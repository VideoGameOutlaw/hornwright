/* Clause compiler.  Works on a Rec (term copied out of the heap).
 *
 * Variables are permanent (environment slots) when they occur in more than
 * one chunk; a chunk ends at a call and at the edges of every control
 * construct.  Permanent slots are ordered by last use, so each call can trim
 * the environment, and each call site carries a liveness mask for the
 * garbage collector.  All variables live on the heap: no unsafe variables. */
#include "hw.h"
#include "ops.h"
#include <stdlib.h>

typedef struct { uint32_t first, last, count, fchunk, lchunk; int home; bool perm, seen, live; int reg; } Var;
typedef struct { uint32_t start, end, lev, inner; int branch; } Con;

static Rec *R;
static Var *V; static uint32_t nV, capV;       /* clause variables, then cut-level pseudo variables */
static Con *cons_; static uint32_t ncon, capcon, conidx;
static int *bparent; static int nbr, capbr;
static W *code; static size_t nc, capc;
static uint32_t pos, chunk, ncalls, nY;
static bool needenv, lastcall_only, allperm, overflow, maybe_wake;
static int tbase, depth, clause_level;
static uint8_t used[MAXX];
static struct { size_t at; W *bits; } *ext; static size_t next_, capext;

static void emit(W w) { if (nc == capc) { capc = capc ? capc * 2 : 256; code = xrealloc(code, capc * 8); } code[nc++] = w; }
static W *cargs(W w, uint32_t *n, uint32_t *a) {
  W *p = &R->c[w >> 3];
  if (TAG(w) == LST) { *n = 2; *a = A_dot; return p; }
  *n = FARITY(*p); *a = FATOM(*p); return p + 1;
}
static bool isvar(W w) { return IS_VARI(w); }
static bool isgoal(W w, uint32_t a, uint32_t n, W **args) {
  if (n == 0) return w == ATOM(a);
  if (TAG(w) != STR) return false;
  uint32_t k, b; *args = cargs(w, &k, &b); return k == n && b == a;
}
static W strip(W g) { W *a; while (isgoal(g, A_colon, 2, &a) && !isvar(a[1])) g = a[1]; return g; }

/* ---- goal classification ---- */
enum { G_CALL, G_CONJ, G_OR, G_ITE, G_SOFT, G_NOT, G_CUT, G_TRUE, G_FAIL, G_UNIFY, G_IS, G_CMP, G_TEST };
static const struct { const char *n; uint32_t ar; int kind, sub; } inl[] = {
  {"=", 2, G_UNIFY, 0}, {"is", 2, G_IS, 0}, {"=:=", 2, G_CMP, T_EQ}, {"=\\=", 2, G_CMP, T_NE}, {"<", 2, G_CMP, T_LT}, {"=<", 2, G_CMP, T_LE},
  {">", 2, G_CMP, T_GT}, {">=", 2, G_CMP, T_GE}, {"var", 1, G_TEST, T_VAR}, {"nonvar", 1, G_TEST, T_NONVAR}, {"atom", 1, G_TEST, T_ATOM},
  {"integer", 1, G_TEST, T_INTEGER}, {"float", 1, G_TEST, T_FLOAT}, {"number", 1, G_TEST, T_NUMBER}, {"atomic", 1, G_TEST, T_ATOMIC},
  {"compound", 1, G_TEST, T_COMPOUND}, {"callable", 1, G_TEST, T_CALLABLE}, {"==", 2, G_TEST, T_EQ}, {"\\==", 2, G_TEST, T_NE},
  {"@<", 2, G_TEST, T_LT}, {"@=<", 2, G_TEST, T_LE}, {"@>", 2, G_TEST, T_GT}, {"@>=", 2, G_TEST, T_GE}};
static int8_t *inltab; static uint32_t ninl;
static bool arith_ok(W e, int d) {
  if (d > 24) return false;
  if (isvar(e) || TAG(e) == INT) return true;
  if (TAG(e) == CON) return arith_op(ATOMI(e), 0) != 0;
  if (TAG(e) != STR) return false;
  uint32_t n, a; W *p = cargs(e, &n, &a);
  if (n > 2 || !arith_op(a, n)) return false;
  for (uint32_t i = 0; i < n; i++) if (!arith_ok(p[i], d + 1)) return false;
  return true;
}
static int classify(W g, W **a, int *sub) {
  if (isvar(g)) return G_CALL;
  if (TAG(g) == CON) return g == ATOM(A_cut) ? G_CUT : g == ATOM(A_true) ? G_TRUE : g == ATOM(A_fail) || g == ATOM(A_false) ? G_FAIL : G_CALL;
  if (TAG(g) != STR) return G_CALL;
  uint32_t n, f; *a = cargs(g, &n, &f);
  if (n == 2) {
    W *b;
    if (f == A_comma) return G_CONJ;
    if (f == A_semi || f == A_bar) return f == A_bar ? G_CALL : isgoal((*a)[0], A_arrow, 2, &b) ? G_ITE : isgoal((*a)[0], A_soft, 2, &b) ? G_SOFT : G_OR;
    if (f == A_arrow) return G_ITE;
    if (f == A_soft) return G_SOFT;
  }
  if (n == 1 && f == A_not) return G_NOT;
  if (!inltab) {
    for (size_t i = 0; i < sizeof inl / sizeof *inl; i++) { uint32_t x = functor(atom(inl[i].n), inl[i].ar); if (x >= ninl) ninl = x + 1; }
    inltab = calloc(ninl, 1);
    for (size_t i = 0; i < sizeof inl / sizeof *inl; i++) inltab[functor(atom(inl[i].n), inl[i].ar)] = (int8_t)(i + 1);
  }
  uint32_t fx = FUNI(R->c[g >> 3]);
  if (fx < ninl && inltab[fx]) {
    int k = inl[inltab[fx] - 1].kind; *sub = inl[inltab[fx] - 1].sub;
    if (k == G_IS && !arith_ok((*a)[1], 0)) return G_CALL;
    if (k == G_CMP && (!arith_ok((*a)[0], 0) || !arith_ok((*a)[1], 0))) return G_CALL;
    return k;
  }
  return G_CALL;
}
static bool simple_test(W g) {
  W *a; int s; g = strip(g); int k = classify(g, &a, &s);
  if (k == G_CONJ) { if (++depth > 5000) return false; bool r = simple_test(a[0]) && simple_test(a[1]); depth--; return r; }
  return k == G_CMP || k == G_TEST || k == G_TRUE || k == G_FAIL;
}

/* ---- pass 1: occurrences ---- */
static bool ancestor(int a, int b) { while (b > a) b = bparent[b]; return a == b; }
static void occ(uint32_t v, int br) {
  Var *x = &V[v];
  if (!x->count++) { x->first = pos; x->fchunk = chunk; x->home = br; }
  while (!ancestor(x->home, br)) x->home = bparent[x->home];
  x->last = pos; x->lchunk = chunk;
}
static W *ostk; static size_t ocap;
static void occs(W t, int br) {
  size_t n = 0;
  for (;;) {
    if (isvar(t)) occ((uint32_t)BOXN(t), br);
    else if (TAG(t) == STR || TAG(t) == LST) {
      uint32_t k, a; W *p = cargs(t, &k, &a);
      if (n + k > ocap) { ocap = (n + k) * 2; ostk = xrealloc(ostk, ocap * 8); }
      while (k) ostk[n++] = p[--k];
    }
    if (!n) return;
    t = ostk[--n];
  }
}
static int newbr(int parent) {
  if (nbr == capbr) { capbr = capbr ? capbr * 2 : 64; bparent = xrealloc(bparent, (size_t)capbr * sizeof(int)); }
  bparent[nbr] = parent; return nbr++;
}
static uint32_t newcon(int br) {
  if (ncon == capcon) { capcon = capcon ? capcon * 2 : 64; cons_ = xrealloc(cons_, capcon * sizeof *cons_); }
  cons_[ncon].branch = br; cons_[ncon].start = pos + 1; return ncon++;
}
static uint32_t newlevel(int br) {
  if (nV == capV) { capV = capV ? capV * 2 : 64; V = xrealloc(V, capV * sizeof *V); }
  memset(&V[nV], 0, sizeof *V); V[nV].perm = true; V[nV].home = br; V[nV].first = pos; V[nV].last = pos; return nV++;
}
static void scan(W g, int br, int lev, bool last, int bdepth) {
  W *a, *b; int sub = 0;
  if (++depth > 20000) resource_error("clause_nesting");
  for (;;) {
    g = strip(g); int k = classify(g, &a, &sub);
    if (k == G_CONJ) { scan(a[0], br, lev, false, bdepth); g = a[1]; continue; }
    if (k == G_OR || k == G_ITE || k == G_SOFT || k == G_NOT) {
      needenv = true; uint32_t ci = newcon(br); bool st = false; pos++;
      W cond = 0, then = 0, els = 0;
      if (k == G_NOT) cond = a[0];
      else if (k == G_OR) { then = a[0]; els = a[1]; }
      else { if (isgoal(g, A_semi, 2, &b)) { els = b[1]; isgoal(b[0], k == G_ITE ? A_arrow : A_soft, 2, &a); } cond = a[0]; then = a[1]; }
      if (k == G_ITE || k == G_NOT) { int dsave = depth; st = simple_test(cond); depth = dsave; }
      uint32_t lv = 0, inner = 0;
      if (!st) chunk++;
      if (k != G_OR && !st) { lv = newlevel(br); cons_[ci].lev = lv; inner = newlevel(br); cons_[ci].inner = inner; }
      int b1 = newbr(br);
      if (cond) scan(cond, b1, st ? lev : (int)inner, false, bdepth + 1);
      if (k != G_OR && !st) { pos++; V[lv].last = pos; }
      if (st) chunk++;
      if (then) scan(then, b1, lev, last, bdepth + 1);
      pos++; chunk++;
      if (els) scan(els, newbr(br), lev, last, bdepth + 1);
      pos++; chunk++; cons_[ci].end = pos; break;
    }
    pos++;
    if (k == G_CUT) { if (lev >= 0) { V[lev].last = pos; V[lev].count++; } else if (chunk > 0 || bdepth) { if (clause_level < 0) { clause_level = (int)newlevel(0); V[clause_level].first = 0; } V[clause_level].last = pos; needenv = true; } break; }
    if (k == G_TRUE || k == G_FAIL) break;
    if (isvar(g)) occ((uint32_t)BOXN(g), br); else occs(g, br);
    if (k == G_CALL) {
      ncalls++;
      if (!last) lastcall_only = false;
      int ar = 1; if (TAG(g) == STR) ar = (int)FARITY(R->c[g >> 3]); else if (TAG(g) == LST) ar = 2;
      if (ar > tbase) tbase = ar;
      chunk++;
    }
    break;
  }
  depth--;
}

/* ---- pass 2: code ---- */
static int talloc(void) {
  int lim = allperm ? MAXX - 8 : TMPX;
  for (int i = tbase; i < lim; i++) if (!used[i]) { used[i] = 1; return i; }
  overflow = true; return MAXX - 2;
}
static void tfree(int r) { if (r >= 0 && r < MAXX) used[r] = 0; }
static void free_dead(void) {
  for (uint32_t i = 0; i < R->nvars; i++) if (V[i].seen && !V[i].perm && V[i].reg >= 0 && V[i].last <= pos) { tfree(V[i].reg); V[i].reg = -1; }
}
/* Liveness of environment slots after position p: trim size and bit mask. */
typedef struct { uint32_t trim; W mask; W *bits; } Meta;
static Meta meta_make(uint32_t p) {
  Meta m = {0, 0, NULL};
  if (nY >= 63) { m.bits = xmalloc((nY / 64 + 1) * 8); memset(m.bits, 0, (nY / 64 + 1) * 8); m.mask = EXTMASK; }
  for (uint32_t i = 0; i < nV; i++) {
    if (!V[i].perm || V[i].last <= p) continue;
    uint32_t r = (uint32_t)V[i].reg; if (r + 1 > m.trim) m.trim = r + 1;
    if (!V[i].seen) continue;
    if (m.bits) m.bits[r / 64] |= (W)1 << (r % 64); else m.mask |= (W)1 << r;
  }
  return m;
}
static void meta_emit(Meta m) {
  emit(((W)(nc + 2) << 16) | m.trim); emit(m.mask);
  if (m.bits) {
    if (next_ == capext) { capext = capext ? capext * 2 : 16; ext = xrealloc(ext, capext * sizeof *ext); }
    ext[next_].at = nc - 1; ext[next_++].bits = m.bits;
  }
}

static void check_wake(void) {
  if (!maybe_wake) return;
  maybe_wake = false; W mask = 0;
  for (uint32_t i = 0; i < R->nvars; i++) if (!V[i].perm && V[i].seen && V[i].reg >= 0 && V[i].last >= pos) {
    if (V[i].reg < TMPX) mask |= (W)1 << V[i].reg; else overflow = true;
  }
  emit(INS(OP_WAKE, needenv ? nY + 1 : 0, 0, 0)); emit(mask);
  meta_emit(meta_make(pos > 0 ? pos - 1 : 0));
}
/* BUILD template for a compound or boxed cell; variables are read or created. */
static void build(W t, int dst) {
  size_t n, start;
  emit(0); start = nc; emit(t);            /* root patched below */
  for (size_t i = start; i < nc; i++) {
    W w = code[i];
    if (TAG(w) == HDR) {
      if (IS_VARI(w)) {
        Var *v = &V[BOXN(w)]; bool first = !v->seen, isvoid = v->count == 1;
        if (first && !isvoid) { v->seen = true; if (!v->perm) v->reg = talloc(); }
        code[i] = TV(isvoid ? 0 : v->reg, v->perm, first, isvoid);
      } else if (!IS_FUN(w)) i += BOXN(w);
      continue;
    }
    if (TAG(w) == CON || TAG(w) == INT) continue;
    W *p = &R->c[w >> 3]; size_t k = TAG(w) == LST ? 2 : TAG(w) == BOX ? BOXN(*p) + 1 : FARITY(*p) + 1;
    code[i] = ((W)(nc - start - 1) << 3) | TAG(w);
    for (size_t j = 0; j < k; j++) emit(p[j]);
  }
  n = nc - start - 1;
  code[start - 1] = INS(OP_BUILD, dst, 0, 0) | ((W)n << 24);
}
static size_t tsize(W t, size_t lim) {
  static W st[512]; size_t n = 0, c = 0; st[n++] = t;
  while (n) {
    t = st[--n]; if (++c > lim) return c;
    if (!isvar(t) && (TAG(t) == STR || TAG(t) == LST)) { uint32_t k, a; W *p = cargs(t, &k, &a); if (k + n > 512) return lim + 1; while (k) st[n++] = p[--k]; }
  }
  return c;
}
static int load(W t);
static void move(int d, int s) { if (d != s) emit(INS(OP_GET_VAR_X, d, s, 0)); }

/* Unify register r with a non-variable term (head arguments and =/2). */
typedef struct { int r; W t; bool own; } Work;
static void match(int r, W t, bool own) {
  static Work *wk; static size_t cw; size_t n = 0;
  if (!cw) { cw = 64; wk = xmalloc(cw * sizeof *wk); }
  wk[n++] = (Work){r, t, own};
  while (n) {
    Work w = wk[--n]; t = w.t;
    if (TAG(t) == CON || TAG(t) == INT) { emit(INS(OP_GET_CONST, w.r, 0, 0)); emit(t); }
    else if (TAG(t) == BOX || tsize(t, 300) > 300) { int x = talloc(); build(t, x); emit(INS(OP_GET_VAL_X, x, w.r, 0)); tfree(x); }
    else {
      uint32_t k, f; W *p = cargs(t, &k, &f);
      if (TAG(t) == LST) emit(INS(OP_GET_LIST, w.r, 0, 0)); else { emit(INS(OP_GET_STR, w.r, 0, 0)); emit(R->c[t >> 3]); }
      size_t mark = n;
      for (uint32_t i = 0; i < k; i++) {
        W x = p[i];
        if (isvar(x)) {
          Var *v = &V[BOXN(x)];
          if (v->count == 1) emit(INS(OP_UNI_VOID, 1, 0, 0));
          else if (!v->seen) { v->seen = true; if (v->perm) emit(INS(OP_UNI_VAR_Y, v->reg, 0, 0)); else { v->reg = talloc(); emit(INS(OP_UNI_VAR_X, v->reg, 0, 0)); } }
          else emit(INS(v->perm ? OP_UNI_VAL_Y : OP_UNI_VAL_X, v->reg, 0, 0));
        } else if (TAG(x) == CON || TAG(x) == INT) { emit(INS(OP_UNI_CONST, 0, 0, 0)); emit(x); }
        else {
          int tr = talloc(); emit(INS(OP_UNI_VAR_X, tr, 0, 0));
          if (n == cw) { cw *= 2; wk = xrealloc(wk, cw * sizeof *wk); }
          wk[n++] = (Work){tr, x, true};
        }
      }
      for (size_t i = mark, j = n; i + 1 < j; i++, j--) { Work s = wk[i]; wk[i] = wk[j - 1]; wk[j - 1] = s; }
    }
    if (w.own) tfree(w.r);
  }
}
/* Load a term into some register; the result may be a variable's own register. */
static bool load_own;
static int load(W t) {
  int r; load_own = true;
  if (isvar(t)) {
    Var *v = &V[BOXN(t)];
    if (v->seen && !v->perm) { load_own = false; return v->reg; }
    r = talloc();
    if (v->seen) emit(INS(OP_PUT_VAL_Y, v->reg, r, 0));
    else if (v->perm) { v->seen = true; emit(INS(OP_PUT_VAR_Y, v->reg, r, 0)); }
    else { emit(INS(OP_PUT_VAR_X, r, r, 0)); if (v->count > 1) { v->seen = true; v->reg = r; load_own = false; } }
    return r;
  }
  r = talloc();
  if (TAG(t) == CON || TAG(t) == INT) { emit(INS(OP_PUT_CONST, r, 0, 0)); emit(t); } else build(t, r);
  return r;
}
static void init_var(uint32_t i) {
  Var *v = &V[i]; if (v->seen) return;
  v->seen = true;
  if (v->perm) emit(INS(OP_PUT_VAR_Y, v->reg, MAXX - 1, 0));
  else { v->reg = talloc(); emit(INS(OP_PUT_VAR_X, v->reg, v->reg, 0)); }
}
static bool occurs_in(W t, uint32_t v) {
  if (isvar(t)) return BOXN(t) == v;
  static W st[512]; size_t n = 0; st[n++] = t;
  while (n) {
    t = st[--n]; if (isvar(t)) { if (BOXN(t) == v) return true; continue; }
    if (TAG(t) == STR || TAG(t) == LST) { uint32_t k, a; W *p = cargs(t, &k, &a); if (k + n > 512) return true; while (k) st[n++] = p[--k]; }
  }
  return false;
}
static void gen_unify(W a, W b) {
  if (isvar(b) && (!isvar(a) || !V[BOXN(b)].seen)) { W t = a; a = b; b = t; }
  if (isvar(a)) {
    uint32_t vi = (uint32_t)BOXN(a); Var *v = &V[vi];
    if (!v->seen && occurs_in(b, vi)) { if (a == b && v->count == 2) return; init_var(vi); if (a == b) return; }
    if (!v->seen) {
      if (v->count == 1) {                     /* the other side still introduces its variables */
        if (!isvar(b) && TAG(b) != CON && TAG(b) != INT) { int x = talloc(); build(b, x); tfree(x); }
        else if (isvar(b) && !V[BOXN(b)].seen && V[BOXN(b)].count > 1) init_var((uint32_t)BOXN(b));
        return;
      }
      int r = load(b); bool own = load_own;
      v->seen = true;
      if (v->perm) { emit(INS(OP_GET_VAR_Y, v->reg, r, 0)); if (own) tfree(r); }
      else if (own) v->reg = r;
      else { v->reg = talloc(); move(v->reg, r); }
      return;
    }
    int r = load(a); bool own = load_own; maybe_wake = true;
    if (isvar(b)) {
      Var *w = &V[BOXN(b)];
      emit(INS(w->perm ? OP_GET_VAL_Y : OP_GET_VAL_X, w->reg, r, 0)); if (own) tfree(r);
    } else match(r, b, own);
    return;
  }
  if ((TAG(a) == CON || TAG(a) == INT) && (TAG(b) == CON || TAG(b) == INT)) { if (a != b) emit(INS(OP_FAIL, 0, 0, 0)); return; }
  int x = load(a); bool ox = load_own; int y = load(b); bool oy = load_own; maybe_wake = true;
  emit(INS(OP_GET_VAL_X, x, y, 0)); if (ox) tfree(x);
  if (oy) tfree(y);
}
/* A variable on the left is evaluated before a compound right operand, so
 * errors surface in left-to-right order. */
static int eval_first(int x, bool *own, W l, W r) {
  if (!isvar(l) || isvar(r) || TAG(r) == INT) return x;
  int d = *own ? x : talloc(); *own = true; emit(INS(OP_AREVAL, d, x, 0)); return d;
}
static int expr(W e, bool *own) {
  if (isvar(e) || TAG(e) == INT) { int r = load(e); *own = load_own; return r; }
  if (TAG(e) == CON) { int r = load(e); emit(INS(OP_AREVAL, r, r, 0)); *own = true; return r; }
  uint32_t n, a; W *p = cargs(e, &n, &a); bool o1, o2 = false;
  int x = expr(p[0], &o1), d; W op = (W)arith_op(a, n);
  if (n == 2) x = eval_first(x, &o1, p[0], p[1]);
  if (n == 1) { d = o1 ? x : talloc(); emit(INS(OP_AR1, d, x, op)); *own = true; return d; }
  if (TAG(p[1]) == INT) { d = o1 ? x : talloc(); emit(INS(OP_AR2, d, x, 0xFFFF) | (op << 56)); emit(p[1]); *own = true; return d; }
  int y = expr(p[1], &o2);
  d = o1 ? x : o2 ? y : talloc(); emit(INS(OP_AR2, d, x, y) | (op << 56));
  if (o1 && o2) tfree(y);
  *own = true; return d;
}
static void gen_call(W g, bool last) {
  uint32_t n, f; W one[1], *a; W hdr;
  if (isvar(g) || TAG(g) == BOX || TAG(g) == INT) { one[0] = g; a = one; n = 1; hdr = MKFUN(functor(A_call, 1)); }
  else if (TAG(g) == CON) { n = 0; a = one; hdr = MKFUN(functor(ATOMI(g), 0)); }
  else { a = cargs(g, &n, &f); hdr = TAG(g) == LST ? F_dot : R->c[g >> 3]; }
  Pred *pr = pred_get(FUNI(hdr));
  /* Variables first met here and used more than once become heap variables now. */
  static uint32_t *cnt; static size_t ccap;
  if (R->nvars > ccap) { ccap = R->nvars * 2; cnt = xrealloc(cnt, ccap * 4); }
  if (R->nvars) memset(cnt, 0, R->nvars * 4);
  uint8_t src[MAXX]; memset(src, 0, sizeof src);
  size_t sn = 0;
  for (uint32_t i = 0; i < n; i++) {
    W t = a[i]; sn = 0;
    for (;;) {
      if (isvar(t)) { uint32_t v = (uint32_t)BOXN(t); cnt[v]++; if (!V[v].seen && cnt[v] == 2) init_var(v); if (V[v].seen && !V[v].perm) src[V[v].reg] = 1; }
      else if (TAG(t) == STR || TAG(t) == LST) { uint32_t k, x; W *p = cargs(t, &k, &x); if (sn + k > ocap) { ocap = (sn + k) * 2; ostk = xrealloc(ostk, ocap * 8); } while (k) ostk[sn++] = p[--k]; }
      if (!sn) break;
      t = ostk[--sn];
    }
  }
  int from[MAXX]; int tmp[64], ntmp = 0; uint32_t nm = 0; int mv[MAXX]; mv[0] = 0;
  for (uint32_t i = 0; i < n; i++) {
    from[i] = -1; W t = a[i];
    if (isvar(t)) { Var *v = &V[BOXN(t)]; if (v->seen && !v->perm) { from[i] = v->reg; } }
    else if (TAG(t) != CON && TAG(t) != INT) {
      if (!src[i] || (TAG(t) == BOX && i >= MAXX)) { build(t, (int)i); from[i] = (int)i; src[i] = 1; }
      else { int x = talloc(); build(t, x); from[i] = x; if (ntmp < 64) tmp[ntmp++] = x; }
    }
  }
  for (uint32_t i = 0; i < n; i++) if (from[i] >= 0 && from[i] != (int)i) mv[nm++] = (int)i;
  while (nm) {
    bool done = false;
    for (uint32_t m = 0; m < nm; m++) {
      bool busy = false; for (uint32_t q = 0; q < nm; q++) if (q != m && from[mv[q]] == mv[m]) busy = true;
      if (!busy) { move(mv[m], from[mv[m]]); mv[m] = mv[--nm]; done = true; break; }
    }
    if (!done) { int x = talloc(); move(x, from[mv[0]]); int old = from[mv[0]]; for (uint32_t q = 0; q < nm; q++) if (from[mv[q]] == old) from[mv[q]] = x; if (ntmp < 64) tmp[ntmp++] = x; }
  }
  for (uint32_t i = 0; i < n; i++) if (from[i] < 0) {
    W t = a[i];
    if (!isvar(t)) { emit(INS(OP_PUT_CONST, i, 0, 0)); emit(t); continue; }
    Var *v = &V[BOXN(t)];
    if (v->perm) { emit(INS(v->seen ? OP_PUT_VAL_Y : OP_PUT_VAR_Y, v->reg, i, 0)); v->seen = true; }
    else emit(INS(OP_PUT_VAR_X, i, i, 0));
  }
  while (ntmp) tfree(tmp[--ntmp]);
  memset(used, 0, sizeof used);              /* the chunk ends: all temporaries die */
  for (uint32_t i = 0; i < R->nvars; i++) if (!V[i].perm) V[i].reg = -1;
  maybe_wake = false;
  if (last) { if (needenv) emit(INS(OP_DEALLOCATE, 0, 0, 0)); emit(INS(OP_EXECUTE, 0, 0, 0)); emit((W)(uintptr_t)pr); }
  else { emit(INS(OP_CALL, 0, 0, 0)); emit((W)(uintptr_t)pr); meta_emit(meta_make(pos)); }
}
static void proceed(void) { if (needenv) emit(INS(OP_DEALLOCATE, 0, 0, 0)); emit(INS(OP_PROCEED, 0, 0, 0)); }

/* else-targets waiting for a label */
typedef struct { size_t *at; size_t n, cap; } Patch;
static void patch_add(Patch *p, size_t at) { if (p->n == p->cap) { p->cap = p->cap ? p->cap * 2 : 8; p->at = xrealloc(p->at, p->cap * sizeof(size_t)); } p->at[p->n++] = at; }
static void patch_here(Patch *p) { for (size_t i = 0; i < p->n; i++) code[p->at[i]] = (W)(int64_t)(nc - p->at[i]); free(p->at); p->at = NULL; p->n = p->cap = 0; }

static void gen_test(int kind, int sub, W *a, Patch *els) {
  if (kind == G_CMP) {
    bool o1, o2; int x = expr(a[0], &o1), y = -1; x = eval_first(x, &o1, a[0], a[1]);
    if (TAG(a[1]) == INT) { emit(INS(OP_CMP, x, 0xFFFF, sub)); emit(0); emit(a[1]); if (els) patch_add(els, nc - 2); }
    else { y = expr(a[1], &o2); emit(INS(OP_CMP, x, y, sub)); emit(0); if (els) patch_add(els, nc - 1); if (o2) tfree(y); }
    if (o1) tfree(x);
    return;
  }
  bool bin = sub >= T_EQ; int x = load(a[0]); bool o1 = load_own, o2 = false; int y = 0;
  if (bin) { y = load(a[1]); o2 = load_own; }
  emit(INS(OP_TEST, x, y, sub)); emit(0); if (els) patch_add(els, nc - 1);
  if (o1) tfree(x);
  if (o2) tfree(y);
}
static void gen_tests(W g, Patch *els) {
  W *a; int sub = 0;
  for (;;) {
    g = strip(g); int k = classify(g, &a, &sub);
    if (k == G_CONJ) { gen_tests(a[0], els); g = a[1]; continue; }
    pos++;
    if (k == G_FAIL) { emit(INS(OP_JUMP, 0, 0, 0)); emit(0); patch_add(els, nc - 1); }
    else if (k != G_TRUE) { gen_test(k, sub, a, els); free_dead(); }
    return;
  }
}
static void gen(W g, int lev, bool last) {
  W *a, *b; int sub = 0;
  if (++depth > 20000) resource_error("clause_nesting");
  for (;;) {
    g = strip(g); int k = classify(g, &a, &sub);
    if (k == G_CONJ) { gen(a[0], lev, false); g = a[1]; continue; }
    if (k == G_OR || k == G_ITE || k == G_SOFT || k == G_NOT) {
      Con cn = cons_[conidx++]; pos++;
      W cond = 0, then = 0, els = 0; bool st = false;
      if (k == G_NOT) cond = a[0];
      else if (k == G_OR) { then = a[0]; els = a[1]; }
      else { if (isgoal(g, A_semi, 2, &b)) { els = b[1]; isgoal(b[0], k == G_ITE ? A_arrow : A_soft, 2, &a); } cond = a[0]; then = a[1]; }
      if (k == G_ITE || k == G_NOT) { int ds = depth; st = simple_test(cond); depth = ds; }
      for (uint32_t i = 0; i < R->nvars; i++)
        if (!V[i].seen && V[i].count && V[i].home == cn.branch && V[i].first >= cn.start && V[i].first <= cn.end && V[i].perm) init_var(i);
      check_wake();
      uint32_t lv = 0; Meta altm = {0, 0, NULL}; Patch pe = {0}, pend = {0}; size_t tr = 0;
      if (st) {
        gen_tests(cond, &pe);
        if (k == G_NOT) { emit(INS(OP_FAIL, 0, 0, 0)); }
        else gen(then, lev, last);
      } else {
        if (k != G_OR) { lv = cn.lev; V[lv].seen = true; emit(INS(OP_GET_LEVEL, V[lv].reg, 1, 0)); }
        emit(INS(OP_TRY_OR, nY, 0, 0)); tr = nc; emit(0); altm = meta_make(cn.start);
        if (cond) {
          if (V[cn.inner].count) { V[cn.inner].seen = true; emit(INS(OP_GET_LEVEL, V[cn.inner].reg, 1, 0)); }
          gen(cond, (int)cn.inner, false); pos++; check_wake();
        }
        if (k == G_NOT) { emit(INS(OP_CUT_Y, V[lv].reg, 0, 0)); emit(INS(OP_FAIL, 0, 0, 0)); }
        else { if (k != G_OR) emit(INS(k == G_SOFT ? OP_SOFTCUT : OP_CUT_Y, V[lv].reg, 0, 0)); gen(then, lev, last); }
      }
      pos++;
      if (!last && k != G_NOT) { emit(INS(OP_JUMP, 0, 0, 0)); emit(0); patch_add(&pend, nc - 1); }
      if (st) patch_here(&pe);
      else { code[tr] = (W)(int64_t)(nc - tr); emit(INS(OP_TRUST_OR, 0, 0, 0)); meta_emit(altm); }
      memset(used, 0, sizeof used); maybe_wake = false;
      if (els) gen(els, lev, last);
      else if (k != G_NOT) { if (k == G_ITE || k == G_SOFT) emit(INS(OP_FAIL, 0, 0, 0)); }
      else if (last) proceed();
      pos++;
      patch_here(&pend); memset(used, 0, sizeof used); maybe_wake = true; break;
    }
    pos++;
    bool isinl = true;
    switch (k) {
      case G_CUT:
        check_wake();
        if (lev >= 0) emit(INS(OP_CUT_Y, V[lev].reg, 0, 0));
        else if (clause_level >= 0) emit(INS(OP_CUT_Y, V[clause_level].reg, 0, 0));
        else emit(INS(OP_NECK_CUT, 0, 0, 0));
        break;
      case G_TRUE: break;
      case G_FAIL: emit(INS(OP_FAIL, 0, 0, 0)); break;
      case G_UNIFY: gen_unify(a[0], a[1]); break;
      case G_IS: {
        bool own; int r = expr(a[1], &own);
        if (isvar(a[1]) || TAG(a[1]) == CON) { int d = own ? r : talloc(); emit(INS(OP_AREVAL, d, r, 0)); r = d; own = true; }
        if (isvar(a[0])) {
          Var *v = &V[BOXN(a[0])];
          if (v->seen) { emit(INS(v->perm ? OP_GET_VAL_Y : OP_GET_VAL_X, v->reg, r, 0)); maybe_wake = true; if (own) tfree(r); }
          else if (v->count == 1) { if (own) tfree(r); }
          else if (v->perm) { v->seen = true; emit(INS(OP_GET_VAR_Y, v->reg, r, 0)); if (own) tfree(r); }
          else { v->seen = true; if (own) v->reg = r; else { v->reg = talloc(); move(v->reg, r); } }
        } else { match(r, a[0], own); maybe_wake = true; }
        break; }
      case G_CMP: case G_TEST: check_wake(); gen_test(k, sub, a, NULL); break;
      default: isinl = false; gen_call(g, last);
    }
    if (isinl) { free_dead(); if (last) proceed(); }
    break;
  }
  depth--;
}

static Clause *compile_rec(Rec *r, W head, W body) {
  R = r; uint32_t n = 0, f; W *a = NULL;
  if (TAG(head) == STR || TAG(head) == LST) a = cargs(head, &n, &f);
  if (n > MAXX - 110) resource_error("predicate_arity");
  for (allperm = n > 40;; allperm = true) {
    nV = r->nvars; if (nV > capV || !V) { capV = nV * 2 + 16; V = xrealloc(V, capV * sizeof *V); }
    memset(V, 0, nV * sizeof *V); for (uint32_t i = 0; i < nV; i++) V[i].reg = -1;
    ncon = 0; nbr = 0; newbr(-1); pos = 0; chunk = 0; ncalls = 0; needenv = false; lastcall_only = true; overflow = false; depth = 0; clause_level = -1;
    tbase = (int)n;
    for (uint32_t i = 0; i < n; i++) occs(a[i], 0);
    scan(body, 0, -1, true, 0);
    if (ncalls && (!lastcall_only || ncalls > 1)) needenv = true;
    for (uint32_t i = 0; i < r->nvars; i++) { V[i].perm = V[i].count > 1 && (allperm || V[i].fchunk != V[i].lchunk || V[i].home < 0); if (V[i].perm) needenv = true; }
    /* order slots by decreasing last use */
    nY = 0; uint32_t *ord = tmp_alloc((nV + 1) * 4);
    for (uint32_t i = 0; i < nV; i++) if (V[i].perm) ord[nY++] = i;
    for (uint32_t i = 1; i < nY; i++) { uint32_t x = ord[i], j = i; while (j && V[ord[j - 1]].last < V[x].last) { ord[j] = ord[j - 1]; j--; } ord[j] = x; }
    for (uint32_t i = 0; i < nY; i++) V[ord[i]].reg = (int)i;
    if (nY > 60000) resource_error("permanent_variables");
    conidx = 0; nc = 0; next_ = 0; pos = 0; depth = 0; memset(used, 0, sizeof used); maybe_wake = false;
    if (needenv) emit(INS(OP_ALLOCATE, nY, 0, 0));
    if (clause_level >= 0) { V[clause_level].seen = true; emit(INS(OP_GET_LEVEL, V[clause_level].reg, 0, 0)); }
    for (uint32_t i = 0; i < n; i++) {
      W t = a[i];
      if (isvar(t)) {
        Var *v = &V[BOXN(t)];
        if (v->count == 1) continue;
        if (!v->seen) { v->seen = true; if (v->perm) emit(INS(OP_GET_VAR_Y, v->reg, i, 0)); else { v->reg = (int)i; used[i] = 1; } }
        else { emit(INS(v->perm ? OP_GET_VAL_Y : OP_GET_VAL_X, v->reg, i, 0)); maybe_wake = true; }
      } else { match((int)i, t, false); maybe_wake = true; }
    }
    free_dead();
    if (body == ATOM(A_true)) proceed(); else { gen(body, -1, true); }
    if (!overflow || allperm) break;
    while (next_) free(ext[--next_].bits);
  }
  if (overflow) resource_error("registers");
  for (size_t i = 0; i < next_; i++) {
    code[ext[i].at] = EXTMASK | (W)(nc - ext[i].at);
    for (uint32_t j = 0; j < nY / 64 + 1; j++) emit(ext[i].bits[j]);
    free(ext[i].bits);
  }
  Clause *c = xmalloc(sizeof *c + nc * 8); memset(c, 0, sizeof *c); c->rec = r; c->ncode = (uint32_t)nc; memcpy(c->code, code, nc * 8);
  c->death = ALIVE_FOREVER; 
  uint32_t fx = TAG(head) == CON ? functor(ATOMI(head), 0) : TAG(head) == LST ? FUNI(F_dot) : FUNI(R->c[head >> 3]);
  c->pred = pred_get(fx);
  for (uint32_t i = 0; i < NKEYS && i < n; i++) {
    W t = a[i];
    c->key[i] = isvar(t) ? 0 : TAG(t) == CON || TAG(t) == INT ? t : TAG(t) == LST ? F_dot : TAG(t) == STR ? R->c[t >> 3] : 1;
    if (TAG(t) == BOX && !isvar(t)) { W *p = &R->c[t >> 3]; W h = 1469598103934665603u; for (size_t j = 0; j <= BOXN(*p); j++) h = (h ^ p[j]) * 1099511628211u; c->key[i] = (h << 4) | 15; }
  }
  return c;
}

Clause *compile_clause(W t) {                  /* t is Head:-Body, checked by the caller */
  Rec *r = rec_make(t, false);
  if (r->n > 200000 && !is_acyclic(t)) { free(r); repr_error("cyclic_term"); }
  W *p = &r->c[(r->c[0] >> 3) + 1];
  return compile_rec(r, p[0], p[1]);
}

/* Body check for call/1 and assert: control constructs down to callables. */
bool body_ok(W g) {
  static W *st; static size_t cap; size_t n = 0;
  if (!cap) { cap = 64; st = xmalloc(cap * 8); }
  size_t steps = 0; st[n++] = g; W root = g;
  while (n) {
    g = deref(st[--n]);
    if (++steps == 1u << 18 && !is_acyclic(root)) repr_error("cyclic_term");
    if (IS_VAR(g)) continue;
    if (!is_callable(g)) return false;
    if (TAG(g) != STR) continue;
    uint32_t k, a; W *p = term_args(g, &k, &a);
    if ((k == 2 && (a == A_comma || a == A_semi || a == A_arrow || a == A_soft)) || (k == 1 && a == A_not)) {
      if (n + 2 > cap) { cap *= 2; st = xrealloc(st, cap * 8); }
      while (k) st[n++] = p[--k];
    }
  }
  return true;
}
/* A goal containing control becomes an anonymous clause over its variables. */
Clause *compile_goal(W goal, W *list, uint32_t *nv) {
  W vars = term_vars(goal, NIL, false); size_t n; list_kind(vars, &n); W head;
  uint32_t a = atom("$call");
  bool many = n > 200; uint32_t m = many ? 1 : (uint32_t)n;
  W *p = heap(n + 1); p[0] = MKFUN(functor(many ? atom("v") : a, (uint32_t)n)); W l = vars;
  for (size_t i = 1; i <= n; i++) { p[i] = PTR(l)[0]; l = deref(PTR(l)[1]); }
  head = n ? MK(p, STR) : ATOM(a); *list = many ? MK(p, STR) : n ? MK(p, STR) : 0; *nv = m;
  if (many) { W *q = heap(2); q[0] = MKFUN(functor(a, 1)); q[1] = head; head = MK(q, STR); }
  return compile_clause(mkstr(":-", 2, head, goal));
}

static const char *const opname[] = {
#define X(n, k) #n,
  OPS(X)
#undef X
};
static const int oplen[] = {
#define X(n, k) k,
  OPS(X)
#undef X
};
static void put_operand(Buf *o, W w) {
  if (TAG(w) == CON) write_atom(o, w, true);
  else if (TAG(w) == INT) { char t[32]; snprintf(t, sizeof t, "%lld", (long long)INTV(w)); buf_put(o, t, strlen(t)); }
  else if (IS_FUN(w)) { write_atom(o, ATOM(FATOM(w)), true); char t[16]; snprintf(t, sizeof t, "/%u", FARITY(w)); buf_put(o, t, strlen(t)); }
}
void disassemble(Clause *c, Buf *o) {
  char t[128];
  for (uint32_t i = 0; i < c->ncode;) {
    W w = c->code[i]; unsigned op = w & 0xFF; if (op >= OP_COUNT) break;
    snprintf(t, sizeof t, "%5u  %-12s", i, opname[op]); for (char *q = t; *q; q++) if (*q >= 'A' && *q <= 'Z') *q = (char)(*q + 32);
    buf_put(o, t, strlen(t));
    if (op == OP_BUILD) { snprintf(t, sizeof t, " x%u, %llu cells", IA(w), (unsigned long long)(w >> 24)); buf_put(o, t, strlen(t)); i += 2 + (uint32_t)(w >> 24); }
    else {
      if (op == OP_CALL || op == OP_EXECUTE) { Pred *p = (Pred *)(uintptr_t)c->code[i + 1]; buf_c(o, ' '); write_atom(o, ATOM(p->atom), true); snprintf(t, sizeof t, "/%u", p->arity); buf_put(o, t, strlen(t)); }
      else { snprintf(t, sizeof t, " %u, %u, %u", IA(w), IB(w), IC(w)); buf_put(o, t, strlen(t)); }
      if (op == OP_CALL) { snprintf(t, sizeof t, "  keep %u, live %llx", META_TRIM(c->code[i + 2]), (unsigned long long)c->code[i + 3]); buf_put(o, t, strlen(t)); }
      if (op == OP_JUMP || op == OP_TRY_OR) { snprintf(t, sizeof t, " -> %u", (uint32_t)(i + 1 + c->code[i + 1])); buf_put(o, t, strlen(t)); }
      if (oplen[op] == 1 && op != OP_EXECUTE && op != OP_JUMP && op != OP_TRY_OR && op != OP_TEST) { buf_put(o, "  ", 2); put_operand(o, c->code[i + 1]); }
      int k = oplen[op];
      if (op == OP_AR2) k = IC(w) == 0xFFFF;
      if (op == OP_CMP) k = IB(w) == 0xFFFF ? 2 : 1;
      i += 1 + (uint32_t)k;
    }
    buf_c(o, '\n');
    if ((op == OP_PROCEED || op == OP_EXECUTE) && i < c->ncode && (c->code[i] & 0xFF) >= OP_COUNT) break;
  }
}
