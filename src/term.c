/* Term operations.  All traversals use explicit stacks, and switch to
 * memoising visited pairs after a step budget so cyclic terms terminate. */
#include "hw.h"
#include <stdlib.h>
#include <stdarg.h>
#include <math.h>

W mkvar(void) { W *p = heap(1); return *p = MK(p, REF); }
W mkatom(const char *s) { return ATOM(atom(s)); }
W mkfloat(double d) { W *p = heap(2); p[0] = MKBOX(1, BT_FLT); memcpy(p + 1, &d, 8); return MK(p, BOX); }
double dbl(W b) { double d; memcpy(&d, PTR(b) + 1, 8); return d; }
W mkint(int64_t i) {
  if (FITS_SMALL(i)) return MKINT(i);
  uint32_t l[2]; uint64_t u = i < 0 ? 0 - (uint64_t)i : (uint64_t)i; l[0] = (uint32_t)u; l[1] = (uint32_t)(u >> 32);
  return big_w((Big){i < 0, 2, l});
}
W mkstring(const char *s, size_t n) {
  size_t nw = 1 + (n + 8) / 8; W *p = heap(nw + 1); p[0] = MKBOX(nw, BT_STR); p[nw] = 0; p[1] = n; memcpy(p + 2, s, n); return MK(p, BOX);
}
W mkstr(const char *name, int n, ...) {
  va_list ap; va_start(ap, n);
  W *p = heap((size_t)n + 1); p[0] = MKFUN(functor(atom(name), (uint32_t)n));
  for (int i = 1; i <= n; i++) p[i] = va_arg(ap, W);
  va_end(ap); return MK(p, STR);
}
W mkcons(W h, W t) { W *p = heap(2); p[0] = h; p[1] = t; return MK(p, LST); }
W *term_args(W t, uint32_t *n, uint32_t *a) {
  W *p = PTR(t);
  if (TAG(t) == LST) { *n = 2; *a = A_dot; return p; }
  *n = FARITY(*p); *a = FATOM(*p); return p + 1;
}
bool is_callable(W t) { return TAG(t) == CON || TAG(t) == STR || TAG(t) == LST; }

/* ---- visited sets ---- */
typedef struct { W a, b; uint64_t stamp; } PE;
static PE *pset; static size_t pcap, pn; static uint64_t pstamp;
static void pset_reset(void) { pstamp++; pn = 0; if (!pcap) { pcap = 1024; pset = calloc(pcap, sizeof *pset); } }
static PE *pset_find(W a, W b) {
  size_t h = (size_t)((a * 0x9E3779B97F4A7C15u ^ b * 0xC2B2AE3D27D4EB4Fu) >> 20) & (pcap - 1);
  while (pset[h].stamp == pstamp && (pset[h].a != a || pset[h].b != b)) h = (h + 1) & (pcap - 1);
  return &pset[h];
}
static bool pset_add(W a, W b, W val) {        /* true when already present */
  (void)val;
  PE *e = pset_find(a, b); if (e->stamp == pstamp) return true;
  *e = (PE){a, b, pstamp};
  if (++pn * 2 > pcap) {
    PE *old = pset; size_t oc = pcap; pcap *= 2; pset = calloc(pcap, sizeof *pset);
    for (size_t i = 0; i < oc; i++) if (old[i].stamp == pstamp) *pset_find(old[i].a, old[i].b) = old[i];
    free(old);
  }
  return false;
}
#define BUDGET 200000

static W *stk; static size_t scap, sn;
static void push(W w) { if (sn == scap) { scap = scap ? scap * 2 : 4096; stk = xrealloc(stk, scap * 8); } stk[sn++] = w; }

/* ---- binding ---- */
void trail_grow(void) { resource_error("trail"); }
static inline void trail_push(W w) { if (M.tr >= M.trmax) resource_error("trail"); M.TR0[M.tr++] = w; }
void trail_value(W *addr) {
  if (addr >= M.HB && addr < M.H && addr >= M.hbase) return;
  trail_push(*addr); trail_push(MK(addr, 1));
}
void bind(W v, W val) {
  W *p = PTR(v);
  if (TAG(v) == REF) {
    if (TAG(val) == ATT) val = MK(PTR(val), REF);      /* a plain variable always points at the attributed one */
    else if (TAG(val) == REF && PTR(val) > p) { W *q = PTR(val); *q = v; if (q < M.HB) trail_push(MK(q, 0)); return; }
    *p = val; if (p < M.HB) trail_push(MK(p, 0));
    return;
  }
  if (TAG(val) == REF) { W *q = PTR(val); *q = MK(p, REF); if (q < M.HB) trail_push(MK(q, 0)); return; }
  W ref = TAG(val) == ATT ? MK(PTR(val), REF) : val;
  W *g = heap(3); g[0] = MKFUN(functor(atom("wakeup"), 2)); g[1] = p[1]; g[2] = ref;
  M.wake = mkcons(MK(g, STR), M.wake ? M.wake : NIL);
  trail_value(p); *p = ref;
}

static bool occurs(W v, W t) {
  size_t base = sn, steps = 0; bool memo = false, found = false; push(t);
  while (sn > base) {
    W w = deref(stk[--sn]);
    if (w == v) { found = true; break; }
    if (TAG(w) != STR && TAG(w) != LST) continue;
    if (++steps == BUDGET) { memo = true; pset_reset(); }
    if (memo && pset_add(w, 1, 0)) continue;
    uint32_t n, a; W *p = term_args(w, &n, &a);
    while (n--) push(p[n]);
  }
  sn = base; return found;
}

bool unify(W a, W b) {
  size_t base = sn, steps = 0; bool memo = false;
  push(a); push(b);
  while (sn > base) {
    b = deref(stk[--sn]); a = deref(stk[--sn]);
  again:
    if (a == b) continue;
    if (IS_VAR(a) || IS_VAR(b)) {
      if (!IS_VAR(a) || (TAG(a) == ATT && TAG(b) == REF)) { W t = a; a = b; b = t; }
      if (M.occurs_check && (TAG(b) == STR || TAG(b) == LST) && occurs(a, b)) {
        sn = base;
        if (M.occurs_error) throw_term(mkstr("error", 2, mkstr("occurs_check", 2, TAG(a) == ATT ? MK(PTR(a), REF) : a, b), mkvar()));
        return false;
      }
      bind(a, b); continue;
    }
    if (TAG(a) != TAG(b)) { sn = base; return false; }
    if (TAG(a) == BOX) {
      W *p = PTR(a), *q = PTR(b);
      if (p[0] != q[0] || memcmp(p + 1, q + 1, BOXN(p[0]) * 8)) { sn = base; return false; }
      continue;
    }
    if (TAG(a) != STR && TAG(a) != LST) { sn = base; return false; }
    if (TAG(a) == STR && *PTR(a) != *PTR(b)) { sn = base; return false; }
    if (++steps == BUDGET) { memo = true; pset_reset(); }
    if (memo && pset_add(a, b, 0)) continue;
    uint32_t n, at; W *p = term_args(a, &n, &at), *q = term_args(b, &n, &at);
    for (uint32_t i = n - 1; i > 0; i--) { push(p[i]); push(q[i]); }
    a = deref(p[0]); b = deref(q[0]);
    if (n) goto again;
  }
  return true;
}

/* ---- standard order: Var < Float < Integer/Rational < Atom < String < Compound ---- */
static int rank(W w) {
  switch (TAG(w)) {
    case REF: case ATT: return 0;
    case INT: return 2;
    case CON: return 3;
    case BOX: return IS_FLT(w) ? 1 : IS_STRING(w) ? 4 : 2;
    default: return 5;
  }
}
static int cmp_text(const char *a, size_t n, const char *b, size_t m) {
  int c = memcmp(a, b, n < m ? n : m); return c ? (c < 0 ? -1 : 1) : n < m ? -1 : n > m;
}
int compare(W a, W b) {
  size_t base = sn, steps = 0; bool memo = false; int r = 0;
  push(b); push(a);
  while (sn > base) {
    a = deref(stk[--sn]); b = deref(stk[--sn]);
    if (a == b) continue;
    int x = rank(a), y = rank(b);
    if (x != y) { r = x < y ? -1 : 1; break; }
    if (x == 0) { r = PTR(a) < PTR(b) ? -1 : PTR(a) > PTR(b); if (r) break; continue; }
    if (x == 1) { double f = dbl(a), g = dbl(b); r = f < g ? -1 : f > g; if (!r) r = f != f || g != g ? (g != g) - (f != f) : signbit(g) ? !signbit(f) : -!!signbit(f); if (r) break; continue; }
    if (x == 2) { tmp_alloc(0); r = num_cmp(a, b); if (r) break; continue; }
    if (x == 3) { r = cmp_text(ATOMSTR(a), ATOMLEN(a), ATOMSTR(b), ATOMLEN(b)); if (r) break; continue; }
    if (x == 4) { r = cmp_text((char *)(PTR(a) + 2), PTR(a)[1], (char *)(PTR(b) + 2), PTR(b)[1]); if (r) break; continue; }
    uint32_t n, m, f, g; W *p = term_args(a, &n, &f), *q = term_args(b, &m, &g);
    if (n != m) { r = n < m ? -1 : 1; break; }
    if (f != g) { r = cmp_text(atoms[f].s, atoms[f].len, atoms[g].s, atoms[g].len); if (r) break; }
    if (++steps == BUDGET) { memo = true; pset_reset(); }
    if (memo && pset_add(a, b, 0)) continue;
    while (n--) { push(q[n]); push(p[n]); }
  }
  sn = base; return r;
}

int list_kind(W t, size_t *len) {
  size_t n = 0, lim = 1; W slow = 0; t = deref(t);
  while (TAG(t) == LST) {
    if (t == slow) { *len = n; return 3; }
    if (n == lim) { slow = t; lim *= 2; }
    n++; t = deref(PTR(t)[1]);
  }
  *len = n; return t == NIL ? 0 : IS_VAR(t) ? 1 : 2;
}

bool is_ground(W t) {
  size_t base = sn, steps = 0; bool memo = false; push(t);
  while (sn > base) {
    W w = deref(stk[--sn]);
    if (IS_VAR(w)) { sn = base; return false; }
    if (TAG(w) != STR && TAG(w) != LST) continue;
    if (++steps == BUDGET) { memo = true; pset_reset(); }
    if (memo && pset_add(w, 1, 0)) continue;
    uint32_t n, a; W *p = term_args(w, &n, &a); while (n--) push(p[n]);
  }
  return true;
}

W term_vars(W t, W tail, bool attonly) {
  size_t base = sn, steps = 0, nv = 0; bool memo = false;
  static W *undo; static size_t ucap; push(t);
  while (sn > base) {
    W w = deref(stk[--sn]);
    if (IS_VAR(w)) {
      W *p = PTR(w);
      if (attonly && TAG(w) == REF) continue;
      if (nv * 2 + 2 > ucap) { ucap = ucap ? ucap * 2 : 256; undo = xrealloc(undo, ucap * 8); }
      undo[nv * 2] = w; undo[nv * 2 + 1] = *p; nv++; *p = MKVARI(0); continue;
    }
    if (TAG(w) != STR && TAG(w) != LST) continue;
    if (++steps == BUDGET) { memo = true; pset_reset(); }
    if (memo && pset_add(w, 1, 0)) continue;
    uint32_t n, a; W *p = term_args(w, &n, &a); while (n--) push(p[n]);
  }
  for (size_t i = 0; i < nv; i++) *PTR(undo[2 * i]) = undo[2 * i + 1];
  W l = tail;
  for (size_t i = nv; i--;) l = mkcons(MK(PTR(undo[2 * i]), REF), l);
  return l;
}

/* Depth-first search with grey and black marks. */
bool is_acyclic(W t) {
  t = deref(t);
  if (TAG(t) != STR && TAG(t) != LST) return true;
  size_t base = sn; bool ok = true; pset_reset(); push(t); push(0);
  while (sn > base) {
    W st = stk[--sn], w = stk[--sn];
    if (st) { pset_add(w, 2, 0); continue; }
    if (pset_find(w, 2)->stamp == pstamp) continue;
    if (pset_add(w, 1, 0)) { ok = false; break; }
    push(w); push(1);
    uint32_t n, a; W *p = term_args(w, &n, &a);
    while (n--) { W c = deref(p[n]); if (TAG(c) == STR || TAG(c) == LST) { push(c); push(0); } }
  }
  sn = base; return ok;
}

/* ---- records ---- */
typedef struct { W key; uint32_t off; uint64_t stamp; } ME;
static ME *map; static size_t mcap, mn; static uint64_t mstamp;
static ME *map_find(W k) {
  size_t h = (size_t)((k * 0x9E3779B97F4A7C15u) >> 22) & (mcap - 1);
  while (map[h].stamp == mstamp && map[h].key != k) h = (h + 1) & (mcap - 1);
  return &map[h];
}
static void map_put(W k, uint32_t off) {
  if (!mcap) { mcap = 4096; map = calloc(mcap, sizeof *map); }
  if (++mn * 2 > mcap) {
    ME *old = map; size_t oc = mcap; mcap *= 2; map = calloc(mcap, sizeof *map);
    for (size_t i = 0; i < oc; i++) if (old[i].stamp == mstamp) *map_find(old[i].key) = old[i];
    free(old);
  }
  *map_find(k) = (ME){k, off, mstamp};
}
static W *rb; static size_t rcap;
static void need(size_t n) { if (n > rcap) { rcap = n * 2 + 256; rb = xrealloc(rb, rcap * 8); } }
#define BT_ATTOFF 9
#define BT_ATTMARK 10

Rec *rec_make(W t, bool attrs) {
  static W *undo; static size_t ucap; size_t un = 0, n = 1, i = 0; uint32_t nv = 0; bool memo = false;
  need(16); rb[0] = t;
  while (i < n) {
    W w = rb[i];
    if (TAG(w) == HDR) {
      if (IS_FUN(w)) { i++; continue; }
      if (BOXT(w) == BT_ATTMARK) { i += 2; continue; }
      i += BOXN(w) + 1; continue;
    }
    w = deref(w);
    switch (TAG(w)) {
      case REF: case ATT: {
        W *p = PTR(w);
        if (un + 2 > ucap) { ucap = ucap ? ucap * 2 : 256; undo = xrealloc(undo, ucap * 8); }
        undo[un++] = (W)(uintptr_t)p; undo[un++] = *p;
        if (TAG(w) == ATT && attrs) {
          need(n + 3); W av = p[1]; rb[n] = MKBOX(0, BT_ATTMARK); rb[n + 1] = ((W)(n + 1) << 3) | ATT; rb[n + 2] = av;
          *p = MKBOX(n + 1, BT_ATTOFF); rb[i] = ((W)(n + 1) << 3) | REF; n += 3;
        } else { *p = MKVARI(nv); rb[i] = MKVARI(nv); nv++; }
        break;
      }
      case HDR: rb[i] = BOXT(w) == BT_ATTOFF ? ((W)BOXN(w) << 3) | REF : w; break;
      case CON: case INT: rb[i] = w; break;
      case BOX: { W *p = PTR(w); size_t k = BOXN(*p) + 1; need(n + k); memcpy(rb + n, p, k * 8); rb[i] = ((W)n << 3) | BOX; n += k; break; }
      default: {
        if (memo) { ME *e = mcap ? map_find(w) : NULL; if (e && e->stamp == mstamp) { rb[i] = ((W)e->off << 3) | TAG(w); break; } }
        W *p = PTR(w); size_t k = TAG(w) == LST ? 2 : FARITY(*p) + 1; need(n + k); memcpy(rb + n, p, k * 8);
        /* Source variables are self references: turn them into explicit refs. */
        for (size_t j = TAG(w) == LST ? 0 : 1; j < k; j++) if (TAG(p[j]) == HDR || TAG(p[j]) == ATT) rb[n + j] = MK(p + j, REF);
        rb[i] = ((W)n << 3) | TAG(w);
        if (memo) map_put(w, (uint32_t)n);
        n += k;
        if (n > BUDGET && !memo) { memo = true; mstamp++; mn = 0; }
        if (n > UINT32_MAX / 2) { while (un) { un -= 2; *(W *)(uintptr_t)undo[un] = undo[un + 1]; } resource_error("memory"); }
      }
    }
    i++;
  }
  while (un) { un -= 2; *(W *)(uintptr_t)undo[un] = undo[un + 1]; }
  Rec *r = xmalloc(sizeof *r + n * 8); r->n = (uint32_t)n; r->nvars = nv; memcpy(r->c, rb, n * 8); return r;
}

W rec_term_into(const Rec *r, W *vars) {
  if (r->n == 1 && TAG(r->c[0]) != HDR) return r->c[0];
  W *h = heap(r->n); W d = (W)(uintptr_t)h;
  for (uint32_t i = 0; i < r->n;) {
    W w = r->c[i];
    switch (TAG(w)) {
      case CON: case INT: h[i++] = w; break;
      case HDR:
        if (IS_FUN(w)) h[i++] = w;
        else if (IS_VARI(w)) { W *v = &vars[BOXN(w)]; if (!*v) *v = MK(&h[i], REF); h[i] = *v; i++; }
        else { size_t k = BOXN(w) + 1; memcpy(h + i, r->c + i, k * 8); i += (uint32_t)k; }
        break;
      default: h[i++] = w + d;       /* relocation: offset<<3|tag plus base */
    }
  }
  return h[0];
}
W rec_term(const Rec *r) {
  static W *v; static uint32_t cap;
  if (r->nvars > cap) { cap = r->nvars * 2; v = xrealloc(v, cap * 8); }
  if (r->nvars) memset(v, 0, r->nvars * 8);
  return rec_term_into(r, v);
}

/* ---- errors ---- */
void throw_term(W ball) {
  ball = deref(ball); sn = 0; free(M.ballrec); M.ballrec = rec_make(ball, false); longjmp(M.err, 1);
}
static _Noreturn void err(W formal) {
  W ctx = M.cur ? mkstr("/", 2, ATOM(M.cur->atom), MKINT(M.cur->arity)) : mkvar();
  throw_term(mkstr("error", 2, formal, ctx));
}
static W cul(W c) { c = deref(c); return TAG(c) == ATT ? MK(PTR(c), REF) : c; }
void type_error(const char *t, W c) { err(mkstr("type_error", 2, mkatom(t), cul(c))); }
void domain_error(const char *t, W c) { err(mkstr("domain_error", 2, mkatom(t), cul(c))); }
void inst_error(void) { err(mkatom("instantiation_error")); }
void existence_error(const char *k, W w) { err(mkstr("existence_error", 2, mkatom(k), cul(w))); }
void permission_error(const char *a, const char *t, W w) { err(mkstr("permission_error", 3, mkatom(a), mkatom(t), cul(w))); }
void repr_error(const char *w) { err(mkstr("representation_error", 1, mkatom(w))); }
void eval_error(const char *w) { err(mkstr("evaluation_error", 1, mkatom(w))); }
void resource_error(const char *w) {
  /* The areas carry slack beyond their limits, so building the ball is safe. */
  W *save = M.hmax; M.hmax += 4096; W b = mkstr("error", 2, mkstr("resource_error", 1, mkatom(w)), mkvar()); M.hmax = save;
  throw_term(b);
}
