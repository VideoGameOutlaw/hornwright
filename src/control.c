/* Control, database, findall, flags and tabling primitives. */
#include "hw.h"
#include <stdlib.h>
#include <time.h>

static void special(const char *n, uint32_t ar, int k) { Pred *p = pred_get(functor(atom(n), ar)); p->kind = PK_SPECIAL; p->special = k; p->flags |= PF_SYSTEM; }
static bool c_true(W *a) { (void)a; return true; }
static bool c_fail(W *a) { (void)a; return false; }
static bool c_throw(W *a) { W b = deref(a[0]); if (IS_VAR(b)) inst_error(); throw_term(b); }
static bool c_halt(W *a) { W c = deref(a[0]); if (IS_VAR(c)) inst_error(); if (!IS_INTEGER(c)) type_error("integer", c); M.halted = true; M.halt_code = (int)INTV(c); return true; }

/* ---- findall: a stack of result lists ---- */
typedef struct { Rec **v; size_t n, cap; } FA;
static FA *fas; static uint32_t nfas;
static bool fa_push(W *a) {
  (void)a; uint32_t d = M.fadepth++;
  if (d >= nfas) { fas = xrealloc(fas, (d + 8) * 2 * sizeof *fas); memset(fas + nfas, 0, ((d + 8) * 2 - nfas) * sizeof *fas); nfas = (d + 8) * 2; }
  FA *f = &fas[d]; for (size_t i = 0; i < f->n; i++) free(f->v[i]);
  f->n = 0; return true;
}
static bool fa_add(W *a) { Rec *r = rec_make(a[0], true); FA *f = &fas[M.fadepth - 1]; if (f->n == f->cap) { f->cap = f->cap ? f->cap * 2 : 16; f->v = xrealloc(f->v, f->cap * sizeof *f->v); } f->v[f->n++] = r; return true; }
static bool fa_pop(W *a) {
  FA *f = &fas[M.fadepth - 1]; W l = deref(a[1]);
  for (size_t i = f->n; i--;) l = mkcons(rec_term(f->v[i]), l);
  for (size_t i = 0; i < f->n; i++) free(f->v[i]);
  f->n = 0; M.fadepth--; return out(a[0], l);
}

/* ---- database ---- */
static W strip_mod(W t) { size_t steps = 0; for (;;) { if (++steps == 1u << 18 && !is_acyclic(t)) repr_error("cyclic_term"); t = deref(t); if (TAG(t) == STR && *PTR(t) == MKFUN(functor(A_colon, 2)) && TAG(deref(PTR(t)[1])) == CON) t = PTR(t)[2]; else return t; } }
static bool is_ctl2(W t, uint32_t *n) { uint32_t a; if (TAG(t) != STR) return false; term_args(t, n, &a); return (*n == 2 && (a == A_comma || a == A_semi || a == A_arrow || a == A_soft)) || (*n == 1 && a == A_not); }
static bool has_var_goal(W b, int d) {
  for (;;) { b = deref(b); if (IS_VAR(b)) return true; uint32_t n; if (d > 10000 || !is_ctl2(b, &n)) return false; W *p = PTR(b) + 1; if (n == 2 && has_var_goal(p[0], d + 1)) return true; b = p[n - 1]; }
}
static W wrap_vars(W b, int d) {               /* X as a goal becomes call(X) */
  b = deref(b); uint32_t n;
  if (IS_VAR(b)) return mkstr("call", 1, TAG(b) == ATT ? MK(PTR(b), REF) : b);
  if (!is_ctl2(b, &n) || d > 10000) return b;
  W f = *PTR(b), x = wrap_vars(PTR(b)[1], d + 1), y = n == 2 ? wrap_vars(PTR(b)[2], d + 1) : 0;
  W *p = heap(n + 1); p[0] = f; p[1] = x; if (n == 2) p[2] = y;
  return MK(p, STR);
}
static W norm_clause(W t, Pred **pp) {
  t = strip_mod(t); W h = t, b = ATOM(A_true);
  if (IS_VAR(t)) inst_error();
  if (TAG(t) == STR && *PTR(t) == MKFUN(functor(A_neck, 2))) { h = strip_mod(PTR(t)[1]); b = deref(PTR(t)[2]); }
  if (IS_VAR(h)) inst_error();
  if (!is_callable(h)) type_error("callable", h);
  if (!body_ok(b)) type_error("callable", b);
  if (has_var_goal(b, 0)) b = wrap_vars(b, 0);
  uint32_t n = 0, a = TAG(h) == CON ? ATOMI(h) : 0; if (TAG(h) != CON) term_args(h, &n, &a);
  *pp = pred_get(TAG(h) == LST ? FUNI(F_dot) : functor(a, n)); return mkstr(":-", 2, h, b);
}
static W indicator(const Pred *p) { return mkstr("/", 2, ATOM(p->atom), MKINT(p->arity)); }
static bool ctl_pred(const Pred *p) { return (p->arity == 2 && (p->atom == A_comma || p->atom == A_semi || p->atom == A_arrow || p->atom == A_soft || p->atom == A_bar || p->atom == A_neck)) || (p->arity == 1 && p->atom == A_not); }
static bool add(W t, bool front) {
  Pred *p; W c = norm_clause(t, &p);
  if ((p->flags & PF_SYSTEM && !(p->flags & PF_DYNAMIC)) || ctl_pred(p) || (p->kind == PK_USER && !(p->flags & PF_DYNAMIC))) permission_error("modify", "static_procedure", indicator(p));
  if (p->kind == PK_UNDEF) { p->kind = PK_USER; p->flags |= PF_DYNAMIC; }
  clause_add(compile_clause(c), front); return true;
}
static bool d_assertz(W *a) { return add(a[0], false); }
static bool d_asserta(W *a) { return add(a[0], true); }
static bool loading_system;
static bool d_load(W *a) {                     /* '$load_clause'(Clause): consult */
  Pred *p; W c = norm_clause(a[0], &p);
  if ((p->flags & PF_SYSTEM && !(p->flags & PF_MULTI) && !loading_system) || (ctl_pred(p) && !loading_system) || p->kind == PK_C || p->kind == PK_SPECIAL) permission_error("modify", "static_procedure", indicator(p));
  if (p->kind == PK_UNDEF) p->kind = PK_USER;
  if (loading_system) p->flags |= PF_SYSTEM;
  clause_add(compile_clause(c), false); return true;
}
static bool d_sysmode(W *a) { loading_system = deref(a[0]) == ATOM(A_true); return true; }
static Pred *head_pred(W h, bool create) {
  h = strip_mod(h); uint32_t n = 0, a; if (IS_VAR(h)) inst_error();
  if (!is_callable(h)) type_error("callable", h);
  if (TAG(h) == CON) a = ATOMI(h); else term_args(h, &n, &a);
  uint32_t f = TAG(h) == LST ? FUNI(F_dot) : functor(a, n); return create ? pred_get(f) : pred_find(f);
}
static bool d_head(W *a) {                     /* '$head'(Term, StrippedHead) */
  return out(a[1], strip_mod(a[0]));
}
static bool d_erase_all(W *a) { Pred *p = head_pred(a[0], false); if (p) for (Node *n = p->first; n; n = n->next) clause_erase(n->c); return true; }
static bool d_flag(W *a) {                     /* '$set_pred'(Head, Flag, Bool) */
  Pred *p = head_pred(a[0], true); const char *s = ATOMSTR(deref(a[1])); bool on = deref(a[2]) == ATOM(A_true);
  uint32_t f = !strcmp(s, "dynamic") ? PF_DYNAMIC : !strcmp(s, "discontiguous") ? PF_DISCONTIG : !strcmp(s, "tabled") ? PF_TABLED : !strcmp(s, "det") ? PF_DET : !strcmp(s, "library") ? PF_LIBRARY : !strcmp(s, "multifile") ? PF_MULTI : PF_SYSTEM;
  if (f == PF_DYNAMIC && on) {
    if ((p->flags & PF_SYSTEM && !loading_system) || ctl_pred(p)) permission_error("modify", "static_procedure", indicator(p));
    if (p->kind == PK_UNDEF) p->kind = PK_USER;
  }
  if (f == PF_DYNAMIC && !on && p->kind == PK_UNDEF) p->kind = PK_USER;
  if (on) p->flags |= f; else p->flags &= ~f;
  return true;
}
static bool d_undefine(W *a) { Pred *p = head_pred(a[0], false); if (p && p->kind == PK_USER) { p->kind = PK_UNDEF; p->flags &= ~(uint32_t)PF_DYNAMIC; } return true; }
/* '$pred'(Head, Kind, Flags, NClauses): Kind is undefined, user, builtin or control */
static bool d_pred(W *a) {
  Pred *p = head_pred(a[0], false); if (!p) return false;
  W l = NIL; if (p->flags & PF_DYNAMIC) l = mkcons(mkatom("dynamic"), l);
  if (p->flags & PF_SYSTEM || ctl_pred(p)) l = mkcons(mkatom("system"), l);
  if (p->flags & PF_LIBRARY) l = mkcons(mkatom("library"), l);
  if (p->flags & PF_TABLED) l = mkcons(mkatom("tabled"), l);
  if (p->flags & PF_DISCONTIG) l = mkcons(mkatom("discontiguous"), l);
  if (p->flags & PF_DET) l = mkcons(mkatom("det"), l);
  if (p->flags & PF_MULTI) l = mkcons(mkatom("multifile"), l);
  const char *k = ctl_pred(p) ? "control" : p->kind == PK_UNDEF ? "undefined" : p->kind == PK_USER ? "user" : "builtin";
  return out(a[1], mkatom(k)) && out(a[2], l) && out(a[3], MKINT(p->nlive));
}
static bool d_preds(W *a) {                    /* '$preds'(user|all, List of Name/Arity) */
  bool user = deref(a[0]) == ATOM(A_user); W l = NIL;
  for (Pred *p = all_preds; p; p = p->nextp) {
    if (p->kind == PK_UNDEF && !(p->flags & PF_DYNAMIC)) continue;
    if (user && (p->flags & (PF_SYSTEM | PF_LIBRARY))) continue;
    l = mkcons(indicator(p), l);
  }
  return out(a[1], l);
}
static bool d_disasm(W *a) {
  Pred *p = head_pred(a[0], false); if (!p || p->kind != PK_USER) return false;
  Buf b = {0}; buf_put(&b, "", 0); int i = 0;
  for (Node *n = p->first; n; n = n->next) if (n->c->death == ALIVE_FOREVER) { char t[40]; snprintf(t, sizeof t, "clause %d\n", ++i); buf_put(&b, t, strlen(t)); disassemble(n->c, &b); }
  W r = list_from_text(b.s, b.n, 0); free(b.s); return out(a[1], r);
}
static bool d_profile(W *a) {                  /* '$profile'(List of p(Name/Arity,Calls,Redos)) */
  W l = NIL; for (Pred *p = all_preds; p; p = p->nextp) if (p->calls) l = mkcons(mkstr("p", 3, indicator(p), mkint((int64_t)p->calls), mkint((int64_t)p->redos)), l);
  return out(a[0], l);
}
static bool d_profreset(W *a) { (void)a; for (Pred *p = all_preds; p; p = p->nextp) p->calls = p->redos = 0; return true; }
/* '$unifiable'(X, Y, Vars): variables that unifying X and Y would bind; no wakeups, no bindings */
static bool d_unifiable(W *a) {
  W *hb = M.HB, wk = M.wake; size_t t0 = M.tr; M.HB = M.H; bool ok = unify(a[0], a[1]); W l = NIL; size_t t = M.tr;
  size_t n = 0; W *v = tmp_alloc((M.tr - t0 + 1) * 16);
  while (t > t0) { W e = M.TR0[--t]; W *p = PTR(e); W o = deref(*p); if (TAG(e) == 0) *p = MK(p, REF); else *p = M.TR0[--t]; v[n++] = MK(p, REF); if (IS_VAR(o)) v[n++] = MK(PTR(o), REF); }
  M.tr = t0; M.HB = hb; M.wake = wk; if (!ok) return false;
  while (n) l = mkcons(v[--n], l);
  return out(a[2], l);
}
static bool c_choice(W *a) { return out(a[0], MKINT((char *)M.B - M.cbase)); }
static bool c_cutto(W *a) { cut_to((size_t)INTV(deref(a[0]))); return true; }

/* ---- operators and flags ---- */
static const char *const optypes[] = {"", "fx", "fy", "xfx", "xfy", "yfx", "xf", "yf"};
static bool o_op(W *a) {                       /* '$op'(P, Type, Atom), checked in Prolog */
  const char *t = ATOMSTR(deref(a[1])); int ty = 1; while (strcmp(optypes[ty], t)) ty++;
  Op *o = op_get(ATOMI(deref(a[2])), true); int c = ty <= 2 ? 0 : ty <= 5 ? 1 : 2; o->pri[c] = (int)INTV(deref(a[0])); o->type[c] = ty; return true;
}
static bool o_get(W *a) {                      /* '$op_get'(Atom, List) */
  Op *o = op_get(ATOMI(deref(a[0])), false); W l = NIL;
  if (o) for (int c = 0; c < 3; c++) if (o->pri[c]) l = mkcons(mkstr("op", 3, MKINT(o->pri[c]), mkatom(optypes[o->type[c]]), a[0]), l);
  return out(a[1], l);
}
static bool o_all(W *a) { W l = NIL; for (uint32_t i = 0; i < natoms; i++) { Op *o = op_get(i, false); if (o) for (int c = 0; c < 3; c++) if (o->pri[c]) l = mkcons(mkstr("op", 3, MKINT(o->pri[c]), mkatom(optypes[o->type[c]]), ATOM(i)), l); } return out(a[0], l); }
static bool f_set(W *a) {
  const char *k = ATOMSTR(deref(a[0])); W v = deref(a[1]); const char *s = TAG(v) == CON ? ATOMSTR(v) : "";
  if (!strcmp(k, "double_quotes")) flags.dq = !strcmp(s, "codes") ? 0 : !strcmp(s, "chars") ? 1 : !strcmp(s, "atom") ? 2 : 3;
  else if (!strcmp(k, "char_conversion")) flags.char_conv = !strcmp(s, "on");
  else if (!strcmp(k, "occurs_check")) { M.occurs_check = strcmp(s, "false") != 0; M.occurs_error = !strcmp(s, "error"); }
  else if (!strcmp(k, "gc_stress")) { M.gc_stress = !strcmp(s, "true"); M.hlim = M.gc_stress ? M.hbase : M.hgc; }
  return true;
}
static bool s_stat(W *a) {
  const char *k = ATOMSTR(deref(a[0])); struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); int64_t v = 0;
  if (!strcmp(k, "inferences")) v = (int64_t)M.inferences;
  else if (!strcmp(k, "cputime")) v = (int64_t)((double)clock() / CLOCKS_PER_SEC * 1000);
  else if (!strcmp(k, "walltime")) v = ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
  else if (!strcmp(k, "gc")) v = (int64_t)M.gcs;
  else if (!strcmp(k, "gctime")) v = (int64_t)(M.gc_time * 1000);
  else if (!strcmp(k, "heap")) v = (M.H - M.hbase) * 8;
  else if (!strcmp(k, "trail")) v = (int64_t)M.tr * 8;
  else if (!strcmp(k, "env")) v = M.E ? (M.E - M.ebase) * 8 : 0;
  else if (!strcmp(k, "choice")) v = (char *)M.B - M.cbase;
  else if (!strcmp(k, "atoms")) v = natoms;
  return out(a[1], mkint(v));
}
static bool s_gc(W *a) { (void)a; M.hlim = M.hbase; if (M.hgc > M.H) M.hgc = M.H; return true; }
static bool s_seed(W *a) { srand((unsigned)get_int(a[0])); return true; }
static bool s_getenv(W *a) { size_t n; char *v = getenv(text_of(a[0], &n, 0)); return v && out(a[1], mkatom(v)); }

/* ---- tables ---- */
typedef struct { Rec *key, *val; uint64_t h; } Ans;
typedef struct { Rec *key; uint64_t h; int state, comp; Ans *ans; size_t n, cap; uint32_t *tab; size_t ntab; Rec **cont; size_t *prog; size_t nc, cc, cur; bool queued; } Table;
static uint32_t *queue; static size_t nq, capq;
static Table **tabs; static size_t nt, capt; static uint32_t *ttab; static size_t nttab; static int depth_;
static uint64_t rhash(const Rec *r) { uint64_t h = r->n; for (uint32_t i = 0; i < r->n; i++) { h = (h ^ r->c[i]) * 0x9E3779B97F4A7C15u; h ^= h >> 29; } return h; }
static bool req(const Rec *a, const Rec *b) { return a->n == b->n && !memcmp(a->c, b->c, a->n * 8); }
static Table *tb(W id) { return tabs[INTV(deref(id))]; }
static void enqueue(W id) {
  Table *t = tb(id); if (t->queued || t->state != 1) return;
  if (nq == capq) { capq = capq ? capq * 2 : 64; queue = xrealloc(queue, capq * sizeof *queue); }
  t->queued = true; queue[nq++] = (uint32_t)INTV(deref(id));
}
static bool tb_variant(W *a) {                 /* '$tbl_variant'(Goal, Id, State) */
  Rec *r = rec_make(a[0], false); uint64_t h = rhash(r);
  if (nttab) for (size_t i = h & (nttab - 1); ttab[i]; i = (i + 1) & (nttab - 1)) {
    Table *t = tabs[ttab[i] - 1];
    if (t->h == h && req(t->key, r)) { free(r); static const char *const st[] = {"fresh", "incomplete", "complete"}; return out(a[1], MKINT(ttab[i] - 1)) && out(a[2], mkatom(st[t->state])); }
  }
  if (nt == capt) { capt = capt ? capt * 2 : 64; tabs = xrealloc(tabs, capt * sizeof *tabs); }
  Table *t = xmalloc(sizeof *t); memset(t, 0, sizeof *t); t->key = r; t->h = h; tabs[nt++] = t;
  if (nt * 2 > nttab) {
    nttab = nttab ? nttab * 2 : 256; free(ttab); ttab = calloc(nttab, 4);
    for (size_t k = 0; k < nt; k++) if (tabs[k]->state < 3) { size_t i = tabs[k]->h & (nttab - 1); while (ttab[i]) i = (i + 1) & (nttab - 1); ttab[i] = (uint32_t)k + 1; }
  } else { size_t i = h & (nttab - 1); while (ttab[i]) i = (i + 1) & (nttab - 1); ttab[i] = (uint32_t)nt; }
  return out(a[1], MKINT((int64_t)nt - 1)) && out(a[2], mkatom("fresh"));
}
static bool tb_begin(W *a) { Table *t = tb(a[0]); t->state = 1; t->comp = ++depth_; return out(a[1], MKINT(depth_)); }
static bool tb_end(W *a) { (void)a; depth_--; return true; }
static bool tb_comp(W *a) { return out(a[1], MKINT(tb(a[0])->comp)); }
static bool tb_merge(W *a) { int c = tb(a[0])->comp; for (size_t i = 0; i < nt; i++) if (tabs[i]->state == 1 && tabs[i]->comp > c) tabs[i]->comp = c; return true; }
static bool tb_complete(W *a) {
  int c = (int)INTV(deref(a[0]));
  for (size_t i = 0; i < nt; i++) if (tabs[i]->state == 1 && tabs[i]->comp == c) { Table *t = tabs[i]; t->state = 2; for (size_t k = 0; k < t->nc; k++) free(t->cont[k]); free(t->cont); free(t->prog); t->cont = NULL; t->prog = NULL; t->nc = t->cc = 0; }
  return true;
}
static bool tb_put(W *a) {                     /* '$tbl_put'(Id, Key, Val): fails on an identical answer */
  Table *t = tb(a[0]); Rec *k = rec_make(a[1], false), *v = rec_make(a[2], false); uint64_t h = rhash(k); size_t i = 0;
  if (t->ntab) for (i = h & (t->ntab - 1); t->tab[i]; i = (i + 1) & (t->ntab - 1)) {
    Ans *x = &t->ans[t->tab[i] - 1];
    if (x->h == h && req(x->key, k)) {
      if (req(x->val, v)) { free(k); free(v); return false; }
      break;
    }
  }
  bool found = t->ntab && t->tab[i];
  if (t->n == t->cap) { t->cap = t->cap ? t->cap * 2 : 8; t->ans = xrealloc(t->ans, t->cap * sizeof *t->ans); }
  if (found) { Ans *x = &t->ans[t->tab[i] - 1]; free(x->val); x->val = NULL; free(x->key); x->key = NULL; }
  t->ans[t->n++] = (Ans){k, v, h}; t->cur = 0; if (t->nc) enqueue(a[0]);
  if (found) t->tab[i] = (uint32_t)t->n;
  else if (t->n * 2 > t->ntab) {
    t->ntab = t->ntab ? t->ntab * 2 : 16; free(t->tab); t->tab = calloc(t->ntab, 4);
    for (size_t j = 0; j < t->n; j++) if (t->ans[j].key) { size_t q = t->ans[j].h & (t->ntab - 1); while (t->tab[q]) q = (q + 1) & (t->ntab - 1); t->tab[q] = (uint32_t)j + 1; }
  } else { i = h & (t->ntab - 1); while (t->tab[i]) i = (i + 1) & (t->ntab - 1); t->tab[i] = (uint32_t)t->n; }
  return true;
}
static bool tb_lookup(W *a) {                  /* '$tbl_lookup'(Id, Key, Val) */
  Table *t = tb(a[0]); Rec *k = rec_make(a[1], false); uint64_t h = rhash(k); bool r = false;
  if (t->ntab) for (size_t i = h & (t->ntab - 1); t->tab[i]; i = (i + 1) & (t->ntab - 1)) { Ans *x = &t->ans[t->tab[i] - 1]; if (x->h == h && req(x->key, k)) { r = out(a[2], rec_term(x->val)); break; } }
  free(k); return r;
}
/* '$tbl_next'(Id, From, Val, Next): first live answer at or after From */
static bool tb_next(W *a) { Table *t = tb(a[0]); size_t i = (size_t)INTV(deref(a[1])); while (i < t->n && !t->ans[i].val) i++; return i < t->n && out(a[2], rec_term(t->ans[i].val)) && out(a[3], MKINT((int64_t)i + 1)); }
static bool tb_cont(W *a) { Table *t = tb(a[0]); if (t->nc == t->cc) { t->cc = t->cc ? t->cc * 2 : 8; t->cont = xrealloc(t->cont, t->cc * sizeof *t->cont); t->prog = xrealloc(t->prog, t->cc * sizeof *t->prog); } t->prog[t->nc] = 0; t->cont[t->nc++] = rec_make(a[1], false); if (t->n) enqueue(a[0]); return true; }
/* '$tbl_work'(Comp, Cont, Answer): take one unprocessed continuation/answer pair */
static bool tb_work(W *a) {
  int c = (int)INTV(deref(a[0]));
  for (size_t q = nq; q--;) {
    Table *t = tabs[queue[q]];
    if (t->state != 1) { t->queued = false; queue[q] = queue[--nq]; continue; }
    if (t->comp != c) continue;
    for (size_t k = t->cur; k < t->nc; k++) {
      while (t->prog[k] < t->n && !t->ans[t->prog[k]].val) t->prog[k]++;
      if (t->prog[k] < t->n) { size_t p = t->prog[k]++; t->cur = k; return out(a[1], rec_term(t->cont[k])) && out(a[2], rec_term(t->ans[p].val)); }
    }
    t->queued = false; t->cur = 0; memmove(queue + q, queue + q + 1, (nq - q - 1) * sizeof *queue); nq--;
  }
  return false;
}
static void tb_free(Table *t) {
  free(t->key); for (size_t i = 0; i < t->n; i++) { free(t->ans[i].key); free(t->ans[i].val); }
  for (size_t k = 0; k < t->nc; k++) free(t->cont[k]);
  free(t->ans); free(t->tab); free(t->cont); free(t->prog); memset(t, 0, sizeof *t); t->state = 3;
}
static bool tb_abolish(W *a) {                 /* '$tbl_abolish'(all|incomplete); table numbers are never reused */
  bool all = deref(a[0]) == mkatom("all");
  if (all) for (size_t i = 0; i < nt; i++) if (tabs[i]->state == 1) return false;
  for (size_t i = 0; i < nt; i++) if (tabs[i]->state < 3 && (all || tabs[i]->state < 2)) tb_free(tabs[i]);
  depth_ = 0; nq = 0; if (nttab) memset(ttab, 0, nttab * 4);
  for (size_t k = 0; k < nt; k++) if (tabs[k]->state < 3) { size_t i = tabs[k]->h & (nttab - 1); while (ttab[i]) i = (i + 1) & (nttab - 1); ttab[i] = (uint32_t)k + 1; }
  return true;
}
static bool tb_count(W *a) { return out(a[0], MKINT((int64_t)nt)); }

void init_control(void) {
  for (uint32_t i = 1; i <= 8; i++) special("call", i, SP_CALL);
  special("$clause", 2, SP_CLAUSE); special("$retract", 2, SP_RETRACT); special("reset", 3, SP_RESET); special("shift", 1, SP_SHIFT); special("call_continuation", 1, SP_CALLCONT);
  special("catch", 3, SP_CATCH);
  def("true", 0, c_true); def("!", 0, c_true); def("fail", 0, c_fail); def("false", 0, c_fail); def("throw", 1, c_throw); def("$halt", 1, c_halt);
  def("$fa_push", 0, fa_push); def("$fa_add", 1, fa_add); def("$fa_pop", 2, fa_pop);
  def("assertz", 1, d_assertz); def("asserta", 1, d_asserta); def("assert", 1, d_assertz); def("$load_clause", 1, d_load); def("$system_mode", 1, d_sysmode); def("$head", 2, d_head);
  def("$erase_all", 1, d_erase_all); def("$set_pred", 3, d_flag); def("$undefine", 1, d_undefine); def("$pred", 4, d_pred); def("$preds", 2, d_preds); def("$disassemble", 2, d_disasm);
  def("$profile", 1, d_profile); def("$profile_reset", 0, d_profreset); def("$choice", 1, c_choice); def("$cut", 1, c_cutto);
  def("$op", 3, o_op); def("$op_get", 2, o_get); def("$ops", 1, o_all); def("$set_flag", 2, f_set); def("$stat", 2, s_stat); def("garbage_collect", 0, s_gc); def("$seed", 1, s_seed); def("getenv", 2, s_getenv);
  def("$unifiable", 3, d_unifiable); def("$tbl_variant", 3, tb_variant); def("$tbl_begin", 2, tb_begin); def("$tbl_end", 0, tb_end); def("$tbl_comp", 2, tb_comp); def("$tbl_merge", 1, tb_merge); def("$tbl_complete", 1, tb_complete);
  def("$tbl_put", 3, tb_put); def("$tbl_lookup", 3, tb_lookup); def("$tbl_next", 4, tb_next); def("$tbl_cont", 2, tb_cont); def("$tbl_work", 3, tb_work); def("$tbl_abolish", 1, tb_abolish); def("$tbl_count", 1, tb_count);
}
