/* Term inspection and construction, sorting, attributed variables, globals. */
#include "hw.h"
#include <stdlib.h>

bool out(W a, W v) { return unify(a, v); }
void def(const char *n, uint32_t ar, Builtin f) { Pred *p = pred_get(functor(atom(n), ar)); p->kind = PK_C; p->fn = f; p->flags |= PF_SYSTEM; }

#define TT(name, cond) static bool name(W *a) { W t = deref(a[0]); return cond; }
TT(t_var, IS_VAR(t)) TT(t_nonvar, !IS_VAR(t)) TT(t_atom, TAG(t) == CON) TT(t_integer, IS_INTEGER(t)) TT(t_float, IS_FLT(t)) TT(t_number, IS_NUMBER(t))
TT(t_atomic, IS_ATOMIC(t)) TT(t_compound, TAG(t) == STR || TAG(t) == LST) TT(t_callable, is_callable(t)) TT(t_string, IS_STRING(t))
TT(t_rational, IS_INTEGER(t) || IS_RAT(t)) TT(t_ground, is_ground(t)) TT(t_acyclic, is_acyclic(t)) TT(t_attvar, TAG(t) == ATT)
static bool t_islist(W *a) { size_t n; return list_kind(a[0], &n) == 0; }
static bool t_listkind(W *a) { size_t n; int k = list_kind(a[0], &n); return out(a[1], MKINT(k)) && out(a[2], MKINT((int64_t)n)); }
static bool t_unify(W *a) { return unify(a[0], a[1]); }
static bool t_eq(W *a) { return compare(a[0], a[1]) == 0; }
static bool t_ne(W *a) { return compare(a[0], a[1]) != 0; }
static bool t_lt(W *a) { return compare(a[0], a[1]) < 0; }
static bool t_le(W *a) { return compare(a[0], a[1]) <= 0; }
static bool t_gt(W *a) { return compare(a[0], a[1]) > 0; }
static bool t_ge(W *a) { return compare(a[0], a[1]) >= 0; }
static bool t_compare(W *a) {
  W o = deref(a[0]);
  if (!IS_VAR(o)) { if (TAG(o) != CON) type_error("atom", o); if (o != ATOM(A_eq) && o != mkatom("<") && o != mkatom(">")) domain_error("order", o); }
  int c = compare(a[1], a[2]); return out(a[0], mkatom(c < 0 ? "<" : c > 0 ? ">" : "="));
}
static bool n_is(W *a) { return out(a[0], eval(a[1])); }
#define NC(name, test) static bool name(W *a) { W x = eval(a[0]), y = eval(a[1]); int c = num_cmp(x, y); return test; }
NC(n_eq, c == 0) NC(n_ne, c != 0) NC(n_lt, c < 0) NC(n_le, c <= 0) NC(n_gt, c == 1) NC(n_ge, c == 0 || c == 1)

static bool t_functor(W *a) {
  W t = deref(a[0]);
  if (IS_VAR(t)) {
    W n = deref(a[1]), k = deref(a[2]);
    if (IS_VAR(n) || IS_VAR(k)) inst_error();
    if (!IS_INTEGER(k)) type_error("integer", k);
    if (TAG(n) == STR || TAG(n) == LST) type_error("atomic", n);
    if (TAG(k) != INT) resource_error("memory");
    int64_t ar = INTV(k);
    if (ar < 0) domain_error("not_less_than_zero", k);
    if (ar == 0) return out(t, n);
    if (TAG(n) != CON) type_error(IS_ATOMIC(n) ? (ar > 0 ? "atom" : "callable") : "callable", n);
    if (ar > 10000000) resource_error("memory");
    if (ar == 2 && ATOMI(n) == A_dot) { W *p = heap(2); p[0] = MK(p, REF); p[1] = MK(p + 1, REF); return out(t, MK(p, LST)); }
    W *p = heap((size_t)ar + 1); p[0] = MKFUN(functor(ATOMI(n), (uint32_t)ar)); for (int64_t i = 1; i <= ar; i++) p[i] = MK(p + i, REF);
    return out(t, MK(p, STR));
  }
  if (IS_ATOMIC(t)) return out(a[1], t) && out(a[2], MKINT(0));
  uint32_t n, f; term_args(t, &n, &f); return out(a[1], ATOM(f)) && out(a[2], MKINT(n));
}
static bool t_arg(W *a) {
  W n = deref(a[0]), t = deref(a[1]);
  if (IS_VAR(n) || IS_VAR(t)) inst_error();
  if (!IS_INTEGER(n)) type_error("integer", n);
  if (TAG(t) != STR && TAG(t) != LST) type_error("compound", t);
  if (num_cmp(n, MKINT(0)) < 0) domain_error("not_less_than_zero", n);
  if (TAG(n) != INT) return false;
  uint32_t k, f; W *p = term_args(t, &k, &f); int64_t i = INTV(n);
  return i >= 1 && i <= k && out(a[2], p[i - 1]);
}
static bool t_univ(W *a) {
  W t = deref(a[0]);
  if (!IS_VAR(t)) {
    if (IS_ATOMIC(t)) return out(a[1], mkcons(t, NIL));
    uint32_t n, f; W *p = term_args(t, &n, &f); W l = NIL; while (n--) l = mkcons(p[n], l);
    return out(a[1], mkcons(ATOM(f), l));
  }
  W l = deref(a[1]); size_t n;
  if (IS_VAR(l)) inst_error();
  int k = list_kind(l, &n);
  if (k == 1) inst_error();
  if (k) type_error("list", l);
  if (!n) domain_error("non_empty_list", l);
  W h = deref(PTR(l)[0]); W r = deref(PTR(l)[1]);
  if (IS_VAR(h)) inst_error();
  if (n == 1) { if (!IS_ATOMIC(h)) type_error("atomic", h); return out(t, h); }
  if (TAG(h) == STR || TAG(h) == LST) type_error("atomic", h);
  if (TAG(h) != CON) type_error("atom", h);
  if (n - 1 > 10000000) resource_error("memory");
  if (n == 3 && ATOMI(h) == A_dot) return out(t, mkcons(PTR(r)[0], PTR(deref(PTR(r)[1]))[0]));
  W *p = heap(n); p[0] = MKFUN(functor(ATOMI(h), (uint32_t)(n - 1)));
  for (size_t i = 1; i < n; i++) { p[i] = PTR(r)[0]; r = deref(PTR(r)[1]); }
  return out(t, MK(p, STR));
}
static bool t_copy(W *a) { Rec *r = rec_make(a[0], true); W t = rec_term(r); free(r); return out(a[1], t); }
static bool t_copy_noatt(W *a) { Rec *r = rec_make(a[0], false); W t = rec_term(r); free(r); return out(a[1], t); }
static bool t_vars(W *a) { return out(a[1], term_vars(a[0], NIL, false)); }
static bool t_vars3(W *a) { return out(a[1], term_vars(a[0], a[2], false)); }
static bool t_attvars(W *a) { return out(a[1], term_vars(a[0], NIL, true)); }
static bool t_variant(W *a) {
  Rec *x = rec_make(a[0], false), *y = rec_make(a[1], false);
  bool r = x->n == y->n && !memcmp(x->c, y->c, x->n * 8); free(x); free(y); return r;
}
static bool t_hash(W *a) {
  if (!is_ground(a[0])) return true;
  Rec *x = rec_make(a[0], false); uint64_t h = 1469598103934665603u;
  for (uint32_t i = 0; i < x->n; i++) {
    W w = x->c[i]; if (TAG(w) == CON) w = atoms[ATOMI(w)].hash; else if (IS_FUN(w)) w = atoms[FATOM(w)].hash * 31u + FARITY(w);
    h = (h ^ w) * 1099511628211u; h ^= h >> 29;
  }
  free(x); return out(a[1], MKINT((int64_t)(h & 0xFFFFFF)));
}
static bool t_occ_unify(W *a) {
  bool s = M.occurs_check, e = M.occurs_error; M.occurs_check = true; M.occurs_error = false; bool r = unify(a[0], a[1]); M.occurs_check = s; M.occurs_error = e; return r;
}
/* ---- sorting ---- */
static int skey; static bool sdesc;
static W key_of(W t) { if (!skey) return t; W d = deref(t); uint32_t n, f; return term_args(d, &n, &f)[skey - 1]; }
static void msort_(W *v, W *t, size_t n) {
  if (n < 2) return;
  size_t m = n / 2; msort_(v, t, m); msort_(v + m, t, n - m);
  memcpy(t, v, m * 8); size_t i = 0, j = m, k = 0;
  while (i < m && j < n) { int c = compare(key_of(t[i]), key_of(v[j])); if (sdesc) c = -c; v[k++] = c <= 0 ? t[i++] : v[j++]; }
  while (i < m) v[k++] = t[i++];
}
static bool sort_list(W in, W outl, int key, bool desc, bool dedup) {
  size_t n; int k = list_kind(in, &n);
  if (k == 1) inst_error();
  if (k) type_error("list", in);
  W *v = tmp_alloc(n * 8 + 8), *t = tmp_alloc(n * 8 + 8); W l = deref(in);
  for (size_t i = 0; i < n; i++) {
    v[i] = PTR(l)[0]; l = deref(PTR(l)[1]); W e = deref(v[i]);
    if (key > 0) {
      if (IS_VAR(e)) inst_error();
      if (TAG(e) != STR && TAG(e) != LST) type_error("compound", e);
      uint32_t ar, f; term_args(e, &ar, &f); if ((uint32_t)key > ar) type_error("compound", e);
    }
  }
  skey = key; sdesc = desc; msort_(v, t, n); size_t m = n;
  if (dedup && n) { m = 1; for (size_t i = 1; i < n; i++) if (compare(key_of(v[m - 1]), key_of(v[i])) != 0) v[m++] = v[i]; }
  W r = NIL; while (m) r = mkcons(v[--m], r);
  return out(outl, r);
}
static void check_listish(W l) { size_t n; int k = list_kind(l, &n); if (k == 2) type_error("list", l); if (k == 3) type_error("list", l); }
static bool t_sort(W *a) { size_t n; int k = list_kind(a[0], &n); if (k == 1) inst_error(); if (k) type_error("list", a[0]); check_listish(a[1]); return sort_list(a[0], a[1], 0, false, true); }
static bool t_msort(W *a) { return sort_list(a[0], a[1], 0, false, false); }
static bool t_keysort(W *a) {
  size_t n; int k = list_kind(a[0], &n); if (k == 1) inst_error();
  if (k) type_error("list", a[0]);
  W l = deref(a[0]);
  for (; TAG(l) == LST; l = deref(PTR(l)[1])) { W e = deref(PTR(l)[0]); if (IS_VAR(e)) inst_error(); if (TAG(e) != STR || *PTR(e) != MKFUN(functor(A_minus, 2))) type_error("pair", e); }
  check_listish(a[1]);
  for (l = deref(a[1]); TAG(l) == LST; l = deref(PTR(l)[1])) { W e = deref(PTR(l)[0]); if (!IS_VAR(e) && (TAG(e) != STR || *PTR(e) != MKFUN(functor(A_minus, 2)))) type_error("pair", e); }
  return sort_list(a[0], a[1], 1, false, false);
}
static bool t_sort4(W *a) {
  int64_t k = get_int(a[0]); W o = deref(a[1]); if (IS_VAR(o)) inst_error();
  if (TAG(o) != CON) type_error("atom", o);
  if (k < 0 || k > 1 << 20) domain_error("not_less_than_zero", a[0]);
  const char *s = ATOMSTR(o); bool desc = s[0] == '@' && s[1] == '>', dd = !strcmp(s, "@<") || !strcmp(s, "@>");
  if (!dd && strcmp(s, "@=<") && strcmp(s, "@>=")) domain_error("order", o);
  return sort_list(a[2], a[3], (int)k, desc, dd);
}
/* ---- destructive assignment, attributed variables, global variables ---- */
static W *arg_ref(W n, W t) {
  t = deref(t); if (IS_VAR(t)) inst_error();
  if (TAG(t) != STR && TAG(t) != LST) type_error("compound", t);
  int64_t i = get_int(n); uint32_t k, f; W *p = term_args(t, &k, &f); return i >= 1 && i <= k ? &p[i - 1] : NULL;
}
static W nonself(W v) { v = deref(v); return TAG(v) == ATT ? MK(PTR(v), REF) : v; }
static bool t_setarg(W *a) { W *p = arg_ref(a[0], a[1]); if (!p) return false; trail_value(p); *p = nonself(a[2]); return true; }
/* A cell older than some choice points now refers to newer terms: backtracking
 * to those choice points must not give the space back. */
static void heap_keep(const W *cell) {
  for (Choice *c = M.B; c && c->H > cell; c = c->prev) c->H = M.H;
  if (M.B) M.HB = M.B->H;
}
static bool t_nbsetarg(W *a) { W *p = arg_ref(a[0], a[1]); if (!p) return false; Rec *r = rec_make(a[2], false); *p = rec_term(r); free(r); heap_keep(p); return true; }
static bool t_getatts(W *a) { W v = deref(a[0]); return TAG(v) == ATT && out(a[1], PTR(v)[1]); }
static bool t_putatts(W *a) {
  W v = deref(a[0]); if (!IS_VAR(v)) { extern _Noreturn void uninst(W); uninst(v); }
  W val = nonself(a[1]);
  if (TAG(v) == ATT) { W *p = PTR(v) + 1; trail_value(p); *p = val; return true; }
  W *c = heap(2); c[0] = MK(c, ATT); c[1] = val; W *p = PTR(v);
  trail_value(p); *p = MK(c, REF);
  return true;
}
_Noreturn void uninst(W v) { throw_term(mkstr("error", 2, mkstr("uninstantiation_error", 1, v), mkvar())); }
static bool t_delatts(W *a) { W v = deref(a[0]); if (TAG(v) != ATT) return true; W *c = heap(1); *c = MK(c, REF); trail_value(PTR(v)); *PTR(v) = *c; return true; }

static int gslot(W k, bool create) {
  k = deref(k); if (IS_VAR(k)) inst_error();
  if (TAG(k) != CON) type_error("atom", k);
  static uint32_t *map; static uint32_t nmap;
  if (ATOMI(k) < nmap && map[ATOMI(k)]) return (int)map[ATOMI(k)] - 1;
  if (!create) return -1;
  if (ATOMI(k) >= nmap) { uint32_t n = ATOMI(k) * 2 + 64; map = xrealloc(map, n * 4); memset(map + nmap, 0, (n - nmap) * 4); nmap = n; }
  if (M.nglobals == 4096) resource_error("global_variables");
  M.globals[M.nglobals] = NIL; map[ATOMI(k)] = ++M.nglobals; return (int)M.nglobals - 1;
}
static bool t_bset(W *a) { int i = gslot(a[0], true); trail_value(&M.globals[i]); M.globals[i] = nonself(a[1]); return true; }
/* Non-backtrackable values live outside the heap; the slot holds a reference number. */
static Rec **nbrec; static uint32_t nnb;
static bool t_nbset(W *a) {
  int i = gslot(a[0], true); Rec *r = rec_make(a[1], true);
  if ((uint32_t)i >= nnb) { nbrec = xrealloc(nbrec, ((size_t)i + 16) * sizeof *nbrec); while (nnb < (uint32_t)i + 16) nbrec[nnb++] = NULL; }
  free(nbrec[i]); nbrec[i] = r;
  M.globals[i] = LEVEL((W)i);        /* marker: look in nbrec */
  return true;
}
static bool t_getval(W *a) {
  int i = gslot(a[0], false); if (i < 0) existence_error("variable", a[0]);
  W v = M.globals[i]; if (IS_LEVEL(v)) v = rec_term(nbrec[i]);
  return out(a[1], v);
}

void init_terms(void) {
  def("var", 1, t_var); def("nonvar", 1, t_nonvar); def("atom", 1, t_atom); def("integer", 1, t_integer); def("float", 1, t_float); def("number", 1, t_number);
  def("atomic", 1, t_atomic); def("compound", 1, t_compound); def("callable", 1, t_callable); def("string", 1, t_string); def("rational", 1, t_rational);
  def("ground", 1, t_ground); def("acyclic_term", 1, t_acyclic); def("attvar", 1, t_attvar); def("is_list", 1, t_islist); def("$list_kind", 3, t_listkind);
  def("=", 2, t_unify); def("==", 2, t_eq); def("\\==", 2, t_ne); def("@<", 2, t_lt); def("@=<", 2, t_le); def("@>", 2, t_gt); def("@>=", 2, t_ge); def("compare", 3, t_compare);
  def("is", 2, n_is); def("=:=", 2, n_eq); def("=\\=", 2, n_ne); def("<", 2, n_lt); def("=<", 2, n_le); def(">", 2, n_gt); def(">=", 2, n_ge);
  def("functor", 3, t_functor); def("$arg", 3, t_arg); def("=..", 2, t_univ); def("copy_term", 2, t_copy); def("copy_term_nat", 2, t_copy_noatt); def("term_variables", 2, t_vars); def("term_variables", 3, t_vars3);
  def("term_attvars", 2, t_attvars); def("=@=", 2, t_variant); def("term_hash", 2, t_hash); def("unify_with_occurs_check", 2, t_occ_unify);
  def("sort", 2, t_sort); def("msort", 2, t_msort); def("keysort", 2, t_keysort); def("sort", 4, t_sort4);
  def("setarg", 3, t_setarg); def("nb_setarg", 3, t_nbsetarg); def("$get_attrs", 2, t_getatts); def("$put_attrs", 2, t_putatts); def("$del_attrs", 1, t_delatts);
  def("b_setval", 2, t_bset); def("nb_setval", 2, t_nbset); def("b_getval", 2, t_getval); def("nb_getval", 2, t_getval);
}
