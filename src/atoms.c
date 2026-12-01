/* Atoms, characters, strings and number conversion. */
#include "hw.h"
#include <stdlib.h>
#include <math.h>

W list_from_text(const char *s, size_t n, int kind) {   /* 0 codes, 1 chars */
  W l = NIL; const char *e = s + n; size_t k = utf8_len(s, n);
  if (!k) return NIL;
  W *h = heap(2 * k); size_t i = 0;
  while (s < e) {
    uint32_t c; size_t m = utf8_dec(s, e, &c);
    h[2 * i] = kind ? ATOM(atom_n(s, m)) : MKINT(c); h[2 * i + 1] = i + 1 < k ? MK(h + 2 * i + 2, LST) : NIL; s += m; i++;
  }
  l = MK(h, LST); return l;
}
static bool list_text(W l, Buf *b, int kind) {   /* kind: 0 codes, 1 chars, 2 either; raises ISO errors */
  l = deref(l); size_t n; int k = list_kind(l, &n);
  if (k == 1) inst_error();
  if (k) return false;
  buf_put(b, "", 0);
  for (; TAG(l) == LST; l = deref(PTR(l)[1])) {
    W e = deref(PTR(l)[0]);
    if (IS_VAR(e)) { free(b->s); inst_error(); }
    if (TAG(e) == CON && kind != 0 && utf8_len(ATOMSTR(e), ATOMLEN(e)) == 1) buf_put(b, ATOMSTR(e), ATOMLEN(e));
    else if (TAG(e) == INT && kind != 1) { if (INTV(e) < 0 || INTV(e) > 0x10FFFF) { free(b->s); repr_error("character_code"); } buf_cp(b, (uint32_t)INTV(e)); }
    else { free(b->s); if (kind == 0 && IS_INTEGER(e)) repr_error("character_code"); type_error(kind == 0 ? "integer" : "character", e); }
  }
  return true;
}
static char *keep(Buf *b, size_t *n) { char *p = tmp_alloc(b->n + 1); memcpy(p, b->s, b->n + 1); *n = b->n; free(b->s); return p; }
/* what: 0 atomic, 1 also code or character lists, 2 atom or string only */
char *text_of(W t, size_t *n, int what) {
  t = deref(t); Buf b = {0};
  if (IS_VAR(t)) inst_error();
  if (TAG(t) == CON && !(what == 1 && t == NIL)) { *n = ATOMLEN(t); return ATOMSTR(t); }
  if (IS_STRING(t)) { char *p = tmp_alloc(PTR(t)[1] + 1); memcpy(p, PTR(t) + 2, PTR(t)[1]); p[PTR(t)[1]] = 0; *n = PTR(t)[1]; return p; }
  if (what != 2 && IS_ATOMIC(t) && t != NIL) { WOpts o = {0}; write_term(&b, t, o, 1200); return keep(&b, n); }
  if (what == 1 && (t == NIL || TAG(t) == LST)) { if (!list_text(t, &b, 2)) type_error("list", t); return keep(&b, n); }
  type_error(what == 2 ? "atom" : "atomic", t);
}
static W mkat(const char *s, size_t n) { return ATOM(atom_n(s, n)); }
static bool a_length(W *a) {
  size_t n; char *s = text_of(a[0], &n, 2); W l = deref(a[1]);
  if (!IS_VAR(l)) { if (!IS_INTEGER(l)) type_error("integer", l); if (num_cmp(l, MKINT(0)) < 0) domain_error("not_less_than_zero", l); }
  return out(l, MKINT((int64_t)utf8_len(s, n)));
}
static void list_shape(W l, int kind) {           /* partial lists are fine, wrong elements are not */
  l = deref(l); 
  size_t n; W whole = l; int k = list_kind(l, &n); if (k >= 2) type_error("list", whole);
  for (; TAG(l) == LST; l = deref(PTR(l)[1])) {
    W e = deref(PTR(l)[0]); if (IS_VAR(e)) continue;
    if (kind == 1 && (TAG(e) != CON || utf8_len(ATOMSTR(e), ATOMLEN(e)) != 1)) type_error("character", e);
    if (kind == 0) { if (!IS_INTEGER(e)) type_error("integer", e); if (TAG(e) != INT || INTV(e) < 0 || INTV(e) > 0x10FFFF) repr_error("character_code"); }
  }
}
static bool a_text(W *a, int kind) {
  W t = deref(a[0]);
  if (!IS_VAR(t)) { size_t n; char *s = text_of(t, &n, 2); list_shape(a[1], kind); return out(a[1], list_from_text(s, n, kind)); }
  Buf b = {0}; if (!list_text(a[1], &b, kind)) type_error("list", a[1]);
  W r = mkat(b.s, b.n); free(b.s); return out(t, r);
}
static bool a_chars(W *a) { return a_text(a, 1); }
static bool a_codes(W *a) { return a_text(a, 0); }
static bool a_char_code(W *a) {
  W c = deref(a[0]), n = deref(a[1]);
  if (IS_VAR(c) && IS_VAR(n)) inst_error();
  if (!IS_VAR(c) && (TAG(c) != CON || utf8_len(ATOMSTR(c), ATOMLEN(c)) != 1)) type_error("character", c);
  if (!IS_VAR(n)) { if (!IS_INTEGER(n)) type_error("integer", n); if (TAG(n) != INT || INTV(n) < 0 || INTV(n) > 0x10FFFF) repr_error("character_code"); }
  if (!IS_VAR(c)) { uint32_t cp; utf8_dec(ATOMSTR(c), ATOMSTR(c) + ATOMLEN(c), &cp); return out(n, MKINT(cp)); }
  Buf b = {0}; buf_cp(&b, (uint32_t)INTV(n)); W r = mkat(b.s, b.n); free(b.s); return out(c, r);
}
static _Noreturn void bad_number(void) { throw_term(mkstr("error", 2, mkstr("syntax_error", 1, mkatom("illegal_number")), mkvar())); }
static bool n_text(W *a, int kind) {
  W t = deref(a[0]); size_t n; int k = list_kind(a[1], &n);
  if (!IS_VAR(t) && !IS_NUMBER(t)) type_error("number", t);
  bool full = k == 0;
  if (full) for (W l = deref(a[1]); TAG(l) == LST; l = deref(PTR(l)[1])) if (IS_VAR(deref(PTR(l)[0]))) full = false;
  if (k >= 2) type_error("list", a[1]);
  if (full) {
    Buf b = {0}; list_text(a[1], &b, kind); size_t m; char *s = keep(&b, &m); bool ok; W r = parse_number(s, m, &ok);
    if (!ok) bad_number();
    return out(t, r);
  }
  if (IS_VAR(t)) inst_error();
  list_shape(a[1], kind);
  char *s = text_of(t, &n, 0); return out(a[1], list_from_text(s, n, kind));
}
static bool n_chars(W *a) { return n_text(a, 1); }
static bool n_codes(W *a) { return n_text(a, 0); }
static bool a_number(W *a) {
  W t = deref(a[0]);
  if (IS_VAR(t)) { W v = deref(a[1]); if (IS_VAR(v)) inst_error(); if (!IS_NUMBER(v)) type_error("number", v); size_t n; char *s = text_of(v, &n, 0); return out(t, mkat(s, n)); }
  size_t n; char *s = text_of(t, &n, 0); bool ok; W r = parse_number(s, n, &ok); return ok && out(a[1], r);
}
static bool a_concat(W *a) {                      /* '$concat'(A, B, C), both bound */
  size_t n, m; char *s = text_of(a[0], &n, 0), *t = text_of(a[1], &m, 0); char *p = tmp_alloc(n + m + 1);
  memcpy(p, s, n); memcpy(p + n, t, m); return out(a[2], mkat(p, n + m));
}
static bool a_is_prefix(W *a) {                   /* '$strip_prefix'(Whole, Prefix, Rest) */
  size_t n, m; char *s = text_of(a[0], &n, 0), *t = text_of(a[1], &m, 0);
  return m <= n && !memcmp(s, t, m) && out(a[2], mkat(s + m, n - m));
}
static bool a_is_suffix(W *a) {
  size_t n, m; char *s = text_of(a[0], &n, 0), *t = text_of(a[1], &m, 0);
  return m <= n && !memcmp(s + n - m, t, m) && out(a[2], mkat(s, n - m));
}
static size_t at(const char *s, size_t n, int64_t i) { const char *p = s, *e = s + n; while (i-- > 0 && p < e) { uint32_t c; p += utf8_dec(p, e, &c); } return (size_t)(p - s); }
static bool a_slice(W *a) {                       /* '$slice'(Text, Before, Length, Sub) */
  size_t n; char *s = text_of(a[0], &n, 0); int64_t b = INTV(deref(a[1])), l = INTV(deref(a[2])); size_t x, y;
  if (utf8_len(s, n) == n) { if (b < 0 || l < 0 || (size_t)(b + l) > n) return false; x = (size_t)b; y = (size_t)(b + l); }
  else { if (b < 0 || l < 0 || (size_t)(b + l) > utf8_len(s, n)) return false; x = at(s, n, b); y = x + at(s + x, n - x, l); }
  return out(a[3], mkat(s + x, y - x));
}
static bool a_find(W *a) {                        /* '$find'(Text, Sub, From, Pos) */
  size_t n, m; char *s = text_of(a[0], &n, 0), *t = text_of(a[1], &m, 0); int64_t f = INTV(deref(a[2])); size_t x = at(s, n, f);
  for (; x + m <= n; x++) if (((uint8_t)s[x] & 0xC0) != 0x80 && !memcmp(s + x, t, m)) return out(a[3], MKINT((int64_t)utf8_len(s, x)));
  return false;
}
static bool a_case(W *a) {                        /* '$case'(upper|lower, Text, Atom), ASCII */
  size_t n; char *s = text_of(a[1], &n, 1), *p = tmp_alloc(n + 1); bool up = deref(a[0]) == mkatom("upper");
  for (size_t i = 0; i < n; i++) p[i] = up && s[i] >= 'a' && s[i] <= 'z' ? (char)(s[i] - 32) : !up && s[i] >= 'A' && s[i] <= 'Z' ? (char)(s[i] + 32) : s[i];
  return out(a[2], mkat(p, n));
}
static bool s_make(W *a) { size_t n; char *s = text_of(a[0], &n, 1); return out(a[1], mkstring(s, n)); }
static bool s_atom(W *a) { size_t n; char *s = text_of(a[0], &n, 1); return out(a[1], mkat(s, n)); }
static bool s_codes(W *a) { size_t n; char *s = text_of(a[0], &n, 1); return out(a[1], list_from_text(s, n, 0)); }
static bool s_chars(W *a) { size_t n; char *s = text_of(a[0], &n, 1); return out(a[1], list_from_text(s, n, 1)); }
static bool s_length(W *a) { size_t n; char *s = text_of(a[0], &n, 1); return out(a[1], MKINT((int64_t)utf8_len(s, n))); }
static bool s_concat(W *a) {
  size_t n, m; char *s = text_of(a[0], &n, 0), *t = text_of(a[1], &m, 0); char *p = tmp_alloc(n + m + 1);
  memcpy(p, s, n); memcpy(p + n, t, m); return out(a[2], mkstring(p, n + m));
}
static bool f_fmt(W *a) {                         /* '$fmt_float'(Letter, Digits, Number, Codes) */
  char f[32], buf[1400]; W x = eval(a[2]); int64_t k = get_int(a[1]); if (k < 0 || k > 1000) domain_error("precision", a[1]);
  snprintf(f, sizeof f, "%%.%d%c", (int)k, ATOMSTR(deref(a[0]))[0]);
  W fl = IS_FLT(x) ? x : arith1((uint32_t)arith_op(atom("float"), 1), x); snprintf(buf, sizeof buf, f, dbl(fl));
  return out(a[3], list_from_text(buf, strlen(buf), 0));
}
static bool n_radix(W *a) {                       /* '$radix'(Int, Base, Codes) */
  W x = deref(a[0]); if (!IS_INTEGER(x)) type_error("integer", x); int64_t r = get_int(a[1]); if (r < 2 || r > 36) domain_error("radix", a[1]);
  uint32_t s[2]; char *p = big_str(big_of(x, s), (int)r); return out(a[2], list_from_text(p, strlen(p), 0)); }
static bool c_conv(W *a) {
  W x = deref(a[0]), y = deref(a[1]); charconv[(uint8_t)ATOMSTR(x)[0]] = x == y ? 0 : (uint8_t)ATOMSTR(y)[0]; return true;
}
static bool c_cur(W *a) { W x = deref(a[0]); uint8_t c = (uint8_t)ATOMSTR(x)[0]; char t[2] = {(char)(c < 128 && charconv[c] ? charconv[c] : c), 0}; return out(a[1], mkatom(t)); }
static bool a_gensym(W *a) { static int64_t n; char t[32]; snprintf(t, sizeof t, "%lld", (long long)++n); size_t k; char *s = text_of(a[0], &k, 0); Buf b = {0}; buf_put(&b, s, k); buf_put(&b, t, strlen(t)); W r = mkat(b.s, b.n); free(b.s); return out(a[1], r); }

void init_atoms(void) {
  def("atom_length", 2, a_length); def("atom_chars", 2, a_chars); def("atom_codes", 2, a_codes); def("char_code", 2, a_char_code); def("number_chars", 2, n_chars);
  def("number_codes", 2, n_codes); def("atom_number", 2, a_number); def("$concat", 3, a_concat); def("$strip_prefix", 3, a_is_prefix); def("$strip_suffix", 3, a_is_suffix);
  def("$slice", 4, a_slice); def("$find", 4, a_find); def("$case", 3, a_case); def("string_to_atom", 2, s_atom); def("$to_string", 2, s_make); def("text_to_atom", 2, s_atom);
  def("$text_codes", 2, s_codes); def("$text_chars", 2, s_chars); def("string_length", 2, s_length); def("$string_concat", 3, s_concat); def("$fmt_float", 4, f_fmt); def("$radix", 3, n_radix);
  def("$char_conversion", 2, c_conv); def("$cur_char_conversion", 2, c_cur); def("gensym", 2, a_gensym);
}
