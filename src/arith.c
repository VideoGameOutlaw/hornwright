/* Arithmetic evaluation with the ISO error terms. */
#include "hw.h"
#include <math.h>
#include <float.h>
#include <stdlib.h>
#include <time.h>

enum { O_ADD = 1, O_SUB, O_MUL, O_FDIV, O_IDIV, O_MOD, O_REM, O_DIV, O_POW, O_HAT, O_SHL, O_SHR, O_AND, O_OR, O_XOR,
  O_MIN, O_MAX, O_GCD, O_ATAN2, O_RDIV, O_COPYSIGN, O_LOG2B, O_TRUNCDIV, O_CMPFLAGS, O_DIVMODSPARE,
  O_NEG = 40, O_POS, O_ABS, O_SIGN, O_SQRT, O_SIN, O_COS, O_TAN, O_ASIN, O_ACOS, O_ATAN, O_EXP, O_LOG, O_FLOAT,
  O_INTEGER, O_TRUNC, O_ROUND, O_CEIL, O_FLOOR, O_FIP, O_FFP, O_NOT, O_MSB, O_NUMER, O_DENOM, O_RATIONAL, O_LOG2,
  O_SINH, O_COSH, O_TANH, O_ASINH, O_ACOSH, O_ATANH, O_SUCC, O_ISQRT, O_POPCOUNT, O_RANDOM,
  O_PI = 100, O_E, O_INF, O_NAN, O_EPS, O_MAXT, O_MINT, O_CPUTIME, O_REALTIME, O_RANDFLOAT, O_MAXTAGGED };
static const struct { const char *n; uint32_t ar; int op; } table[] = {
  {"+", 2, O_ADD}, {"-", 2, O_SUB}, {"*", 2, O_MUL}, {"/", 2, O_FDIV}, {"//", 2, O_IDIV}, {"mod", 2, O_MOD}, {"rem", 2, O_REM},
  {"div", 2, O_DIV}, {"**", 2, O_POW}, {"^", 2, O_HAT}, {"<<", 2, O_SHL}, {">>", 2, O_SHR}, {"/\\", 2, O_AND}, {"\\/", 2, O_OR},
  {"xor", 2, O_XOR}, {"min", 2, O_MIN}, {"max", 2, O_MAX}, {"gcd", 2, O_GCD}, {"atan2", 2, O_ATAN2}, {"atan", 2, O_ATAN2},
  {"rdiv", 2, O_RDIV}, {"copysign", 2, O_COPYSIGN}, {"log", 2, O_LOG2B},
  {"-", 1, O_NEG}, {"+", 1, O_POS}, {"abs", 1, O_ABS}, {"sign", 1, O_SIGN}, {"sqrt", 1, O_SQRT}, {"sin", 1, O_SIN}, {"cos", 1, O_COS},
  {"tan", 1, O_TAN}, {"asin", 1, O_ASIN}, {"acos", 1, O_ACOS}, {"atan", 1, O_ATAN}, {"exp", 1, O_EXP}, {"log", 1, O_LOG},
  {"float", 1, O_FLOAT}, {"integer", 1, O_INTEGER}, {"truncate", 1, O_TRUNC}, {"round", 1, O_ROUND}, {"ceiling", 1, O_CEIL},
  {"floor", 1, O_FLOOR}, {"float_integer_part", 1, O_FIP}, {"float_fractional_part", 1, O_FFP}, {"\\", 1, O_NOT}, {"msb", 1, O_MSB},
  {"numerator", 1, O_NUMER}, {"denominator", 1, O_DENOM}, {"rational", 1, O_RATIONAL}, {"log2", 1, O_LOG2}, {"sinh", 1, O_SINH},
  {"cosh", 1, O_COSH}, {"tanh", 1, O_TANH}, {"asinh", 1, O_ASINH}, {"acosh", 1, O_ACOSH}, {"atanh", 1, O_ATANH}, {"succ", 1, O_SUCC},
  {"isqrt", 1, O_ISQRT}, {"popcount", 1, O_POPCOUNT}, {"random", 1, O_RANDOM},
  {"pi", 0, O_PI}, {"e", 0, O_E}, {"inf", 0, O_INF}, {"nan", 0, O_NAN}, {"epsilon", 0, O_EPS}, {"max_tagged_integer", 0, O_MAXTAGGED},
  {"cputime", 0, O_CPUTIME}, {"realtime", 0, O_REALTIME}, {"random_float", 0, O_RANDFLOAT}};

int arith_op(uint32_t a, uint32_t ar) {
  static uint8_t *cache[3]; static uint32_t ncache;
  if (!ncache) {
    for (size_t i = 0; i < sizeof table / sizeof *table; i++) atom(table[i].n);
    ncache = natoms; for (int i = 0; i < 3; i++) { cache[i] = xmalloc(ncache); memset(cache[i], 0, ncache); }
    for (size_t i = 0; i < sizeof table / sizeof *table; i++) cache[table[i].ar][atom(table[i].n)] = (uint8_t)table[i].op;
  }
  return a < ncache && ar < 3 ? cache[ar][a] : 0;
}

static W chk(double d) {
  if (isnan(d)) eval_error("undefined");
  if (isinf(d)) eval_error("float_overflow");
  return mkfloat(d);
}
/* Correctly rounded quotient: scale to 64+ bits, divide, fold the remainder into a sticky bit. */
static double rat_dbl(Big n, Big d) {
  if (!n.n) return 0;
  long nb = (long)n.n * 32 - __builtin_clz(n.d[n.n - 1]), db = (long)d.n * 32 - __builtin_clz(d.d[d.n - 1]);
  long sh = 64 - (nb - db); int neg = n.neg; n.neg = 0; Big a = n, b = d, q, r;
  if (sh > 0) a = big_shl(a, (size_t)sh); else b = big_shl(b, (size_t)-sh);
  big_divmod(a, b, &q, &r);
  if (r.n) { Big two = big_shl(q, 1); two.d[0] |= 1; q = two; sh++; }
  /* Denormal results are rounded once by big_dbl and once by ldexp; acceptable. */
  double v = ldexp(big_dbl(q), (int)-sh); return neg ? -v : v;
}
static double to_dbl(W w) {
  if (TAG(w) == INT) return (double)INTV(w);
  if (IS_FLT(w)) return dbl(w);
  uint32_t s[2]; Big n, d;
  if (IS_BIG(w)) { double v = big_dbl(big_of(w, s)); if (isinf(v)) eval_error("float_overflow"); return v; }
  rat_parts(w, &n, &d, s); double v = rat_dbl(n, d); if (isinf(v)) eval_error("float_overflow"); return v;
}
static W need_int(W w) { if (!IS_INTEGER(w)) type_error("integer", w); return w; }

/* A finite float as an exact fraction; *one is storage for a denominator of 1. */
static void dbl_parts(double x, Big *n, Big *d, uint32_t one[1]) {
  int e; double m = frexp(x, &e); one[0] = 1; *n = big_from_dbl(ldexp(m, 53)); *d = (Big){0, 1, one}; e -= 53;
  if (e >= 0) *n = big_shl(*n, (size_t)e); else *d = big_shl(*d, (size_t)-e);
}
static int cmp_exact(W a, W b) {
  uint32_t sa[2], sb[2];
  if (IS_INTEGER(a) && IS_INTEGER(b)) return big_cmp(big_of(a, sa), big_of(b, sb));
  Big an, ad, bn, bd; rat_parts(a, &an, &ad, sa); rat_parts(b, &bn, &bd, sb);
  return big_cmp(big_mul(an, bd), big_mul(bn, ad));
}
/* Returns -1, 0 or 1, and 2 when a NaN makes the numbers unordered. */
int num_cmp(W a, W b) {
  if (TAG(a) == INT && TAG(b) == INT) return (int64_t)a < (int64_t)b ? -1 : (int64_t)a > (int64_t)b;
  if (IS_FLT(a) || IS_FLT(b)) {
    double x, y;
    if (IS_FLT(a) && IS_FLT(b)) { x = dbl(a); y = dbl(b); return x < y ? -1 : x > y ? 1 : x == y ? 0 : 2; }
    /* Mixed: compare exactly, never by rounding the integer or rational. */
    W f = IS_FLT(a) ? a : b, i = IS_FLT(a) ? b : a; int s = IS_FLT(a) ? 1 : -1; x = dbl(f);
    if (isnan(x)) return 2;
    if (isinf(x)) return x > 0 ? s : -s;
    if (TAG(i) == INT && llabs(INTV(i)) < (1LL << 53)) { y = (double)INTV(i); return s * (x < y ? -1 : x > y); }
    uint32_t sm[2], one[1]; Big fn, fd, n, d; dbl_parts(x, &fn, &fd, one); rat_parts(i, &n, &d, sm);
    return s * big_cmp(big_mul(fn, d), big_mul(n, fd));
  }
  return cmp_exact(a, b);
}

static W intpow(W a, W b) {                    /* integer ** integer, ISO (^)/2 */
  uint32_t s[2];
  if (TAG(a) == INT && (INTV(a) == 1 || INTV(a) == 0 || INTV(a) == -1)) {
    int64_t v = INTV(a); Big e = big_of(b, s);
    if (v == 1) return a;
    if (v == -1) return e.n && (e.d[0] & 1) ? a : MKINT(1);
    if (e.neg) { if (v == 0) eval_error("zero_divisor"); }
    return e.n ? MKINT(0) : MKINT(1);
  }
  if (TAG(b) != INT) { if (big_of(b, s).neg) type_error("float", a); resource_error("memory"); }
  int64_t e = INTV(b);
  if (e < 0) type_error("float", a);
  uint32_t t[2]; Big x = big_of(a, t), r; uint32_t one = 1; r.neg = 0; r.n = 1; r.d = &one;
  if ((double)e * (double)x.n * 32 > 1e9) resource_error("memory");
  while (e) { if (e & 1) r = big_mul(r, x); e >>= 1; if (e) x = big_mul(x, x); }
  return big_w(r);
}
static W ratpow(W a, W b) {
  if (TAG(b) != INT) resource_error("memory");
  int64_t e = INTV(b); bool inv = e < 0; uint32_t s[2], s1[2], s2[2]; Big n, d; rat_parts(a, &n, &d, s);
  W p = intpow(big_w(n), MKINT(inv ? -e : e)), q = intpow(big_w(d), MKINT(inv ? -e : e));
  Big P = big_of(p, s1), Q = big_of(q, s2); return inv ? rat_make(Q, P) : rat_make(P, Q);
}
static W floor_div(W a, W b, bool want_mod) {
  uint32_t s[2], t[2]; Big x = big_of(a, s), y = big_of(b, t), q, r;
  if (!y.n) eval_error("zero_divisor");
  big_divmod(x, y, &q, &r);
  if (r.n && r.neg != y.neg) { uint32_t one = 1; Big o = {0, 1, &one}; q = big_sub(q, o); r = big_add(r, y); }
  return big_w(want_mod ? r : q);
}

W arith2(uint32_t op, W a, W b) {
  uint32_t s[2], t[2], s2[2];
  if (TAG(a) == INT && TAG(b) == INT) {
    int64_t x = INTV(a), y = INTV(b), z;
    switch (op) {
      case O_ADD: z = x + y; if (FITS_SMALL(z)) return MKINT(z); break;
      case O_SUB: z = x - y; if (FITS_SMALL(z)) return MKINT(z); break;
      case O_MUL: if (!__builtin_mul_overflow(x, y, &z) && FITS_SMALL(z)) return MKINT(z); break;
      case O_IDIV: if (!y) eval_error("zero_divisor"); z = x / y; if (FITS_SMALL(z)) return MKINT(z); break;
      case O_REM: if (!y) eval_error("zero_divisor"); return MKINT(x % y);
      case O_MOD: if (!y) eval_error("zero_divisor"); z = x % y; if (z && (z ^ y) < 0) z += y; return MKINT(z);
      case O_DIV: if (!y) eval_error("zero_divisor"); z = x / y; if (x % y && (x ^ y) < 0) z--; if (FITS_SMALL(z)) return MKINT(z); break;
      case O_AND: return MKINT(x & y);
      case O_OR: return MKINT(x | y);
      case O_XOR: return MKINT(x ^ y);
      case O_SHR: if (y >= 0) return MKINT(y > 62 ? (x < 0 ? -1 : 0) : x >> y); break;
      case O_SHL: if (y >= 0 && y < 60 && llabs(x) < (1LL << (60 - y))) return MKINT(x * (1LL << y)); break;
      case O_MIN: return x <= y ? a : b;
      case O_MAX: return x >= y ? a : b;
    }
  }
  bool fl = IS_FLT(a) || IS_FLT(b), rat = !fl && (IS_RAT(a) || IS_RAT(b));
  switch (op) {
    case O_ADD: case O_SUB: case O_MUL:
      if (fl) { double x = to_dbl(a), y = to_dbl(b); return chk(op == O_ADD ? x + y : op == O_SUB ? x - y : x * y); }
      if (rat) {
        Big an, ad, bn, bd; rat_parts(a, &an, &ad, s); rat_parts(b, &bn, &bd, t);
        if (op == O_MUL) return rat_make(big_mul(an, bn), big_mul(ad, bd));
        Big l = big_mul(an, bd), r = big_mul(bn, ad);
        return rat_make(op == O_ADD ? big_add(l, r) : big_sub(l, r), big_mul(ad, bd));
      }
      { Big x = big_of(a, s), y = big_of(b, t); return big_w(op == O_ADD ? big_add(x, y) : op == O_SUB ? big_sub(x, y) : big_mul(x, y)); }
    case O_FDIV:
      if (rat) { Big an, ad, bn, bd; rat_parts(a, &an, &ad, s); rat_parts(b, &bn, &bd, t); return rat_make(big_mul(an, bd), big_mul(ad, bn)); }
      if (!fl) {
        Big x = big_of(a, s), y = big_of(b, t); if (!y.n) eval_error("zero_divisor");
        return chk(x.neg != y.neg ? -rat_dbl((Big){0, x.n, x.d}, (Big){0, y.n, y.d}) : rat_dbl((Big){0, x.n, x.d}, (Big){0, y.n, y.d}));
      }
      { double y = to_dbl(b); if (y == 0) { double x = to_dbl(a); eval_error(x == 0 || isnan(x) ? "undefined" : "zero_divisor"); } return chk(to_dbl(a) / y); }
    case O_RDIV: {
      if (IS_FLT(a)) type_error("rational", a);
      if (IS_FLT(b)) type_error("rational", b);
      Big an, ad, bn, bd; rat_parts(a, &an, &ad, s); rat_parts(b, &bn, &bd, t); return rat_make(big_mul(an, bd), big_mul(ad, bn)); }
    case O_IDIV: case O_REM: {
      need_int(a); need_int(b); Big y = big_of(b, t), q, r; if (!y.n) eval_error("zero_divisor");
      big_divmod(big_of(a, s), y, &q, &r); return big_w(op == O_IDIV ? q : r); }
    case O_MOD: need_int(a); need_int(b); return floor_div(a, b, true);
    case O_DIV: need_int(a); need_int(b); return floor_div(a, b, false);
    case O_HAT:
      if (!fl && IS_INTEGER(b)) return IS_RAT(a) ? ratpow(a, b) : intpow(a, b);
      /* fall through */
    case O_POW: {
      if (op == O_POW && rat && TAG(b) == INT) return ratpow(a, b);
      double x = to_dbl(a), y = to_dbl(b);
      if (x == 0 && y < 0) eval_error("zero_divisor");
      double r = pow(x, y); if (isnan(r)) eval_error("undefined"); return chk(r); }
    case O_SHL: case O_SHR: {
      need_int(a); need_int(b); if (TAG(b) != INT) resource_error("memory");
      int64_t n = INTV(b); if (op == O_SHR) n = -n;
      Big x = big_of(a, s); return big_w(n >= 0 ? big_shl(x, (size_t)n) : big_shr(x, (size_t)-n)); }
    case O_AND: case O_OR: case O_XOR: need_int(a); need_int(b); return big_bitop(op == O_AND ? 0 : op == O_OR ? 1 : 2, big_of(a, s), big_of(b, t));
    case O_MIN: return num_cmp(a, b) <= 0 ? a : b;
    case O_MAX: return num_cmp(a, b) >= 0 ? a : b;
    case O_GCD: need_int(a); need_int(b); return big_w(big_gcd(big_of(a, s), big_of(b, s2)));
    case O_ATAN2: { double x = to_dbl(a), y = to_dbl(b); if (x == 0 && y == 0) eval_error("undefined"); return chk(atan2(x, y)); }
    case O_COPYSIGN: return chk(copysign(to_dbl(a), to_dbl(b)));
    case O_LOG2B: return chk(log(to_dbl(b)) / log(to_dbl(a)));
  }
  return 0;
}

static W round_fn(uint32_t op, W a) {
  if (IS_INTEGER(a)) return a;
  if (IS_RAT(a)) {
    uint32_t s[2], t[2]; Big n, d; rat_parts(a, &n, &d, s);
    if (op == O_INTEGER || op == O_ROUND) {     /* floor(x + 1/2), away from zero on ties */
      int neg = n.neg; n.neg = 0; n = big_add(big_shl(n, 1), d); d = big_shl(d, 1); Big q; big_divmod(n, d, &q, NULL); q.neg = q.n ? neg : 0; return big_w(q);
    }
    Big q, r; big_divmod(n, d, &q, &r); uint32_t one = 1; Big o = {0, 1, &one}; (void)t;
    if (op == O_FLOOR && n.neg) q = big_sub(q, o);
    if (op == O_CEIL && !n.neg) q = big_add(q, o);
    return big_w(q);
  }
  double x = dbl(a);
  if (isinf(x) || isnan(x)) eval_error("undefined");
  x = op == O_FLOOR ? floor(x) : op == O_CEIL ? ceil(x) : op == O_TRUNC ? trunc(x) : round(x);
  return fabs(x) < 1e17 ? MKINT((int64_t)x) : big_w(big_from_dbl(x));
}

W arith1(uint32_t op, W a) {
  uint32_t s[2]; double x;
  switch (op) {
    case O_NEG:
      if (TAG(a) == INT && a != MKINT(-SMALL_MAX)) return MKINT(-INTV(a));
      if (IS_FLT(a)) return mkfloat(-dbl(a));
      if (IS_RAT(a)) { Big n, d; rat_parts(a, &n, &d, s); n.neg = !n.neg; return rat_make(n, d); }
      { Big b = big_of(a, s); b.neg = !b.neg; return big_w(b); }
    case O_POS: return a;
    case O_ABS: return num_cmp(a, MKINT(0)) < 0 ? arith1(O_NEG, a) : (IS_FLT(a) ? mkfloat(fabs(dbl(a))) : a);
    case O_SIGN: { if (IS_FLT(a)) { x = dbl(a); return mkfloat(x > 0 ? 1 : x < 0 ? -1 : x); } return MKINT(num_cmp(a, MKINT(0))); }
    case O_FLOAT: return IS_FLT(a) ? a : mkfloat(to_dbl(a));
    case O_INTEGER: case O_TRUNC: case O_ROUND: case O_CEIL: case O_FLOOR:
      if (op != O_INTEGER && !IS_FLT(a) && !IS_RAT(a) && !IS_INTEGER(a)) type_error("float", a);
      return round_fn(op, a);
    case O_FIP: if (!IS_FLT(a)) type_error("float", a); return mkfloat(trunc(dbl(a)));
    case O_FFP: if (!IS_FLT(a)) type_error("float", a); x = dbl(a); return mkfloat(x - trunc(x));
    case O_NOT: need_int(a); return TAG(a) == INT ? MKINT(~INTV(a)) : arith2(O_SUB, arith1(O_NEG, a), MKINT(1));
    case O_MSB: { need_int(a); Big b = big_of(a, s); if (!b.n || b.neg) type_error("not_less_than_one", a); return MKINT((int64_t)(b.n * 32 - 1 - (size_t)__builtin_clz(b.d[b.n - 1]))); }
    case O_POPCOUNT: { need_int(a); Big b = big_of(a, s); int64_t c = 0; for (size_t i = 0; i < b.n; i++) c += __builtin_popcount(b.d[i]); return MKINT(c); }
    case O_NUMER: case O_DENOM: { if (IS_FLT(a)) type_error("rational", a); Big n, d; rat_parts(a, &n, &d, s); return big_w(op == O_NUMER ? n : d); }
    case O_RATIONAL: {
      if (!IS_FLT(a)) return a;
      x = dbl(a); if (isnan(x) || isinf(x)) eval_error("undefined");
      uint32_t one[1]; Big n, d; dbl_parts(x, &n, &d, one); return rat_make(n, d); }
    case O_SUCC: return arith2(O_ADD, need_int(a), MKINT(1));
    case O_ISQRT: {
      need_int(a); if (num_cmp(a, MKINT(0)) < 0) eval_error("undefined");
      if (a == MKINT(0)) return a;
      W x0 = arith2(O_SHL, MKINT(1), arith2(O_ADD, arith2(O_IDIV, arith1(O_MSB, a), MKINT(2)), MKINT(1)));
      for (;;) { W y = arith2(O_IDIV, arith2(O_ADD, x0, arith2(O_IDIV, a, x0)), MKINT(2)); if (num_cmp(y, x0) >= 0) return x0; x0 = y; } }
    case O_RANDOM: { need_int(a); if (TAG(a) != INT || INTV(a) < 1) type_error("positive_integer", a); return MKINT((int64_t)((double)rand() / ((double)RAND_MAX + 1) * (double)INTV(a))); }
  }
  x = to_dbl(a);
  switch (op) {
    case O_SQRT: if (x < 0) eval_error("undefined"); return chk(sqrt(x));
    case O_SIN: return chk(sin(x));
    case O_COS: return chk(cos(x));
    case O_TAN: return chk(tan(x));
    case O_ASIN: return chk(asin(x));
    case O_ACOS: return chk(acos(x));
    case O_ATAN: return chk(atan(x));
    case O_EXP: return chk(exp(x));
    case O_LOG: if (x <= 0) { if (x == 0 && IS_INTEGER(a)) eval_error("undefined"); eval_error("undefined"); } return chk(log(x));
    case O_LOG2: if (x <= 0) eval_error("undefined"); return chk(log2(x));
    case O_SINH: return chk(sinh(x));
    case O_COSH: return chk(cosh(x));
    case O_TANH: return chk(tanh(x));
    case O_ASINH: return chk(asinh(x));
    case O_ACOSH: return chk(acosh(x));
    case O_ATANH: return chk(atanh(x));
  }
  return 0;
}

static W arith0(uint32_t op) {
  struct timespec ts;
  switch (op) {
    case O_PI: return mkfloat(M_PI);
    case O_E: return mkfloat(M_E);
    case O_INF: return mkfloat(INFINITY);
    case O_NAN: return mkfloat(NAN);
    case O_EPS: return mkfloat(DBL_EPSILON);
    case O_MAXTAGGED: return MKINT(SMALL_MAX - 1);
    case O_CPUTIME: return mkfloat((double)clock() / CLOCKS_PER_SEC);
    case O_REALTIME: clock_gettime(CLOCK_REALTIME, &ts); return MKINT(ts.tv_sec);
    case O_RANDFLOAT: return mkfloat(((double)rand() + 0.5) / ((double)RAND_MAX + 1));
  }
  return 0;
}

static _Noreturn void not_evaluable(uint32_t a, uint32_t n) { type_error("evaluable", mkstr("/", 2, ATOM(a), MKINT(n))); }

/* Iterative post-order evaluation: deep expressions never touch the C stack. */
typedef struct { W t; uint32_t op, ar, i; W v; } Frame;
W eval(W t) {
  t = deref(t);
  if (TAG(t) == INT) return t;
  Frame small[32], *st = small; size_t cap = 32, n = 0, steps = 0; W v = 0, root = t;
  for (;;) {
    t = deref(t);
    if (++steps == 1u << 20 && !is_acyclic(root)) repr_error("cyclic_term");
    if (IS_VAR(t)) inst_error();
    if (TAG(t) == INT || (TAG(t) == BOX && !IS_STRING(t))) v = t;
    else if (TAG(t) == CON) {
      int op = arith_op(ATOMI(t), 0); if (!op) not_evaluable(ATOMI(t), 0);
      v = arith0((uint32_t)op);
    } else if (TAG(t) == BOX) {
      char *s; size_t l; s = text_of(t, &l, 0);
      if (utf8_len(s, l) != 1) type_error("character", t);
      uint32_t cp; utf8_dec(s, s + l, &cp); v = MKINT(cp);
    } else {
      uint32_t ar, a; W *p = term_args(t, &ar, &a);
      if (a == A_dot && ar == 2 && deref(p[1]) == NIL) { t = p[0]; continue; }
      int op = arith_op(a, ar); if (!op || ar > 2) not_evaluable(a, ar);
      if (n == cap) { Frame *f = tmp_alloc(cap * 2 * sizeof *f); memcpy(f, st, cap * sizeof *f); st = f; cap *= 2; }
      st[n++] = (Frame){t, (uint32_t)op, ar, 0, 0}; t = p[0]; continue;
    }
    for (;;) {
      if (!n) return v;
      Frame *f = &st[n - 1];
      if (f->ar == 1) { v = arith1(f->op, v); n--; continue; }
      if (f->i == 0) { f->i = 1; f->v = v; uint32_t ar, a; t = term_args(f->t, &ar, &a)[1]; break; }
      v = arith2(f->op, f->v, v); n--;
    }
  }
}

char *fmt_float(double d, char *buf) {
  if (isinf(d)) { strcpy(buf, d < 0 ? "-inf" : "inf"); return buf; }
  if (isnan(d)) { strcpy(buf, "nan"); return buf; }
  for (int p = 1; p <= 17; p++) { snprintf(buf, 40, "%.*e", p - 1, d); if (strtod(buf, NULL) == d) break; }
  /* buf is d.ddde[+-]xx with the fewest digits that read back exactly. */
  char dig[32]; int nd = 0, e; char *p = buf; bool neg = *p == '-';
  if (neg) p++;
  for (; *p != 'e'; p++) if (*p != '.') dig[nd++] = *p;
  e = atoi(p + 1); char *o = buf; if (neg) *o++ = '-';
  if (e >= -4 && e < 15) {
    if (e < 0) { *o++ = '0'; *o++ = '.'; for (int i = -1; i > e; i--) *o++ = '0'; for (int i = 0; i < nd; i++) *o++ = dig[i]; }
    else {
      for (int i = 0; i <= e; i++) *o++ = i < nd ? dig[i] : '0';
      *o++ = '.';
      if (nd <= e + 1) *o++ = '0';
      for (int i = e + 1; i < nd; i++) *o++ = dig[i];
    }
    *o = 0;
  } else {
    *o++ = dig[0]; *o++ = '.';
    if (nd == 1) *o++ = '0';
    for (int i = 1; i < nd; i++) *o++ = dig[i];
    snprintf(o, 16, "e%s%02d", e < 0 ? "-" : "+", abs(e));
  }
  return buf;
}

int64_t get_int(W t) {
  t = deref(t);
  if (IS_VAR(t)) inst_error();
  if (!IS_INTEGER(t)) type_error("integer", t);
  if (TAG(t) != INT) resource_error("integer_too_large");
  return INTV(t);
}
