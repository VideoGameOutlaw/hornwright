/* Arbitrary-precision integers and rationals: 32-bit limbs, sign-magnitude.
 * Every intermediate lives in the temporary arena; big_w copies the result
 * to the heap, narrowing it to a tagged small integer when it fits. */
#include "hw.h"
#include <math.h>

static Big mk(size_t n) { Big b; b.neg = 0; b.n = n; b.d = tmp_alloc(n * 4 + 8); memset(b.d, 0, n * 4); return b; }
static Big norm(Big a) { while (a.n && !a.d[a.n - 1]) a.n--; if (!a.n) a.neg = 0; return a; }

Big big_of(W w, uint32_t sm[2]) {
  Big b;
  if (TAG(w) == INT) {
    int64_t v = INTV(w); uint64_t u = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
    b.neg = v < 0; sm[0] = (uint32_t)u; sm[1] = (uint32_t)(u >> 32); b.d = sm; b.n = sm[1] ? 2 : sm[0] ? 1 : 0;
  } else { W *p = PTR(w); b.neg = (int)(p[1] & 1); b.n = (size_t)(p[1] >> 1); b.d = (uint32_t *)(void *)(p + 2); }
  return b;
}

W big_w(Big a) {
  a = norm(a);
  if (a.n <= 2) {
    uint64_t u = (a.n > 0 ? a.d[0] : 0) | (a.n > 1 ? (uint64_t)a.d[1] << 32 : 0);
    if (u < (uint64_t)SMALL_MAX || (a.neg && u == (uint64_t)SMALL_MAX)) return MKINT(a.neg ? -(int64_t)u : (int64_t)u);
  }
  if (a.n > 1u << 24) resource_error("memory");
  size_t nw = 1 + (a.n + 1) / 2; W *p = heap(nw + 1);
  p[0] = MKBOX(nw, BT_BIG); p[nw] = 0; p[1] = ((W)a.n << 1) | (W)(a.neg ? 1 : 0); memcpy(p + 2, a.d, a.n * 4);
  return MK(p, BOX);
}

static int cmpmag(Big a, Big b) {
  if (a.n != b.n) return a.n < b.n ? -1 : 1;
  for (size_t i = a.n; i-- > 0;) if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
  return 0;
}
int big_cmp(Big a, Big b) {
  if (a.neg != b.neg) return a.neg ? -1 : 1;
  int c = cmpmag(a, b); return a.neg ? -c : c;
}
static Big addmag(Big a, Big b) {
  if (a.n < b.n) { Big t = a; a = b; b = t; }
  Big r = mk(a.n + 1); uint64_t c = 0;
  for (size_t i = 0; i < a.n; i++) { c += (uint64_t)a.d[i] + (i < b.n ? b.d[i] : 0); r.d[i] = (uint32_t)c; c >>= 32; }
  r.d[a.n] = (uint32_t)c; return norm(r);
}
static Big submag(Big a, Big b) {
  Big r = mk(a.n); int64_t c = 0;
  for (size_t i = 0; i < a.n; i++) { c += (int64_t)a.d[i] - (i < b.n ? b.d[i] : 0); r.d[i] = (uint32_t)c; c >>= 32; }
  return norm(r);
}
Big big_add(Big a, Big b) {
  Big r;
  if (a.neg == b.neg) { r = addmag(a, b); r.neg = r.n ? a.neg : 0; return r; }
  int c = cmpmag(a, b);
  if (c == 0) return mk(0);
  if (c > 0) { r = submag(a, b); r.neg = a.neg; } else { r = submag(b, a); r.neg = b.neg; }
  return r;
}
Big big_sub(Big a, Big b) { b.neg = b.n ? !b.neg : 0; return big_add(a, b); }

static Big slice(Big a, size_t from, size_t to) {
  Big r; r.neg = 0; r.d = a.d + (from < a.n ? from : a.n);
  r.n = from >= a.n ? 0 : (to < a.n ? to : a.n) - from; return norm(r);
}
static Big limbshl(Big a, size_t k) { if (!a.n) return a; Big r = mk(a.n + k); memcpy(r.d + k, a.d, a.n * 4); return r; }
Big big_mul(Big a, Big b) {
  int neg = a.neg ^ b.neg; a.neg = b.neg = 0;
  if (a.n < b.n) { Big t = a; a = b; b = t; }
  if (!b.n) return mk(0);
  Big r;
  if (b.n < 40) {
    r = mk(a.n + b.n);
    for (size_t j = 0; j < b.n; j++) {
      uint64_t c = 0, y = b.d[j];
      for (size_t i = 0; i < a.n; i++) { c += y * a.d[i] + r.d[i + j]; r.d[i + j] = (uint32_t)c; c >>= 32; }
      r.d[a.n + j] = (uint32_t)c;
    }
    r = norm(r);
  } else {                                   /* Karatsuba */
    size_t k = (a.n + 1) / 2;
    Big a0 = slice(a, 0, k), a1 = slice(a, k, a.n), b0 = slice(b, 0, k), b1 = slice(b, k, b.n);
    Big z0 = big_mul(a0, b0), z2 = big_mul(a1, b1);
    Big z1 = big_sub(big_sub(big_mul(big_add(a0, a1), big_add(b0, b1)), z0), z2);
    r = big_add(big_add(z0, limbshl(z1, k)), limbshl(z2, 2 * k));
  }
  r.neg = r.n ? neg : 0; return r;
}

Big big_shl(Big a, size_t n) {
  if (!a.n) return a;
  if (n > (size_t)1 << 29) resource_error("memory");
  size_t w = n / 32, s = n % 32; Big r = mk(a.n + w + 1);
  for (size_t i = 0; i < a.n; i++) { uint64_t v = (uint64_t)a.d[i] << s; r.d[i + w] |= (uint32_t)v; r.d[i + w + 1] |= (uint32_t)(v >> 32); }
  r.neg = a.neg; return norm(r);
}
Big big_shr(Big a, size_t n) {               /* floor */
  size_t w = n / 32, s = n % 32; Big r;
  if (w >= a.n) { r = mk(1); if (a.neg) { r.d[0] = 1; r.neg = 1; } return norm(r); }
  r = mk(a.n - w); bool lost = false;
  for (size_t i = 0; i < w; i++) if (a.d[i]) lost = true;
  if (s && (a.d[w] & ((1u << s) - 1))) lost = true;
  for (size_t i = w; i < a.n; i++) {
    uint64_t v = a.d[i] | (i + 1 < a.n ? (uint64_t)a.d[i + 1] << 32 : 0); r.d[i - w] = (uint32_t)(v >> s);
  }
  r.neg = a.neg; r = norm(r);
  if (a.neg && lost) { uint32_t one = 1; Big o = {0, 1, &one}; r = big_sub(r, o); }
  return r;
}

static uint32_t divsmall(Big a, uint32_t d, uint32_t *q) {
  uint64_t r = 0;
  for (size_t i = a.n; i-- > 0;) { r = (r << 32) | a.d[i]; q[i] = (uint32_t)(r / d); r %= d; }
  return (uint32_t)r;
}
void big_divmod(Big a, Big b, Big *q, Big *r) {          /* Knuth D */
  int qn = a.neg ^ b.neg, rn = a.neg; a.neg = b.neg = 0;
  Big Q, R;
  if (cmpmag(a, b) < 0) { Q = mk(0); R = a; }
  else if (b.n == 1) { Q = mk(a.n); R = mk(1); R.d[0] = divsmall(a, b.d[0], Q.d); }
  else {
    unsigned s = (unsigned)__builtin_clz(b.d[b.n - 1]);
    Big v = big_shl(b, s), u0 = big_shl(a, s), u = mk(a.n + 1);
    memcpy(u.d, u0.d, u0.n * 4);
    size_t n = v.n, m = a.n - n; Q = mk(m + 1);
    for (size_t j = m + 1; j-- > 0;) {
      uint64_t num = ((uint64_t)u.d[j + n] << 32) | u.d[j + n - 1], qh = num / v.d[n - 1], rh = num % v.d[n - 1];
      while (qh >> 32 || qh * v.d[n - 2] > ((rh << 32) | u.d[j + n - 2])) { qh--; rh += v.d[n - 1]; if (rh >> 32) break; }
      int64_t bor = 0; uint64_t c = 0;
      for (size_t i = 0; i < n; i++) {
        c += qh * v.d[i]; int64_t t = (int64_t)u.d[i + j] - (int64_t)(uint32_t)c + bor;
        u.d[i + j] = (uint32_t)t; bor = t >> 32; c >>= 32;
      }
      int64_t t = (int64_t)u.d[j + n] - (int64_t)c + bor; u.d[j + n] = (uint32_t)t;
      if (t < 0) {
        qh--; uint64_t cc = 0;
        for (size_t i = 0; i < n; i++) { cc += (uint64_t)u.d[i + j] + v.d[i]; u.d[i + j] = (uint32_t)cc; cc >>= 32; }
        u.d[j + n] += (uint32_t)cc;
      }
      Q.d[j] = (uint32_t)qh;
    }
    u.n = n; R = big_shr(norm(u), s);
  }
  Q = norm(Q); R = norm(R);
  Q.neg = Q.n ? qn : 0; R.neg = R.n ? rn : 0;
  if (q) *q = Q;
  if (r) *r = R;
}

Big big_gcd(Big a, Big b) {
  a.neg = b.neg = 0;
  while (b.n > 2 || a.n > 2) { if (!b.n) return a; Big r; big_divmod(a, b, NULL, &r); a = b; b = r; }
  uint64_t x = 0, y = 0;
  for (size_t i = a.n; i-- > 0;) x = (x << 32) | a.d[i];
  for (size_t i = b.n; i-- > 0;) y = (y << 32) | b.d[i];
  while (y) { uint64_t t = x % y; x = y; y = t; }
  Big r = mk(2); r.d[0] = (uint32_t)x; r.d[1] = (uint32_t)(x >> 32); return norm(r);
}

static char digit(uint32_t d) { return "0123456789abcdefghijklmnopqrstuvwxyz"[d]; }
static Big pow_small(uint32_t b, size_t e) {
  Big r = mk(1); r.d[0] = 1; Big s = mk(1); s.d[0] = b;
  for (; e; e >>= 1) { if (e & 1) r = big_mul(r, s); if (e > 1) s = big_mul(s, s); }
  return norm(r);
}
/* Divide and conquer, so printing large factorials is not quadratic twice over. */
static char *str_rec(Big a, int base, char *out, size_t width) {
  if (a.n <= 30) {
    Big q = mk(a.n); memcpy(q.d, a.d, a.n * 4); q = norm(q);
    size_t i = width ? width : a.n * 32 + 2; char *buf = tmp_alloc(i + 1); size_t p = i;
    uint32_t chunk = (uint32_t)base, k = 1; while ((uint64_t)chunk * (uint32_t)base < 0xFFFFFFFFu) { chunk *= (uint32_t)base; k++; }
    while (q.n) { uint32_t r = divsmall(q, chunk, q.d); q = norm(q); for (uint32_t j = 0; j < k && p && (q.n || r); j++) { buf[--p] = digit(r % (uint32_t)base); r /= (uint32_t)base; } }
    if (width) while (p) buf[--p] = '0';
    else if (p == i) buf[--p] = '0';
    memcpy(out, buf + p, i - p); return out + (i - p);
  }
  size_t k = (size_t)((double)a.n * 32 * log(2) / log(base) / 2);
  Big q, r; big_divmod(a, pow_small((uint32_t)base, k), &q, &r);
  out = str_rec(q, base, out, width ? width - k : 0); return str_rec(r, base, out, k);
}
char *big_str(Big a, int base) {
  char *s = tmp_alloc(a.n * 32 + 64), *o = s;
  if (a.neg) *o++ = '-';
  a.neg = 0; o = str_rec(a, base, o, 0); *o = 0; return s;
}
static uint32_t dval(char c) { return (uint32_t)(c <= '9' ? c - '0' : (c | 32) - 'a' + 10); }
Big big_parse(const char *s, size_t n, int base, int neg) {
  Big r;
  if (n <= 200) {
    r = mk(n * 6 / 32 + 2); r.n = 0; Big t = r; size_t cap = n * 6 / 32 + 2;
    for (size_t i = 0; i < n; i++) {
      uint64_t c = dval(s[i]);
      for (size_t j = 0; j < t.n; j++) { c += (uint64_t)t.d[j] * (uint32_t)base; t.d[j] = (uint32_t)c; c >>= 32; }
      if (c && t.n < cap) t.d[t.n++] = (uint32_t)c;
    }
    r = norm(t);
  } else {
    size_t lo = n / 2; Big h = big_parse(s, n - lo, base, 0), l = big_parse(s + n - lo, lo, base, 0);
    r = big_add(big_mul(h, pow_small((uint32_t)base, lo)), l);
  }
  r.neg = r.n ? neg : 0; return r;
}

double big_dbl(Big a) {                       /* round to nearest, ties to even */
  size_t bits = a.n ? a.n * 32 - (size_t)__builtin_clz(a.d[a.n - 1]) : 0; double r;
  if (bits <= 64) { uint64_t u = (a.n > 0 ? a.d[0] : 0) | (a.n > 1 ? (uint64_t)a.d[1] << 32 : 0); r = (double)u; }
  else {
    size_t sh = bits - 62; int neg = a.neg; a.neg = 0; Big t = big_shr(a, sh); bool sticky = false;
    for (size_t i = 0; i < sh / 32; i++) if (a.d[i]) sticky = true;
    if (sh % 32 && (a.d[sh / 32] & ((1u << (sh % 32)) - 1))) sticky = true;
    uint64_t u = ((uint64_t)t.d[1] << 32) | t.d[0];
    u = (u << 1) | (sticky ? 1 : 0); a.neg = neg; r = sh > 2000 ? INFINITY : ldexp((double)u, (int)sh - 1);
  }
  return a.neg ? -r : r;
}
Big big_from_dbl(double d) {                  /* d is integral */
  int e; double m = frexp(fabs(d), &e); uint64_t u = (uint64_t)ldexp(m, 53);
  Big b = mk(2); b.d[0] = (uint32_t)u; b.d[1] = (uint32_t)(u >> 32); b = norm(b);
  b = e >= 53 ? big_shl(b, (size_t)(e - 53)) : big_shr(b, (size_t)(53 - e));
  b.neg = b.n ? d < 0 : 0; return b;
}

static uint32_t twos(Big a, size_t i, uint64_t *c) {     /* limb i in two's complement */
  uint32_t v = i < a.n ? a.d[i] : 0;
  if (!a.neg) return v;
  *c += (uint32_t)~v; v = (uint32_t)*c; *c >>= 32; return v;
}
W big_bitop(int op, Big a, Big b) {
  size_t n = (a.n > b.n ? a.n : b.n) + 1; Big r = mk(n); uint64_t ca = 1, cb = 1;
  for (size_t i = 0; i < n; i++) {
    uint32_t x = twos(a, i, &ca), y = twos(b, i, &cb);
    r.d[i] = op == 0 ? x & y : op == 1 ? x | y : x ^ y;
  }
  if (r.d[n - 1] >> 31) { uint64_t c = 1; for (size_t i = 0; i < n; i++) { c += (uint32_t)~r.d[i]; r.d[i] = (uint32_t)c; c >>= 32; } r.neg = 1; }
  int neg = r.neg; r = norm(r); r.neg = r.n ? neg : 0; return big_w(r);
}

W rat_make(Big n, Big d) {
  if (!d.n) eval_error("zero_divisor");
  if (d.neg) { d.neg = 0; n.neg = n.n ? !n.neg : 0; }
  Big g = big_gcd(n, d);
  if (!(g.n == 1 && g.d[0] == 1)) { big_divmod(n, g, &n, NULL); big_divmod(d, g, &d, NULL); }
  if (d.n == 1 && d.d[0] == 1) return big_w(n);
  size_t wn = (n.n + 1) / 2, wd = (d.n + 1) / 2; W *p = heap(wn + wd + 3);
  p[0] = MKBOX(wn + wd + 2, BT_RAT); p[1] = ((W)n.n << 1) | (W)n.neg; p[2] = (W)d.n;
  if (wn) p[2 + wn] = 0;
  p[2 + wn + wd] = 0; memcpy(p + 3, n.d, n.n * 4); memcpy(p + 3 + wn, d.d, d.n * 4);
  return MK(p, BOX);
}
void rat_parts(W w, Big *n, Big *d, uint32_t sm[2]) {
  static uint32_t one[1] = {1};
  if (!IS_RAT(w)) { *n = big_of(w, sm); d->neg = 0; d->n = 1; d->d = one; return; }
  W *p = PTR(w); n->neg = (int)(p[1] & 1); n->n = (size_t)(p[1] >> 1); n->d = (uint32_t *)(void *)(p + 3);
  d->neg = 0; d->n = (size_t)p[2]; d->d = (uint32_t *)(void *)(p + 3 + (n->n + 1) / 2);
}
