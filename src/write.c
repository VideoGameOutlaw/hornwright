/* Operator table and term writer (iterative: depth never uses the C stack). */
#include "hw.h"
#include <stdlib.h>

static Op *ops; static uint32_t nops; static bool *opset;
Op *op_get(uint32_t a, bool create) {
  if (a >= nops) {
    if (!create) return NULL;
    uint32_t n = (a + 1) * 2; ops = xrealloc(ops, n * sizeof *ops); opset = xrealloc(opset, n * sizeof *opset);
    memset(ops + nops, 0, (n - nops) * sizeof *ops); memset(opset + nops, 0, (n - nops) * sizeof *opset); nops = n;
  }
  if (!opset[a]) { if (!create) return NULL; opset[a] = true; }
  return &ops[a];
}
static bool is_op(uint32_t a) { Op *o = op_get(a, false); return o && (o->pri[0] || o->pri[1] || o->pri[2]); }

static bool sym(int c) { return c > 0 && c < 128 && strchr("+-*/\\^<>=~:.?@#&$", c); }
static bool aln(int c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c >= 128; }
bool atom_needs_quote(const char *s, size_t n) {
  if (!n) return true;
  const uint8_t *u = (const uint8_t *)s;
  if (u[0] >= 'a' && u[0] <= 'z') { for (size_t i = 0; i < n; i++) if (!aln(u[i])) return true; return false; }
  if (u[0] >= 128) {
    uint32_t c; utf8_dec(s, s + n, &c);
    if (c < 0xAA || (c >= 0xC0 && c <= 0xDE && c != 0xD7) || (c >= 0x391 && c <= 0x3A9) || (c >= 0x410 && c <= 0x42F)) return true;
    for (size_t i = 0; i < n; i++) if (!aln(u[i])) return true;
    return false;
  }
  if (n == 2 && (!memcmp(s, "[]", 2) || !memcmp(s, "{}", 2))) return false;
  if (n == 1 && (*s == '!' || *s == ';')) return false;
  if (n == 1 && *s == '.') return true;
  if (n >= 2 && s[0] == '/' && s[1] == '*') return true;
  for (size_t i = 0; i < n; i++) if (!sym(u[i])) return true;
  return false;
}
static void quoted(Buf *b, const char *s, size_t n, char q) {
  buf_c(b, q);
  for (size_t i = 0; i < n; i++) {
    char c = s[i]; char t[8];
    if (c == q || c == '\\') { buf_c(b, '\\'); buf_c(b, c); }
    else if ((uint8_t)c < 32 || c == 127) {
      const char *e = strchr("\a\b\f\n\r\t\v", c);
      if (c && e) { buf_c(b, '\\'); buf_c(b, "abfnrtv"[e - "\a\b\f\n\r\t\v"]); }
      else { snprintf(t, sizeof t, "\\x%x\\", (unsigned)(uint8_t)c); buf_put(b, t, strlen(t)); }
    } else buf_c(b, c);
  }
  buf_c(b, q);
}
/* Append a token, with a space when it would fuse with what precedes it. */
static void token(Buf *b, const char *s, size_t n) {
  if (b->n && n) {
    int l = (uint8_t)b->s[b->n - 1], f = (uint8_t)s[0];
    if ((aln(l) && aln(f)) || (sym(l) && sym(f)) || (f == '\'' && l == '\'') || (f == '\'' && l >= '0' && l <= '9')) buf_c(b, ' ');
  }
  buf_put(b, s, n);
}
void write_atom(Buf *b, W a, bool q) {
  const char *s = ATOMSTR(a); size_t n = ATOMLEN(a);
  if (q && atom_needs_quote(s, n)) { Buf t = {0}; quoted(&t, s, n, '\''); token(b, t.s, t.n); free(t.s); }
  else token(b, s, n);
}
/* An opening parenthesis right after a prefix operator would read as
 * functional notation, so it is kept apart. */
static size_t prefix_end;
static void open_paren(Buf *b) {
  if (b->n && (aln((uint8_t)b->s[b->n - 1]) || prefix_end == b->n)) buf_c(b, ' ');
  buf_c(b, '(');
}
enum { I_TERM, I_STR, I_ATOM, I_LISTTAIL, I_SPACEPAREN, I_PREFIX };
typedef struct { uint8_t k; bool operand; int prec; uint32_t depth; W t; const char *s; } Item;
static Item *st; static size_t sn, sc;
static void add(uint8_t k, W t, int prec, const char *s, bool operand, uint32_t depth) {
  if (sn == sc) { sc = sc ? sc * 2 : 256; st = xrealloc(st, sc * sizeof *st); }
  st[sn++] = (Item){k, operand, prec, depth, t, s};
}
static void wnum(Buf *b, W t) {
  char buf[64];
  if (TAG(t) == INT) { snprintf(buf, sizeof buf, "%lld", (long long)INTV(t)); token(b, buf, strlen(buf)); return; }
  if (IS_FLT(t)) { fmt_float(dbl(t), buf); token(b, buf, strlen(buf)); return; }
  uint32_t s[2];
  if (IS_BIG(t)) { char *p = big_str(big_of(t, s), 10); token(b, p, strlen(p)); return; }
  Big n, d; rat_parts(t, &n, &d, s); char *p = big_str(n, 10); token(b, p, strlen(p)); buf_c(b, 'r'); p = big_str(d, 10); buf_put(b, p, strlen(p));
}
void write_term(Buf *out, W t, WOpts o, int prec) {
  size_t base = sn, nodes = 0; bool cyc = false; W root = t;
  Buf local = {0}; Buf *b = &local; prefix_end = SIZE_MAX;
  add(I_TERM, t, prec, NULL, false, 0);
  while (sn > base) {
    Item it = st[--sn]; t = it.t; uint32_t d = it.depth;
    switch (it.k) {
      case I_STR: buf_put(b, it.s, strlen(it.s)); continue;
      case I_PREFIX: write_atom(b, t, o.quoted); prefix_end = it.operand ? b->n : SIZE_MAX; continue;
      case I_ATOM: write_atom(b, t, o.quoted); continue;
      case I_SPACEPAREN: buf_c(b, ' '); continue;   /* keep "-(" and "- 1" apart */
      case I_LISTTAIL: {
        W x = deref(t);
        if (TAG(x) == LST) {
          if (o.max_depth && ++nodes && (int64_t)d > o.max_depth) { buf_put(b, "|...]", 5); continue; }
          buf_c(b, ','); add(I_LISTTAIL, PTR(x)[1], 0, NULL, false, d + 1); add(I_TERM, PTR(x)[0], 999, NULL, false, d + 1);
          if (++nodes == 2000000 && !o.max_depth && !is_acyclic(root)) { cyc = true; o.max_depth = 1; }
        } else if (x == NIL) buf_c(b, ']');
        else { buf_c(b, '|'); add(I_STR, 0, 0, "]", false, d); add(I_TERM, x, 999, NULL, false, d + 1); }
        continue;
      }
    }
    t = deref(t);
    if (o.max_depth && (int64_t)d > o.max_depth) { token(b, "...", 3); continue; }
    if (++nodes == 2000000 && !o.max_depth && !is_acyclic(root)) { cyc = true; o.max_depth = 1; }
    switch (TAG(t)) {
      case REF: case ATT: { char n[32]; snprintf(n, sizeof n, "_G%llu", (unsigned long long)(PTR(t) - M.hbase)); token(b, n, strlen(n)); continue; }
      case INT: wnum(b, t); continue;
      case BOX:
        if (IS_STRING(t)) { char *s = (char *)(PTR(t) + 2); size_t n = PTR(t)[1]; if (o.quoted) quoted(b, s, n, '"'); else buf_put(b, s, n); }
        else wnum(b, t);
        continue;
      case CON:
        if (it.operand && is_op(ATOMI(t)) && t != NIL && t != ATOM(A_curly)) { open_paren(b); write_atom(b, t, o.quoted); buf_c(b, ')'); }
        else write_atom(b, t, o.quoted);
        continue;
      case LST:
        token(b, "[", 1); add(I_LISTTAIL, PTR(t)[1], 0, NULL, false, d + 1); add(I_TERM, PTR(t)[0], 999, NULL, false, d + 1); continue;
    }
    uint32_t n, a; W *p = term_args(t, &n, &a);
    if (o.numbervars && a == A_var && n == 1 && TAG(deref(p[0])) == INT && INTV(deref(p[0])) >= 0) {
      int64_t i = INTV(deref(p[0])); char nm[32]; if (i >= 26) snprintf(nm, sizeof nm, "%c%lld", (char)('A' + i % 26), (long long)(i / 26)); else snprintf(nm, sizeof nm, "%c", (char)('A' + i));
      token(b, nm, strlen(nm)); continue;
    }
    if (o.numbervars && n == 1 && TAG(deref(p[0])) == CON && a == atom("$VARNAME")) { write_atom(b, deref(p[0]), false); continue; }
    if (!o.ignore_ops) {
      if (a == A_curly && n == 1) { token(b, "{", 1); add(I_STR, 0, 0, "}", false, d); add(I_TERM, p[0], 1200, NULL, false, d + 1); continue; }
      Op *op = op_get(a, false);
      if (n == 2 && (a == A_comma || (op && op->pri[1]))) {
        int pri = a == A_comma ? 1000 : op->pri[1], ty = a == A_comma ? OP_XFY : op->type[1];
        int lp = ty == OP_YFX ? pri : pri - 1, rp = ty == OP_XFY ? pri : pri - 1; bool paren = pri > it.prec;
        if (paren) { open_paren(b); add(I_STR, 0, 0, ")", false, d); }
        add(I_TERM, p[1], rp, NULL, true, d + 1);
        if (a == A_comma) add(I_STR, 0, 0, ",", false, d);
        else {
          const char *s = atoms[a].s; bool alpha = aln((uint8_t)s[0]) || (o.quoted && atom_needs_quote(s, atoms[a].len) && a != A_bar);
          bool sp = alpha || a == A_arrow || a == A_neck || a == A_soft || !strcmp(s, "-->");
          if (sp) add(I_STR, 0, 0, " ", false, d);
          if (a == A_bar) add(I_STR, 0, 0, "|", false, d); else add(I_ATOM, ATOM(a), 0, NULL, false, d);
          if (sp) add(I_STR, 0, 0, " ", false, d);
        }
        add(I_TERM, p[0], lp, NULL, true, d + 1); continue;
      }
      if (n == 1 && op && op->pri[0]) {
        int pri = op->pri[0], ap = op->type[0] == OP_FY ? pri : pri - 1; bool paren = pri > it.prec; W x = deref(p[0]);
        if (paren) { open_paren(b); add(I_STR, 0, 0, ")", false, d); }
        bool direct = false, space = ((a == A_minus || a == A_plus) && IS_NUMBER(x));
        if (TAG(x) == CON && is_op(ATOMI(x))) space = true;
        if (TAG(x) == STR && !space) {         /* operand that will open with a parenthesis */
          uint32_t k, f; term_args(x, &k, &f); Op *q = op_get(f, false); int qp = 0;
          if (k == 2) qp = f == A_comma ? 1000 : q ? q->pri[1] : 0;
          else if (k == 1) qp = q ? (q->pri[0] ? q->pri[0] : q->pri[2]) : 0;
          if (qp > 999 && qp > ap) space = true;
          /* or whose leftmost leaf is a number after a sign */
          W y = x;
          while (qp <= ap && TAG(y) == STR) {
            term_args(y, &k, &f); q = op_get(f, false);
            if ((k == 2 && (f == A_comma || (q && q->pri[1]))) || (k == 1 && q && !q->pri[0] && q->pri[2])) y = deref(PTR(y)[1]);
            else break;
          }
          if (qp <= ap && (a == A_minus || a == A_plus) && IS_NUMBER(y)) space = true;
          direct = qp > ap;
        }
        add(I_TERM, x, ap, NULL, true, d + 1);
        if (space) add(I_SPACEPAREN, x, 0, NULL, false, d);
        add(I_PREFIX, ATOM(a), 0, NULL, !direct, d); continue;
      }
      if (n == 1 && op && op->pri[2]) {
        int pri = op->pri[2], ap = op->type[2] == OP_YF ? pri : pri - 1; bool paren = pri > it.prec;
        if (paren) { open_paren(b); add(I_STR, 0, 0, ")", false, d); }
        add(I_ATOM, ATOM(a), 0, NULL, false, d); add(I_TERM, p[0], ap, NULL, true, d + 1); continue;
      }
    }
    write_atom(b, ATOM(a), o.quoted); buf_c(b, '('); add(I_STR, 0, 0, ")", false, d);
    for (uint32_t i = n; i--;) { add(I_TERM, p[i], 999, NULL, false, d + 1); if (i) add(I_STR, 0, 0, ",", false, d); }
  }
  if (cyc) { while (sn > base) sn--; }
  buf_put(out, b->s ? b->s : "", b->n); free(b->s);
}
