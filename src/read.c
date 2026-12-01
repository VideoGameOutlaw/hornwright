/* Tokeniser and operator precedence reader. */
#include "hw.h"
#include <stdlib.h>
#include <math.h>

enum { T_ATOM, T_QATOM, T_VARTOK, T_NUM, T_DQ, T_BQ, T_PUNCT, T_OPENCT, T_END, T_EOF };
static struct { int k; uint32_t a; W num; char p; bool layout; int64_t line, col; } tk;
static bool have; static Stream *in; static Buf tb; static bool quiet; static int pdepth; static const char *lexerr;
static struct PV { uint32_t name; W v; int n; } *pv; static size_t npv, cappv;
static W *ps; static size_t psn, pscap;
static int64_t tline, tcol;
uint8_t charconv[128];
extern int parse_limit;
struct Flags flags = {0, 0, false, false, false, false};

static _Noreturn void syntax(const char *msg) {
  if (!quiet) {
    quiet = true;
    int64_t l = have ? tk.line : in->line, c = have ? tk.col : in->col;
    extern void skip_to_end(void); skip_to_end(); quiet = false; have = false;
    W ctx = mkstr("read", 2, MKINT(l + 1), MKINT(c + 1));
    throw_term(mkstr("error", 2, mkstr("syntax_error", 1, mkatom(msg)), ctx));
  }
  abort();
}
static bool symch(int32_t c) { return c > 0 && c < 128 && strchr("+-*/\\^<>=~:.?@#&$", c); }
static bool alnum(int32_t c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c >= 0xAA; }
static bool upper(int32_t c) { return (c >= 'A' && c <= 'Z') || c == '_' || (c >= 0xC0 && c <= 0xDE && c != 0xD7) || (c >= 0x391 && c <= 0x3A9) || (c >= 0x410 && c <= 0x42F); }
static bool space(int32_t c) { return c == ' ' || (c >= 9 && c <= 13) || c == 0xA0; }
static int32_t conv(int32_t c) { return flags.char_conv && c >= 0 && c < 128 && charconv[c] ? charconv[c] : c; }
static int32_t pk(void) { return conv(st_peek(in)); }
static int32_t gt(void) { return conv(st_getc(in)); }
static void addc(int32_t c) { buf_cp(&tb, (uint32_t)c); }
static int hexv(int32_t c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : 99; }

/* One possibly escaped character inside quotes; -2 means end, -3 nothing. */
static int32_t qchar(int q) {
  int32_t c = st_getc(in);
  if (c < 0) { lexerr = "end_of_file_in_quoted"; return -2; }
  if (c == q) { if (st_peek(in) == q) { st_getc(in); return q; } return -2; }
  if (c == '\n') { lexerr = "newline_in_quoted"; return -3; }
  if (c != '\\') return c;
  c = st_getc(in);
  switch (c) {
    case 'a': return 7; case 'b': return 8; case 'f': return 12; case 'n': return 10; case 'r': return 13; case 't': return 9; case 'v': return 11;
    case 'e': return 27; case '\\': case '\'': case '"': case '`': return c;
    case '\n': return -3;
    case 'x': {
      int64_t v = 0; int n = 0;
      while (hexv(st_peek(in)) < 16) { v = v * 16 + hexv(st_getc(in)); n++; if (v > 0x10FFFF) v = 0x110000; }
      if (!n || st_peek(in) != '\\') { lexerr = "undefined_char_escape(x)"; return -3; }
      st_getc(in); if (v > 0x10FFFF || (v >= 0xD800 && v < 0xE000)) { lexerr = "illegal_character_code"; return -3; }
      return (int32_t)v;
    }
    default:
      if (c >= '0' && c <= '7') {
        int64_t v = c - '0'; while (st_peek(in) >= '0' && st_peek(in) <= '7') { v = v * 8 + st_getc(in) - '0'; if (v > 0x10FFFF) v = 0x110000; }
        if (st_peek(in) != '\\') { lexerr = "undefined_char_escape(0)"; return -3; }
        st_getc(in); if (v > 0x10FFFF || (v >= 0xD800 && v < 0xE000)) { lexerr = "illegal_character_code"; return -3; }
        return (int32_t)v;
      }
      lexerr = "undefined_char_escape"; return -3;
  }
}
static void lex_quoted(int q) {
  for (;;) { int32_t c = qchar(q); if (c == -2) return; if (c >= 0) addc(c); }
}
static void lex_number(int32_t c) {
  int base = 10; tk.k = T_NUM;
  if (c == '0') {
    int32_t n = pk();
    if (n == '\'') {
      int64_t l = in->line, co = in->col, po = in->pos; st_getc(in); int32_t x = st_peek(in);
      if (x == '\\') { x = qchar(-9); if (x >= 0) { tk.num = MKINT(x); return; } if (!lexerr) lexerr = "illegal_number"; return; }
      if (x == '\'') {
        st_getc(in); if (st_peek(in) == '\'') { st_getc(in); tk.num = MKINT('\''); return; }
        lexerr = "illegal_number"; tk.num = MKINT('\''); return;
      }
      if (x >= 0 && x != '\n') { tk.num = MKINT(st_getc(in)); return; }
      st_unget(in, '\'', l, co, po); tk.num = MKINT(0); return;
    }
    if (n == 'x' || n == 'o' || n == 'b') {
      int b = n == 'x' ? 16 : n == 'o' ? 8 : 2; int64_t l = in->line, co = in->col, po = in->pos; st_getc(in);
      if (hexv(st_peek(in)) < b) base = b; else st_unget(in, n, l, co, po);
    }
  }
  if (base == 10) addc(c);
  while (hexv(pk()) < base) addc(gt());
  bool flt = false;
  if (base == 10 && pk() == '.') {
    int64_t l = in->line, co = in->col, po = in->pos; gt();
    if (pk() >= '0' && pk() <= '9') {
      flt = true; addc('.'); while (pk() >= '0' && pk() <= '9') addc(gt());
      if (pk() == 'e' || pk() == 'E') {
        int64_t l2 = in->line, c2 = in->col, p2 = in->pos; int32_t e = gt(), sg = 0; int64_t l3 = in->line, c3 = in->col, p3 = in->pos;
        if (pk() == '+' || pk() == '-') sg = gt();
        if (pk() >= '0' && pk() <= '9') { addc(e); if (sg) addc(sg); while (pk() >= '0' && pk() <= '9') addc(gt()); }
        else { if (sg) st_unget(in, sg, l3, c3, p3); st_unget(in, e, l2, c2, p2); }
      }
    } else st_unget(in, '.', l, co, po);
  }
  if (flt) { double d = strtod(tb.s, NULL); if (isinf(d)) { lexerr = "float_overflow"; d = 0; } tk.num = mkfloat(d); return; }
  Big b = big_parse(tb.s, tb.n, base, 0); tk.num = big_w(b);
  if (base == 10 && pk() == 'r') {
    int64_t l = in->line, co = in->col, po = in->pos; gt();
    if (pk() >= '0' && pk() <= '9') {
      tb.n = 0; while (pk() >= '0' && pk() <= '9') addc(gt());
      Big d = big_parse(tb.s, tb.n, 10, 0); if (!d.n) { lexerr = "illegal_number"; return; }
      uint32_t s[2]; tk.num = rat_make(big_of(tk.num, s), d);
    } else st_unget(in, 'r', l, co, po);
  }
}

static void next_token(void) {
  if (have) return;
  have = true; tk.layout = false; tb.n = 0; buf_put(&tb, "", 0); lexerr = NULL; int32_t c;
  for (;;) {
    c = pk();
    if (c < 0) { tk.k = T_EOF; tk.line = in->line; tk.col = in->col; return; }
    if (space(c)) { gt(); tk.layout = true; }
    else if (c == '%') { while ((c = st_peek(in)) >= 0 && c != '\n') st_getc(in); tk.layout = true; }
    else if (c == '/') {
      int64_t l = in->line, co = in->col, po = in->pos; gt();
      if (pk() != '*') { st_unget(in, '/', l, co, po); break; }
      st_getc(in); int32_t prev = 0; bool closed = false;
      while ((c = st_getc(in)) >= 0) { if (prev == '*' && c == '/') { closed = true; break; } prev = c; }
      if (!closed && !quiet) { tk.line = l; tk.col = co; syntax("end_of_file_in_block_comment"); }
      tk.layout = true;
    } else break;
  }
  tk.line = in->line; tk.col = in->col; c = gt();
  if (c >= '0' && c <= '9') lex_number(c);
  else if (upper(c)) { tk.k = T_VARTOK; addc(c); while (alnum(pk())) addc(gt()); tk.a = atom_n(tb.s, tb.n); }
  else if (alnum(c)) { tk.k = T_ATOM; addc(c); while (alnum(pk())) addc(gt()); tk.a = atom_n(tb.s, tb.n); }
  else if (c == '\'' || c == '"' || c == '`') { tk.k = c == '\'' ? T_QATOM : c == '"' ? T_DQ : T_BQ; lex_quoted(c); if (tk.k == T_QATOM) tk.a = atom_n(tb.s ? tb.s : "", tb.n); }
  else if (c == '(') { tk.k = tk.layout ? T_PUNCT : T_OPENCT; tk.p = '('; }
  else if (strchr(")[]{},|", c) && c) { tk.k = T_PUNCT; tk.p = (char)c; }
  else if (c == '!' || c == ';') { tk.k = T_ATOM; tk.a = c == '!' ? A_cut : A_semi; }
  else if (symch(c)) {
    if (c == '.') { int32_t n = pk(); if (n < 0 || space(n) || n == '%') { tk.k = T_END; return; } }
    tk.k = T_ATOM; addc(c); while (symch(pk())) addc(gt()); tk.a = atom_n(tb.s, tb.n);
  } else { lexerr = "illegal_character"; tk.k = T_ATOM; tk.a = A_empty; }
  if (lexerr && !quiet) syntax(lexerr);
}
void skip_to_end(void) {
  if (have && (tk.k == T_END || tk.k == T_EOF)) return;
  for (;;) { have = false; next_token(); if (tk.k == T_END || tk.k == T_EOF) break; }
}
static bool ispunct_(char c) { return (tk.k == T_PUNCT || (tk.k == T_OPENCT && c == '(')) && tk.p == c; }
static bool term_end(void) {
  return tk.k == T_END || tk.k == T_EOF || (tk.k == T_PUNCT && strchr(")]},|", tk.p));
}
static void ppush(W w) { if (psn == pscap) { pscap = pscap ? pscap * 2 : 256; ps = xrealloc(ps, pscap * 8); } ps[psn++] = w; }

static W parse(int max, int *outp);
static W arg(void) { int p; return parse(999, &p); }
static void expect(char c, const char *msg) { next_token(); if (!ispunct_(c)) syntax(msg); have = false; }
static W text_term(int mode) {          /* 0 codes, 1 chars, 2 atom, 3 string */
  if (mode == 2) return ATOM(atom_n(tb.s, tb.n));
  if (mode == 3) return mkstring(tb.s, tb.n);
  return list_from_text(tb.s, tb.n, mode);
}
static W parse_args(uint32_t a) {
  size_t base = psn; have = false;
  do { ppush(arg()); next_token(); if (ispunct_(',')) { have = false; continue; } break; } while (1);
  expect(')', "expected_comma_or_close_paren");
  uint32_t n = (uint32_t)(psn - base); W t;
  if (a == A_dot && n == 2) t = mkcons(ps[base], ps[base + 1]);
  else { W *h = heap(n + 1); h[0] = MKFUN(functor(a, n)); memcpy(h + 1, ps + base, n * 8); t = MK(h, STR); }
  psn = base; return t;
}
static W variable(uint32_t a) {
  if (atoms[a].len == 1 && atoms[a].s[0] == '_') return mkvar();
  for (size_t i = 0; i < npv; i++) if (pv[i].name == a) { pv[i].n++; return pv[i].v; }
  if (npv == cappv) { cappv = cappv ? cappv * 2 : 32; pv = xrealloc(pv, cappv * sizeof *pv); }
  pv[npv].name = a; pv[npv].n = 1; pv[npv].v = mkvar(); return pv[npv++].v;
}
/* After an atom: functional notation, prefix operator, or the atom itself. */
static W atom_term(uint32_t a, bool quoted, int max, int *outp) {
  *outp = 0; next_token();
  if (tk.k == T_OPENCT) return parse_args(a);
  if (a == A_minus && !quoted && tk.k == T_NUM && !tk.layout) { have = false; tmp_reset(); return arith1((uint32_t)arith_op(A_minus, 1), tk.num); }
  Op *op = op_get(a, false);
  if (!op || !op->pri[0]) {
    if (op && (op->pri[1] || op->pri[2])) { int p = op->pri[1] > op->pri[2] ? op->pri[1] : op->pri[2]; *outp = p <= max ? p : 0; if (term_end()) *outp = 0; }
    return ATOM(a);
  }
  if (term_end()) return ATOM(a);
  if (tk.k == T_ATOM || tk.k == T_QATOM) {       /* an infix operator next means this one is an operand */
    Op *o2 = op_get(tk.a, false);
    if (o2 && (o2->pri[1] || o2->pri[2]) && !o2->pri[0]) {
      int32_t c = pk();
      if (c != 0x28) return ATOM(a);
    }
  }
  int pri = op->pri[0], am = op->type[0] == OP_FY ? pri : pri - 1;
  if (pri > max) { if (max < 999) { pri = 999 < max ? 999 : max; am = am < pri ? am : pri; } else return ATOM(a); }
  int p; W t = parse(am, &p); *outp = pri;
  W *h = heap(2); h[0] = MKFUN(functor(a, 1)); h[1] = t; return MK(h, STR);
}
static W primary(int max, int *outp) {
  *outp = 0; next_token(); have = false; uint32_t a;
  switch (tk.k) {
    case T_NUM: return tk.num;
    case T_VARTOK: return variable(tk.a);
    case T_DQ: return text_term(flags.dq);
    case T_BQ: return text_term(0);
    case T_ATOM: case T_QATOM: a = tk.a; return atom_term(a, tk.k == T_QATOM, max, outp);
    case T_EOF: have = true; syntax("unexpected_end_of_file");
    case T_END: have = true; syntax("unexpected_end_of_clause");
    case T_OPENCT: case T_PUNCT: break;
  }
  int p;
  switch (tk.p) {
    case '(': { W t = parse(1200, &p); expect(')', "expected_close_paren"); return t; }
    case '[': {
      next_token();
      if (ispunct_(']')) { have = false; return atom_term(A_nil, false, max, outp); }
      W first = mkcons(arg(), NIL), last = first;
      for (;;) {
        next_token();
        if (ispunct_(',')) { have = false; W n = mkcons(arg(), NIL); PTR(last)[1] = n; last = n; }
        else if (ispunct_('|')) { have = false; W t = arg(); PTR(last)[1] = t; expect(']', "expected_close_bracket"); return first; }
        else { expect(']', "expected_comma_bar_or_bracket"); return first; }
      }
    }
    case '{': {
      next_token();
      if (ispunct_('}')) { have = false; return atom_term(A_curly, false, max, outp); }
      W t = parse(1200, &p); expect('}', "expected_close_brace"); return mkstr("{}", 1, t);
    }
    case ',': syntax("unexpected_comma");
    case '|': have = true; syntax("unexpected_bar");
  }
  have = true; syntax("illegal_start_of_term");
}
static W parse(int max, int *outp) {
  if (++pdepth > parse_limit) { pdepth = 0; resource_error("parse_depth"); }
  int lp; W left = primary(max, &lp);
  for (;;) {
    next_token(); uint32_t a; 
    if (tk.k == T_ATOM || tk.k == T_QATOM) a = tk.a;
    else if (tk.k == T_PUNCT && tk.p == ',') a = A_comma;
    else if (tk.k == T_PUNCT && tk.p == '|') a = A_bar;
    else break;
    Op *op = op_get(a, false); if (!op) break;
    int pri = op->pri[1], ty = op->type[1];
    if (a == A_comma) { pri = 1000; ty = OP_XFY; }
    if (pri) {
      int la = ty == OP_YFX ? pri : pri - 1, ra = ty == OP_XFY ? pri : pri - 1;
      if (pri <= max && lp <= la) {
        have = false; int rp; W r = parse(ra, &rp); W *h = heap(3); h[0] = MKFUN(functor(a, 2)); h[1] = left; h[2] = r;
        left = a == A_dot ? mkcons(left, r) : MK(h, STR); lp = pri; continue;
      }
    }
    if (op->pri[2]) {
      pri = op->pri[2]; int la = op->type[2] == OP_YF ? pri : pri - 1;
      if (pri <= max && lp <= la) { have = false; W *h = heap(2); h[0] = MKFUN(functor(a, 1)); h[1] = left; left = MK(h, STR); lp = pri; continue; }
    }
    break;
  }
  if (lp > max) syntax("operator_priority_clash");
  pdepth--; *outp = lp; return left;
}

W read_term(Stream *s, W *vars, W *names, W *singles, W *posn) {
  in = s; have = false; npv = 0; psn = 0; pdepth = 0; quiet = false;
  next_token(); tline = tk.line; tcol = tk.col;
  if (posn) *posn = mkstr("-", 2, MKINT(tk.line + 1), MKINT(tk.col + 1));
  W t; int p;
  if (tk.k == T_EOF) { have = false; t = ATOM(A_eof); st_getc(in); }
  else {
    t = parse(1200, &p); next_token();
    if (tk.k != T_END) syntax(tk.k == T_EOF ? "end_of_file" : "operator_expected");
    have = false;
  }
  if (vars) {
    W vl = NIL, nl = NIL, sl = NIL;
    for (size_t i = npv; i--;) {
      vl = mkcons(pv[i].v, vl); W e = mkstr("=", 2, ATOM(pv[i].name), pv[i].v); nl = mkcons(e, nl);
      if (pv[i].n == 1) sl = mkcons(e, sl);
    }
    *vars = vl; *names = nl; *singles = sl;
    vl = term_vars(t, NIL, false); *vars = vl;
  }
  return t;
}

/* Text to number, with the reader's own rules: leading layout, optional sign. */
W parse_number(const char *s, size_t n, bool *ok) {
  Stream st; memset(&st, 0, sizeof st); st.ismem = true; st.in = true; st.text = true; st.mem.s = (char *)(uintptr_t)s; st.mem.n = n;
  Stream *save = in; in = &st; have = false; quiet = true; lexerr = NULL; bool neg = false; W r = 0; *ok = false;
  next_token();
  if ((tk.k == T_ATOM || tk.k == T_QATOM) && (tk.a == A_minus || tk.a == A_plus)) {
    neg = tk.a == A_minus; have = false; next_token(); if (tk.layout) tk.k = T_EOF;
  }
  if (tk.k == T_NUM && !lexerr && st_peek(in) < 0) { *ok = true; r = neg ? arith1((uint32_t)arith_op(A_minus, 1), tk.num) : tk.num; }
  have = false; quiet = false; in = save; return r;
}
