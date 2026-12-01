/* Streams and the input/output builtins. */
#include "hw.h"
#include <stdlib.h>
#include <errno.h>
#include <unistd.h>

#define NS 256
Stream streams[NS]; int cur_in = 0, cur_out = 1;

static int32_t raw(Stream *s) {
  if (s->ismem) { if (s->mpos >= s->mem.n) return -1; return (uint8_t)s->mem.s[s->mpos++]; }
  if (s->tty) fflush(stdout);
  return getc(s->f);
}
int32_t st_getc(Stream *s) {
  int32_t c;
  if (s->nback) {
    s->nback--; c = s->back[s->nback].c; s->line = s->back[s->nback].line; s->col = s->back[s->nback].col; s->pos = s->back[s->nback].pos;
  } else {
    c = raw(s);
    if (c >= 0xC0 && s->text) {
      char t[4]; t[0] = (char)c; int n = c >= 0xF0 ? 4 : c >= 0xE0 ? 3 : 2, i = 1;
      for (; i < n; i++) { int32_t d = raw(s); if (d < 0) break; t[i] = (char)d; }
      uint32_t cp; utf8_dec(t, t + i, &cp); c = (int32_t)cp;
    }
  }
  if (c < 0) { s->eof_past = true; if (s->f && !s->ismem) clearerr(s->f); return -1; }
  s->pos++;
  if (c == '\n') { s->line++; s->col = 0; } else s->col++;
  return c;
}
void st_unget(Stream *s, int32_t c, int64_t l, int64_t co, int64_t pos) {
  s->back[s->nback].c = c; s->back[s->nback].line = l; s->back[s->nback].col = co; s->back[s->nback].pos = pos; s->nback++;
  s->line = l; s->col = co; s->pos = pos;
}
int32_t st_peek(Stream *s) {
  if (s->nback) return s->back[s->nback - 1].c;
  bool past = s->eof_past; int64_t l = s->line, c = s->col, p = s->pos; int32_t ch = st_getc(s);
  if (ch >= 0) st_unget(s, ch, l, c, p); else if (!s->ismem && s->f == stdin) { st_unget(s, -1, l, c, p); s->eof_past = past; } else s->eof_past = past;
  return ch;
}
void st_puts(Stream *s, const char *p, size_t n) {
  if (s->ismem) buf_put(&s->mem, p, n); else fwrite(p, 1, n, s->f);
  for (size_t i = 0; i < n; i++) { if (p[i] == '\n') { s->line++; s->col = 0; } else if (((uint8_t)p[i] & 0xC0) != 0x80) s->col++; }
  s->pos += (int64_t)n;
}
void st_putc(Stream *s, uint32_t c) {
  Buf b = {0};
  if (s->text) buf_cp(&b, c); else buf_c(&b, (int)c);
  st_puts(s, b.s, b.n); free(b.s);
}
static W mkstream(int i) { return mkstr("$stream", 1, MKINT(i)); }
/* dir: 0 any, 1 input, 2 output */
int get_stream(W t, int dir) {
  t = deref(t); int i = -1;
  if (IS_VAR(t)) inst_error();
  if (TAG(t) == CON) {
    for (int j = 0; j < NS && i < 0; j++) if (streams[j].used && streams[j].alias && streams[j].alias == ATOMI(t)) i = j;
    if (i < 0) existence_error("stream", t);
  } else if (TAG(t) == STR && FATOM(*PTR(t)) == atom("$stream") && TAG(deref(PTR(t)[1])) == INT) {
    i = (int)INTV(deref(PTR(t)[1])); if (i < 0 || i >= NS || !streams[i].used) existence_error("stream", t);
  } else domain_error("stream_or_alias", t);
  if (dir == 1 && !streams[i].in) permission_error("input", "stream", t);
  if (dir == 2 && streams[i].in) permission_error("output", "stream", t);
  return i;
}
static Stream *instream(W t, bool text) {
  int i = get_stream(t, 1); Stream *s = &streams[i];
  if (text && !s->text) permission_error("input", "binary_stream", t);
  if (!text && s->text) permission_error("input", "text_stream", t);
  return s;
}
static Stream *outstream(W t, bool text) {
  int i = get_stream(t, 2); Stream *s = &streams[i];
  if (text && !s->text) permission_error("output", "binary_stream", t);
  if (!text && s->text) permission_error("output", "text_stream", t);
  return s;
}
static void past_check(Stream *s, W t) {
  if (s->eof_past && s->eof_action == 0 && !s->nback) {
    /* at end: a second read past the end is an error for eof_action(error) */
    permission_error("input", "past_end_of_stream", t);
  }
  if (s->eof_past && s->eof_action == 2) s->eof_past = false;
}
static bool bi_open(W *a) {      /* '$open'(File, Mode, Stream, Type, Alias, EofAction) */
  size_t n; W f = deref(a[0]); char *name = text_of(f, &n, 0); int i = 3;
  while (i < NS && streams[i].used) i++;
  if (i == NS) resource_error("streams");
  const char *mode = ATOMSTR(deref(a[1])); bool bin = deref(a[3]) == mkatom("binary");
  FILE *fp = fopen(name, !strcmp(mode, "read") ? "rb" : !strcmp(mode, "write") ? "wb" : "ab");
  if (!fp) { if (errno == ENOENT || errno == ENOTDIR) existence_error("source_sink", f); permission_error("open", "source_sink", f); }
  Stream *s = &streams[i]; memset(s, 0, sizeof *s); s->f = fp; s->used = true; s->in = !strcmp(mode, "read"); s->text = !bin; s->mode = !strcmp(mode, "read") ? "read" : !strcmp(mode, "write") ? "write" : "append";
  W al = deref(a[4]); s->alias = al == NIL ? 0 : ATOMI(al); s->file = TAG(f) == CON ? ATOMI(f) : atom_n(name, n);
  W e = deref(a[5]); s->eof_action = e == mkatom("error") ? 0 : e == mkatom("reset") ? 2 : 1;
  return out(a[2], mkstream(i));
}
static bool bi_open_mem(W *a) {  /* '$open_text'(Text, Stream) */
  size_t n; char *p = text_of(a[0], &n, 1); int i = 3; while (i < NS && streams[i].used) i++;
  if (i == NS) resource_error("streams");
  Stream *s = &streams[i]; memset(s, 0, sizeof *s); s->used = s->ismem = s->in = s->text = true; s->mode = "read"; s->eof_action = 1; buf_put(&s->mem, p, n);
  return out(a[1], mkstream(i));
}
static bool bi_open_buf(W *a) {  /* '$open_buffer'(Stream) */
  int i = 3; while (i < NS && streams[i].used) i++;
  if (i == NS) resource_error("streams");
  Stream *s = &streams[i]; memset(s, 0, sizeof *s); s->used = s->ismem = s->text = true; s->mode = "write"; buf_put(&s->mem, "", 0);
  return out(a[0], mkstream(i));
}
static bool bi_buf_text(W *a) { Stream *s = &streams[get_stream(a[0], 2)]; return out(a[1], list_from_text(s->mem.s, s->mem.n, 0)); }
static bool bi_close(W *a) {
  int i = get_stream(a[0], 0); if (i < 3) return true;
  Stream *s = &streams[i]; if (s->f) fclose(s->f);
  if (s->ismem) free(s->mem.s);
  s->used = false; s->alias = 0;
  if (cur_in == i) cur_in = 0;
  if (cur_out == i) cur_out = 1;
  return true;
}
static bool bi_cur_in(W *a) { return out(a[0], mkstream(cur_in)); }
static bool bi_cur_out(W *a) { return out(a[0], mkstream(cur_out)); }
static bool bi_set_in(W *a) { cur_in = get_stream(a[0], 1); return true; }
static bool bi_set_out(W *a) { cur_out = get_stream(a[0], 2); return true; }
static bool bi_flush(W *a) { int i = get_stream(a[0], 2); if (streams[i].f) fflush(streams[i].f); return true; }
static bool bi_streams(W *a) { W l = NIL; for (int i = NS - 1; i >= 0; i--) if (streams[i].used) l = mkcons(mkstream(i), l); return out(a[0], l); }
static bool bi_stream_id(W *a) { return out(a[1], mkstream(get_stream(a[0], 0))); }
static bool bi_props(W *a) {
  int i = get_stream(a[0], 0); Stream *s = &streams[i]; W l = NIL;
  l = mkcons(mkstr("type", 1, mkatom(s->text ? "text" : "binary")), l);
  l = mkcons(mkstr("reposition", 1, mkatom("false")), l);
  l = mkcons(mkstr("position", 1, mkstr("$pos", 3, MKINT(s->pos), MKINT(s->line), MKINT(s->col))), l);
  l = mkcons(mkstr("line_count", 1, MKINT(s->line + 1)), l);
  if (s->alias) l = mkcons(mkstr("alias", 1, ATOM(s->alias)), l);
  if (s->file) l = mkcons(mkstr("file_name", 1, ATOM(s->file)), l);
  l = mkcons(mkstr("mode", 1, mkatom(s->mode)), l);
  l = mkcons(mkatom(s->in ? "input" : "output"), l);
  if (s->in) {
    const char *e = "not"; if (s->eof_past) e = "past"; else if (!s->tty && !(s->f == stdin) && st_peek(s) < 0) e = "at";
    l = mkcons(mkstr("end_of_stream", 1, mkatom(e)), l);
    l = mkcons(mkstr("eof_action", 1, mkatom(s->eof_action == 0 ? "error" : s->eof_action == 1 ? "eof_code" : "reset")), l);
  }
  return out(a[1], l);
}
static bool bi_col(W *a) { return out(a[1], MKINT(streams[get_stream(a[0], 2)].col)); }
static W chr(int32_t c) { if (c < 0) return ATOM(A_eof); Buf b = {0}; buf_cp(&b, (uint32_t)c); W w = ATOM(atom_n(b.s, b.n)); free(b.s); return w; }
static void in_char_arg(W w) {
  w = deref(w); if (IS_VAR(w)) return;
  if (TAG(w) != CON || (w != ATOM(A_eof) && utf8_len(ATOMSTR(w), ATOMLEN(w)) != 1)) type_error("in_character", w);
}
static void in_code_arg(W w) {
  w = deref(w); if (IS_VAR(w)) return;
  if (!IS_INTEGER(w)) type_error("integer", w);
  if (TAG(w) != INT || INTV(w) < -1 || INTV(w) > 0x10FFFF) repr_error("in_character_code");
}
static void in_byte_arg(W w) { w = deref(w); if (IS_VAR(w)) return; if (TAG(w) != INT || INTV(w) < -1 || INTV(w) > 255) type_error("in_byte", w); }
static bool bi_get_char(W *a) { Stream *s = instream(a[0], true); in_char_arg(a[1]); past_check(s, a[0]); return out(a[1], chr(st_getc(s))); }
static bool bi_peek_char(W *a) { Stream *s = instream(a[0], true); in_char_arg(a[1]); past_check(s, a[0]); return out(a[1], chr(st_peek(s))); }
static bool bi_get_code(W *a) { Stream *s = instream(a[0], true); in_code_arg(a[1]); past_check(s, a[0]); return out(a[1], MKINT(st_getc(s))); }
static bool bi_peek_code(W *a) { Stream *s = instream(a[0], true); in_code_arg(a[1]); past_check(s, a[0]); return out(a[1], MKINT(st_peek(s))); }
static bool bi_get_byte(W *a) { Stream *s = instream(a[0], false); in_byte_arg(a[1]); past_check(s, a[0]); return out(a[1], MKINT(st_getc(s))); }
static bool bi_peek_byte(W *a) { Stream *s = instream(a[0], false); in_byte_arg(a[1]); past_check(s, a[0]); return out(a[1], MKINT(st_peek(s))); }
static bool bi_put_char(W *a) {
  W c = deref(a[1]); if (IS_VAR(c)) { get_stream(a[0], 0); inst_error(); }
  if (TAG(c) != CON || utf8_len(ATOMSTR(c), ATOMLEN(c)) != 1) type_error("character", c);
  Stream *s = outstream(a[0], true); st_puts(s, ATOMSTR(c), ATOMLEN(c)); return true;
}
static bool bi_put_code(W *a) {
  W c = deref(a[1]); if (IS_VAR(c)) inst_error();
  if (!IS_INTEGER(c)) type_error("integer", c);
  if (TAG(c) != INT || INTV(c) < 0 || INTV(c) > 0x10FFFF) repr_error("character_code");
  Stream *s = outstream(a[0], true); st_putc(s, (uint32_t)INTV(c)); return true;
}
static bool bi_put_byte(W *a) {
  W c = deref(a[1]); if (IS_VAR(c)) inst_error();
  if (TAG(c) != INT || INTV(c) < 0 || INTV(c) > 255) type_error("byte", c);
  Stream *s = outstream(a[0], false); st_putc(s, (uint32_t)INTV(c)); return true;
}
static bool bi_at_eof(W *a) { Stream *s = &streams[get_stream(a[0], 1)]; return s->eof_past || st_peek(s) < 0; }

/* '$write'(Stream, Term, opts(Quoted, IgnoreOps, NumberVars, MaxDepth), Prec) */
static bool bi_write(W *a) {
  Stream *s = outstream(a[0], true); W *p = PTR(deref(a[2])) + 1; WOpts o;
  o.quoted = deref(p[0]) == ATOM(A_true); o.ignore_ops = deref(p[1]) == ATOM(A_true); o.numbervars = deref(p[2]) == ATOM(A_true); o.max_depth = INTV(deref(p[3]));
  Buf b = {0}; write_term(&b, a[1], o, (int)INTV(deref(a[3]))); st_puts(s, b.s, b.n); free(b.s); return true;
}
static bool w_(W s, W t, bool q, bool nv, bool ig) { Stream *o = outstream(s, true); Buf b = {0}; WOpts w = {q, ig, nv, 0}; write_term(&b, t, w, 1200); st_puts(o, b.s, b.n); free(b.s); return true; }
static W cur(void) { return mkstream(cur_out); }
static bool bi_w1(W *a) { return w_(cur(), a[0], false, true, false); }
static bool bi_w2(W *a) { return w_(a[0], a[1], false, true, false); }
static bool bi_q1(W *a) { return w_(cur(), a[0], true, true, false); }
static bool bi_q2(W *a) { return w_(a[0], a[1], true, true, false); }
static bool bi_c1(W *a) { return w_(cur(), a[0], true, false, true); }
static bool bi_c2(W *a) { return w_(a[0], a[1], true, false, true); }
static bool bi_nl0(W *a) { (void)a; st_puts(outstream(cur(), true), "\n", 1); return true; }
static bool bi_nl1(W *a) { st_puts(outstream(a[0], true), "\n", 1); return true; }
/* '$read'(Stream, Term, Vars, Names, Singletons, Position) */
static bool bi_read(W *a) {
  Stream *s = instream(a[0], true); past_check(s, a[0]); W v, n, g, p; W t = read_term(s, &v, &n, &g, &p);
  return unify(a[1], t) && unify(a[2], v) && unify(a[3], n) && unify(a[4], g) && unify(a[5], p);
}
static bool bi_delete(W *a) { size_t n; return remove(text_of(a[0], &n, 0)) == 0; }
static bool bi_exists(W *a) { size_t n; return access(text_of(a[0], &n, 0), R_OK) == 0; }

void init_streams(void) {
  Stream *s = streams; s[0].f = stdin; s[0].used = s[0].in = s[0].text = true; s[0].mode = "read"; s[0].eof_action = 2; s[0].alias = atom("user_input"); s[0].tty = isatty(0);
  s[1].f = stdout; s[1].used = s[1].text = true; s[1].mode = "append"; s[1].alias = atom("user_output"); s[1].tty = isatty(1);
  s[2].f = stderr; s[2].used = s[2].text = true; s[2].mode = "append"; s[2].alias = atom("user_error");
  def("$open", 6, bi_open); def("$open_text", 2, bi_open_mem); def("$open_buffer", 1, bi_open_buf); def("$buffer_codes", 2, bi_buf_text); def("$close", 1, bi_close);
  def("current_input", 1, bi_cur_in); def("current_output", 1, bi_cur_out); def("set_input", 1, bi_set_in); def("set_output", 1, bi_set_out); def("flush_output", 1, bi_flush);
  def("$streams", 1, bi_streams); def("$stream_id", 2, bi_stream_id); def("$stream_props", 2, bi_props); def("$column", 2, bi_col);
  def("get_char", 2, bi_get_char); def("peek_char", 2, bi_peek_char); def("get_code", 2, bi_get_code); def("peek_code", 2, bi_peek_code);
  def("get_byte", 2, bi_get_byte); def("peek_byte", 2, bi_peek_byte); def("put_char", 2, bi_put_char); def("put_code", 2, bi_put_code); def("put_byte", 2, bi_put_byte);
  def("at_end_of_stream", 1, bi_at_eof); def("$write", 4, bi_write); def("write", 1, bi_w1); def("write", 2, bi_w2); def("writeq", 1, bi_q1); def("writeq", 2, bi_q2);
  def("print", 1, bi_q1); def("print", 2, bi_q2); def("write_canonical", 1, bi_c1); def("write_canonical", 2, bi_c2); def("nl", 0, bi_nl0); def("nl", 1, bi_nl1);
  def("$read", 6, bi_read); def("delete_file", 1, bi_delete); def("exists_file", 1, bi_exists);
}
