/* Entry point: boots the embedded library on a thread with a large C stack. */
#include "hw.h"
#include "libtext.h"
#include <stdlib.h>
#include <pthread.h>
#include <signal.h>

#if defined(__SANITIZE_ADDRESS__)
#define STACK_MB 32
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define STACK_MB 32       /* every longjmp clears the shadow of the whole stack */
#endif
#endif
#ifndef STACK_MB
#define STACK_MB 512
#endif
int parse_limit = STACK_MB * 400;

static void on_int(int s) { (void)s; M.signal = true; M.hlim = M.hbase; }
static const struct { int p; int t; const char *names; } optab[] = {
  {1200, OP_XFX, ":- -->"}, {1200, OP_FX, ":- ?-"}, {1100, OP_XFY, "; |"}, {1050, OP_XFY, "-> *->"}, {1000, OP_XFY, ","},
  {900, OP_FY, "\\+"}, {700, OP_XFX, "= \\= == \\== @< @> @=< @>= =.. is =:= =\\= < > =< >= =@= \\=@= as"}, {600, OP_XFY, ":"},
  {500, OP_YFX, "+ - /\\ \\/ xor"}, {400, OP_YFX, "* / // rem mod div rdiv << >>"}, {200, OP_XFX, "**"}, {200, OP_XFY, "^"}, {200, OP_FY, "- + \\"},
  {1150, OP_FX, "dynamic discontiguous initialization multifile table module_transparent meta_predicate"},
};

static bool lib_text(W *a) {                    /* '$library_text'(Name, Codes) */
  W n = deref(a[0]); if (TAG(n) != CON) return false;
  for (size_t i = 0; i < sizeof libs / sizeof *libs; i++) if (!strcmp(libs[i].name, ATOMSTR(n))) return out(a[1], list_from_text(libs[i].text, libs[i].len, 0));
  return false;
}
static Stream boot_stream; static const char *boot_name;
static void boot_fail(void) {
  Buf b = {0}; WOpts o = {true, false, true, 0}; write_term(&b, rec_term(M.ballrec), o, 1200);
  fprintf(stderr, "boot %s line %lld: %s\n", boot_name, (long long)boot_stream.line + 1, b.s); exit(3);
}
static bool boot_clause(void) {
  M.H = M.hbase + 2; M.tr = 0; M.wake = 0; tmp_reset();
  if (setjmp(M.err)) boot_fail();
  W v, n, g, t = read_term(&boot_stream, &v, &n, &g, NULL);
  if (t == ATOM(A_eof)) return false;
  if (TAG(t) == STR && *PTR(t) == MKFUN(functor(A_neck, 1))) {
    if (vm_run(PTR(t)[1]) != 1) { fprintf(stderr, "boot %s: directive failed near line %lld\n", boot_name, (long long)boot_stream.line + 1); exit(3); }
  } else pred_find(functor(atom("$load_clause"), 1))->fn(&t);
  return true;
}
static void boot(const char *name) {
  for (size_t i = 0; i < sizeof libs / sizeof *libs; i++) {
    if (strcmp(libs[i].name, name)) continue;
    memset(&boot_stream, 0, sizeof boot_stream); boot_stream.ismem = boot_stream.in = boot_stream.text = true;
    boot_stream.mem.s = (char *)(uintptr_t)libs[i].text; boot_stream.mem.n = libs[i].len; boot_name = name;
    while (boot_clause()) { }
  }
}
static int argc_; static char **argv_; static int rc;
static void *run(void *x) {
  (void)x; size_t words = (size_t)1 << 27; const char *env = getenv("HORNWRIGHT_HEAP_MB"); 
  if (env) { long mb = atol(env); if (mb < 1 || mb > 1L << 24) { fputs("hornwright: HORNWRIGHT_HEAP_MB must be a number of megabytes\n", stderr); rc = 3; return NULL; } words = (size_t)mb << 17; }
  mem_init(words);
  for (size_t i = 0; i < sizeof optab / sizeof *optab; i++) {
    const char *p = optab[i].names;
    while (*p) {
      const char *e = strchr(p, ' '); size_t n = e ? (size_t)(e - p) : strlen(p);
      if (n && p[n - 1] != '_') { Op *o = op_get(atom_n(p, n), true); int c = optab[i].t <= OP_FY ? 0 : 1; o->pri[c] = optab[i].p; o->type[c] = optab[i].t; }
      p += n + (e ? 1 : 0);
    }
  }
  Op *o = op_get(A_bar, true); o->pri[1] = 1100; o = op_get(A_semi, true); o->pri[1] = 1100; o->type[1] = OP_XFY;
  o = op_get(atom(">>"), true); o->pri[1] = 400; o->type[1] = OP_YFX;
  init_terms(); init_atoms(); init_streams(); init_control(); init_table(); def("$library_text", 2, lib_text);
  W t = mkatom("true"); pred_find(functor(atom("$system_mode"), 1))->fn(&t);
  boot("boot"); boot("lists"); boot("system");
  t = mkatom("false"); pred_find(functor(atom("$system_mode"), 1))->fn(&t);
  signal(SIGINT, on_int);
  M.H = M.hbase + 2; W l = NIL; for (int i = argc_; --i > 0;) l = mkcons(mkatom(argv_[i]), l);
  int r = vm_run(mkstr("$main", 1, l));
  fflush(stdout); rc = M.halted ? M.halt_code : r == 1 ? 0 : 2; return NULL;
}
int main(int argc, char **argv) {
  argc_ = argc; argv_ = argv; pthread_attr_t at; pthread_t th; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)STACK_MB << 20);
  if (pthread_create(&th, &at, run, NULL)) { fputs("hornwright: cannot start\n", stderr); return 3; }
  pthread_join(th, NULL); return rc;
}
