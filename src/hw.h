/* Hornwright: shared types and the machine state. */
#ifndef HW_H
#define HW_H
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <setjmp.h>
#include <string.h>

typedef uint64_t W;
/* ATT marks an attributed variable cell; a reference to it dereferences to
 * ATT|address.  HDR words never appear as values, only inside structures. */
enum { REF, ATT, STR, LST, CON, INT, BOX, HDR };
#define TAG(w) ((unsigned)((w) & 7u))
#define PTR(w) ((W *)(uintptr_t)((w) & ~(W)7))
#define MK(p, t) ((W)(uintptr_t)(p) | (W)(t))
#define INTV(w) ((int64_t)(w) >> 3)
#define MKINT(i) (((W)(int64_t)(i) << 3) | INT)
#define SMALL_MAX ((int64_t)1 << 60)
#define FITS_SMALL(i) ((i) < SMALL_MAX && (i) >= -SMALL_MAX)
#define ATOM(i) (((W)(i) << 3) | CON)
#define ATOMI(w) ((uint32_t)((w) >> 3))
/* functor header: index<<4 | HDR.  boxed header: words<<8 | type<<4 | 8 | HDR */
#define MKFUN(i) (((W)(i) << 4) | HDR)
#define FUNI(w) ((uint32_t)((w) >> 4))
#define IS_FUN(w) (((w) & 15) == HDR)
#define IS_BOXHDR(w) (((w) & 15) == 15)
#define MKBOX(n, ty) (((W)(n) << 8) | ((W)(ty) << 4) | 15)
#define BOXN(h) ((size_t)((h) >> 8))
#define BOXT(h) ((unsigned)((h) >> 4) & 15)
enum { BT_FLT = 1, BT_BIG, BT_RAT, BT_STR, BT_VAR = 8 };
#define MKVARI(i) MKBOX(i, BT_VAR)
#define IS_VARI(w) (((w) & 255) == ((BT_VAR << 4) | 15))

typedef struct { char *s; uint32_t len; uint32_t hash, next; } Atom;
typedef struct { uint32_t atom, arity; struct Pred *pred; uint32_t next; } Functor;

/* A term copied out of the heap.  Pointers inside are offsets<<3 | tag. */
typedef struct Rec { uint32_t n, nvars; W c[]; } Rec;   /* c[0] is the root cell */

#define NKEYS 4
typedef struct Clause {
  struct Pred *pred;
  struct Clause *nextall;
  Rec *rec;             /* Head:-Body, or Head for facts: root is :-(H,B) always */
  uint64_t birth, death;
  W key[NKEYS];
  uint32_t ncode, mark, pinned, id;
  W code[];
} Clause;
#define ALIVE_FOREVER UINT64_MAX

typedef struct Node { Clause *c; struct Node *next; } Node;
typedef struct Bucket { W key; Node *head, *tail; uint32_t count; struct Bucket *next; } Bucket;
typedef struct Index { uint32_t nb, n; Bucket **tab; Bucket vars; } Index;

typedef bool (*Builtin)(W *a);
enum { PK_UNDEF, PK_USER, PK_C, PK_SPECIAL };
enum { PF_DYNAMIC = 1, PF_SYSTEM = 2, PF_DISCONTIG = 4, PF_TABLED = 8, PF_DET = 16, PF_LIBRARY = 32, PF_MULTI = 64 };
typedef struct Pred {
  uint32_t atom, arity, kind, flags;
  int special;
  Builtin fn;
  Node *first, *last;
  uint32_t nlive, nerased;
  uint32_t keymask;               /* arguments that have at least one bound key */
  uint32_t nbound[NKEYS];
  Index *ix[NKEYS];
  uint64_t calls, redos;
  uint32_t busy;
  struct Pred *nextp;
} Pred;

enum { K_CLAUSES, K_OR, K_CATCH, K_ITER, K_STOP, K_DEAD };
typedef struct Choice {
  struct Choice *prev;
  W *E; const W *cp; W *H; W *etop;
  size_t tr;
  size_t b0;
  const W *alt; Pred *pred; Node *node; uint64_t gen;
  uint32_t kind, nargs;
  uint32_t fa;                    /* findall depth, for exception unwinding */
  W a[];
} Choice;

/* Environment frame layout, in words from E. */
enum { E_CE, E_CP, E_SEEN, E_MASK, E_Y };

#define MAXX 1100
#define TMPX 56           /* temporaries live below this register number */

typedef struct {
  W X[MAXX];
  W *H, *hbase, *hlim, *hmax, *hgc;
  W *E; const W *CP; W *ebase, *emax;
  W *HB;
  Choice *B; char *cbase, *cmax;
  W *TR0; size_t tr, trmax;
  size_t B0;
  uint64_t gen;
  W wake;                        /* pending goals from attributed variables, or 0 */
  Rec *ballrec;
  jmp_buf err;
  Pred *cur;                     /* running builtin */
  bool occurs_check, occurs_error, gc_stress, halted;
  bool signal;
  int halt_code;
  uint64_t inferences, gcs, gc_cells, gc_kept; double gc_time;
  size_t erased_clauses, erase_trigger;
  uint32_t fadepth;
  W *globals; uint32_t nglobals;
} Machine;
extern Machine M;

extern W F_dot;
/* mem.c */
void mem_init(size_t heap_words);
uint32_t atom_n(const char *s, size_t n);
uint32_t atom(const char *s);
extern Atom *atoms; extern uint32_t natoms;
extern Functor *functors; extern uint32_t nfunctors;
uint32_t functor(uint32_t atom, uint32_t arity);
#define ATOMSTR(w) (atoms[ATOMI(w)].s)
#define ATOMLEN(w) (atoms[ATOMI(w)].len)
#define FATOM(h) (functors[FUNI(h)].atom)
#define FARITY(h) (functors[FUNI(h)].arity)
void *tmp_alloc(size_t n);
void tmp_reset(void);
void *xmalloc(size_t n);
void *xrealloc(void *p, size_t n);
W *heap(size_t n);               /* allocate cells, may raise resource_error */
typedef struct { char *s; size_t n, cap; } Buf;
void buf_put(Buf *b, const char *s, size_t n);
void buf_c(Buf *b, int c);
void buf_cp(Buf *b, uint32_t cp);
size_t utf8_dec(const char *s, const char *end, uint32_t *cp);
size_t utf8_len(const char *s, size_t n);

/* term.c */
static inline W deref(W w) {
  while (TAG(w) == REF) { W v = *PTR(w); if (v == w) return w; w = v; }
  return w;
}
W mkvar(void);
W mkatom(const char *s);
W mkfloat(double d);
W mkstring(const char *s, size_t n);
W mkint(int64_t i);
W mkstr(const char *name, int n, ...);
W mkcons(W h, W t);
W *term_args(W t, uint32_t *n, uint32_t *atom);   /* LST or STR */
bool unify(W a, W b);
void bind(W var, W val);
void trail_grow(void);
void trail_value(W *addr);
int compare(W a, W b);
bool is_callable(W t);
int list_kind(W t, size_t *len);      /* 0 proper, 1 partial, 2 not a list, 3 cyclic */
Rec *rec_make(W t, bool attrs);
W rec_term(const Rec *r);
W rec_term_into(const Rec *r, W *vars);
bool is_acyclic(W t);
bool is_ground(W t);
W term_vars(W t, W tail, bool attonly);

double dbl(W box);
#define IS_VAR(w) (TAG(w) == REF || TAG(w) == ATT)
#define IS_ATOMIC(w) (TAG(w) == CON || TAG(w) == INT || TAG(w) == BOX)
#define IS_FLT(w) (TAG(w) == BOX && BOXT(*PTR(w)) == BT_FLT)
#define IS_BIG(w) (TAG(w) == BOX && BOXT(*PTR(w)) == BT_BIG)
#define IS_RAT(w) (TAG(w) == BOX && BOXT(*PTR(w)) == BT_RAT)
#define IS_STRING(w) (TAG(w) == BOX && BOXT(*PTR(w)) == BT_STR)
#define IS_INTEGER(w) (TAG(w) == INT || IS_BIG(w))
#define IS_NUMBER(w) (TAG(w) == INT || (TAG(w) == BOX && !IS_STRING(w)))

/* errors */
_Noreturn void throw_term(W ball);
_Noreturn void type_error(const char *ty, W culprit);
_Noreturn void domain_error(const char *d, W culprit);
_Noreturn void inst_error(void);
_Noreturn void existence_error(const char *k, W what);
_Noreturn void permission_error(const char *act, const char *ty, W what);
_Noreturn void repr_error(const char *what);
_Noreturn void eval_error(const char *what);
_Noreturn void resource_error(const char *what);

/* big.c and arith.c */
typedef struct { int neg; size_t n; uint32_t *d; } Big;
Big big_of(W w, uint32_t small[2]);
W big_w(Big b);
Big big_add(Big a, Big b); Big big_sub(Big a, Big b); Big big_mul(Big a, Big b);
void big_divmod(Big a, Big b, Big *q, Big *r);      /* truncating */
int big_cmp(Big a, Big b);
Big big_shl(Big a, size_t n); Big big_shr(Big a, size_t n);
Big big_gcd(Big a, Big b);
char *big_str(Big a, int base);
Big big_parse(const char *s, size_t n, int base, int neg);
double big_dbl(Big a);
Big big_from_dbl(double d);
W big_bitop(int op, Big a, Big b);
W rat_make(Big n, Big d);
void rat_parts(W w, Big *n, Big *d, uint32_t sm[2]);
W eval(W t);
int num_cmp(W a, W b);
W arith2(uint32_t op, W a, W b);
int arith_op(uint32_t atom, uint32_t arity);
W arith1(uint32_t op, W a);
char *fmt_float(double d, char *buf);
int64_t get_int(W t);
W parse_number(const char *s, size_t n, bool *ok);

/* db.c */
Pred *pred_get(uint32_t f);
Pred *pred_find(uint32_t f);
void clause_add(Clause *c, bool front);
void clause_erase(Clause *c);
W box_key(W t);
static inline W call_key(W t) {
  t = deref(t);
  switch (TAG(t)) { case CON: case INT: return t; case LST: return F_dot; case STR: return *PTR(t); case BOX: return box_key(t); }
  return 0;
}
Node *pred_candidates(Pred *p, W *a, W *k);
void clause_gc_mark(const W *cp);
void clause_sweep(void);
void clause_discard(Clause *c);
Clause *clause_of_cp(const W *cp);
extern Pred *all_preds;
static inline bool key_match(const Pred *p, const Clause *c, const W *k) {
  if (k[0] && c->key[0] && k[0] != c->key[0]) return false;
  if (p->keymask > 1) for (int i = 1; i < NKEYS; i++) if (k[i] && c->key[i] && k[i] != c->key[i]) return false;
  return true;
}
void compute_keys(const Pred *p, W *a, W *k);

/* compile.c */
Clause *compile_clause(W term);
Clause *compile_goal(W goal, W *vars, uint32_t *nvars);
bool body_ok(W g);
void disassemble(Clause *c, Buf *out);

/* gc.c */
void gc_run(uint32_t nargs);

/* vm.c */
int vm_run(W goal);
void cut_to(size_t b0);
enum { SP_CALL = 1, SP_CATCH, SP_CLAUSE, SP_RETRACT, SP_SHIFT, SP_CALLCONT, SP_RESET };
Choice *push_choice(uint32_t kind, uint32_t nargs);
#define LEVEL(off) MKBOX(off, 11)         /* cut barrier kept in an environment slot */
#define IS_LEVEL(w) (((w) & 255) == ((11 << 4) | 15))

/* stream.c */
typedef struct {
  FILE *f; bool used, in, text, tty, eof_past, reposition; int eof_action;
  const char *mode; uint32_t alias, file;
  Buf mem; size_t mpos; bool ismem;
  int64_t line, col, pos; struct { int32_t c; int64_t line, col, pos; } back[4]; int nback;
} Stream;
extern Stream streams[]; extern int cur_in, cur_out;
int get_stream(W t, int dir);
int32_t st_getc(Stream *s); int32_t st_peek(Stream *s);
void st_putc(Stream *s, uint32_t c);
void st_puts(Stream *s, const char *p, size_t n);
void st_unget(Stream *s, int32_t c, int64_t line, int64_t col, int64_t pos);

/* read.c / write.c / ops */
typedef struct { int pri[3]; int type[3]; } Op;   /* prefix, infix, postfix */
enum { OP_FX = 1, OP_FY, OP_XFX, OP_XFY, OP_YFX, OP_XF, OP_YF };
Op *op_get(uint32_t atom, bool create);
extern struct Flags { int dq, bq; bool unknown_fail, unknown_warn, char_conv, traditional; } flags;
W read_term(Stream *s, W *vars, W *names, W *singles, W *pos);
typedef struct { bool quoted, ignore_ops, numbervars; int64_t max_depth; } WOpts;
void write_term(Buf *b, W t, WOpts o, int prec);
bool atom_needs_quote(const char *s, size_t n);
void write_atom(Buf *b, W a, bool quoted);
extern uint8_t charconv[128];

/* builtins */
void def(const char *name, uint32_t arity, Builtin f);
void init_terms(void); void init_atoms(void); void init_streams(void);
void init_control(void); void init_db(void); void init_table(void);
bool out(W a, W v);
char *text_of(W t, size_t *n, int what);
W list_from_text(const char *s, size_t n, int kind);
extern uint32_t A_nil, A_dot, A_comma, A_minus, A_plus, A_curly, A_neck, A_empty, A_semi, A_arrow, A_soft, A_not,
  A_true, A_false, A_call, A_cut, A_fail, A_eof, A_bar, A_eq, A_error, A_user, A_colon, A_var;
#define NIL ATOM(A_nil)
#endif
