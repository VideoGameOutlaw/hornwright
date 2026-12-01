/* Memory areas, atom and functor tables, temporary arena, byte buffers. */
#include "hw.h"
#include <stdlib.h>
#include <sys/mman.h>

Machine M;
Atom *atoms; uint32_t natoms; static uint32_t capatoms, *atab, natab;
Functor *functors; uint32_t nfunctors; static uint32_t capfun, *ftab, nftab;
W F_dot;
uint32_t A_nil, A_dot, A_comma, A_minus, A_plus, A_curly, A_neck, A_empty, A_semi, A_arrow, A_soft, A_not, A_true,
    A_false, A_call, A_cut, A_fail, A_eof, A_bar, A_eq, A_error, A_user, A_colon, A_var;

void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) { fputs("hornwright: out of memory\n", stderr); exit(3); } return p; }
void *xrealloc(void *q, size_t n) { void *p = realloc(q, n ? n : 1); if (!p) { fputs("hornwright: out of memory\n", stderr); exit(3); } return p; }

/* Areas are reserved once as untouched address space, so nothing ever moves
 * because an area grew; the operating system commits pages on first use. */
static void *reserve(size_t bytes) {
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) { fputs("hornwright: cannot reserve address space\n", stderr); exit(3); }
  return p;
}

void mem_init(size_t words) {
  size_t slack = (size_t)1 << 20;
  M.hbase = reserve((words + slack) * 8); M.H = M.hbase + 2; M.hmax = M.hbase + words;
  M.hgc = M.hbase + ((size_t)1 << 20); M.hlim = M.hgc;
  M.ebase = reserve((words / 2 + slack) * 8); M.emax = M.ebase + words / 2;
  M.cbase = reserve((words + slack) * 8); M.cmax = M.cbase + words * 8;
  M.TR0 = reserve((words / 2 + slack) * 8); M.trmax = words / 2;
  M.globals = xmalloc(sizeof(W) * 4096);
  M.gen = 1; M.erase_trigger = 256; M.HB = M.hbase;
  A_nil = atom("[]"); A_dot = atom("."); A_comma = atom(","); A_minus = atom("-"); A_plus = atom("+");
  A_curly = atom("{}"); A_neck = atom(":-"); A_empty = atom(""); A_semi = atom(";"); A_arrow = atom("->");
  A_soft = atom("*->"); A_not = atom("\\+"); A_true = atom("true"); A_false = atom("false"); A_call = atom("call");
  A_cut = atom("!"); A_fail = atom("fail"); A_eof = atom("end_of_file"); A_bar = atom("|"); A_eq = atom("=");
  A_error = atom("error"); A_user = atom("user"); A_colon = atom(":"); A_var = atom("$VAR");
  F_dot = MKFUN(functor(A_dot, 2));
}

static uint32_t hash_bytes(const char *s, size_t n) {
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)s[i]) * 16777619u;
  return h ^ (h >> 15);
}

uint32_t atom_n(const char *s, size_t n) {
  uint32_t h = hash_bytes(s, n);
  if (natab) for (uint32_t i = atab[h & (natab - 1)]; i; i = atoms[i - 1].next)
      if (atoms[i - 1].hash == h && atoms[i - 1].len == n && !memcmp(atoms[i - 1].s, s, n)) return i - 1;
  if (natoms >= capatoms) { capatoms = capatoms ? capatoms * 2 : 1024; atoms = xrealloc(atoms, capatoms * sizeof *atoms); }
  if (natoms >= natab) {
    natab = natab ? natab * 2 : 1024; free(atab); atab = calloc(natab, 4);
    for (uint32_t i = 0; i < natoms; i++) { uint32_t *b = &atab[atoms[i].hash & (natab - 1)]; atoms[i].next = *b; *b = i + 1; }
  }
  Atom *a = &atoms[natoms]; a->s = xmalloc(n + 1); memcpy(a->s, s, n); a->s[n] = 0; a->len = (uint32_t)n; a->hash = h;
  uint32_t *b = &atab[h & (natab - 1)]; a->next = *b; *b = natoms + 1;
  return natoms++;
}
uint32_t atom(const char *s) { return atom_n(s, strlen(s)); }

uint32_t functor(uint32_t a, uint32_t ar) {
  uint32_t h = a * 2654435761u + ar * 40503u; h ^= h >> 13;
  if (nftab) for (uint32_t i = ftab[h & (nftab - 1)]; i; i = functors[i - 1].next)
      if (functors[i - 1].atom == a && functors[i - 1].arity == ar) return i - 1;
  if (nfunctors >= capfun) { capfun = capfun ? capfun * 2 : 1024; functors = xrealloc(functors, capfun * sizeof *functors); }
  if (nfunctors >= nftab) {
    nftab = nftab ? nftab * 2 : 1024; free(ftab); ftab = calloc(nftab, 4);
    for (uint32_t i = 0; i < nfunctors; i++) {
      uint32_t g = functors[i].atom * 2654435761u + functors[i].arity * 40503u; g ^= g >> 13;
      uint32_t *b = &ftab[g & (nftab - 1)]; functors[i].next = *b; *b = i + 1;
    }
  }
  Functor *f = &functors[nfunctors]; f->atom = a; f->arity = ar; f->pred = NULL;
  uint32_t *b = &ftab[h & (nftab - 1)]; f->next = *b; *b = nfunctors + 1;
  return nfunctors++;
}

typedef struct Chunk { struct Chunk *next; size_t cap, used; _Alignas(16) char d[]; } Chunk;
static Chunk *chunks;
void *tmp_alloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!chunks || chunks->used + n > chunks->cap) {
    size_t cap = n > 65536 ? n : 65536;
    Chunk *c = xmalloc(sizeof *c + cap); c->next = chunks; c->cap = cap; c->used = 0; chunks = c;
  }
  void *p = chunks->d + chunks->used; chunks->used += n; return p;
}
void tmp_reset(void) {
  while (chunks && chunks->next) { Chunk *c = chunks; chunks = c->next; free(c); }
  if (chunks) { if (chunks->cap > 1u << 20) { free(chunks); chunks = NULL; } else chunks->used = 0; }
}

W *heap(size_t n) {
  if (n > (size_t)(M.hmax - M.H)) resource_error("heap");
  W *p = M.H; M.H += n; return p;
}

void buf_put(Buf *b, const char *s, size_t n) {
  if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->s = xrealloc(b->s, b->cap); }
  if (n) memcpy(b->s + b->n, s, n);
  b->n += n; b->s[b->n] = 0;
}
void buf_c(Buf *b, int c) { char ch = (char)c; buf_put(b, &ch, 1); }
void buf_cp(Buf *b, uint32_t c) {
  char t[4];
  if (c < 0x80) { t[0] = (char)c; buf_put(b, t, 1); }
  else if (c < 0x800) { t[0] = (char)(0xC0 | (c >> 6)); t[1] = (char)(0x80 | (c & 63)); buf_put(b, t, 2); }
  else if (c < 0x10000) { t[0] = (char)(0xE0 | (c >> 12)); t[1] = (char)(0x80 | ((c >> 6) & 63)); t[2] = (char)(0x80 | (c & 63)); buf_put(b, t, 3); }
  else { t[0] = (char)(0xF0 | (c >> 18)); t[1] = (char)(0x80 | ((c >> 12) & 63)); t[2] = (char)(0x80 | ((c >> 6) & 63)); t[3] = (char)(0x80 | (c & 63)); buf_put(b, t, 4); }
}
size_t utf8_dec(const char *s, const char *end, uint32_t *cp) {
  uint8_t c = (uint8_t)*s; size_t n = c < 0x80 ? 1 : c >= 0xF0 ? 4 : c >= 0xE0 ? 3 : c >= 0xC0 ? 2 : 1;
  if ((size_t)(end - s) < n || n == 1) { *cp = c; return 1; }
  uint32_t v = c & (0xFFu >> (n + 1));
  for (size_t i = 1; i < n; i++) v = (v << 6) | ((uint8_t)s[i] & 63);
  *cp = v; return n;
}
size_t utf8_len(const char *s, size_t n) { size_t k = 0; for (size_t i = 0; i < n; i++) if (((uint8_t)s[i] & 0xC0) != 0x80) k++; return k; }
