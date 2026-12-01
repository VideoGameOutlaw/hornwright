/* Predicates, clause lists, multi-argument hash indexes, clause collection. */
#include "hw.h"
#include "ops.h"
#include <stdlib.h>

Pred *all_preds;
Pred *pred_find(uint32_t f) { return functors[f].pred; }
Pred *pred_get(uint32_t f) {
  Pred *p = functors[f].pred; if (p) return p;
  p = xmalloc(sizeof *p); memset(p, 0, sizeof *p); p->atom = functors[f].atom; p->arity = functors[f].arity;
  p->nextp = all_preds; all_preds = p; return functors[f].pred = p;
}
W box_key(W t) { W *p = PTR(t), h = 1469598103934665603u; for (size_t j = 0; j <= BOXN(*p); j++) h = (h ^ p[j]) * 1099511628211u; return (h << 4) | 15; }
void compute_keys(const Pred *p, W *a, W *k) {
  for (int i = 0; i < NKEYS; i++) k[i] = (p->keymask >> i) & 1 ? call_key(a[i]) : 0;
}
static size_t hk(W k, uint32_t nb) { return (size_t)((k * 0x9E3779B97F4A7C15u) >> 32) & (nb - 1); }
static Bucket *bucket_find(Index *x, W k) { for (Bucket *b = x->tab[hk(k, x->nb)]; b; b = b->next) if (b->key == k) return b; return NULL; }
static void list_add(Node **h, Node **t, Clause *c, bool front) {
  Node *n = xmalloc(sizeof *n); n->c = c; n->next = NULL;
  if (front) { n->next = *h; *h = n; if (!*t) *t = n; }
  else { if (*t) (*t)->next = n; else *h = n; *t = n; }
}
static void bucket_add(Bucket *b, Clause *c, bool front) { list_add(&b->head, &b->tail, c, front); b->count++; }
static void index_add(Index *x, Clause *c, int j, bool front) {
  W k = c->key[j];
  if (!k) {
    bucket_add(&x->vars, c, front);
    for (uint32_t i = 0; i < x->nb; i++) for (Bucket *b = x->tab[i]; b; b = b->next) bucket_add(b, c, front);
    return;
  }
  Bucket *b = bucket_find(x, k);
  if (!b) {
    if (x->n >= x->nb * 2) {
      uint32_t nb = x->nb * 4; Bucket **t = calloc(nb, sizeof *t);
      for (uint32_t i = 0; i < x->nb; i++) for (Bucket *q = x->tab[i], *nx; q; q = nx) { nx = q->next; size_t h = hk(q->key, nb); q->next = t[h]; t[h] = q; }
      free(x->tab); x->tab = t; x->nb = nb;
    }
    b = xmalloc(sizeof *b); memset(b, 0, sizeof *b); b->key = k; size_t h = hk(k, x->nb); b->next = x->tab[h]; x->tab[h] = b; x->n++;
    for (Node *n = x->vars.head; n; n = n->next) if (n->c != c) bucket_add(b, n->c, false);
  }
  bucket_add(b, c, front);
}
static void free_list(Node *n) { while (n) { Node *x = n->next; free(n); n = x; } }
static void index_free(Index *x) {
  if (!x) return;
  for (uint32_t i = 0; i < x->nb; i++) for (Bucket *b = x->tab[i], *nx; b; b = nx) { nx = b->next; free_list(b->head); free(b); }
  free_list(x->vars.head); free(x->tab); free(x);
}
static void index_build(Pred *p, int j) {
  Index *x = xmalloc(sizeof *x); memset(x, 0, sizeof *x); x->nb = 16; x->tab = calloc(16, sizeof *x->tab);
  for (Node *n = p->first; n; n = n->next) if (n->c->death == ALIVE_FOREVER) index_add(x, n->c, j, false);
  p->ix[j] = x;
}
void clause_add(Clause *c, bool front) {
  static uint32_t ids; Pred *p = c->pred; c->id = ++ids;
  list_add(&p->first, &p->last, c, front); p->nlive++;
  for (int j = 0; j < NKEYS; j++) if (c->key[j]) { p->nbound[j]++; p->keymask |= 1u << j; }
  for (int j = 0; j < NKEYS; j++) if (p->ix[j]) index_add(p->ix[j], c, j, front);
  c->birth = ++M.gen;
}
void clause_erase(Clause *c) {
  if (c->death != ALIVE_FOREVER) return;
  c->death = ++M.gen; c->pred->nlive--; c->pred->nerased++; M.erased_clauses++;
  for (int j = 0; j < NKEYS; j++) if (c->key[j]) c->pred->nbound[j]--;
  if (M.erased_clauses > M.erase_trigger) M.hlim = M.hbase;      /* ask for a safe point */
}
/* Pick the shortest candidate list among the indexes of bound arguments. */
Node *pred_candidates(Pred *p, W *a, W *k) {
  compute_keys(p, a, k);
  if (p->nlive + p->nerased <= 8) return p->first;
  Node *best = p->first; uint32_t cnt = p->nlive;
  for (int j = 0; j < NKEYS; j++) {
    if (!k[j] || p->nbound[j] * 2 < p->nlive) continue;
    if (!p->ix[j]) { if (cnt <= 8) break; index_build(p, j); }
    Bucket *b = bucket_find(p->ix[j], k[j]); uint32_t n = b ? b->count : p->ix[j]->vars.count;
    if (n < cnt || (best == p->first && n <= cnt)) { cnt = n; best = b ? b->head : p->ix[j]->vars.head; }
    if (n <= 4) break;
  }
  return best;
}

/* ---- clause garbage collection: called at a safe point ---- */
static uint32_t epoch;
static Clause *limbo;            /* unlinked from predicates but possibly still running */
void clause_discard(Clause *c) { c->nextall = limbo; limbo = c; if (++M.erased_clauses > M.erase_trigger) M.hlim = M.hbase; }
Clause *clause_of_cp(const W *cp) {
  size_t back = META_BACK(CALL_META(cp)); if (!back) return NULL;       /* static code */
  return (Clause *)(void *)((char *)(uintptr_t)(cp - back) - offsetof(Clause, code));
}
void clause_gc_mark(const W *cp) { Clause *c = clause_of_cp(cp); if (c) c->mark = epoch; }
void clause_sweep(void) {
  epoch++;
  size_t frames = 0;
  Choice *c = M.B; W *E = M.E; const W *cp = M.CP; W seen = ((W)epoch << 1) | 1;
  for (;;) {
    while (E) {
      clause_gc_mark(cp); frames++;
      if (E[E_SEEN] == seen) break;
      E[E_SEEN] = seen; cp = (const W *)(uintptr_t)E[E_CP]; E = (W *)(uintptr_t)E[E_CE];
    }
    if (!c) break;
    if ((c->kind == K_CLAUSES || c->kind == K_ITER) && c->pred) c->pred->busy = epoch;
    E = c->E; cp = c->cp; c = c->prev;
  }
  size_t left = 0;
  for (Pred *p = all_preds; p; p = p->nextp) {
    if (!p->nerased) continue;
    if (p->busy == epoch) { left += p->nerased; continue; }
    for (int j = 0; j < NKEYS; j++) { index_free(p->ix[j]); p->ix[j] = NULL; }
    Node **q = &p->first; p->last = NULL;
    while (*q) {
      Node *n = *q;
      if (n->c->death != ALIVE_FOREVER) { *q = n->next; n->c->nextall = limbo; limbo = n->c; free(n); } else { p->last = n; q = &n->next; }
    }
    p->nerased = 0; p->keymask = 0;
    for (int j = 0; j < NKEYS; j++) if (p->nbound[j]) p->keymask |= 1u << j;
  }
  Clause **q = &limbo;
  while (*q) { Clause *x = *q; if (x->mark != epoch && !x->pinned) { *q = x->nextall; free(x->rec); free(x); } else q = &x->nextall; }
  M.erased_clauses = left; M.erase_trigger = left + 256 + frames / 8;
}
