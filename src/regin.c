/* Regin's filtering for all_distinct: maximum matching, then strongly
 * connected components of the residual graph.  Iterative throughout. */
#include "hw.h"
#include <stdlib.h>

static int cmp_v(const void *a, const void *b) { int64_t x = *(const int64_t *)a, y = *(const int64_t *)b; return x < y ? -1 : x > y; }
/* '$regin'(Domains, Removals): domains are lists of L-H with finite ends */
static bool c_regin(W *a) {
  size_t n; list_kind(a[0], &n); W l = deref(a[0]); size_t cap = 64, m = 0; size_t *off = tmp_alloc((n + 1) * sizeof *off);
  int64_t *val = malloc(cap * 8);
  for (size_t i = 0; i < n; i++, l = deref(PTR(l)[1])) {
    off[i] = m;
    for (W d = deref(PTR(l)[0]); TAG(d) == LST; d = deref(PTR(d)[1])) {
      W p = deref(PTR(d)[0]); int64_t lo = INTV(deref(PTR(p)[1])), hi = INTV(deref(PTR(p)[2]));
      if (hi - lo > 1000000 || m > 4000000) { free(val); W r = NIL; for (size_t k = 0; k < n; k++) r = mkcons(NIL, r); return out(a[1], r); }
      for (; lo <= hi; lo++) { if (m == cap) { cap *= 2; val = xrealloc(val, cap * 8); } val[m++] = lo; }
    }
  }
  off[n] = m;
  int64_t *vals = tmp_alloc(m * 8 + 8); memcpy(vals, val, m * 8); qsort(vals, m, 8, cmp_v);
  size_t nv = 0; for (size_t i = 0; i < m; i++) if (!nv || vals[nv - 1] != vals[i]) vals[nv++] = vals[i];
  int *to = tmp_alloc(m * sizeof(int) + 8);
  for (size_t i = 0; i < m; i++) to[i] = (int)((int64_t *)bsearch(&val[i], vals, nv, 8, cmp_v) - vals);
  free(val);
  int *mv = tmp_alloc(nv * 4 + 8), *mx = tmp_alloc(n * 4 + 8), *seen = tmp_alloc(nv * 4 + 8), *par = tmp_alloc(nv * 4 + 8), *q = tmp_alloc(n * 4 + 8);
  for (size_t i = 0; i < nv; i++) { mv[i] = -1; seen[i] = -1; }
  for (size_t s = 0; s < n; s++) {               /* breadth-first augmenting path */
    size_t h = 0, t = 0; q[t++] = (int)s; mx[s] = -1; int end = -1;
    while (h < t && end < 0) {
      int x = q[h++];
      for (size_t e = off[x]; e < off[x + 1]; e++) {
        int v = to[e]; if (seen[v] == (int)s) continue;
        seen[v] = (int)s; par[v] = x;
        if (mv[v] < 0) { end = v; break; }
        q[t++] = mv[v];
      }
    }
    if (end < 0) return false;
    while (end >= 0) { int x = par[end], nx = mx[x]; mv[end] = x; mx[x] = end; end = nx; }
  }
  /* nodes 0..n-1 variables, n..n+nv-1 values, n+nv the sink joining free values.
   * Matched edges run value->variable, others variable->value. */
  size_t N = n + nv + 1; int T = (int)(n + nv);
  int *idx = tmp_alloc(N * 4), *low = tmp_alloc(N * 4), *comp = tmp_alloc(N * 4), *stk = tmp_alloc(N * 4), *cs = tmp_alloc(N * 4); size_t *it = tmp_alloc(N * sizeof *it);
  bool *on = tmp_alloc(N); int counter = 0, nc = 0; size_t sp = 0;
  for (size_t i = 0; i < N; i++) { idx[i] = -1; on[i] = false; }
  for (size_t r = 0; r < N; r++) {
    if (idx[r] >= 0) continue;
    size_t d = 0; cs[d++] = (int)r; idx[r] = low[r] = counter++; stk[sp++] = (int)r; on[r] = true; it[r] = 0;
    while (d) {
      int u = cs[d - 1], w = -1; bool more = false;
      if (u < (int)n) { if (off[u] + it[u] < off[u + 1]) { w = to[off[u] + it[u]++]; more = true; if (w == mx[u]) w = -1; else w += (int)n; } }
      else if (u < T) { if (it[u] == 0) { it[u] = 1; more = true; w = mv[u - (int)n] >= 0 ? mv[u - (int)n] : T; } }
      else if (it[u] < nv) { int v = (int)it[u]++; more = true; w = mv[v] >= 0 ? (int)n + v : -1; }
      if (more) {
        if (w < 0) continue;
        if (idx[w] < 0) { idx[w] = low[w] = counter++; stk[sp++] = w; on[w] = true; it[w] = 0; cs[d++] = w; }
        else if (on[w] && idx[w] < low[u]) low[u] = idx[w];
        continue;
      }
      d--;
      if (d && low[u] < low[cs[d - 1]]) low[cs[d - 1]] = low[u];
      if (low[u] == idx[u]) { int w2; do { w2 = stk[--sp]; on[w2] = false; comp[w2] = nc; } while (w2 != u); nc++; }
    }
  }
  W res = NIL;
  for (size_t i = n; i--;) {
    W r = NIL;
    for (size_t e = off[i + 1]; e-- > off[i];) if (to[e] != mx[i] && comp[i] != comp[n + (size_t)to[e]]) r = mkcons(MKINT(vals[to[e]]), r);
    res = mkcons(r, res);
  }
  return out(a[1], res);
}
void init_table(void) { def("$regin", 2, c_regin); }
