/* Precise sliding garbage collector for the heap and the trail.
 *
 * Marking uses one bit per cell and an explicit stack.  The forwarding
 * address of a cell is its rank: the number of marked cells below it, found
 * with a running count per 64 cells plus a population count.  Sliding keeps
 * the allocation order, so choice point heap marks and variable age order
 * stay meaningful.  Choice points are visited youngest first, and trail
 * entries for cells nobody has reached yet are reset early and dropped. */
#include "hw.h"
#include "ops.h"
#include <stdlib.h>
#include <time.h>

static uint64_t *bits, *cnt; static size_t capbits;
static W *ms; static size_t msn, mscap;
static W **roots; static size_t nroots, caproots;
static bool dup_roots; static uint32_t gcepoch;

static inline bool inheap(const W *p) { return p >= M.hbase && p < M.H; }
static inline size_t ix(const W *p) { return (size_t)(p - M.hbase); }
static inline bool marked(const W *p) { size_t i = ix(p); return (bits[i >> 6] >> (i & 63)) & 1; }
static inline bool setmark(const W *p) { size_t i = ix(p); uint64_t b = (uint64_t)1 << (i & 63); if (bits[i >> 6] & b) return false; bits[i >> 6] |= b; return true; }
static inline void mpush(W w) {
  if (TAG(w) == CON || TAG(w) == INT) return;
  if (msn == mscap) { mscap = mscap ? mscap * 2 : 65536; ms = xrealloc(ms, mscap * 8); }
  ms[msn++] = w;
}
static void mark(W w) {
  mpush(w);
  while (msn) {
    w = ms[--msn]; W *p = PTR(w);
    if (TAG(w) == HDR || !inheap(p)) continue;
    switch (TAG(w)) {
      case REF: if (setmark(p)) mpush(*p); break;
      case ATT: setmark(p); if (setmark(p + 1)) mpush(p[1]); break;
      case LST: if (setmark(p + 1)) mpush(p[1]); if (setmark(p)) mpush(*p); break;
      case STR: {
        if (!setmark(p)) break;
        for (uint32_t i = FARITY(*p); i; i--) if (setmark(p + i)) mpush(p[i]);
        break;
      }
      case BOX: if (setmark(p)) for (size_t i = BOXN(*p); i; i--) setmark(p + i); break;
    }
  }
}
static void root(W *slot) {
  if (nroots == caproots) { caproots = caproots ? caproots * 2 : 4096; roots = xrealloc(roots, caproots * sizeof *roots); }
  roots[nroots++] = slot; mark(*slot);
}
static void walk(W *E, const W *cp) {
  W seen = (W)gcepoch << 1;
  while (E) {
    bool first = E[E_SEEN] != seen; if (first) { E[E_SEEN] = seen; E[E_MASK] = 0; }
    W m = cp[-1];
    if (m & EXTMASK) {
      const W *b = cp - 1 + (m & ~EXTMASK); uint32_t trim = META_TRIM(CALL_META(cp)); dup_roots = true;
      for (uint32_t i = 0; i < trim; i++) if ((b[i / 64] >> (i % 64)) & 1) root(&E[E_Y + i]);
    } else {
      W nw = m & ~E[E_MASK]; E[E_MASK] |= m;
      while (nw) { int i = __builtin_ctzll(nw); nw &= nw - 1; root(&E[E_Y + i]); }
    }
    if (!first) return;
    cp = (const W *)(uintptr_t)E[E_CP]; E = (W *)(uintptr_t)E[E_CE];
  }
}
static inline W *fwd(const W *p) { size_t i = ix(p); return M.hbase + cnt[i >> 6] + (size_t)__builtin_popcountll(bits[i >> 6] & (((uint64_t)1 << (i & 63)) - 1)); }
static inline W fix(W w) {
  if (TAG(w) == CON || TAG(w) == INT || TAG(w) == HDR) return w;
  W *p = PTR(w); return inheap(p) ? MK(fwd(p), TAG(w)) : w;
}
static int cmp_ptr(const void *a, const void *b) { W *x = *(W *const *)a, *y = *(W *const *)b; return x < y ? -1 : x > y; }

void gc_run(uint32_t nargs) {
  clock_t t0 = clock();
  size_t n = (size_t)(M.H - M.hbase), nw = n / 64 + 2;
  if (nw > capbits) { capbits = nw * 2; free(bits); free(cnt); bits = xmalloc(capbits * 8); cnt = xmalloc(capbits * 8); }
  memset(bits, 0, nw * 8); nroots = 0; msn = 0; dup_roots = false; gcepoch++;
  bits[0] |= 3;                       /* the two reserved cells at the bottom */
  for (uint32_t i = 0; i < nargs; i++) root(&M.X[i]);
  if (M.wake) root(&M.wake);
  for (uint32_t i = 0; i < M.nglobals; i++) root(&M.globals[i]);
  walk(M.E, M.CP);

  static W *nt; static size_t ntcap; size_t ntn = 0, tr = M.tr;
  if (M.tr + 2 > ntcap) { ntcap = M.tr * 2 + 64; nt = xrealloc(nt, ntcap * 8); }
  for (Choice *c = M.B; c; c = c->prev) {
    while (tr > c->tr) {
      W e = M.TR0[--tr]; W *p = PTR(e);
      if (TAG(e) == 0) {
        if (inheap(p) && !marked(p)) { *p = MK(p, REF); continue; }
        nt[ntn++] = e;
      } else {
        W old = M.TR0[--tr];
        if (inheap(p) && !marked(p)) { *p = old; continue; }
        mark(old); nt[ntn++] = e; nt[ntn++] = old;
      }
    }
    c->tr = ntn;          /* entries above this choice, fixed below */
    for (uint32_t i = 0; i < c->nargs; i++) root(&c->a[i]);
    walk(c->E, c->cp);
  }
  while (tr) {
    W e = M.TR0[--tr];
    if (TAG(e) == 0) nt[ntn++] = e; else { W old = M.TR0[--tr]; if (inheap(PTR(e)) && !marked(PTR(e))) continue; mark(old); nt[ntn++] = e; nt[ntn++] = old; }
  }

  size_t total = 0;
  for (size_t i = 0; i < nw; i++) { cnt[i] = total; total += (size_t)__builtin_popcountll(bits[i]); }
  if (dup_roots) {
    qsort(roots, nroots, sizeof *roots, cmp_ptr); size_t k = 0;
    for (size_t i = 0; i < nroots; i++) if (!k || roots[k - 1] != roots[i]) roots[k++] = roots[i];
    nroots = k;
  }
  for (size_t i = 0; i < nroots; i++) *roots[i] = fix(*roots[i]);
  for (Choice *c = M.B; c; c = c->prev) { c->H = fwd(c->H); c->tr = ntn - c->tr; }
  /* Rebuild the trail bottom up from the reversed copy. */
  M.tr = ntn;
  for (size_t i = 0; i < ntn; i++) {
    W e = nt[i];
    if (TAG(e) == 1) { W old = nt[i + 1]; M.TR0[ntn - 1 - i] = inheap(PTR(e)) ? MK(fwd(PTR(e)), 1) : e; M.TR0[ntn - 2 - i] = fix(old); i++; }
    else M.TR0[ntn - 1 - i] = inheap(PTR(e)) ? (W)(uintptr_t)fwd(PTR(e)) : e;
  }
  /* Slide. */
  W *dst = M.hbase + 2;
  for (size_t w = 0; w < nw; w++) {
    uint64_t b = bits[w]; if (w == 0) b &= ~(uint64_t)3;
    while (b) {
      size_t i = w * 64 + (size_t)__builtin_ctzll(b); b &= b - 1; W v = M.hbase[i];
      if (TAG(v) == HDR) {
        if (IS_FUN(v)) { *dst++ = v; continue; }
        size_t k = BOXN(v); memmove(dst, M.hbase + i, (k + 1) * 8); dst += k + 1;
        size_t next = i + k + 1;         /* skip the raw payload bits */
        while (w < next / 64) { w++; b = bits[w]; }
        b = next % 64 ? bits[w] & ~(((uint64_t)1 << (next % 64)) - 1) : bits[w];
        continue;
      }
      *dst++ = fix(v);
    }
  }
  M.gcs++; M.gc_cells += n; M.gc_kept += (size_t)(dst - M.hbase);
  M.H = dst; M.HB = M.B ? M.B->H : M.hbase;
  size_t live = (size_t)(dst - M.hbase);
  size_t lim = live * 2 + ((size_t)1 << 20), max = (size_t)(M.hmax - M.hbase);
  if (lim > max / 8 * 7) lim = live + (max - live) / 2;
  M.hgc = M.hbase + lim; M.hlim = M.gc_stress ? M.hbase : M.hgc;
  M.gc_time += (double)(clock() - t0) / CLOCKS_PER_SEC;
  if (live > max / 10 * 9) resource_error("heap");
}
