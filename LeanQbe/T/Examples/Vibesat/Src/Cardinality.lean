/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Vibesat Root AMO-Clique / Pigeonhole Cardinality Refuter (`Vibesat.Src.Cardinality`)

Exact root-level (`cur_level == 0`) AMO-clique / pigeonhole cardinality refuter (`P4 VIBESAT-CARD`):
- `vibesat_card_uf_find`: union-find root finder with iterative two-pass path compression.
- `vibesat_card_refute`: builds connected components of active unassigned negative-binary
  watches `(¬u ∨ ¬v)` (`u ≠ v`), verifies exact clique degree `deg[u] == csz[r] - 1` per
  component to certify at-most-one (`AMO`) holes, and scans active irreducible non-satisfied
  arena clauses for pairwise-disjoint positive pigeon clauses; if `pigeons > holes`, sets
  `h->inconsistent = 1ULL` and returns `20ULL`, otherwise returns `1ULL`.

Uses only scratch arrays (`work_stk1`, `work_stk2`, `wsort`, `tarjan_reach`), leaving `mark`,
`lit_mark`, `tarjan_mark`, and all core CDCL arrays untouched.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Src.Cardinality

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! (postlude := false) cardinality "
#include \"kissat_internal.h\"

extern u32 kissat_arena_next(FullHdr *h, u32 cref);

u32 vibesat_card_uf_find(u32 *par, u32 x) {
  u32 r = x;
  while (par[r] != r) { r = par[r]; }
  while (par[x] != r) {
    u32 nx = par[x];
    par[x] = r;
    x = nx;
  }
  return r;
}

u64 vibesat_card_refute(FullHdr *h) {
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->cur_level != 0ULL || h->unassigned == 0ULL) { return 1ULL; }
  if (h->num_binary == 0ULL) { return 1ULL; }
  u64 cv = h->cur_vars;
  if (cv < 2ULL || cv > h->max_vars) { return 1ULL; }
  u64 nlits = cv << 1;
  i8 *vals = (i8 *)h->values;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *par = (u32 *)h->work_stk1;
  u32 *csz = (u32 *)h->work_stk2;
  u32 *deg = (u32 *)h->wsort;
  u32 *seen = (u32 *)h->tarjan_reach;
  u32 *pused = seen + cv;

  u64 vi = 0ULL;
  while (vi < cv) {
    par[vi] = 0xFFFFFFFFu;
    csz[vi] = 0u;
    deg[vi] = 0u;
    seen[vi] = 0xFFFFFFFFu;
    pused[vi] = 0u;
    vi = vi + 1ULL;
  }

  bool any_edge = false;
  u64 u = 0ULL;
  while (u < cv) {
    u64 nl = (u << 1) | 1ULL;
    if (vals[nl] == (i8)0) {
      u64 off = (u64)wvec[nl << 1];
      u64 wsz = (u64)wvec[(nl << 1) + 1ULL];
      if (off <= h->wlen && wsz <= h->wlen - off) {
        u64 p = off;
        u64 end = off + wsz;
        while (p < end) {
          u32 w0 = wstk[p];
          if ((w0 & PW_BIN_FLAG) != 0u) {
            u64 l1 = (u64)(w0 & PW_LIT_MASK);
            if (l1 < nlits && (l1 & 1ULL) != 0ULL && vals[l1] == (i8)0) {
              u32 v = (u32)(l1 >> 1);
              if ((u64)v != u) {
                any_edge = true;
                if (seen[v] != (u32)u) {
                  seen[v] = (u32)u;
                  deg[u] = deg[u] + 1u;
                }
                if (par[u] == 0xFFFFFFFFu) { par[u] = (u32)u; csz[u] = 1u; }
                if (par[v] == 0xFFFFFFFFu) { par[v] = v; csz[v] = 1u; }
                u32 ra = vibesat_card_uf_find(par, (u32)u);
                u32 rb = vibesat_card_uf_find(par, v);
                if (ra != rb) {
                  if (csz[ra] < csz[rb]) { u32 tmp = ra; ra = rb; rb = tmp; }
                  par[rb] = ra;
                  csz[ra] = csz[ra] + csz[rb];
                }
              }
            }
            p = p + 1ULL;
          } else {
            p = p + 2ULL;
          }
        }
      }
    }
    u = u + 1ULL;
  }
  if (!any_edge) { return 1ULL; }

  u = 0ULL;
  while (u < cv) {
    if (par[u] != 0xFFFFFFFFu) {
      u32 r = vibesat_card_uf_find(par, (u32)u);
      par[u] = r;
      if (csz[r] > 0u && deg[u] != csz[r] - 1u) { csz[r] = 0u; }
    }
    u = u + 1ULL;
  }

  u64 holes = 0ULL;
  u = 0ULL;
  while (u < cv) {
    if (par[u] == (u32)u && csz[u] >= 2u) { holes = holes + 1ULL; }
    u = u + 1ULL;
  }
  if (holes == 0ULL) { return 1ULL; }

  u64 pigeons = 0ULL;
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 cref = 0ULL;
  while (cref + 3ULL <= alen) {
    u32 hdr = ar[cref];
    u32 sz = ar[cref + 2ULL];
    u64 nxt = (u64)kissat_arena_next(h, (u32)cref);
    if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 2u && cref + 3ULL + (u64)sz <= alen) {
      bool ok = true;
      u32 unass_pos = 0u;
      u32 j = 0u;
      while (j < sz) {
        u32 lit = ar[cref + 3ULL + (u64)j];
        if ((u64)lit >= nlits) { ok = false; break; }
        i8 lv = vals[lit];
        if (lv > (i8)0) { ok = false; break; }
        if (lv == (i8)0) {
          if ((lit & 1u) != 0u) { ok = false; break; }
          u32 v = lit >> 1;
          u32 r = par[v];
          if (r == 0xFFFFFFFFu || csz[r] < 2u || pused[v] != 0u) { ok = false; break; }
          unass_pos = unass_pos + 1u;
        }
        j = j + 1u;
      }
      if (ok && unass_pos >= 1u) {
        j = 0u;
        while (j < sz) {
          u32 lit = ar[cref + 3ULL + (u64)j];
          if (vals[lit] == (i8)0) { pused[lit >> 1] = 1u; }
          j = j + 1u;
        }
        pigeons = pigeons + 1ULL;
        if (pigeons > holes) {
          h->inconsistent = 1ULL;
          return 20ULL;
        }
      }
    }
    if (nxt <= cref) { break; }
    cref = nxt;
  }
  return 1ULL;
}
"

end

public section

kissat_src_postlude! cardinality

end

end LeanQbe.T.Examples.Vibesat.Src.Cardinality
