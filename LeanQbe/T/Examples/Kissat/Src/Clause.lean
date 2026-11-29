/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
meta import LeanQbe.T.Examples.Kissat.Src.Header

/-!
# Kissat C0 Clause Creation (Large, Binary & Unit) (`Src/Clause.lean`)

Mirrors upstream `kissat/src/clause.c` (`4` live functions, DAG level `L2`):
- `kissat_new_clause` (R4: `kissat_new_clause`)
- `kissat_new_binary_clause_impl` (R4: `kissat_new_binary_clause_impl`)
- `kissat_new_binary_clause` (R4: `kissat_new_binary_clause`)
- `kissat_assign_unit` (R4: `kissat_assign_unit`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Clause

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! clause "
#include \"kissat_internal.h\"

extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_pop_watch(FullHdr *h, u32 lit, u32 cnt);
extern u64 kissat_allocate_clause(FullHdr *h, u32 sz, u32 glue, bool red);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern bool kissat_has_binary(FullHdr *h, u32 a, u32 b);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);

u64 kissat_new_clause(FullHdr *h, u32 len, u32 glue, bool red) {
  u32 *tmp = (u32 *)h->tmp_lits;
  if (len == 2u) {
    u32 b0 = (tmp[1] & PW_LIT_MASK) | PW_BIN_FLAG;
    u32 b1 = (tmp[0] & PW_LIT_MASK) | PW_BIN_FLAG;
    if (!kissat_push_watch(h, tmp[0], b0, 0u, 1u)) { return 0xFFFFFFFFULL; }
    if (!kissat_push_watch(h, tmp[1], b1, 0u, 1u)) {
      kissat_pop_watch(h, tmp[0], 1u);
      return 0xFFFFFFFFULL;
    }
    u32 *fl_b = (u32 *)h->flags;
    u32 v0 = tmp[0] >> 1; u32 v1 = tmp[1] >> 1;
    fl_b[v0] = fl_b[v0] | 8u | 16u | (((tmp[0] & 1u) != 0u) ? 64u : 32u);
    fl_b[v1] = fl_b[v1] | 8u | 16u | (((tmp[1] & 1u) != 0u) ? 64u : 32u);
    h->num_binary = h->num_binary + 1ULL;
    return 0xFFFFFFFEULL;
  }
  if (len < 3u) { return 0xFFFFFFFFULL; }
  u64 cref = kissat_allocate_clause(h, len, glue, red);
  if (cref == 0xFFFFFFFFULL) { return 0xFFFFFFFFULL; }
  u32 *ar = (u32 *)h->arena;
  u32 i = 0u;
  while (i < len) { ar[cref + 3ULL + (u64)i] = tmp[i]; i = i + 1u; }
  if (!kissat_push_watch(h, tmp[0], tmp[1] & PW_LIT_MASK, (u32)cref, 2u)) {
    h->arena_len = cref;
    return 0xFFFFFFFFULL;
  }
  if (!kissat_push_watch(h, tmp[1], tmp[0] & PW_LIT_MASK, (u32)cref, 2u)) {
    kissat_pop_watch(h, tmp[0], 2u);
    h->arena_len = cref;
    return 0xFFFFFFFFULL;
  }
  if (red) {
    h->num_redundant = h->num_redundant + 1ULL;
    if (h->first_reducible == 0xFFFFFFFFULL) { h->first_reducible = cref; }
  } else {
    h->num_irred = h->num_irred + 1ULL;
  }
  return cref;
}

u64 kissat_new_binary_clause_impl(FullHdr *h, u32 a, u32 b) {
  u64 nlits = h->cur_vars << 1;
  if ((u64)a >= nlits || (u64)b >= nlits || a == (b ^ 1u)) { return 0ULL; }
  i8 *vals = (i8 *)h->values;
  if (vals[a] > (i8)0 || vals[b] > (i8)0) { return 0ULL; }
  if (vals[a] < (i8)0 && vals[b] < (i8)0) { h->inconsistent = 1ULL; return 20ULL; }
  if (vals[a] < (i8)0 || a == b) { kissat_assign_at_level(h, b, 0xFFFFFFFFu, 0u); return 1ULL; }
  if (vals[b] < (i8)0) { kissat_assign_at_level(h, a, 0xFFFFFFFFu, 0u); return 1ULL; }
  if (kissat_has_binary(h, a, b)) { return 0ULL; }
  u32 b0 = (b & PW_LIT_MASK) | PW_BIN_FLAG;
  u32 b1 = (a & PW_LIT_MASK) | PW_BIN_FLAG;
  if (!kissat_push_watch(h, a, b0, 0u, 1u) || !kissat_push_watch(h, b, b1, 0u, 1u)) {
    h->oom = 1ULL; return 2ULL;
  }
  u32 *fl = (u32 *)h->flags;
  u32 va = a >> 1; u32 vb = b >> 1;
  u32 addf = FL_TRANS | FL_BONE0 | FL_BONE1 | FL_SUBSUME | FL_ELIM_C;
  fl[va] = fl[va] | addf | (((a & 1u) != 0u) ? 64u : 32u);
  fl[vb] = fl[vb] | addf | (((b & 1u) != 0u) ? 64u : 32u);
  h->num_binary = h->num_binary + 1ULL;
  return 1ULL;
}

u64 kissat_new_binary_clause(FullHdr *h, u32 a, u32 b) {
  return kissat_new_binary_clause_impl(h, a, b);
}

bool kissat_assign_unit(FullHdr *h, u32 lit) {
  if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
  if ((u64)(lit >> 1) >= h->cur_vars) { return false; }
  i8 *vals = (i8 *)h->values;
  if (vals[lit] > (i8)0) { return true; }
  if (vals[lit] < (i8)0) { h->inconsistent = 1ULL; return false; }
  kissat_assign_at_level(h, lit, 0xFFFFFFFFu, 0u);
  return true;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Clause
