/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Pure-GPR Extended C0 `#validMap2D` Certificate Verifier (`BRep/Query/Src/ValidMap2DCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready), zero `malloc`, zero `BiPool`,
zero recursion, `<= 6` GPR args/fn Extended C0 verifier for certified 2D cylindrical cell
decompositions (`ValidMap2DCert`):
* `Vm2dFiberRec` (32 B, LP64 ABI-locked): vertical `u`-slab `[u_lo, u_hi]` with interior
  sample `u_sample` and certified projection-barrier non-vanishing flag `proj_nonzero`.
* `Vm2dCellRec` (48 B, LP64 ABI-locked): 2D cell `[u_lo, u_hi] × [v_lo, v_hi]` with
  interior sample `(u_sample, v_sample)`, parent `fiber_idx`, `status ∈ {0, 1}`,
  `sample_valid == status`, and certified barrier non-vanishing flag `barriers_nonzero`.
* Three pure-GPR functions returning `1ULL` (pass) or `0ULL` (reject):
  1. `bq_check_vm2d_cell_bounds`: single-cell strict bounds, sample enclosure, status,
     and barrier non-vanishing verifier (1 GPR arg).
  2. `bq_check_vm2d_fiber_partition`: contiguous strict ascending vertical-slab partition
     verifier over `[dom_u_lo, dom_u_hi]` (4 GPR args).
  3. `bq_check_vm2d_cover_all`: full 2D cylindrical cell-cover verifier calling
     `bq_check_vm2d_cell_bounds`, checking `fiber_idx` slab alignment and strict contiguous
     ascending `v` partitions of `[dom_v_lo, dom_v_hi]` across every fiber (6 GPR args).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Src.ValidMap2DCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "valid_map_2d_cert_types.h" "
#ifndef LEANQBE_VALID_MAP_2D_CERT_TYPES_H
#define LEANQBE_VALID_MAP_2D_CERT_TYPES_H

#include \"brep_types.h\"

/* 32-byte vertical u-slab descriptor (LP64 ABI locked, 8 x u32). */
typedef struct {
  u32 u_lo;         /* offset 0:  slab lower u order-key */
  u32 u_hi;         /* offset 4:  slab upper u order-key */
  u32 u_sample;     /* offset 8:  interior sample u order-key */
  u32 proj_nonzero; /* offset 12: 1 iff projBarriers nonzero on (u_lo, u_hi) */
  u32 pad0;         /* offset 16 */
  u32 pad1;         /* offset 20 */
  u32 pad2;         /* offset 24 */
  u32 pad3;         /* offset 28 */
} Vm2dFiberRec;

_Static_assert(sizeof(Vm2dFiberRec) == 32, \"Vm2dFiberRec must be 32 bytes\");
_Static_assert(offsetof(Vm2dFiberRec, u_lo) == 0, \"Vm2dFiberRec.u_lo offset\");
_Static_assert(offsetof(Vm2dFiberRec, u_hi) == 4, \"Vm2dFiberRec.u_hi offset\");
_Static_assert(offsetof(Vm2dFiberRec, u_sample) == 8, \"Vm2dFiberRec.u_sample offset\");
_Static_assert(offsetof(Vm2dFiberRec, proj_nonzero) == 12, \"Vm2dFiberRec.proj_nonzero offset\");

/* 48-byte 2D cylindrical cell descriptor (LP64 ABI locked, 12 x u32). */
typedef struct {
  u32 u_lo;             /* offset 0:  cell lower u order-key */
  u32 u_hi;             /* offset 4:  cell upper u order-key */
  u32 v_lo;             /* offset 8:  cell lower v order-key */
  u32 v_hi;             /* offset 12: cell upper v order-key */
  u32 u_sample;         /* offset 16: interior sample u order-key */
  u32 v_sample;         /* offset 20: interior sample v order-key */
  u32 fiber_idx;        /* offset 24: parent vertical fiber index < n_fibers */
  u32 status;           /* offset 28: certified validity bit in {0, 1} */
  u32 sample_valid;     /* offset 32: exact sample evaluation bit (must equal status) */
  u32 barriers_nonzero; /* offset 36: 1 iff all 2D barriers nonzero on cell interior */
  u32 pad0;             /* offset 40 */
  u32 pad1;             /* offset 44 */
} Vm2dCellRec;

_Static_assert(sizeof(Vm2dCellRec) == 48, \"Vm2dCellRec must be 48 bytes\");
_Static_assert(offsetof(Vm2dCellRec, u_lo) == 0, \"Vm2dCellRec.u_lo offset\");
_Static_assert(offsetof(Vm2dCellRec, u_hi) == 4, \"Vm2dCellRec.u_hi offset\");
_Static_assert(offsetof(Vm2dCellRec, v_lo) == 8, \"Vm2dCellRec.v_lo offset\");
_Static_assert(offsetof(Vm2dCellRec, v_hi) == 12, \"Vm2dCellRec.v_hi offset\");
_Static_assert(offsetof(Vm2dCellRec, u_sample) == 16, \"Vm2dCellRec.u_sample offset\");
_Static_assert(offsetof(Vm2dCellRec, v_sample) == 20, \"Vm2dCellRec.v_sample offset\");
_Static_assert(offsetof(Vm2dCellRec, fiber_idx) == 24, \"Vm2dCellRec.fiber_idx offset\");
_Static_assert(offsetof(Vm2dCellRec, status) == 28, \"Vm2dCellRec.status offset\");
_Static_assert(offsetof(Vm2dCellRec, sample_valid) == 32, \"Vm2dCellRec.sample_valid offset\");
_Static_assert(offsetof(Vm2dCellRec, barriers_nonzero) == 36, \"Vm2dCellRec.barriers_nonzero\");

#endif
"

brep_c0! validMap2DCert "
#include \"valid_map_2d_cert_types.h\"

/* 1. Single 2D cell strict bounds, interior sample, status & barrier check (1 GPR arg).
 * Returns 1ULL on pass, 0ULL on reject. */
u64 bq_check_vm2d_cell_bounds(const Vm2dCellRec *cell) {
  u64 u_lo = (u64)cell->u_lo;
  u64 u_hi = (u64)cell->u_hi;
  u64 v_lo = (u64)cell->v_lo;
  u64 v_hi = (u64)cell->v_hi;
  u64 u_s  = (u64)cell->u_sample;
  u64 v_s  = (u64)cell->v_sample;
  u64 st   = (u64)cell->status;
  u64 sv   = (u64)cell->sample_valid;
  u64 bnz  = (u64)cell->barriers_nonzero;
  if (u_lo >= u_hi || v_lo >= v_hi) {
    return 0ULL;
  }
  if (u_lo >= u_s || u_s >= u_hi) {
    return 0ULL;
  }
  if (v_lo >= v_s || v_s >= v_hi) {
    return 0ULL;
  }
  if (st > 1ULL || sv != st || bnz != 1ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* 2. Strict contiguous ascending vertical-slab partition verifier over [dom_u_lo, dom_u_hi].
 * Returns 1ULL on pass, 0ULL on reject (4 GPR args). */
u64 bq_check_vm2d_fiber_partition(const Vm2dFiberRec *fibers, u64 n_fibers,
                                  u64 dom_u_lo, u64 dom_u_hi) {
  if (n_fibers == 0ULL || dom_u_lo >= dom_u_hi) {
    return 0ULL;
  }
  u64 cur_u = dom_u_lo;
  u64 i = 0ULL;
  while (i < n_fibers) {
    u64 f_lo  = (u64)fibers[i].u_lo;
    u64 f_hi  = (u64)fibers[i].u_hi;
    u64 f_s   = (u64)fibers[i].u_sample;
    u64 pnz   = (u64)fibers[i].proj_nonzero;
    if (f_lo != cur_u) {
      return 0ULL;
    }
    if (f_lo >= f_hi) {
      return 0ULL;
    }
    if (f_lo >= f_s || f_s >= f_hi) {
      return 0ULL;
    }
    if (pnz != 1ULL) {
      return 0ULL;
    }
    cur_u = f_hi;
    i = i + 1ULL;
  }
  if (cur_u != dom_u_hi) {
    return 0ULL;
  }
  return 1ULL;
}

/* 3. Full 2D cylindrical cell-cover verifier over fibers[0..n_fibers) and cells[0..n_cells).
 * Cells must be grouped by ascending fiber_idx = 0..n_fibers-1, with each fiber forming a
 * strict contiguous ascending v partition of [dom_v_lo, dom_v_hi]. Returns 1ULL/0ULL (6 args). */
u64 bq_check_vm2d_cover_all(const Vm2dFiberRec *fibers, u64 n_fibers,
                            const Vm2dCellRec *cells, u64 n_cells,
                            u64 dom_v_lo, u64 dom_v_hi) {
  if (n_fibers == 0ULL || n_cells == 0ULL || dom_v_lo >= dom_v_hi) {
    return 0ULL;
  }
  u64 cur_f = 0ULL;
  u64 cur_v = dom_v_lo;
  u64 i = 0ULL;
  while (i < n_cells) {
    if (bq_check_vm2d_cell_bounds(cells + i) != 1ULL) {
      return 0ULL;
    }
    u64 fidx = (u64)cells[i].fiber_idx;
    if (fidx != cur_f) {
      if (cur_v != dom_v_hi) {
        return 0ULL;
      }
      u64 next_f = cur_f + 1ULL;
      if (fidx != next_f || next_f >= n_fibers) {
        return 0ULL;
      }
      cur_f = next_f;
      cur_v = dom_v_lo;
    }
    u64 cu_lo = (u64)cells[i].u_lo;
    u64 cu_hi = (u64)cells[i].u_hi;
    u64 fu_lo = (u64)fibers[cur_f].u_lo;
    u64 fu_hi = (u64)fibers[cur_f].u_hi;
    if (cu_lo != fu_lo || cu_hi != fu_hi) {
      return 0ULL;
    }
    u64 cv_lo = (u64)cells[i].v_lo;
    u64 cv_hi = (u64)cells[i].v_hi;
    if (cv_lo != cur_v) {
      return 0ULL;
    }
    cur_v = cv_hi;
    i = i + 1ULL;
  }
  if (cur_f + 1ULL != n_fibers || cur_v != dom_v_hi) {
    return 0ULL;
  }
  return 1ULL;
}
"

def validMap2DCertMod : Module :=
  { fns := validMap2DCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Query.Src.ValidMap2DCert
