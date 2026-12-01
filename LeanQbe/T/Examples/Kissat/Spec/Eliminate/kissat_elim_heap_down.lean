/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_elim_heap_down`
(`Spec.Eliminate.kissat_elim_heap_down`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array specification of `kissat_elim_heap_down(h, hlen, v)`:
sifts variable `v` downward in the BVE max-heap stored in `work_stk1` (keyed by `sim_sig`),
updating only `work_stk1` while preserving its length `2 * h.max_vars`. -/
@[expose] def elimHeapDownSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop),
      ElimHeapOk h ws1 ss ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m' →
        Q () m'

theorem elimHeapDownSpec_xfree : Spec.XFree elimHeapDownSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
