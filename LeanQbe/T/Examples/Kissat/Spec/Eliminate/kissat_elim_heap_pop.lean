/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_elim_heap_pop`
(`Spec.Eliminate.kissat_elim_heap_pop`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array specification of `kissat_elim_heap_pop(h, hlen)`:
pops the maximum-priority variable from `work_stk1` (keyed by `sim_sig`) and sifts the replacement
down, updating only `work_stk1` while preserving its length `2 * h.max_vars`. -/
@[expose] def elimHeapPopSpec : Spec [i64, i64] [i32] :=
  fun (hp, _hlen, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop),
      ElimHeapOk h ws1 ss ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m' →
        Q (r, ()) m'

theorem elimHeapPopSpec_xfree : Spec.XFree elimHeapPopSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
