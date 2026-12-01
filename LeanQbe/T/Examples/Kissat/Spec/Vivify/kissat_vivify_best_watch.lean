/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_best_watch` (`Spec.Vivify.kissat_vivify_best_watch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) specification of `kissat_vivify_best_watch(h, olen)`:
permutes `work_stk2[0 ..< olen)` in place to bring the two highest-rank watch literals to
slots `0, 1`. -/
@[expose] def vivBestWatchSpec : Spec [i64, i32] [] :=
  fun (hp, olen, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      olen.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivBestWatchArrs vs ∧
      (∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivBestWatchArrs vs ⋆ R) m ∧
      ∀ (ws2' : List (BitVec 32)) (m' : Mem 64),
        ws2'.length = 2 * h.max_vars.toNat →
        (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h vivBestWatchArrs { vs with work_stk2 := ws2' } ⋆ R) m' →
        Q () m'

theorem vivBestWatchSpec_xfree : Spec.XFree vivBestWatchSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
