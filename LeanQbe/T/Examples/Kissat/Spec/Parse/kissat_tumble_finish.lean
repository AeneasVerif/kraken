/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base

/-!
# Specification of `kissat_tumble_finish` (`Spec.Parse.kissat_tumble_finish`)

Small-footprint `TumbleFinishMem` contract (`2` arrays, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint contract for `kissat_tumble_finish(h)`: when `d.mv < extend_cap`, records
the inverse tumble permutation block in `extend_stk`, resets `frame_dec[0 ..< mv)` to `0xFFFFFFFF`,
and sets `extend_len := d.mv + 1`; otherwise a no-op. -/
@[expose] def tumbleFinishSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      TumbleFinishBounds h ∧ ArrLensOk h tumbleFinishArrs vs ∧
      (TumbleFinishMem hp h vs ⋆ R) m ∧
      ∀ (elen' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := h.set_extend_len elen'
        ArrLensOk h' tumbleFinishArrs vs' →
        (h.d.mv.toNat < h.extend_cap.toNat → elen' = h.d.mv + 1#64) →
        (¬ h.d.mv.toNat < h.extend_cap.toNat → elen' = h.extend_len ∧ vs' = vs) →
        (TumbleFinishMem hp h' vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Parse
