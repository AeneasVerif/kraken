/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_scratch_cap
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_calc_scratch_cap` (`Proofs.Internal.kissat_calc_scratch_cap`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_calc_scratch_cap`. -/
public theorem kissat_calc_scratch_cap_wp (Γ : Env) :
    ∀ a m Q X, kissatCalcScratchCapSpec a m Q X →
      Func.wp Γ kissat_calc_scratch_cap_body a m Q X := by
  rintro ⟨rem, ⟨⟩⟩ m Q X hQ
  sym =>
    fsteps_nogrp
    · ftactic => decide
    · ftactic => intro _; rfl
    · ftactic => simp
    · ftactic =>
        refine wp_join_group (ts := [i64])
          (fun (cand, ()) m0 => m0 = m ∧ 4 * cand.toNat ≤ rem.toNat / 4) ?_ ?_
        · rintro _ ⟨cand, ⟨⟩⟩ m0 ⟨rfl, h4⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64])
                (fun (cand', ()) m1 =>
                  m1 = m0 ∧ cand'.toNat ≤ 67108864 ∧ 4 * cand'.toNat ≤ rem.toNat / 4) ?_ ?_
              · rintro _ ⟨cand', ⟨⟩⟩ m1 ⟨rfl, hle, h4'⟩
                sym =>
                  fsteps
                  · ftactic => have := bv64_and_not1_le cand'; omega
                  · ftactic => intro h; bv_omega
                  · ftactic => have := bv64_and_not1_le cand'; omega
              · intro _ hJc
                sym =>
                  fsteps
                  · ftactic => exact ⟨rfl, by decide, by bv_omega⟩
                  · ftactic => exact ⟨rfl, by bv_omega, h4⟩
        · intro _ hJb
          have hs4 : (rem >>> OfNat.ofNat 4).toNat = rem.toNat / 16 := by
            rw [bv64_ushr_eq 4 rem, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem.toNat / 16 < 2 ^ 64)]
          have hs5 : (rem >>> OfNat.ofNat 5).toNat = rem.toNat / 32 := by
            rw [bv64_ushr_eq 5 rem, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem.toNat / 32 < 2 ^ 64)]
          sym =>
            fsteps
            · ftactic => exact ⟨rfl, by rw [hs4]; omega⟩
            · ftactic => exact ⟨rfl, by rw [hs5]; omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal