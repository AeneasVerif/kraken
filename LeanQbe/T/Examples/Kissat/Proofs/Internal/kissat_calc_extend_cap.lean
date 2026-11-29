/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_calc_extend_cap` (`Proofs.Internal.kissat_calc_extend_cap`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_calc_extend_cap`. -/
public theorem kissat_calc_extend_cap_wp (Γ : Env) :
    ∀ a m Q X, kissatCalcExtendCapSpec a m Q X →
      Func.wp Γ kissat_calc_extend_cap_body a m Q X := by
  rintro ⟨rem, ⟨⟩⟩ m Q X hQ
  sym =>
    fsteps_nogrp
    · ftactic => decide
    · ftactic => intro _; rfl
    · ftactic => simp
    · ftactic =>
        refine wp_join_group (ts := [i64])
          (fun (cand, ()) m0 => m0 = m ∧ cand.toNat ≤ 4194304 ∧ 4 * cand.toNat ≤ rem.toNat / 8)
          ?_ ?_
        · rintro _ ⟨cand, ⟨⟩⟩ m0 ⟨rfl, hle, h4⟩
          sym =>
            fsteps
            · ftactic => have := bv64_and_not1_le cand; omega
            · ftactic => intro h; bv_omega
            · ftactic => have := bv64_and_not1_le cand; omega
        · intro _ hJ
          have hs5 : (rem >>> OfNat.ofNat 5).toNat = rem.toNat / 32 := by
            rw [bv64_ushr_eq 5 rem, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem.toNat / 32 < 2 ^ 64)]
          sym =>
            fsteps
            · ftactic => exact ⟨rfl, by decide, by bv_omega⟩
            · ftactic =>
                have hle : (rem >>> OfNat.ofNat 5).toNat ≤ 4194304 := by bv_omega
                exact ⟨rfl, hle, by rw [hs5] at hle ⊢; omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal