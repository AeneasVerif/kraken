/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc WP Proof of `kissat_def_kitten_max_vars`
(`Proofs.Definition.kissat_def_kitten_max_vars`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- FrameCalc WP soundness proof of `kissat_def_kitten_max_vars` against
`defKittenMaxVarsSpec`. -/
public theorem kissat_def_kitten_max_vars_wp (Γ : Env) :
    ∀ a m Q X, defKittenMaxVarsSpec a m Q X →
      Func.wp Γ kissat_def_kitten_max_vars_body a m Q X := by
  rintro ⟨cap, ⟨⟩⟩ m Q X hQ
  unfold defKittenMaxVarsSpec at hQ
  have heq := fidK6MaxV_bv64_eq (cap := cap.toNat) cap.isLt
  have hcap : BitVec.ofNat 64 cap.toNat = cap := BitVec.eq_of_toNat_eq (by simp)
  dsimp at heq; rw [hcap] at heq
  unfold Func.wp kissat_def_kitten_max_vars_body
  sym =>
    fsteps
    · ftactic =>
        have hlt : cap < 16384#64 := by assumption
        simp only [hlt, ↓reduceIte] at heq
        simpa [← heq] using hQ
    · ftactic =>
        have hge1 : ¬ cap < 16384#64 := by intro h; exact absurd h (by assumption)
        have hge512 : 524288#64 ≤ cap := by
          change (524288#64).toNat ≤ cap.toNat; bv_alg
        simp only [hge1, hge512, ↓reduceIte] at heq
        simpa [← heq] using hQ
    · ftactic =>
        have hge1 : ¬ cap < 16384#64 := by intro h; exact absurd h (by assumption)
        have hlt512 : ¬ 524288#64 ≤ cap := by intro h; exact absurd h (by assumption)
        have hr1 : ((cap - 4224#64) / 64#64 &&& 0xFFFFFFFFFFFFFFC0#64) < 256#64 := by assumption
        simp only [hge1, hlt512, hr1, ↓reduceIte] at heq
        simpa [← heq] using hQ
    · ftactic =>
        have hge1 : ¬ cap < 16384#64 := by intro h; exact absurd h (by assumption)
        have hlt512 : ¬ 524288#64 ≤ cap := by intro h; exact absurd h (by assumption)
        have hr1 : ¬ ((cap - 4224#64) / 64#64 &&& 0xFFFFFFFFFFFFFFC0#64) < 256#64 := by
          intro h; exact absurd h (by assumption)
        have hr2 : 8192#64 < ((cap - 4224#64) / 64#64 &&& 0xFFFFFFFFFFFFFFC0#64) := by assumption
        simp only [hge1, hlt512, hr1, hr2, ↓reduceIte] at heq
        simpa [← heq] using hQ
    · ftactic =>
        have hge1 : ¬ cap < 16384#64 := by intro h; exact absurd h (by assumption)
        have hlt512 : ¬ 524288#64 ≤ cap := by intro h; exact absurd h (by assumption)
        have hr1 : ¬ ((cap - 4224#64) / 64#64 &&& 0xFFFFFFFFFFFFFFC0#64) < 256#64 := by
          intro h; exact absurd h (by assumption)
        have hr2 : ¬ 8192#64 < ((cap - 4224#64) / 64#64 &&& 0xFFFFFFFFFFFFFFC0#64) := by
          intro h; exact absurd h (by assumption)
        simp only [hge1, hlt512, hr1, hr2, ↓reduceIte] at heq
        simpa [← heq] using hQ

end LeanQbe.T.Examples.Kissat.Proofs.Definition
