/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof for `kitten_max_vars` (`Proofs.Kitten.kitten_max_vars`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem bv64_and_not63 (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFC0#64).toNat = x.toNat / 64 * 64 := by
  have heq : x &&& 0xFFFFFFFFFFFFFFC0#64 = (x >>> (6 : Nat)) <<< (6 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h6 : i < 6
    · have hf : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = false := by revert i hi h6; decide
      simp [h6, hf]
    · have ht : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = true := by
        have hge : 6 ≤ i := by omega
        revert i hi h6 hge; decide
      simp [h6, ht]; rw [Nat.add_sub_cancel' (by omega)]
  rw [heq]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mod_eq_of_lt (by omega)]

private theorem kittenMaxVars_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 24576#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 512#64 then 512#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (kittenMaxVars cap) := by
  dsimp only; unfold kittenMaxVars kittenMinScr kittenMaxVCap
  by_cases h1 : cap < 24576
  · have hb1 : BitVec.ofNat 64 cap < 24576#64 := by
      change (BitVec.ofNat 64 cap).toNat < (24576#64).toNat; bv_omega
    simp [h1, hb1]
  · have hb1 : ¬ BitVec.ofNat 64 cap < 24576#64 := by
      change ¬ (BitVec.ofNat 64 cap).toNat < (24576#64).toNat; bv_omega
    simp only [h1, hb1, ↓reduceIte]
    by_cases h2 : 524288 ≤ cap
    · have hb2 : 524288#64 ≤ BitVec.ofNat 64 cap := by
        change (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp [h2, hb2]
    · have hb2 : ¬ 524288#64 ≤ BitVec.ofNat 64 cap := by
        change ¬ (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp only [h2, hb2, ↓reduceIte]
      have hsub : (BitVec.ofNat 64 cap - 1312#64).toNat = cap - 1312 := by bv_omega
      have hdiv : ((BitVec.ofNat 64 cap - 1312#64) / 45#64).toNat = (cap - 1312) / 45 := by
        rw [BitVec.toNat_udiv, hsub]; rfl
      have hraw :
          (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat =
            ((cap - 1312) / 45) / 64 * 64 := by
        rw [bv64_and_not63, hdiv]
      apply BitVec.eq_of_toNat_eq
      by_cases hr1 : ((cap - 1312) / 45) / 64 * 64 < 512
      · have hb :
            (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 512#64 := by
          change
            (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat < 512
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        rw [show max 512 (min 8192 (((cap - 1312) / 45) / 64 * 64)) = 512 by omega]
      · have hb :
            ¬ (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 512#64 := by
          change
            ¬ (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat < 512
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        by_cases hr2 : 8192 < ((cap - 1312) / 45) / 64 * 64
        · have hb2 : (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change 8192 < (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte]
          rw [show max 512 (min 8192 (((cap - 1312) / 45) / 64 * 64)) = 8192 by omega]
        · have hb2 : ¬ (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change ¬ 8192 < (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte, hraw, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- FrameCalc `Func.wp` proof for `kitten_max_vars`. -/
public theorem kitten_max_vars_wp (Γ : Env) :
    ∀ args m Q X, kittenMaxVarsSpec args m Q X →
      Func.wp Γ kitten_max_vars_body args m Q X := by
  rintro ⟨cap, ⟨⟩⟩ m Q X hQ
  have hbv := kittenMaxVars_bv64_eq cap.isLt
  have hcap : BitVec.ofNat 64 cap.toNat = cap := BitVec.eq_of_toNat_eq (by simp)
  dsimp only at hbv; rw [hcap] at hbv
  rw [show (0#64 : BitVec 64) = 0 from rfl, show (512#64 : BitVec 64) = 512 from rfl,
    show (1312#64 : BitVec 64) = 1312 from rfl, show (45#64 : BitVec 64) = 45 from rfl,
    show (8192#64 : BitVec 64) = 8192 from rfl, show (24576#64 : BitVec 64) = 24576 from rfl,
    show (524288#64 : BitVec 64) = 524288 from rfl,
    show (0xFFFFFFFFFFFFFFC0#64 : BitVec 64) = 18446744073709551552 from rfl] at hbv
  dsimp only [kittenMaxVarsSpec] at hQ; rw [← hbv] at hQ
  unfold Func.wp kitten_max_vars_body
  sym =>
    fsteps
    all_goals ftactic =>
      exact Eq.mp (congrArg (fun v => Q (v, ()) m) (by
        repeat (first | rfl | bv_omega | split))) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
