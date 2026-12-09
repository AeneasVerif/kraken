/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_cmp_fixed` (`Runtime.Proofs.BigNum.bn_cmp_fixed`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private structure CmpFixedInv (m : Mem 64) (aXs bXs : List (BitVec 64)) (n : Nat)
    (s : Tup Val [i64]) (m' : Mem 64) : Prop where
  mem : m' = m
  le : s.1.toNat ≤ n
  cmpEq : cmpLimbsFixed aXs bXs s.1.toNat = cmpLimbsFixed aXs bXs n

private theorem cmpLimbsFixed_pos {aXs bXs : List (BitVec 64)} {k : Nat}
    (hk0 : 0 < k) (hka : k ≤ aXs.length) (hkb : k ≤ bXs.length) :
    cmpLimbsFixed aXs bXs k =
      if (aXs[k - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hka)).toNat <
          (bXs[k - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hkb)).toNat then -1
      else if (bXs[k - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hkb)).toNat <
          (aXs[k - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hka)).toNat then 1
      else cmpLimbsFixed aXs bXs (k - 1) := by
  cases k with
  | zero => exact absurd hk0 (Nat.lt_irrefl 0)
  | succ m =>
    dsimp only [cmpLimbsFixed, Nat.add_sub_cancel]
    simp only [getElem!_pos aXs m (Nat.lt_of_succ_le hka),
      getElem!_pos bXs m (Nat.lt_of_succ_le hkb), BitVec.lt_def]
    rfl

/-- `Γ`-parametric WP soundness proof for `bn_cmp_fixed` against `bnCmpFixedSpec`. -/
public theorem bn_cmp_fixed_wp (Γ : Env) :
    ∀ xs m Q X, bnCmpFixedSpec xs m Q X → Func.wp Γ bn_cmp_fixed.body xs m Q X := by
  rintro ⟨a, b, n, ⟨⟩⟩ m Q X ⟨aXs, bXs, R, hna, hnb, hm, hQ⟩
  have hlenA : aXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (show (array64 a aXs ⋆ (array64 b bXs ⋆ R)) m by framecalc using hm)
  have hlenB : bXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (show (array64 b bXs ⋆ (array64 a aXs ⋆ R)) m by framecalc using hm)
  obtain ⟨hm1, hz, hp1⟩ := cmpLimbsFixed_spec aXs bXs n.toNat hna hnb
  have hcases := cmpResult64_cases hm1 hz hp1
  dsimp only [Func.wp, bn_cmp_fixed, bn_cmp_fixed_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv (CmpFixedInv m aXs bXs n.toNat) (fun (i, ()) _ => i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
    · fsteps
      ftactic => exact ⟨rfl, Nat.le_refl _, rfl⟩
    · ftactic => rcases hi with ⟨rfl, hle, hcmp⟩
      fsteps_nogrp
      · ftactic =>
          have hi0 : 0 < i.toNat := by assumption
          have hlt : aXs[i.toNat - 1].toNat < bXs[i.toNat - 1].toNat := by assumption
          have hc : cmpLimbsFixed aXs bXs i.toNat = -1 := by
            rw [cmpLimbsFixed_pos hi0 (Nat.le_trans hle hna) (Nat.le_trans hle hnb)]
            simp only [hlt, ↓reduceIte]
          change Q (-1#64, ()) _
          rwa [hcases.1 (hcmp.symm.trans hc)]
      · ftactic =>
          have hi0 : 0 < i.toNat := by assumption
          have hgt : bXs[i.toNat - 1].toNat < aXs[i.toNat - 1].toNat := by assumption
          have hc : cmpLimbsFixed aXs bXs i.toNat = 1 := by
            rw [cmpLimbsFixed_pos hi0 (Nat.le_trans hle hna) (Nat.le_trans hle hnb)]
            simp only [Nat.not_lt_of_gt hgt, hgt, ↓reduceIte]
          change Q (1#64, ()) _
          rwa [hcases.2.1 (hcmp.symm.trans hc)]
      · ftactic =>
          have hi0 : 0 < i.toNat := by assumption
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1 : BitVec 64).toNat ≤ i.toNat
            from hi0))]
          exact Nat.sub_lt hi0 Nat.one_pos
      · ftactic =>
          have hi0 : 0 < i.toNat := by assumption
          have hsub : (i - 1).toNat = i.toNat - 1 :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1 : BitVec 64).toNat ≤ i.toNat
              from hi0))
          have h1 : ¬ aXs[i.toNat - 1].toNat < bXs[i.toNat - 1].toNat := by assumption
          have h2 : ¬ bXs[i.toNat - 1].toNat < aXs[i.toNat - 1].toNat := by assumption
          have hstep : cmpLimbsFixed aXs bXs i.toNat = cmpLimbsFixed aXs bXs (i.toNat - 1) := by
            rw [cmpLimbsFixed_pos hi0 (Nat.le_trans hle hna) (Nat.le_trans hle hnb)]
            simp only [h1, h2, ↓reduceIte]
          exact ⟨rfl, by dsimp only; rw [hsub]; exact Nat.le_trans (Nat.sub_le _ _) hle,
            by dsimp only; rw [hsub, ← hstep]; exact hcmp⟩
      · ftactic =>
          have hi0 : i.toNat = 0 := Nat.eq_zero_of_not_pos (by assumption)
          have hc : cmpLimbsFixed aXs bXs i.toNat = 0 := by rw [hi0]; rfl
          change Q (0#64, ()) _
          rwa [hcases.2.2 (hcmp.symm.trans hc)]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
