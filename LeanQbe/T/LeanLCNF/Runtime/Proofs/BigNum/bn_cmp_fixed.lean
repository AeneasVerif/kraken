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
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_cmp_fixed` (`Runtime.Proofs.BigNum.bn_cmp_fixed`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private structure CmpFixedInv (m : Mem 64) (aXs bXs : List (BitVec 64)) (n : Nat)
    (s : Tup Val [i64]) (m' : Mem 64) : Prop where
  mem : m' = m
  le : s.1.toNat ≤ n
  cmpEq : cmpLimbsFixed aXs bXs s.1.toNat = cmpLimbsFixed aXs bXs n

/-- `Γ`-parametric WP soundness proof for `bn_cmp_fixed` against `bnCmpFixedSpec`. -/
public theorem bn_cmp_fixed_wp (Γ : Env) :
    ∀ xs m Q X, bnCmpFixedSpec xs m Q X → Func.wp Γ bn_cmp_fixed.body xs m Q X := by
  rintro ⟨a, b, n, ⟨⟩⟩ m Q X ⟨aXs, bXs, R, hna, hnb, hm, hQ⟩
  have hlenA : aXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (show (array64 a aXs ⋆ (array64 b bXs ⋆ R)) m by
      framecalc using hm)
  have hlenB : bXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (show (array64 b bXs ⋆ (array64 a aXs ⋆ R)) m by
      framecalc using hm)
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
          have hi0 : 0 < i.toNat := by bv_omega
          have hce : (2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              i.toNat - 1 := by omega
          have hlt : aXs[i.toNat - 1].toNat < bXs[i.toNat - 1].toNat := by
            have hc : aXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat <
              bXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat := by assumption
            rw [← getElem!_pos aXs _ (by rw [hce]; omega),
              ← getElem!_pos bXs _ (by rw [hce]; omega), hce,
              getElem!_pos aXs _ (by omega), getElem!_pos bXs _ (by omega)] at hc
            exact hc
          have hc : cmpLimbsFixed aXs bXs i.toNat = -1 := by
            rw [show i.toNat = (i.toNat - 1) + 1 by omega]
            unfold cmpLimbsFixed
            simp [getElem!_pos aXs (i.toNat - 1) (by omega),
              getElem!_pos bXs (i.toNat - 1) (by omega), BitVec.lt_def, hlt]
          change Q (BitVec.signExtend 64 (-1 : BitVec 32), ()) _
          rw [show BitVec.signExtend 64 (-1 : BitVec 32) = -1#64 from by decide]
          rw [hcases.1 (hcmp.symm.trans hc)]
          exact hQ
      · ftactic =>
          have hi0 : 0 < i.toNat := by bv_omega
          have hce : (2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              i.toNat - 1 := by omega
          have hgt : bXs[i.toNat - 1].toNat < aXs[i.toNat - 1].toNat := by
            have hc : bXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat <
              aXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat := by assumption
            rw [← getElem!_pos bXs _ (by rw [hce]; omega),
              ← getElem!_pos aXs _ (by rw [hce]; omega), hce,
              getElem!_pos bXs _ (by omega), getElem!_pos aXs _ (by omega)] at hc
            exact hc
          have hnlt : ¬ aXs[i.toNat - 1].toNat < bXs[i.toNat - 1].toNat := by omega
          have hc : cmpLimbsFixed aXs bXs i.toNat = 1 := by
            rw [show i.toNat = (i.toNat - 1) + 1 by omega]
            unfold cmpLimbsFixed
            simp [getElem!_pos aXs (i.toNat - 1) (by omega),
              getElem!_pos bXs (i.toNat - 1) (by omega), BitVec.lt_def, hnlt, hgt]
          change Q (1#64, ()) _
          rw [hcases.2.1 (hcmp.symm.trans hc)]
          exact hQ
      · ftactic =>
          have hi0 : 0 < i.toNat := by bv_omega
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_sub, h1]
          have := i.isLt
          omega
      · ftactic =>
          have hi0 : 0 < i.toNat := by bv_omega
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          have hsub : (i - 1).toNat = i.toNat - 1 := by
            rw [BitVec.toNat_sub, h1]; have := i.isLt; omega
          have hce : (2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              i.toNat - 1 := by omega
          have heq : aXs[i.toNat - 1].toNat = bXs[i.toNat - 1].toNat := by
            have h1 : ¬ aXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat <
              bXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat := by assumption
            have h2 : ¬ bXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat <
              aXs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8].toNat := by assumption
            rw [← getElem!_pos aXs _ (by rw [hce]; omega),
              ← getElem!_pos bXs _ (by rw [hce]; omega), hce,
              getElem!_pos aXs _ (by omega), getElem!_pos bXs _ (by omega)] at h1 h2
            omega
          have hc : cmpLimbsFixed aXs bXs (i.toNat - 1) =
              cmpLimbsFixed aXs bXs n.toNat := by
            have hstep : cmpLimbsFixed aXs bXs (i.toNat - 1 + 1) =
                cmpLimbsFixed aXs bXs (i.toNat - 1) := by
              change (if aXs[i.toNat - 1]! < bXs[i.toNat - 1]! then (-1 : Int)
                  else if bXs[i.toNat - 1]! < aXs[i.toNat - 1]! then 1
                  else cmpLimbsFixed aXs bXs (i.toNat - 1)) =
                cmpLimbsFixed aXs bXs (i.toNat - 1)
              simp only [getElem!_pos aXs (i.toNat - 1) (by omega),
                getElem!_pos bXs (i.toNat - 1) (by omega), BitVec.lt_def, heq,
                Nat.lt_irrefl, ↓reduceIte]
            have hcmp' : cmpLimbsFixed aXs bXs (i.toNat - 1 + 1) =
                cmpLimbsFixed aXs bXs n.toNat := by
              rwa [← show i.toNat = i.toNat - 1 + 1 by omega]
            exact hstep.symm.trans hcmp'
          exact ⟨rfl, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; exact hc⟩
      · ftactic =>
          have hi0 : i.toNat = 0 := by bv_omega
          have hc : cmpLimbsFixed aXs bXs i.toNat = 0 := by rw [hi0]; rfl
          change Q (BitVec.signExtend 64 (0 : BitVec 32), ()) _
          rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide]
          rw [hcases.2.2 (hcmp.symm.trans hc)]
          exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
