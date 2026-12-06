/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_trim` (`Runtime.Proofs.BigNum.bn_trim`)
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

private structure TrimInv (m : Mem 64) (xs : List (BitVec 64)) (n : Nat)
    (s : Tup Val [i64]) (m' : Mem 64) : Prop where
  mem : m' = m
  le : s.1.toNat ≤ n
  trimEq : trimLenLoop xs s.1.toNat = trimLenLoop xs n

/-- `Γ`-parametric WP soundness proof for `bn_trim` against `bnTrimSpec`. -/
public theorem bn_trim_wp (Γ : Env) :
    ∀ xs m Q X, bnTrimSpec xs m Q X → Func.wp Γ bn_trim.body xs m Q X := by
  rintro ⟨a, n, ⟨⟩⟩ m Q X ⟨xs, R, hnle, hm, hQ⟩
  have hlenXs : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  dsimp only [Func.wp, bn_trim, bn_trim_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv (TrimInv m xs n.toNat) (fun (i, ()) _ => i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
    · fsteps
      ftactic => exact ⟨rfl, Nat.le_refl _, rfl⟩
    · ftactic => rcases hi with ⟨rfl, hle, htrim⟩
      fsteps_nogrp
      · ftactic =>
          have hi0 : 0 < i.toNat := by bv_omega
          have hce : (2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              i.toNat - 1 := by omega
          have hne : xs[i.toNat - 1] ≠ 0#64 := by
            have hc : ¬xs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8] = 0 := by assumption
            rw [← getElem!_pos xs _ (by rw [hce]; omega), hce,
              getElem!_pos xs _ (by omega)] at hc
            exact hc
          have htr : trimLenLoop xs i.toNat = i.toNat := by
            rw [show i.toNat = (i.toNat - 1) + 1 by omega]
            unfold trimLenLoop
            simp [getElem!_pos xs (i.toNat - 1) (by omega), beq_iff_eq, hne]
          have heq : i = BitVec.ofNat 64 (trimLenLoop xs n.toNat) := by
            rw [← htrim, htr]; apply BitVec.eq_of_toNat_eq; simp
          rw [heq]; exact hQ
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
          have hz : xs[i.toNat - 1] = 0#64 := by
            have hc : xs[(2 ^ 64 - 1 % 2 ^ 64 + i.toNat) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 / 8] = 0 := by assumption
            rw [← getElem!_pos xs _ (by rw [hce]; omega), hce,
              getElem!_pos xs _ (by omega)] at hc
            exact hc
          have htr : trimLenLoop xs (i.toNat - 1) = trimLenLoop xs n.toNat := by
            have hstep : trimLenLoop xs (i.toNat - 1 + 1) = trimLenLoop xs (i.toNat - 1) := by
              change (if (xs[i.toNat - 1]! == 0#64) = true then
                  trimLenLoop xs (i.toNat - 1) else i.toNat - 1 + 1) =
                trimLenLoop xs (i.toNat - 1)
              rw [getElem!_pos xs (i.toNat - 1) (by omega), hz]
              simp
            have htrim' : trimLenLoop xs (i.toNat - 1 + 1) = trimLenLoop xs n.toNat := by
              rwa [← show i.toNat = i.toNat - 1 + 1 by omega]
            exact hstep.symm.trans htrim'
          exact ⟨rfl, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; exact htr⟩
      · ftactic =>
          have hi0 : i.toNat = 0 := by bv_omega
          have heq : i = BitVec.ofNat 64 (trimLenLoop xs n.toNat) := by
            rw [← htrim, hi0]
            apply BitVec.eq_of_toNat_eq
            simp [trimLenLoop, hi0]
          rw [heq]; exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
