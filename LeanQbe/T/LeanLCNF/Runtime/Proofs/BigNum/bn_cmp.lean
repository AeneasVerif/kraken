/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bn_cmp` (`Runtime.Proofs.BigNum.bn_cmp`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `bn_cmp` against `bnCmpSpec`. -/
public theorem bn_cmp_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec) :
    ∀ xs m Q X, bnCmpSpec xs m Q X → Func.wp Γ bn_cmp.body xs m Q X := by
  rintro ⟨aPtr, alen, bPtr, blen, ⟨⟩⟩ m Q X ⟨aXs, bXs, R, ha, hb, hm, hQ⟩
  dsimp only [Func.wp, bn_cmp, bn_cmp_body]
  have hta_le : trimLenLoop aXs alen.toNat ≤ alen.toNat := trimLenLoop_le aXs alen.toNat
  have htb_le : trimLenLoop bXs blen.toNat ≤ blen.toNat := trimLenLoop_le bXs blen.toNat
  have hta_mod : (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat =
      trimLenLoop aXs alen.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hta_le alen.isLt)]
  have htb_mod : (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat =
      trimLenLoop bXs blen.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htb_le blen.isLt)]
  have hspec := cmpLimbs_spec aXs alen.toNat bXs blen.toNat ha hb
  have hQBox : Unit → Q (cmpResult64 (limbsVal (List.take alen.toNat aXs))
      (limbsVal (List.take blen.toNat bXs)), ()) m := fun _ => hQ
  clear hQ
  sym =>
    fcall hTrim
    · fcall hTrim
      · fsteps_nogrp
        · fsteps
          ftactic =>
            have hlt : (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat <
                (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat := by assumption
            rw [hta_mod, htb_mod] at hlt
            have hcases := cmpResult64_cases hspec.1 hspec.2.1 hspec.2.2
            have hcmpeq : cmpLimbs aXs alen.toNat bXs blen.toNat = -1 := by
              dsimp only [cmpLimbs]; simp [hlt]
            rw [show (BitVec.signExtend 64 (-1 : BitVec 32) : BitVec 64) = -1#64 from rfl,
              hcases.1 hcmpeq]
            exact hQBox ()
        · fsteps
          ftactic =>
            have hnlt : ¬ (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat <
                (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat := by assumption
            have hgt : (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat <
                (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat := by assumption
            rw [hta_mod, htb_mod] at hgt
            have hcases := cmpResult64_cases hspec.1 hspec.2.1 hspec.2.2
            have hcmpeq : cmpLimbs aXs alen.toNat bXs blen.toNat = 1 := by
              dsimp only [cmpLimbs]; simp [Nat.not_lt.mpr (Nat.le_of_lt hgt), hgt]
            rw [hcases.2.1 hcmpeq]
            exact hQBox ()
        · fcall hCmpFixed
          · fsteps
            ftactic =>
              have hnlt : ¬ (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat <
                  (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat := by assumption
              have hngt : ¬ (BitVec.ofNat 64 (trimLenLoop bXs blen.toNat)).toNat <
                  (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat := by assumption
              rw [hta_mod, htb_mod] at hnlt hngt
              have hcmpeq : trimLenLoop aXs alen.toNat = trimLenLoop bXs blen.toNat := by omega
              have hcmp := cmpLimbs_spec aXs alen.toNat bXs blen.toNat ha hb
              have hcases := cmpResult64_cases hcmp.1 hcmp.2.1 hcmp.2.2
              have hcf : cmpLimbs aXs alen.toNat bXs blen.toNat =
                  cmpLimbsFixed aXs bXs (trimLenLoop aXs alen.toNat) := by
                dsimp only [cmpLimbs]; simp [hnlt, hngt]
              have hcfs := cmpLimbsFixed_spec aXs bXs (trimLenLoop aXs alen.toNat)
                (Nat.le_trans hta_le ha) (Nat.le_trans (hcmpeq ▸ htb_le) hb)
              have hcasesf := cmpResult64_cases hcfs.1 hcfs.2.1 hcfs.2.2
              have hresEq :
                  cmpResult64
                    (limbsVal (List.take
                      (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat aXs))
                    (limbsVal (List.take
                      (BitVec.ofNat 64 (trimLenLoop aXs alen.toNat)).toNat bXs)) =
                  cmpResult64 (limbsVal (List.take alen.toNat aXs))
                    (limbsVal (List.take blen.toNat bXs)) := by
                rw [hta_mod]
                rcases Nat.lt_trichotomy
                    (limbsVal (List.take (trimLenLoop aXs alen.toNat) aXs))
                    (limbsVal (List.take (trimLenLoop aXs alen.toNat) bXs)) with
                  hlt | heq | hgt
                · have hr1 := (hcfs.1).mpr hlt
                  have hr2 : cmpLimbs aXs alen.toNat bXs blen.toNat = -1 := hcf.trans hr1
                  rw [← hcasesf.1 hr1, ← hcases.1 hr2]
                · have hr1 := (hcfs.2.1).mpr heq
                  have hr2 : cmpLimbs aXs alen.toNat bXs blen.toNat = 0 := hcf.trans hr1
                  rw [← hcasesf.2.2 hr1, ← hcases.2.2 hr2]
                · have hr1 := (hcfs.2.2).mpr hgt
                  have hr2 : cmpLimbs aXs alen.toNat bXs blen.toNat = 1 := hcf.trans hr1
                  rw [← hcasesf.2.1 hr1, ← hcases.2.1 hr2]
              rw [hresEq]
              exact hQBox ()

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
