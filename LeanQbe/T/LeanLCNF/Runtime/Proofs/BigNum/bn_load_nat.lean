/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bn_load_nat` (`Runtime.Proofs.BigNum.bn_load_nat`)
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

private theorem ushift1_eq (w : BitVec 64) :
    w >>> (BitVec.signExtend 64 1#32 : BitVec 64) = w >>> 1 := rfl

/-- `Γ`-parametric WP soundness proof for `bn_load_nat` against `bnLoadNatSpec`. -/
public theorem bn_load_nat_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnLoadNatSpec xs m Q X → Func.wp Γ bn_load_nat.body xs m Q X := by
  rintro ⟨x, buf, ⟨⟩⟩ m Q X ⟨val, objs, dstXs, R, hRep, hlen, hm, hQ⟩
  dsimp only [Func.wp, bn_load_nat, bn_load_nat_body]
  sym =>
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hodd : x &&& 1#64 ≠ 0#64 := by assumption
        have hshr : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) = 0#64 := by assumption
        obtain ⟨hvlt, hxEq⟩ := natRep_small_of_odd hRep hodd
        have hsh : BitVec.ofNat 64 (2 * val + 1) >>> 1 = BitVec.ofNat 64 val :=
          natSmallEnc_ushiftRight1 hvlt
        rw [ushift1_eq, hxEq, hsh] at hshr
        have hv0 : val = 0 := by
          have h1 : (BitVec.ofNat 64 val).toNat = 0 := by rw [hshr]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          exact h1
        subst hv0
        have hret := hQ dstXs m rfl (by simp [limbLenNat]) rfl hm
        rw [show BitVec.ofNat 64 (limbLenNat 0) = 0#64 from rfl] at hret
        exact hret
    · ftactic =>
        have hodd : x &&& 1#64 ≠ 0#64 := by assumption
        have hnz : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) ≠ 0#64 := by assumption
        obtain ⟨hvlt, hxEq⟩ := natRep_small_of_odd hRep hodd
        have hv0 : 0 < val := Nat.pos_of_ne_zero fun hvz => by
          subst hvz; apply hnz; rw [ushift1_eq, hxEq]; decide
        have hll1 : limbLenNat val = 1 := limbLenNat_eq_one hv0 (by omega)
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide)
          | _ :: _ => rfl
        rw [hcons] at hm
        simp only [array64] at hm
      fsteps
      ftactic =>
        have hodd : x &&& 1#64 ≠ 0#64 := by assumption
        have hnz : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) ≠ 0#64 := by assumption
        obtain ⟨hvlt, hxEq⟩ := natRep_small_of_odd hRep hodd
        have hv0 : 0 < val := Nat.pos_of_ne_zero fun hvz => by
          subst hvz; apply hnz; rw [ushift1_eq, hxEq]; decide
        have hll1 : limbLenNat val = 1 := limbLenNat_eq_one hv0 (by omega)
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hsh : BitVec.ofNat 64 (2 * val + 1) >>> 1 = BitVec.ofNat 64 val :=
          natSmallEnc_ushiftRight1 hvlt
        have hsVal : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) = BitVec.ofNat 64 val := by
          rw [ushift1_eq, hxEq]; exact hsh
        let dstXs' := BitVec.ofNat 64 val :: dstXs.drop 1
        have hlen' : dstXs'.length = dstXs.length := by simp [dstXs']; omega
        have htake' : limbsVal (List.take (limbLenNat val) dstXs') = val := by
          rw [hll1]
          simp [dstXs', limbsVal, BitVec.toNat_ofNat]
        have hdrop' : List.drop (limbLenNat val) dstXs' = List.drop (limbLenNat val) dstXs := by
          rw [hll1]; simp [dstXs']
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val) from by simp [hll1]]
        refine hQ dstXs' _ hlen' htake' hdrop' ?_
        have har : array64 buf dstXs' =
            cell64 buf (x >>> (BitVec.signExtend 64 1#32 : BitVec 64)) ⋆
              array64 (buf + 8#64) (dstXs.drop 1) := by
          rw [hsVal]; simp only [dstXs', array64]; rfl
        rw [har]
        framecalc
    · ftactic =>
        have heven : x &&& 1#64 = 0#64 := by assumption
        have hbig : ¬ val < 2 ^ 63 := natRep_big_of_even hRep heven
        have hrepBig := hRep
        simp only [natRep, hbig, ↓reduceIte] at hrepBig
        rcases hrepBig with ⟨_, o, hoMem, hoAddr, hoWf, hoTag, hoOther, hoArrLen, hoGe1, hoLeMax,
          hoLast, hoVal, _⟩
        have hmAssoc : (lcnfHeap objs ⋆ (array64 buf dstXs ⋆ R)) m := by framecalc
        obtain ⟨idx, hlt, hidxEq, hllEq, hArrLt64, hMetaShift, hmFocus⟩ :=
          mpz_focus_meta hoMem hoAddr hoWf hoTag hoArrLen.symm (hoArrLen ▸ hoGe1) hoLast hoVal
            hmAssoc
        clear hmAssoc
        replace hm := hmFocus
        clear hmFocus
      fsteps
      fcall hCopy
      · fsteps
        ftactic =>
          have hMetaN : o.mpzMeta >>> (32 : Nat) = BitVec.ofNat 64 o.arrSize := hMetaShift
          have hArrMod : (BitVec.ofNat 64 o.arrSize).toNat = o.arrSize := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hArrLt64]
          let dstXs' := List.take o.arrSize o.limbs ++ List.drop o.arrSize dstXs
          have hlen' : dstXs'.length = dstXs.length := by
            have : o.arrSize ≤ dstXs.length := hllEq ▸ hlen
            simp [dstXs', hoArrLen]
            omega
          have htake' : limbsVal (List.take (limbLenNat val) dstXs') = val := by
            rw [hllEq]
            have : List.take o.arrSize dstXs' = o.limbs := by
              simp [dstXs', hoArrLen]
            rw [this, hoVal]
          have hdrop' : List.drop (limbLenNat val) dstXs' = List.drop (limbLenNat val) dstXs := by
            rw [hllEq]; simp [dstXs', hoArrLen]
          rw [hMetaN, ← hllEq]
          refine hQ dstXs' _ hlen' htake' hdrop' ?_
          rw [Std.ExtHashMap.sep_assoc]
          apply lcnfHeap_mpz_restore (R := array64 buf dstXs' ⋆ R) hlt hidxEq hoTag
          rw [hoAddr]
          rw [hMetaN, hArrMod] at *
          framecalc using hm

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
