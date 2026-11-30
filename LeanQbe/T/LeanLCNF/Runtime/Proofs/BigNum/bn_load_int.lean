/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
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
# WP Soundness Proof for `bn_load_int` (`Runtime.Proofs.BigNum.bn_load_int`)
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

private theorem toInt_ofInt_small {z : Int} (h1 : -2 ^ 62 ≤ z) (h2 : z < 2 ^ 62) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

private theorem load_int_mpz_post (x buf : BitVec 64) (val : Int) (objs : List LcnfObj)
    (o : LcnfObj) (idx : Nat) (hlt : idx < objs.length) (hidxEq : objs[idx] = o)
    (hoAddr : o.addr = x) (hoTag : o.tag = mpzTag) (hoArrLen : o.arrSize = o.limbs.length)
    (hllEq : limbLenNat val.natAbs = o.arrSize) (hArrLt64 : o.arrSize < 2 ^ 64)
    (hMetaShift : o.mpzMeta >>> 32#64 = BitVec.ofNat 64 o.arrSize)
    (hoVal : limbsVal o.limbs = val.natAbs) (dstXs : List (BitVec 64))
    (hlen : limbLenNat val.natAbs ≤ dstXs.length) (R : Mem 64 → Prop) (signBit : BitVec 64)
    (hSign : signBit = if val < 0 then 1#64 else 0#64)
    (Q : Post [Ty.bits 64]) (m' : Mem 64)
    (hm : (array64 buf (List.take (o.mpzMeta >>> (32 : Nat)).toNat o.limbs ++
        List.drop (o.mpzMeta >>> (32 : Nat)).toNat dstXs) ⋆
      array64 (x + 16#64) o.limbs ⋆ cell64 (x + 8#64) o.mpzMeta ⋆ cell64 x o.header ⋆
      lcnfHeap (List.take idx objs) ⋆ lcnfHeap (List.drop (idx + 1) objs) ⋆ R) m')
    (hQ : ∀ (dstXs' : List (BitVec 64)) (m' : Mem 64),
      dstXs'.length = dstXs.length →
      limbsVal (List.take (limbLenNat val.natAbs) dstXs') = val.natAbs →
      List.drop (limbLenNat val.natAbs) dstXs' = List.drop (limbLenNat val.natAbs) dstXs →
      (lcnfHeap objs ⋆ array64 buf dstXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1 |||
        if val < 0 then 1#64 else 0#64, ()) m') :
    Q (o.mpzMeta >>> (32 : Nat) <<< (1 : Nat) ||| signBit, ()) m' := by
  have hMetaN : o.mpzMeta >>> (32 : Nat) = BitVec.ofNat 64 o.arrSize := hMetaShift
  have hArrMod : (BitVec.ofNat 64 o.arrSize).toNat = o.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hArrLt64]
  let dstXs' := List.take o.arrSize o.limbs ++ List.drop o.arrSize dstXs
  have hlen' : dstXs'.length = dstXs.length := by
    have : o.arrSize ≤ dstXs.length := hllEq ▸ hlen
    simp [dstXs', hoArrLen]
    omega
  have htake' : limbsVal (List.take (limbLenNat val.natAbs) dstXs') = val.natAbs := by
    rw [hllEq]
    have : List.take o.arrSize dstXs' = o.limbs := by simp [dstXs', hoArrLen]
    rw [this, hoVal]
  have hdrop' : List.drop (limbLenNat val.natAbs) dstXs' =
      List.drop (limbLenNat val.natAbs) dstXs := by
    rw [hllEq]; simp [dstXs', hoArrLen]
  rw [hMetaN, ← hllEq, hSign]
  refine hQ dstXs' m' hlen' htake' hdrop' ?_
  rw [Std.ExtHashMap.sep_assoc]
  apply lcnfHeap_mpz_restore (R := array64 buf dstXs' ⋆ R) hlt hidxEq hoTag
  rw [hoAddr]
  rw [hMetaN, hArrMod] at hm
  framecalc

/-- `Γ`-parametric WP soundness proof for `bn_load_int` against `bnLoadIntSpec`. -/
public theorem bn_load_int_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnLoadIntSpec xs m Q X → Func.wp Γ bn_load_int.body xs m Q X := by
  rintro ⟨x, buf, ⟨⟩⟩ m Q X ⟨val, objs, dstXs, R, hRep, hlen, hm, hQ⟩
  dsimp only [Func.wp, bn_load_int, bn_load_int_body]
  sym =>
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hzero : x.sshiftRight 1 = 0#64 := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have ⟨_, hssh⟩ := intSmallEnc_sshiftRight1 hvlo hvhi
        rw [hxEq, hssh] at hzero
        have hvz : val = 0 := by
          have hti : (BitVec.ofInt 64 val).toInt = 0 := by rw [hzero]; rfl
          rw [toInt_ofInt_small hvlo hvhi] at hti
          exact hti
        subst hvz
        have hret := hQ dstXs m rfl (by simp [limbLenNat]) rfl hm
        have hres : (BitVec.ofNat 64 (limbLenNat (0 : Int).natAbs) <<< 1 |||
            if (0 : Int) < 0 then 1#64 else 0#64) = 0#64 := by decide
        rw [hres] at hret
        exact hret
    · ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = true := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have ⟨_, hssh⟩ := intSmallEnc_sshiftRight1 hvlo hvhi
        rw [hxEq, hssh] at hpos
        have hvpos : 0 < val := by
          have hlt := BitVec.slt_iff_toInt_lt.mp hpos
          rw [toInt_ofInt_small hvlo hvhi] at hlt
          exact hlt
        have hll1 : limbLenNat val.natAbs = 1 :=
          limbLenNat_eq_one (by omega) (by omega)
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide)
          | _ :: _ => rfl
        rw [hcons] at hm
        simp only [array64] at hm
      fsteps
      ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = true := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have ⟨_, hssh⟩ := intSmallEnc_sshiftRight1 hvlo hvhi
        rw [hxEq, hssh] at hpos
        have hvpos : 0 < val := by
          have hlt := BitVec.slt_iff_toInt_lt.mp hpos
          rw [toInt_ofInt_small hvlo hvhi] at hlt
          exact hlt
        have hll1 : limbLenNat val.natAbs = 1 :=
          limbLenNat_eq_one (by omega) (by omega)
        have hvalLimb : x.sshiftRight 1 = BitVec.ofNat 64 val.natAbs := by
          rw [hxEq, hssh]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          omega
        let dstXs' := BitVec.ofNat 64 val.natAbs :: dstXs.drop 1
        have hlen' : dstXs'.length = dstXs.length := by simp [dstXs']; omega
        have htake' : limbsVal (List.take (limbLenNat val.natAbs) dstXs') = val.natAbs := by
          rw [hll1]
          simp [dstXs', limbsVal, BitVec.toNat_ofNat]
        have hdrop' : List.drop (limbLenNat val.natAbs) dstXs' =
            List.drop (limbLenNat val.natAbs) dstXs := by rw [hll1]; simp [dstXs']
        have hnotneg : ¬ val < 0 := by omega
        rw [show (2 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1 |||
            if val < 0 then 1#64 else 0#64 from by simp [hll1, hnotneg]]
        refine hQ dstXs' _ hlen' htake' hdrop' ?_
        have har : array64 buf dstXs' =
            cell64 buf (x.sshiftRight (BitVec.signExtend 64 1#32 : BitVec 64).toNat) ⋆
              array64 (buf + 8#64) (dstXs.drop 1) := by
          change _ = cell64 buf (x.sshiftRight 1) ⋆ _
          rw [hvalLimb]; simp only [dstXs', array64]; rfl
        rw [har]
        framecalc
    · ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hnz : ¬ x.sshiftRight 1 = 0#64 := by assumption
        have hnpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = false := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have ⟨_, hssh⟩ := intSmallEnc_sshiftRight1 hvlo hvhi
        rw [hxEq, hssh] at hnz hnpos
        have hvneg : val < 0 := Classical.byContradiction fun hge => by
          have hval0 : val ≠ 0 := fun hz => by subst hz; exact hnz rfl
          have hlt0 : (0#64 : BitVec 64).slt (BitVec.ofInt 64 val) = true := by
            rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_small hvlo hvhi]
            change (0 : Int) < val
            omega
          rw [hlt0] at hnpos
          exact Bool.noConfusion hnpos
        have hll1 : limbLenNat val.natAbs = 1 :=
          limbLenNat_eq_one (by omega) (by omega)
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide)
          | _ :: _ => rfl
        rw [hcons] at hm
        simp only [array64] at hm
      fsteps
      ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hnz : ¬ x.sshiftRight 1 = 0#64 := by assumption
        have hnpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = false := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have ⟨_, hssh⟩ := intSmallEnc_sshiftRight1 hvlo hvhi
        rw [hxEq, hssh] at hnz hnpos
        have hvneg : val < 0 := Classical.byContradiction fun hge => by
          have hval0 : val ≠ 0 := fun hz => by subst hz; exact hnz rfl
          have hlt0 : (0#64 : BitVec 64).slt (BitVec.ofInt 64 val) = true := by
            rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_small hvlo hvhi]
            change (0 : Int) < val
            omega
          rw [hlt0] at hnpos
          exact Bool.noConfusion hnpos
        have hll1 : limbLenNat val.natAbs = 1 :=
          limbLenNat_eq_one (by omega) (by omega)
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hvalLimb : 0#64 - x.sshiftRight 1 = BitVec.ofNat 64 val.natAbs := by
          rw [hxEq, hssh]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          omega
        let dstXs' := BitVec.ofNat 64 val.natAbs :: dstXs.drop 1
        have hlen' : dstXs'.length = dstXs.length := by simp [dstXs']; omega
        have htake' : limbsVal (List.take (limbLenNat val.natAbs) dstXs') = val.natAbs := by
          rw [hll1]
          simp [dstXs', limbsVal, BitVec.toNat_ofNat]
        have hdrop' : List.drop (limbLenNat val.natAbs) dstXs' =
            List.drop (limbLenNat val.natAbs) dstXs := by rw [hll1]; simp [dstXs']
        rw [show (3 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1 |||
            if val < 0 then 1#64 else 0#64 from by simp [hll1, hvneg]]
        refine hQ dstXs' _ hlen' htake' hdrop' ?_
        have har : array64 buf dstXs' =
            cell64 buf (0#64 - x.sshiftRight (BitVec.signExtend 64 1#32 : BitVec 64).toNat) ⋆
              array64 (buf + 8#64) (dstXs.drop 1) := by
          change _ = cell64 buf (0#64 - x.sshiftRight 1) ⋆ _
          rw [hvalLimb]; simp only [dstXs', array64]; rfl
        rw [har]
        framecalc
    · ftactic =>
        have heven : x &&& 1#64 = 0#64 := by assumption
        have hbig : ¬ (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) := intRep_big_of_even hRep heven
        have hrepBig := hRep
        simp only [intRep, hbig, ↓reduceIte] at hrepBig
        rcases hrepBig with ⟨_, o, hoMem, hoAddr, hoWf, hoTag, hoOther, hoArrLen, hoGe1, hoLeMax,
          hoLast, hoVal, hoSign, _⟩
        have hmAssoc : (lcnfHeap objs ⋆ (array64 buf dstXs ⋆ R)) m := by framecalc
        obtain ⟨idx, hlt, hidxEq, hllEq, hArrLt64, hMetaShift, hmFocus⟩ :=
          mpz_focus_meta hoMem hoAddr hoWf hoTag hoArrLen.symm (hoArrLen ▸ hoGe1) hoLast hoVal
            hmAssoc
        clear hmAssoc
        replace hm := hmFocus
      fsteps
      · fcall hCopy
        · fsteps
          ftactic =>
            have hothNz : (o.header >>> (48 : Nat) &&& 255#64) ≠ 0#64 := by assumption
            have ho48 : o.header >>> 48#64 &&& 255#64 = BitVec.ofNat 64 o.other :=
              LcnfObj.header_other_byte o hoWf
            change o.header >>> (48 : Nat) &&& 255#64 = _ at ho48
            rw [ho48] at hothNz
            have ho1 : o.other = 1 := by
              rcases hoOther with h0 | h1
              · exfalso; apply hothNz; simp [h0]
              · exact h1
            have hvneg : val < 0 := hoSign.mp ho1
            refine load_int_mpz_post x buf val objs o idx hlt hidxEq hoAddr hoTag hoArrLen hllEq
              hArrLt64 hMetaShift hoVal dstXs hlen R 1#64 (by simp [hvneg]) Q _ ?_ hQ
            framecalc
      · fcall hCopy
        · fsteps
          ftactic =>
            have hothZ : o.header >>> (48 : Nat) &&& 255#64 = 0#64 := by assumption
            have ho48 : o.header >>> 48#64 &&& 255#64 = BitVec.ofNat 64 o.other :=
              LcnfObj.header_other_byte o hoWf
            change o.header >>> (48 : Nat) &&& 255#64 = _ at ho48
            rw [ho48] at hothZ
            have ho0 : o.other = 0 := by
              rcases hoOther with h0 | h1
              · exact h0
              · exfalso; rw [h1] at hothZ; exact absurd hothZ (by decide)
            have hvnneg : ¬ val < 0 := fun hv => by
              have := hoSign.mpr hv; omega
            refine load_int_mpz_post x buf val objs o idx hlt hidxEq hoAddr hoTag hoArrLen hllEq
              hArrLt64 hMetaShift hoVal dstXs hlen R 0#64 (by simp [hvnneg]) Q _ ?_ hQ
            framecalc

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
