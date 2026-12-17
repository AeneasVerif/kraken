/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_bytes_to_limbs`

Proves `bssl_rsa_bytes_to_limbs_wp` against `bsslRsaBytesToLimbsSpec ro`: validates pointer/size
bounds, zeroes `out[0..k)`, and accumulates big-endian `in[0..in_len)` bytes into `k` little-endian
`64`-bit limbs matching `Ref.RsaPss.beBytesToLimbs`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private def b2lState (k : Nat) (bs : List UInt8) : Nat → List (BitVec 64)
  | 0 => List.replicate k 0#64
  | i + 1 =>
    let prev := b2lState k bs i
    let rev := bs.length - 1 - i
    let limbIdx := rev / 8
    let shift := (rev % 8) * 8
    let b := bs.getD i 0
    let old := prev.getD limbIdx 0#64
    prev.set limbIdx (old ||| (BitVec.setWidth 64 b.toBitVec <<< shift))

private theorem b2lState_length (k : Nat) (bs : List UInt8) :
    ∀ n, (b2lState k bs n).length = k
  | 0 => List.length_replicate
  | i + 1 => by simp [b2lState, b2lState_length k bs i]

private theorem bv64_zext_u8_getLsbD_ge8 (b : UInt8) (d : Nat) (hd : 8 ≤ d) :
    (BitVec.setWidth 64 b.toBitVec).getLsbD d = false := by
  rw [BitVec.getLsbD_setWidth]
  by_cases h64 : d < 64
  · simp only [h64, decide_true, Bool.true_and, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hlt : b.toBitVec.toNat < 2 ^ d :=
      Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hd)
    rw [Nat.div_eq_of_lt hlt]; rfl
  · simp [h64]

private theorem b2lState_getLsbD (k : Nat) (bs : List UInt8) (hle : bs.length ≤ 8 * k)
    (j : Nat) (hj : j < k) (bit : Nat) (hbit : bit < 64) :
    ∀ m, m ≤ bs.length →
      ((b2lState k bs m).getD j 0#64).getLsbD bit =
        (decide (j * 8 + bit / 8 < bs.length ∧ bs.length - 1 - (j * 8 + bit / 8) < m) &&
          (bs.getD (bs.length - 1 - (j * 8 + bit / 8)) 0).toBitVec.getLsbD (bit % 8))
  | 0, _ => by
    simp [b2lState, List.getD, hj]
  | i + 1, hi => by
    have ih := b2lState_getLsbD k bs hle j hj bit hbit i (by omega)
    let revI := bs.length - 1 - i
    let limbI := revI / 8
    let shI := (revI % 8) * 8
    have hlimbLt : limbI < k := by dsimp only [limbI, revI]; omega
    have hprevL : (b2lState k bs i).length = k := b2lState_length k bs i
    let newW := ((b2lState k bs i).getD limbI 0#64) |||
      (BitVec.setWidth 64 (bs.getD i 0).toBitVec <<< shI)
    change (((b2lState k bs i).set limbI newW).getD j 0#64).getLsbD bit = _
    by_cases hjeq : j = limbI
    · subst hjeq
      have hsetGet : ((b2lState k bs i).set limbI newW).getD limbI 0#64 = newW := by
        simp [List.getD, hprevL, hlimbLt]
      rw [hsetGet]; dsimp only [newW]
      rw [BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft]
      by_cases hbo : bit / 8 = revI % 8
      · have hrevEq : limbI * 8 + bit / 8 = revI := by dsimp only [limbI]; omega
        have hidxEq : bs.length - 1 - (limbI * 8 + bit / 8) = i := by
          rw [hrevEq]; dsimp only [revI]; omega
        have hltLen : limbI * 8 + bit / 8 < bs.length := by
          rw [hrevEq]; dsimp only [revI]; omega
        have hsub : bit - shI = bit % 8 := by dsimp only [shI]; omega
        have hnlt : ¬ (bit < shI) := by dsimp only [shI]; omega
        have hz : (BitVec.setWidth 64 (bs.getD i 0).toBitVec).getLsbD (bit % 8) =
            (bs.getD i 0).toBitVec.getLsbD (bit % 8) := by
          rw [BitVec.getLsbD_setWidth]; simp [show bit % 8 < 64 by omega]
        simp only [hidxEq, hltLen, hbit, hnlt, hsub, hz, Nat.lt_irrefl, Nat.lt_succ_self,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.false_or, and_self, and_false]
      · have hshFalse : (!decide (bit < shI) &&
            (BitVec.setWidth 64 (bs.getD i 0).toBitVec).getLsbD (bit - shI)) = false := by
          by_cases hltS : bit < shI
          · simp [hltS]
          · simp only [hltS, decide_false, Bool.not_false, Bool.true_and]
            exact bv64_zext_u8_getLsbD_ge8 _ _ (by dsimp only [shI]; omega)
        have hneRev : limbI * 8 + bit / 8 ≠ revI := by dsimp only [limbI]; omega
        have hiff : (limbI * 8 + bit / 8 < bs.length ∧
            bs.length - 1 - (limbI * 8 + bit / 8) < i + 1) ↔
            (limbI * 8 + bit / 8 < bs.length ∧
            bs.length - 1 - (limbI * 8 + bit / 8) < i) := by
          dsimp only [revI] at hneRev; omega
        simp only [hbit, decide_true, Bool.true_and, hshFalse, Bool.or_false, hiff]
    · have hgetNe : ((b2lState k bs i).set limbI newW).getD j 0#64 =
          (b2lState k bs i).getD j 0#64 := by
        simp [List.getD, List.getElem?_set_ne (Ne.symm hjeq)]
      rw [hgetNe, ih]
      have hneRev : j * 8 + bit / 8 ≠ revI := by dsimp only [limbI] at hjeq; omega
      have hiff : (j * 8 + bit / 8 < bs.length ∧ bs.length - 1 - (j * 8 + bit / 8) < i + 1) ↔
          (j * 8 + bit / 8 < bs.length ∧ bs.length - 1 - (j * 8 + bit / 8) < i) := by
        dsimp only [revI] at hneRev; omega
      simp only [hiff]

private theorem beBytesToLimbs_fold_getLsbD (bs : List UInt8) (j bit : Nat) (hbit : bit < 64) :
    ∀ o, o ≤ 8 →
      (((List.range o).foldl (fun acc byteOff =>
        let rev := j * 8 + byteOff
        if rev < bs.length then
          let b := bs.getD (bs.length - 1 - rev) 0
          acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
        else acc) 0).toBitVec).getLsbD bit =
      (decide (bit / 8 < o ∧ j * 8 + bit / 8 < bs.length) &&
        (bs.getD (bs.length - 1 - (j * 8 + bit / 8)) 0).toBitVec.getLsbD (bit % 8))
  | 0, _ => by simp
  | o + 1, ho => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := beBytesToLimbs_fold_getLsbD bs j bit hbit o (by omega)
    by_cases hlt : j * 8 + o < bs.length
    · rw [ite_eq_left hlt]
      have hsho : (UInt64.ofNat (o * 8)).toNat % 64 = o * 8 := by
        change ((o * 8) % 2 ^ 64) % 64 = o * 8
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbvOfNat : BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat =
          BitVec.setWidth 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
      change (((List.range o).foldl _ (0 : UInt64)).toBitVec |||
          (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat <<<
            ((UInt64.ofNat (o * 8)).toNat % 64))).getLsbD bit = _
      rw [hsho, hbvOfNat, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft]
      by_cases hbo : bit / 8 = o
      · have hsub : bit - o * 8 = bit % 8 := by omega
        have hnlt : ¬ (bit < o * 8) := by omega
        have hz : (BitVec.setWidth 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toBitVec).getLsbD
            (bit % 8) = (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toBitVec.getLsbD (bit % 8) := by
          rw [BitVec.getLsbD_setWidth]; simp [show bit % 8 < 64 by omega]
        simp only [hbo, hbit, hnlt, hsub, hz, hlt, Nat.lt_irrefl, Nat.lt_succ_self, decide_true,
          decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, and_self,
          false_and]
      · have hshFalse : (!decide (bit < o * 8) &&
            (BitVec.setWidth 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toBitVec).getLsbD
              (bit - o * 8)) = false := by
          by_cases hltS : bit < o * 8
          · simp [hltS]
          · simp only [hltS, decide_false, Bool.not_false, Bool.true_and]
            exact bv64_zext_u8_getLsbD_ge8 _ _ (by omega)
        have hiff : (bit / 8 < o + 1) ↔ (bit / 8 < o) := by omega
        simp only [hbit, decide_true, Bool.true_and, hshFalse, Bool.or_false, hiff]
    · rw [ite_eq_right hlt, ih]
      by_cases hbo : bit / 8 = o
      · subst hbo; simp [hlt]
      · have hiff : (bit / 8 < o + 1) ↔ (bit / 8 < o) := by omega
        simp [hiff]

private theorem b2lState_eq_beBytesToLimbs (k : Nat) (bs : List UInt8) (hle : bs.length ≤ 8 * k) :
    b2lState k bs bs.length = u64LimbsToBv (beBytesToLimbs k bs) := by
  apply List.ext_getElem
  · rw [b2lState_length, u64LimbsToBv_length]; simp [beBytesToLimbs]
  · intro j h1 h2
    have hj : j < k := by rw [b2lState_length] at h1; exact h1
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hL : (b2lState k bs bs.length)[j]'h1 = (b2lState k bs bs.length).getD j 0#64 := by
      simp [List.getD, h1]
    rw [hL, b2lState_getLsbD k bs hle j hj bit hbit bs.length (Nat.le_refl _)]
    have hR : (u64LimbsToBv (beBytesToLimbs k bs))[j]'h2 =
        ((List.range 8).foldl (fun acc byteOff =>
          let rev := j * 8 + byteOff
          if rev < bs.length then
            let b := bs.getD (bs.length - 1 - rev) 0
            acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
          else acc) 0).toBitVec := by
      simp [u64LimbsToBv, beBytesToLimbs]
    rw [hR, beBytesToLimbs_fold_getLsbD bs j bit hbit 8 (Nat.le_refl _)]
    have hbo8 : bit / 8 < 8 := by omega
    have hiff : (j * 8 + bit / 8 < bs.length ∧ bs.length - 1 - (j * 8 + bit / 8) < bs.length) ↔
        (bit / 8 < 8 ∧ j * 8 + bit / 8 < bs.length) := by omega
    simp only [hiff]

private theorem mem_disj_ro_of_array64_eq_mR {ro : RoState} {outPtr : BitVec 64}
    {k : Nat} {xs : List (BitVec 64)} {m mR ml : Mem 64}
    (hk8 : 8 * k ≤ 2 ^ 64) (hxsL : xs.length = k)
    (hm : (region outPtr (8 * k) ⋆ Eq mR) m) (hml : (array64 outPtr xs ⋆ Eq mR) ml)
    (hdisj : m.inter ro.mem = ∅) : ml.inter ro.mem = ∅ := by
  have hregL : (region outPtr (8 * k) ⋆ Eq mR) ml := by
    have h := array64_to_region xs outPtr (Eq mR) ml (by omega) hml
    rwa [hxsL] at h
  rcases sep_iff.mp hm with ⟨m1L, _, hu1, _, h1, rfl⟩
  rcases sep_iff.mp hregL with ⟨m2L, _, hu2, _, h2, rfl⟩
  apply ExtHashMap.ext_getElem?; intro x
  rw [ExtHashMap.getElem?_empty]
  cases hx : (ml.inter ro.mem)[x]? with
  | none => rfl
  | some _ =>
    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
    rcases hmem with ⟨hx2, hxro⟩
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hx2
    have hx1 : x ∈ m := by
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rcases hx2 with hx2L | hxR
      · left
        obtain ⟨bs2, hbs2L, hbs2⟩ := h2; subst hbs2
        obtain ⟨bs1, hbs1L, hbs1⟩ := h1; subst hbs1
        rw [mem_At_iff] at hx2L ⊢
        rcases hx2L with ⟨i, hi, rfl⟩
        exact ⟨i, by omega, rfl⟩
      · exact Or.inr hxR
    have hbad : x ∈ m.inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hx1, hxro⟩
    rw [hdisj] at hbad; exact absurd hbad (by simp)

private theorem load_byte_rsaFrame_array64 {ro : RoState} {outPtr inPtr : BitVec 64}
    {k : Nat} {xs : List (BitVec 64)} {inBs : List UInt8} {R : Mem 64 → Prop} {m mR ml : Mem 64}
    (i : Nat) (hi : i < inBs.length) (hfit : inBs.length < 2 ^ 64)
    (hk8 : 8 * k ≤ 2 ^ 64) (hxsL : xs.length = k) (hR : R mR)
    (hm : (region outPtr (8 * k) ⋆ Eq mR) m) (hml : (array64 outPtr xs ⋆ Eq mR) ml)
    (hr : RsaFrameBytesReadable ro m R inPtr inBs) :
    loadVal (roLoadMem ro.mem ml) i8 (inPtr + BitVec.ofNat 64 i) =
      some (inBs[i]'hi).toBitVec := by
  rcases hr with hram | ⟨hdisj, Rro, hro⟩
  · obtain ⟨R', hmR⟩ := hram mR hR
    rcases sep_iff.mp hml with ⟨mL, _, hu, hd, _, rfl⟩
    have hall : (Eq (inBs.At inPtr) ⋆ (R' ⋆ Eq mL)) ml := by
      have h1 : (Eq mL ⋆ (Eq (inBs.At inPtr) ⋆ R')) ml :=
        sep_iff.mpr ⟨mL, mR, hu, hd, rfl, hmR⟩
      fperm h1
    exact load_byte_off_ro ro inPtr inBs inBs.length i (R' ⋆ Eq mL) ml rfl hi hfit hall
  · have hdisjL := mem_disj_ro_of_array64_eq_mR hk8 hxsL hm hml hdisj
    exact load_byte_off_ro_mem ro inPtr inBs inBs.length i Rro ml hdisjL rfl hi hfit hro

/-- FrameCalc V2.9 WP proof for `bssl_rsa_bytes_to_limbs`. -/
public theorem bssl_rsa_bytes_to_limbs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaBytesToLimbsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_bytes_to_limbs_body a m Q X := by
  rintro ⟨outPtr, k, inPtr, inLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_bytes_to_limbs_body
  dsimp only [bsslRsaBytesToLimbsSpec] at hspec
  have hmaxL : rsaMaxLimbs = 64 := rfl
  by_cases hout0 : outPtr = 0#64
  · subst hout0; rw [ite_eq_left (Or.inl rfl)] at hspec; sym => fsteps_nogrp
  by_cases hk0 : k = 0#64
  · subst hk0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; sym => fsteps_nogrp
  by_cases hkGt : k.toNat > rsaMaxLimbs
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hkGt)))] at hspec
    have hkGt64 : 64 < k.toNat := by omega
    sym => fsteps_nogrp
  have hkLe64 : k.toNat ≤ 64 := by omega
  have hshl3 : (k <<< ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat =
      8 * k.toNat := by
    have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
    rw [hs3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : k.toNat * 2 ^ 3 < 2 ^ 64)]
    omega
  by_cases hinGt : inLen.toNat > 8 * k.toNat
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl hinGt))))] at hspec
    have hugt : ((k <<< ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).ult inLen) = true := by
      simp only [BitVec.ult, hshl3, decide_eq_true_eq]; omega
    sym => fsteps_nogrp
  have hinLe : inLen.toNat ≤ 8 * k.toNat := by omega
  have hugtF : ((k <<< ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).ult inLen) = false := by
    simp only [BitVec.ult, hshl3, decide_eq_false_iff_not]; omega
  by_cases hinNull : inLen ≠ 0#64 ∧ inPtr = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hinNull))))] at hspec
    rcases hinNull with ⟨hinNe, rfl⟩
    have hinPos : 0 < inLen.toNat := by
      have : inLen.toNat ≠ 0 := fun h => hinNe (BitVec.eq_of_toNat_eq h); omega
    sym => fsteps_nogrp
  have hnoBad : ¬ (outPtr = 0#64 ∨ k = 0#64 ∨ k.toNat > rsaMaxLimbs ∨ inLen.toNat > 8 * k.toNat ∨
      (inLen ≠ 0#64 ∧ inPtr = 0#64)) := by
    intro h; rcases h with h | h | h | h | h
    · exact hout0 h
    · exact hk0 h
    · exact hkGt h
    · exact hinGt h
    · exact hinNull h
  rw [ite_eq_right hnoBad] at hspec
  obtain ⟨inBs, R, hinBsL, hmReg, hrIn, hQ⟩ := hspec
  rcases sep_iff.mp hmReg with ⟨mOut, mR, huM, hdM, hOutReg, hR⟩
  have hmSplit : (region outPtr (8 * k.toNat) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mOut, mR, huM, hdM, hOutReg, rfl⟩
  obtain ⟨initArr, hinitL, hmArr⟩ :=
    region_to_array64 k.toNat outPtr (Eq mR) m (by omega) hmSplit
  have hCheck : inLen = 0#64 ∨ inPtr ≠ 0#64 := by
    by_cases hl0 : inLen = 0#64
    · exact Or.inl hl0
    · exact Or.inr (fun h => hinNull ⟨hl0, h⟩)
  sym => fsteps_nogrp; all_goals tactic =>
    -- Loop 1: zero out[0..k)
    let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
      idx.toNat ≤ k.toNat ∧
      (array64 outPtr (List.replicate idx.toNat 0#64 ++ initArr.drop idx.toNat) ⋆ Eq mR) ml
    refine rsa_wpRoInd_loop_inv Inv1 (fun (idx, ()) _ => k.toNat - idx.toNat)
      (fun J1 hJ1 => hJ1 (0#64, ()) m ⟨Nat.zero_le _, by simpa using hmArr⟩)
      (fun J1 (idx, ()) ml ⟨hile1, hml1⟩ ih1 => ?_)
    by_cases hlt1 : idx.toNat < k.toNat
    · let cur := List.replicate idx.toNat 0#64 ++ initArr.drop idx.toNat
      have hcurL : cur.length = k.toNat := by simp [cur, hinitL]; omega
      have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) :=
        bv64_mul8_eq_ofNat idx (by omega)
      obtain ⟨_, hml1'⟩ := store_u64_array64 idx.toNat (by omega : idx.toNat < cur.length) 0#64 hml1
      have hcurSet : cur.set idx.toNat 0#64 =
          List.replicate (idx.toNat + 1) 0#64 ++ initArr.drop (idx.toNat + 1) := by
        dsimp only [cur]
        rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
          List.drop_eq_getElem_cons (by omega : idx.toNat < initArr.length),
          List.set_cons_zero, List.replicate_succ', List.append_assoc, List.singleton_append]
      have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
        have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hml1'Eq : (array64 outPtr (cur.set idx.toNat 0#64) ⋆ Eq mR)
          (Mem.storeInt ml (outPtr + idx * 8#64) 8 (0#64).toInt) := by
        have hstEq : storeMem ml i64 (outPtr + BitVec.ofNat 64 (8 * idx.toNat)) 0#64 =
            Mem.storeInt ml (outPtr + idx * 8#64) 8 (0#64).toInt := by
          rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
          rw [BitVec.setWidth_eq]
        rwa [hstEq] at hml1'
      have hdec1 : k.toNat - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
          k.toNat - idx.toNat := by rw [hidx1]; omega
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        tactic => exact hdec1
        tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hcurSet]; exact hml1'Eq⟩
    · have hidxEq : idx.toNat = k.toNat := by omega
      rw [hidxEq, ← hinitL, List.drop_length, List.append_nil, hinitL] at hml1
      dsimp only [Blocks.get]
      sym => fsteps_nogrp; tactic =>
        -- Loop 2: accumulate big-endian bytes into out[0..k)
        let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m2l =>
          i.toNat ≤ inLen.toNat ∧
          (array64 outPtr (b2lState k.toNat inBs i.toNat) ⋆ Eq mR) m2l
        refine rsa_wpRoInd_loop_inv Inv2 (fun (i, ()) _ => inLen.toNat - i.toNat)
          (fun J2 hJ2 => hJ2 (0#64, ()) ml ⟨Nat.zero_le _, by simpa [b2lState] using hml1⟩)
          (fun J2 (i, ()) m2l ⟨hile2, hm2l⟩ ih2 => ?_)
        by_cases hlt2 : i.toNat < inLen.toNat
        · let revN := inLen.toNat - 1 - i.toNat
          have hrevEq : (inLen - (1 : BitVec 64) - i).toNat = revN := by
            have h1 : (1 : BitVec 64) ≤ inLen := by
              rw [BitVec.le_def]; change 1 ≤ inLen.toNat; omega
            have hs1 : (inLen - (1 : BitVec 64)).toNat = inLen.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le h1]; rfl
            have h2 : i ≤ inLen - (1 : BitVec 64) := by rw [BitVec.le_def, hs1]; omega
            rw [BitVec.toNat_sub_of_le h2, hs1]
          let limbBv := (inLen - (1 : BitVec 64) - i) >>> 3
          have hlimbIdx : limbBv.toNat = revN / 8 := by
            dsimp only [limbBv]
            rw [BitVec.toNat_ushiftRight, hrevEq, Nat.shiftRight_eq_div_pow]
          have hlimbLt : revN / 8 < k.toNat := by dsimp only [revN]; omega
          have hshMod : (((inLen - (1 : BitVec 64) - i) &&& (7 : BitVec 64)) <<< 3).toNat % 64 =
              (revN % 8) * 8 := by
            have hand : ((inLen - (1 : BitVec 64) - i) &&& (7 : BitVec 64)).toNat = revN % 8 := by
              rw [BitVec.toNat_and, hrevEq, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            rw [BitVec.toNat_shiftLeft, hand, Nat.shiftLeft_eq,
              Nat.mod_eq_of_lt (by omega : revN % 8 * 2 ^ 3 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
          have hdiv8 : (limbBv * 8#64).toNat / 8 = revN / 8 := by
            rw [bv64_mul8_eq_ofNat limbBv (by rw [hlimbIdx]; omega), hlimbIdx, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            omega
          let curL := b2lState k.toNat inBs i.toNat
          have hcurLL : curL.length = k.toNat := b2lState_length k.toNat inBs i.toNat
          let oldV := curL[revN / 8]'(by omega)
          have hiOfNat : BitVec.ofNat 64 i.toNat = i :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
          have hiIn : i.toNat < inBs.length := by omega
          have hldIn : loadVal (roLoadMem ro.mem m2l) i8 (inPtr + i) =
              some (inBs[i.toNat]'hiIn).toBitVec := by
            have h := load_byte_rsaFrame_array64 i.toNat hiIn (by omega) (by omega) hcurLL hR
              hmSplit hm2l hrIn
            rwa [hiOfNat] at h
          let newV : BitVec 64 :=
            oldV ||| (BitVec.setWidth 64 (inBs[i.toNat]'hiIn).toBitVec <<< ((revN % 8) * 8))
          have hstateStep : curL.set (revN / 8) newV = b2lState k.toNat inBs (i.toNat + 1) := by
            dsimp only [b2lState, curL, newV, oldV, revN]
            have hrevB : inBs.length - 1 - i.toNat = inLen.toNat - 1 - i.toNat := by omega
            have hgetB : inBs.getD i.toNat 0 = inBs[i.toNat]'hiIn := by
              simp [List.getD, hiIn]
            have hgetOld : (b2lState k.toNat inBs i.toNat).getD ((inLen.toNat - 1 - i.toNat) / 8)
                0#64 = (b2lState k.toNat inBs i.toNat)[(inLen.toNat - 1 - i.toNat) / 8]'(by
                  rw [b2lState_length]; exact hlimbLt) := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [b2lState_length]; exact hlimbLt)]
              rfl
            rw [hrevB, hgetB, hgetOld]
          have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
            have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
            rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdec2 : inLen.toNat - (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
              inLen.toNat - i.toNat := by rw [hi1]; omega
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; all_goals tactic =>
            refine ⟨(inBs[i.toNat]'hiIn).toBitVec, hldIn, ?_⟩
            sym =>
              fsteps_nogrp
              tactic => exact hdec2
              tactic =>
                rename_i m' pk pk_h _ hm'
                refine ⟨by rw [hi1]; omega, ?_⟩
                rw [hi1, ← hstateStep]
                have hpkEq : pk = curL.set (revN / 8) newV := by
                  rw [pk_h]
                  dsimp only [curL, newV, oldV]
                  have hdiv8' : (((inLen - 1#64 - i) >>> 3) * 8#64).toNat / 8 = revN / 8 := hdiv8
                  have hshMod' :
                      (((inLen - 1#64 - i) &&& 7#64) <<< 3).toNat % 64 = (revN % 8) * 8 := hshMod
                  simp only [hdiv8', hshMod']
                rwa [hpkEq] at hm'
        · have hiEq : i.toNat = inLen.toNat := by omega
          rw [hiEq, ← hinBsL, b2lState_eq_beBytesToLimbs k.toNat inBs (by omega)] at hm2l
          have hmFin : (array64 outPtr (u64LimbsToBv (beBytesToLimbs k.toNat inBs)) ⋆ R) m2l :=
            sep_mono_r (fun _ heq => heq ▸ hR) hm2l
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; tactic => exact hmFin

#assert_std3 bssl_rsa_bytes_to_limbs_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
