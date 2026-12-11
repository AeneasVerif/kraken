/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefinesBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 `addMul32` Guard Policy & Speculative-Shadow Safety
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtAddMulPolicy`)

Internal bridge module for `Bao1xCtEndToEndBridge.lean` exporting:
1. `AddMulCtExtraInv` & `addMul32CtGuardPolicy`: `Bao1xProgGuardPolicy` for `addMul32Bytes`
   (68 bytes / 17 RV32IM instructions + 16-byte NOP pad), discharging all 5 `CoreStepGuard` fields
   and `execEbreak = 0#1` unconditionally.
2. `addMul32_specExCtSafe_of_extraInv`: proves `SpecExCtSafe addMul32Bytes baseAddr ra s`
   unconditionally from `FullCoreInv` + `SpecDecodeBoundInv` + `AddMulCtExtraInv` (the only
   speculative shadow in `addMul32` is the `nop` at `baseAddr + 68`, which has `memEn = 0` and
   `branchCtrl = inc`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
  DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

section PrivateAddMulCtHelpers

open Kraken.RISCV

private def addMul32CtPadded : ByteArray :=
  addMul32Bytes ++ nopPad16

private theorem addMul32CtPadded_size : addMul32CtPadded.size = 84 := rfl

private def bytesToWordsCtAm : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) :: bytesToWordsCtAm rest
  | _ => []

private theorem bytesToWordsCtAm_length :
    ∀ bs : List UInt8, bs.length % 4 = 0 → (bytesToWordsCtAm bs).length = bs.length / 4
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: rest, h => by
    simp only [bytesToWordsCtAm, List.length_cons] at h ⊢
    have hrest : rest.length % 4 = 0 := by omega
    rw [bytesToWordsCtAm_length rest hrest]; omega

private theorem bv8_append4_eq_ctAm (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = b3 ++ (b2 ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]; grind

private theorem byteAt_mk_toArray_ctAm (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    byteAt (ByteArray.mk bs.toArray) i = bs[i] := by
  unfold byteAt
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  simp only [hsz, hi, ↓reduceDIte]
  rfl

private theorem readU32LE_mk_eq_bytesToWordsCtAm :
    ∀ (bs : List UInt8) (h4 : bs.length % 4 = 0) (k : Nat) (hk : k < bs.length / 4),
      readU32LE (ByteArray.mk bs.toArray) (4 * k) =
        (bytesToWordsCtAm bs)[k]'(by rw [bytesToWordsCtAm_length bs h4]; exact hk)
  | [], _, _, hk => by simp at hk
  | [_], h, _, _ | [_, _], h, _, _ | [_, _, _], h, _, _ => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h, 0, hk => by
    simp only [bytesToWordsCtAm, List.getElem_cons_zero, Nat.mul_zero]
    unfold readU32LE
    rw [byteAt_mk_toArray_ctAm _ 0 (by simp), byteAt_mk_toArray_ctAm _ 1 (by simp),
      byteAt_mk_toArray_ctAm _ 2 (by simp), byteAt_mk_toArray_ctAm _ 3 (by simp)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact (bv8_append4_eq_ctAm _ _ _ _).symm
  | b0 :: b1 :: b2 :: b3 :: rest, h, k + 1, hk => by
    have hrest : rest.length % 4 = 0 := by simp at h; omega
    have hk' : k < rest.length / 4 := by simp at hk; omega
    simp only [bytesToWordsCtAm, List.getElem_cons_succ]
    rw [← readU32LE_mk_eq_bytesToWordsCtAm rest hrest k hk']
    unfold readU32LE
    have h0 : 4 * (k + 1) < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h1 : 4 * (k + 1) + 1 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h2 : 4 * (k + 1) + 2 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h3 : 4 * (k + 1) + 3 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    rw [byteAt_mk_toArray_ctAm _ _ h0, byteAt_mk_toArray_ctAm _ _ h1,
      byteAt_mk_toArray_ctAm _ _ h2, byteAt_mk_toArray_ctAm _ _ h3,
      byteAt_mk_toArray_ctAm rest (4 * k) (by omega),
      byteAt_mk_toArray_ctAm rest (4 * k + 1) (by omega),
      byteAt_mk_toArray_ctAm rest (4 * k + 2) (by omega),
      byteAt_mk_toArray_ctAm rest (4 * k + 3) (by omega)]
    have e3 : 4 * (k + 1) + 3 = 4 * k + 7 := by omega
    simp only [e3]
    rfl

private def addMul32WordList : List (BitVec 32) :=
  bytesToWordsCtAm addMul32ByteList

private theorem addMul32WordList_length : addMul32WordList.length = 17 := by
  rw [addMul32WordList, bytesToWordsCtAm_length addMul32ByteList
    (by rw [addMul32ByteList_length]), addMul32ByteList_length]

private def addMul32WordAt (k : Nat) : BitVec 32 :=
  (addMul32WordList[k]?).getD 0x00000013#32

private theorem readU32LE_addMul32_eq_wordAt (k : Nat) (hk : k < 17) :
    readU32LE addMul32Bytes (4 * k) = addMul32WordAt k := by
  have hlt : k < addMul32WordList.length := by rw [addMul32WordList_length]; exact hk
  unfold addMul32WordAt addMul32Bytes
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact readU32LE_mk_eq_bytesToWordsCtAm addMul32ByteList
    (by rw [addMul32ByteList_length]) k (by rw [addMul32ByteList_length]; exact hk)

private theorem byteAt_append_left_ctAm {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  unfold byteAt
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hi' : i < (a ++ b).size := by omega
  simp only [hi, hi', ↓reduceDIte]
  exact ByteArray.getElem_append_left hi

private theorem byteAt_append_right_ctAm {a b : ByteArray} {i : Nat}
    (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    byteAt (a ++ b) i = byteAt b (i - a.size) := by
  unfold byteAt
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hi' : i < (a ++ b).size := by omega
  have hsub : i - a.size < b.size := by omega
  simp only [hi', hsub, ↓reduceDIte]
  exact ByteArray.getElem_append_right hge

private theorem readU32LE_padded_left_ctAm (k : Nat) (hk : k < 17) :
    readU32LE addMul32CtPadded (4 * k) = addMul32WordAt k := by
  have hsz : addMul32Bytes.size = 68 := addMul32Bytes_size
  have hEq : readU32LE addMul32CtPadded (4 * k) = readU32LE addMul32Bytes (4 * k) := by
    unfold addMul32CtPadded readU32LE
    rw [byteAt_append_left_ctAm (by omega), byteAt_append_left_ctAm (by omega),
      byteAt_append_left_ctAm (by omega), byteAt_append_left_ctAm (by omega)]
  exact hEq.trans (readU32LE_addMul32_eq_wordAt k hk)

private theorem readU32LE_padded_right_ctAm (k : Nat) (hge : 17 ≤ k) (hlt : k < 21) :
    readU32LE addMul32CtPadded (4 * k) = readU32LE nopPad16 (4 * (k - 17)) := by
  have hsz : addMul32Bytes.size = 68 := addMul32Bytes_size
  have hnop : nopPad16.size = 16 := rfl
  unfold addMul32CtPadded readU32LE
  rw [byteAt_append_right_ctAm (by omega) (by omega),
    byteAt_append_right_ctAm (by omega) (by omega),
    byteAt_append_right_ctAm (by omega) (by omega),
    byteAt_append_right_ctAm (by omega) (by omega)]
  have e0 : 4 * k - addMul32Bytes.size = 4 * (k - 17) := by omega
  have e1 : 4 * k + 1 - addMul32Bytes.size = 4 * (k - 17) + 1 := by omega
  have e2 : 4 * k + 2 - addMul32Bytes.size = 4 * (k - 17) + 2 := by omega
  have e3 : 4 * k + 3 - addMul32Bytes.size = 4 * (k - 17) + 3 := by omega
  rw [e0, e1, e2, e3]

private theorem readU32LE_nopPad16_eq_ctAm (k : Nat) (hk : k < 4) :
    readU32LE nopPad16 (4 * k) = 0x00000013#32 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private def checkRangeCtAm (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => p (lo + n) && checkRangeCtAm p lo n

private theorem checkRangeCtAm_spec {p : Nat → Bool} :
    ∀ lo n, checkRangeCtAm p lo n = true → ∀ i, lo ≤ i → i < lo + n → p i = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, n + 1, h, i, hlo, hhi => by
    simp only [checkRangeCtAm, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | rfl
    · exact checkRangeCtAm_spec lo n h.2 i hlo hlt
    · exact h.1

private theorem checkAll17_ctAm {p : Nat → Bool}
    (h0 : checkRangeCtAm p 0 6 = true)
    (h1 : checkRangeCtAm p 6 6 = true)
    (h2 : checkRangeCtAm p 12 5 = true) :
    ∀ i < 17, p i = true := by
  intro i hi
  by_cases h6 : i < 6
  · exact checkRangeCtAm_spec 0 6 h0 i (Nat.zero_le _) h6
  · by_cases h12 : i < 12
    · exact checkRangeCtAm_spec 6 6 h1 i (by omega) h12
    · exact checkRangeCtAm_spec 12 5 h2 i (by omega) hi

private theorem imgAllWordsLoop_of_forall_ctAm {p : BitVec 32 → Bool} {img : ByteArray} :
    ∀ n, (∀ k < n, p (readU32LE img (4 * k)) = true) → imgAllWordsLoop p img n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold imgAllWordsLoop
    rw [h n (Nat.lt_succ_self n),
      imgAllWordsLoop_of_forall_ctAm n (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    rfl

private theorem addMul32CtPadded_allWords_of_chunks {p : BitVec 32 → Bool}
    (h0 : checkRangeCtAm (fun i => p (addMul32WordAt i)) 0 6 = true)
    (h1 : checkRangeCtAm (fun i => p (addMul32WordAt i)) 6 6 = true)
    (h2 : checkRangeCtAm (fun i => p (addMul32WordAt i)) 12 5 = true)
    (hNop : p 0x00000013#32 = true) :
    imgAllWordsBool p addMul32CtPadded = true := by
  unfold imgAllWordsBool
  rw [addMul32CtPadded_size, Bool.and_eq_true, beq_iff_eq]
  refine ⟨by decide, imgAllWordsLoop_of_forall_ctAm _ fun k hk => ?_⟩
  by_cases h17 : k < 17
  · rw [readU32LE_padded_left_ctAm k h17]
    exact checkAll17_ctAm h0 h1 h2 k h17
  · rw [readU32LE_padded_right_ctAm k (by omega) (by omega),
      readU32LE_nopPad16_eq_ctAm (k - 17) (by omega)]
    exact hNop

private def wordBareMModeBoolCtAm (w : BitVec 32) : Bool :=
  isBareMModeRv32imInstBool w && btfnOffsetAlignedBool w

private theorem addMul32Ct_bareMMode_c0 :
    checkRangeCtAm (fun i => wordBareMModeBoolCtAm (addMul32WordAt i)) 0 6 = true := by decide
private theorem addMul32Ct_bareMMode_c1 :
    checkRangeCtAm (fun i => wordBareMModeBoolCtAm (addMul32WordAt i)) 6 6 = true := by decide
private theorem addMul32Ct_bareMMode_c2 :
    checkRangeCtAm (fun i => wordBareMModeBoolCtAm (addMul32WordAt i)) 12 5 = true := by decide

private theorem addMul32CtPadded_bareMMode :
    imgAllBareMModeBool addMul32CtPadded = true :=
  addMul32CtPadded_allWords_of_chunks
    addMul32Ct_bareMMode_c0 addMul32Ct_bareMMode_c1 addMul32Ct_bareMMode_c2 (by decide)

private theorem addMul32Ct_fullWord_c0 :
    checkRangeCtAm (fun i => isFullWordIfStoreBool (addMul32WordAt i)) 0 6 = true := by decide
private theorem addMul32Ct_fullWord_c1 :
    checkRangeCtAm (fun i => isFullWordIfStoreBool (addMul32WordAt i)) 6 6 = true := by decide
private theorem addMul32Ct_fullWord_c2 :
    checkRangeCtAm (fun i => isFullWordIfStoreBool (addMul32WordAt i)) 12 5 = true := by decide

private theorem addMul32CtPadded_fullWord :
    imgAllStoresFullWordBool addMul32CtPadded = true :=
  addMul32CtPadded_allWords_of_chunks
    addMul32Ct_fullWord_c0 addMul32Ct_fullWord_c1 addMul32Ct_fullWord_c2 (by decide)

private def isAddMulCtUnbypRd (r : BitVec 5) : Bool :=
  r == 1#5 || r == 5#5 || r == 6#5 || r == 10#5

private def wordUnusedRegSafeBoolCtAm (w : BitVec 32) : Bool :=
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)
  let rd := w.extractLsb' 7 5
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let stageOk :=
    !(d.ctrl.rfWe == 1#1 && (d.ctrl.bypEx != 1#1 || d.ctrl.bypMem != 1#1)) || isAddMulCtUnbypRd rd
  let dec1Ok := !(d.rs1Use == 0#1) || !isAddMulCtUnbypRd rs1
  let dec2Ok := !(d.rs2Use == 0#1) || !isAddMulCtUnbypRd rs2
  stageOk && dec1Ok && dec2Ok

private def imgUnusedRegSafeLoopCtAm (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => wordUnusedRegSafeBoolCtAm (readU32LE img (4 * k)) && imgUnusedRegSafeLoopCtAm img k

private theorem imgUnusedRegSafeLoopCtAm_spec {img : ByteArray} :
    ∀ {m : Nat}, imgUnusedRegSafeLoopCtAm img m = true →
      ∀ i < m, wordUnusedRegSafeBoolCtAm (readU32LE img (4 * i)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [imgUnusedRegSafeLoopCtAm, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact imgUnusedRegSafeLoopCtAm_spec h.2 i hlt
    · exact h.1

private theorem imgUnusedRegSafeLoopCtAm_of_forall {img : ByteArray} :
    ∀ m, (∀ i < m, wordUnusedRegSafeBoolCtAm (readU32LE img (4 * i)) = true) →
      imgUnusedRegSafeLoopCtAm img m = true
  | 0, _ => rfl
  | m + 1, h => by
    unfold imgUnusedRegSafeLoopCtAm
    rw [h m (Nat.lt_succ_self m),
      imgUnusedRegSafeLoopCtAm_of_forall m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rfl

private theorem addMul32Ct_unusedReg_c0 :
    checkRangeCtAm (fun i => wordUnusedRegSafeBoolCtAm (addMul32WordAt i)) 0 6 = true := by decide
private theorem addMul32Ct_unusedReg_c1 :
    checkRangeCtAm (fun i => wordUnusedRegSafeBoolCtAm (addMul32WordAt i)) 6 6 = true := by decide
private theorem addMul32Ct_unusedReg_c2 :
    checkRangeCtAm (fun i => wordUnusedRegSafeBoolCtAm (addMul32WordAt i)) 12 5 = true := by decide
private theorem addMul32Ct_unusedReg_nop :
    wordUnusedRegSafeBoolCtAm 0x00000013#32 = true := by decide

private theorem addMul32CtPadded_unusedRegSafe :
    imgUnusedRegSafeLoopCtAm addMul32CtPadded 21 = true :=
  imgUnusedRegSafeLoopCtAm_of_forall 21 fun i hi => by
    by_cases h17 : i < 17
    · rw [readU32LE_padded_left_ctAm i h17]
      exact checkAll17_ctAm addMul32Ct_unusedReg_c0 addMul32Ct_unusedReg_c1
        addMul32Ct_unusedReg_c2 i h17
    · rw [readU32LE_padded_right_ctAm i (by omega) hi,
        readU32LE_nopPad16_eq_ctAm (i - 17) (by omega)]
      exact addMul32Ct_unusedReg_nop

private def isBranchCtrlIncCtAm : BranchCtrl → Bool
  | .inc => true
  | _ => false

private theorem branchCtrl_eq_inc_ctAm {bc : BranchCtrl} (h : isBranchCtrlIncCtAm bc = true) :
    bc = BranchCtrl.inc := by
  cases bc <;> simp [isBranchCtrlIncCtAm] at h ⊢

private def wordPrefixIncBoolCtAm (w : BitVec 32) : Bool :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  isBranchCtrlIncCtAm c.branchCtrl && (c.predBranched == 0#1)

private def imgPrefixIncLoopCtAm (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (readU32LE img (4 * k)))).ctrl
    isBranchCtrlIncCtAm c.branchCtrl && (c.predBranched == 0#1) && imgPrefixIncLoopCtAm img k

private theorem imgPrefixIncLoopCtAm_spec {img : ByteArray} :
    ∀ {m : Nat}, imgPrefixIncLoopCtAm img m = true →
      ∀ i < m,
        let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval
          (readU32LE img (4 * i)))).ctrl
        c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [imgPrefixIncLoopCtAm, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact imgPrefixIncLoopCtAm_spec h.2 i hlt
    · exact ⟨branchCtrl_eq_inc_ctAm h.1.1, h.1.2⟩

private theorem imgPrefixIncLoopCtAm_of_forall {img : ByteArray} :
    ∀ m, (∀ i < m, wordPrefixIncBoolCtAm (readU32LE img (4 * i)) = true) →
      imgPrefixIncLoopCtAm img m = true
  | 0, _ => rfl
  | m + 1, h => by
    unfold imgPrefixIncLoopCtAm
    have hm := h m (Nat.lt_succ_self m)
    dsimp only [wordPrefixIncBoolCtAm] at hm
    dsimp only
    rw [hm, imgPrefixIncLoopCtAm_of_forall m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rfl

private theorem addMul32Ct_prefix16_c0 :
    checkRangeCtAm (fun i => wordPrefixIncBoolCtAm (addMul32WordAt i)) 0 6 = true := by decide
private theorem addMul32Ct_prefix16_c1 :
    checkRangeCtAm (fun i => wordPrefixIncBoolCtAm (addMul32WordAt i)) 6 5 = true := by decide
private theorem addMul32Ct_prefix16_c2 :
    checkRangeCtAm (fun i => wordPrefixIncBoolCtAm (addMul32WordAt i)) 11 5 = true := by decide

private theorem addMul32Ct_prefix16_inc : imgPrefixIncLoopCtAm addMul32CtPadded 16 = true :=
  imgPrefixIncLoopCtAm_of_forall 16 fun i hi => by
    rw [readU32LE_padded_left_ctAm i (by omega)]
    by_cases h6 : i < 6
    · exact checkRangeCtAm_spec 0 6 addMul32Ct_prefix16_c0 i (Nat.zero_le _) h6
    · by_cases h11 : i < 11
      · exact checkRangeCtAm_spec 6 5 addMul32Ct_prefix16_c1 i (by omega) h11
      · exact checkRangeCtAm_spec 11 5 addMul32Ct_prefix16_c2 i (by omega) hi

private theorem addMul32Ct_word60_eq : readU32LE addMul32CtPadded 60 = 0x02010113#32 := by decide
private theorem addMul32Ct_word64_eq : readU32LE addMul32CtPadded 64 = 0x00008067#32 := by decide
private theorem addMul32Ct_word68_eq : readU32LE addMul32CtPadded 68 = 0x00000013#32 := by decide
private theorem addMul32Ct_word72_eq : readU32LE addMul32CtPadded 72 = 0x00000013#32 := by decide
private theorem decode_word60_noMem_ctAm :
    (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x02010113#32)).ctrl.memEn = 0#1 := by
  decide
private theorem decode_word64_props_ctAm :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl
    c.branchCtrl = BranchCtrl.jalr ∧ c.predBranched = 0#1 ∧ c.memEn = 0#1 ∧ c.isDiv = 0#1 := by
  decide
private theorem decode_nop_props_ctAm :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00000013#32)).ctrl
    c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1 ∧ c.memEn = 0#1 := by
  decide

private theorem bv8_append4_assoc_ctAm (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]; grind

private theorem readU32LE_eq_readWord32_ctAm {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hGe : baseAddr.toNat ≤ pc.toNat) (h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) = codeMem.readWord32 pc := by
  let off := pc.toNat - baseAddr.toNat
  have hnw := hM2.no_wrap
  have hByte : ∀ k < 4, (byteAt img (off + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
    intro k hk
    have hlt : off + k < img.size := by omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hAddr, hImg (off + k) hlt]; simp [byteAt, hlt]
  unfold readU32LE PhysMem.readWord32
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  exact bv8_append4_assoc_ctAm _ _ _ _

private theorem pc_mod4_ctAm {pc : BitVec 32} (h : pc.extractLsb' 0 2 = 0#2) :
    pc.toNat % 4 = 0 := by
  simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat h

private theorem addrInRange_weaken_ctAm {baseAddr pc : BitVec 32} {n m : Nat}
    (h : AddrInRange baseAddr n pc) (hle : n ≤ m) : AddrInRange baseAddr m pc :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hle _)⟩

private theorem addrInRange_of_eq_offset_ctAm {baseAddr : BitVec 32} {len off : Nat}
    (hM2 : InM2Aperture baseAddr len) (hoff : off < len) :
    AddrInRange baseAddr len (baseAddr + BitVec.ofNat 32 off) := by
  have hnw := hM2.no_wrap
  have hNat : (baseAddr + BitVec.ofNat 32 off).toNat = baseAddr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem offset_sub_toNat_ctAm {baseAddr : BitVec 32} {len off : Nat}
    (hM2 : InM2Aperture baseAddr len) (hoff : off < len) :
    (baseAddr + BitVec.ofNat 32 off).toNat - baseAddr.toNat = off := by
  have hnw := hM2.no_wrap
  have hNat : (baseAddr + BitVec.ofNat 32 off).toNat = baseAddr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem range64_of_range68_ne64_ctAm {baseAddr pc : BitVec 32}
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (h68 : AddrInRange baseAddr 68 pc)
    (hNe : pc ≠ baseAddr + 64#32) : AddrInRange baseAddr 64 pc := by
  have hnw := hM2.no_wrap; have hPc4 := pc_mod4_ctAm hAl
  have hLo := h68.1; have hHi := h68.2
  refine ⟨hLo, ?_⟩
  by_cases hLt : pc.toNat < baseAddr.toNat + 64
  · exact hLt
  · exfalso
    exact hNe (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

private theorem range68_add4_of_range64_ctAm {baseAddr pc : BitVec 32}
    (hM2 : InM2Aperture baseAddr 84) (h64 : AddrInRange baseAddr 64 pc) :
    AddrInRange baseAddr 68 (pc + 4#32) := by
  have hnw := hM2.no_wrap; have hLo := h64.1; have hHi := h64.2
  have hNat : (pc + 4#32).toNat = pc.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by omega⟩

private theorem branchUnit_inc_zero_ctAm (rs1 : BitVec 32) (pcHi : BitVec 31)
    (instHi : BitVec 25) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pcHi, instHi, srcOut, ()))).branchDo = 0#1 := by
  change (0#1 ^^^ 0#1) = 0#1; decide

private theorem branchUnit_jalr_one_ctAm (rs1 : BitVec 32) (pcHi : BitVec 31)
    (instHi : BitVec 25) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pcHi, instHi, srcOut, ()))).branchDo = 1#1 := by
  change (1#1 ^^^ 0#1) = 1#1; decide

private theorem prefix16_ctrl_ctAm {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32CtPadded)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (h64 : AddrInRange baseAddr 64 pc) :
    let inst := codeMem.readWord32 pc
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1 := by
  have hPc4 := pc_mod4_ctAm hAl; have hLo := h64.1; have hHi := h64.2
  have h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ addMul32CtPadded.size := by
    rw [addMul32CtPadded_size]; omega
  have hW := readU32LE_eq_readWord32_ctAm hImg (by rwa [addMul32CtPadded_size]) hLo h4
  have hIdx : (pc.toNat - baseAddr.toNat) / 4 < 16 := by omega
  have hMul : 4 * ((pc.toNat - baseAddr.toNat) / 4) = pc.toNat - baseAddr.toNat := by omega
  have hP := imgPrefixIncLoopCtAm_spec addMul32Ct_prefix16_inc _ hIdx
  rw [hMul, hW] at hP; exact hP

private theorem nextPc_eq_add4_of_inc_ctAm {pc inst : BitVec 32} {regs : Fin 32 → BitVec 32}
    {mem mem' : PhysMem} {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem')
    (hInc : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl =
      BranchCtrl.inc) : nextPc = pc + 4#32 := by
  have hEx := hExec.2; dsimp only at hEx
  split at hEx
  · exact hEx.2.2.1
  · have hNp := hEx.2.2.1; rw [hInc, branchUnit_inc_zero_ctAm] at hNp; simpa using hNp

private theorem btfn_eq_add4_of_pred0_ctAm {pc inst : BitVec 32}
    (hPr0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 0#1) :
    btfnPredNextPc pc inst = pc + 4#32 := by
  unfold btfnPredNextPc; dsimp only; rw [hPr0]; simp

private theorem mem_branchDo_zero_of_range64_ctAm
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv addMul32CtPadded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m) (h64 : AddrInRange baseAddr 64 m.pc) :
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 ∧
    m.nextPc = m.pc + 4#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned h64
  rw [hMs.fetchedCode] at hCtrl
  have hBd0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
    rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    change (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (m.ctrl.branchCtrl.toQ, m.ctrl.predBranched, 0#1, _, _, _, _, ()))).branchDo = 0#1
    rw [show m.ctrl.branchCtrl = BranchCtrl.inc from hCtrl.1,
      show m.ctrl.predBranched = 0#1 from hCtrl.2]
    exact branchUnit_inc_zero_ctAm _ _ _ _
  exact ⟨hBd0, nextPc_eq_add4_of_inc_ctAm hMs.execMatch hCtrl.1⟩

private theorem word_at_60_64_ctAm {codeMem : PhysMem} {baseAddr : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32CtPadded) (hM2 : InM2Aperture baseAddr 84) :
    codeMem.readWord32 (baseAddr + 60#32) = 0x02010113#32 ∧
    codeMem.readWord32 (baseAddr + 64#32) = 0x00008067#32 := by
  have hM2P : InM2Aperture baseAddr addMul32CtPadded.size := by rwa [addMul32CtPadded_size]
  have h60R := addrInRange_of_eq_offset_ctAm hM2 (show 60 < 84 by decide)
  have h60S := offset_sub_toNat_ctAm hM2 (show 60 < 84 by decide)
  have h64R := addrInRange_of_eq_offset_ctAm hM2 (show 64 < 84 by decide)
  have h64S := offset_sub_toNat_ctAm hM2 (show 64 < 84 by decide)
  exact ⟨by rw [← readU32LE_eq_readWord32_ctAm hImg hM2P h60R.1
              (by rw [addMul32CtPadded_size, h60S]; decide), h60S, addMul32Ct_word60_eq],
         by rw [← readU32LE_eq_readWord32_ctAm hImg hM2P h64R.1
              (by rw [addMul32CtPadded_size, h64S]; decide), h64S, addMul32Ct_word64_eq]⟩

private theorem mem_at64_props_ctAm
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv addMul32CtPadded baseAddr s env g) (hM2 : InM2Aperture baseAddr 84)
    (hMG : g.memG = some m) (h64 : m.pc = baseAddr + 64#32) :
    m.inst = 0x00008067#32 ∧
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 ∧
    m.ctrl.isDiv = 0#1 ∧
    btfnPredNextPc m.pc m.inst = baseAddr + 68#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  have hInst : m.inst = 0x00008067#32 := by
    rw [← hMs.fetchedCode, h64]; exact (word_at_60_64_ctAm hFull.pipe.codeMemHasImg hM2).2
  have hD := decode_word64_props_ctAm
  have hBd1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 := by
    rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    change (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (m.ctrl.branchCtrl.toQ, m.ctrl.predBranched, 0#1, _, _, _, _, ()))).branchDo = 1#1
    have hc1 : m.ctrl.branchCtrl = BranchCtrl.jalr := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.branchCtrl = _
      rw [hInst]; exact hD.1
    have hc2 : m.ctrl.predBranched = 0#1 := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.predBranched = _
      rw [hInst]; exact hD.2.1
    rw [hc1, hc2]; exact branchUnit_jalr_one_ctAm _ _ _ _
  have hDiv0 : m.ctrl.isDiv = 0#1 := by
    change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv = 0#1
    rw [hInst]; exact hD.2.2.2
  have hBtfn : btfnPredNextPc m.pc m.inst = baseAddr + 68#32 := by
    rw [h64, hInst, btfn_eq_add4_of_pred0_ctAm hD.2.1, BitVec.add_assoc]; rfl
  exact ⟨hInst, hBd1, hDiv0, hBtfn⟩

private theorem decAccessOk_nop_ctAm (pc : BitVec 32) (g : PipeGhost) :
    let inst : BitVec 32 := 0x00000013#32
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := g.archReg3 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := g.archReg3 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
    (c.memEn = 1#1 →
      Lsu.lsuIsMisalignedMod.eval
        (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
      InM2Addr srcOut.2.2.1) ∧
    (c.memEn = 0#1 → brOut.branchDo = 1#1 →
      (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) := by
  have hN := decode_nop_props_ctAm
  refine ⟨fun h => absurd (hN.2.2.symm.trans h) (by decide), fun _ hBd => ?_⟩
  rw [hN.1, branchUnit_inc_zero_ctAm] at hBd; cases hBd

private theorem word_at_nop_ctAm {codeMem : PhysMem} {baseAddr : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32CtPadded) (hM2 : InM2Aperture baseAddr 84) :
    codeMem.readWord32 (baseAddr + 68#32) = 0x00000013#32 ∧
    codeMem.readWord32 (baseAddr + 72#32) = 0x00000013#32 := by
  have h68R := addrInRange_of_eq_offset_ctAm hM2 (show 68 < 84 by decide)
  have h68S := offset_sub_toNat_ctAm hM2 (show 68 < 84 by decide)
  have h72R := addrInRange_of_eq_offset_ctAm hM2 (show 72 < 84 by decide)
  have h72S := offset_sub_toNat_ctAm hM2 (show 72 < 84 by decide)
  refine ⟨?_, ?_⟩
  · rw [← readU32LE_eq_readWord32_ctAm hImg (by rwa [addMul32CtPadded_size]) h68R.1
      (by rw [addMul32CtPadded_size, h68S]; decide), h68S, addMul32Ct_word68_eq]
  · rw [← readU32LE_eq_readWord32_ctAm hImg (by rwa [addMul32CtPadded_size]) h72R.1
      (by rw [addMul32CtPadded_size, h72S]; decide), h72S, addMul32Ct_word72_eq]

private theorem decUnusedReg_of_static_ctAm
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv addMul32CtPadded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hDecFetch : env.codeMem.readWord32 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
      qget((icDecode (cpuICache s.1)) .fetchData))
    (hDecIn : AddrInRange baseAddr 84 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc)
    (hExIn : ∀ e, g.exG = some e → AddrInRange baseAddr 84 e.pc)
    (hMemIn : ∀ m, g.memG = some m → AddrInRange baseAddr 84 m.pc) :
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    (d.rs1Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 15 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 15 5 → mem.ctrl.bypMem = 1#1)) ∧
    (d.rs2Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 20 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 20 5 → mem.ctrl.bypMem = 1#1)) := by
  have hWordAt : ∀ pc : BitVec 32, pc.extractLsb' 0 2 = 0#2 → AddrInRange baseAddr 84 pc →
      ∃ idx < 21, env.codeMem.readWord32 pc = readU32LE addMul32CtPadded (4 * idx) := by
    intro pc hAl hR
    have hPc4 := pc_mod4_ctAm hAl; have hLo := hR.1; have hHi := hR.2
    have hIdx : (pc.toNat - baseAddr.toNat) / 4 < 21 := by omega
    have hMul : 4 * ((pc.toNat - baseAddr.toNat) / 4) = pc.toNat - baseAddr.toNat := by omega
    have h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ addMul32CtPadded.size := by
      rw [addMul32CtPadded_size]; omega
    exact ⟨(pc.toNat - baseAddr.toNat) / 4, hIdx, by
      rw [hMul]; exact (readU32LE_eq_readWord32_ctAm hFull.pipe.codeMemHasImg
        (by rwa [addMul32CtPadded_size]) hLo h4).symm⟩
  obtain ⟨jDec, hjDec, hDecW⟩ := hWordAt _ hFull.pipe.bareMMode.decodePcAligned hDecIn
  rw [hDecFetch] at hDecW
  have hDecSafe : wordUnusedRegSafeBoolCtAm qget((icDecode (cpuICache s.1)) .fetchData) = true := by
    rw [hDecW]; exact imgUnusedRegSafeLoopCtAm_spec addMul32CtPadded_unusedRegSafe jDec hjDec
  simp only [wordUnusedRegSafeBoolCtAm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq] at hDecSafe
  have hStageSafe : ∀ wStage : BitVec 32,
      (∃ i < 21, wStage = readU32LE addMul32CtPadded (4 * i)) →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.rfWe = 1#1 →
      isAddMulCtUnbypRd (wStage.extractLsb' 7 5) = false →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.bypEx = 1#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.bypMem = 1#1 := by
    rintro wStage ⟨i, hi, rfl⟩ hRf hNotU
    have hS := imgUnusedRegSafeLoopCtAm_spec addMul32CtPadded_unusedRegSafe i hi
    simp only [wordUnusedRegSafeBoolCtAm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hS
    rcases hS.1.1 with (h1 | ⟨hEx1, hMem1⟩) | hU
    · exact absurd hRf h1
    · exact ⟨bne_eq_false_iff_eq.mp hEx1, bne_eq_false_iff_eq.mp hMem1⟩
    · exact absurd (hNotU.symm.trans hU) (by decide)
  have hExOne : ∀ (rs : BitVec 5), isAddMulCtUnbypRd rs = false →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.rfWe = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.inst.extractLsb' 7 5 = rs →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.bypEx = 1#1 := by
    intro rs hNotU hV hRf hRd
    obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hV)
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    obtain ⟨i, hi, hW⟩ := hWordAt e.pc hEs.pcAligned (hExIn e hEG)
    have hM := hEs.stageMatch
    rw [hM.2.2.2.1] at hRf ⊢; rw [hM.2.1] at hRd
    exact (hStageSafe e.inst ⟨i, hi, hEs.fetchedCode.symm.trans hW⟩ hRf (hRd ▸ hNotU)).1
  have hMemOne : ∀ (rs : BitVec 5), isAddMulCtUnbypRd rs = false →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.wb.rfWe = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.inst.rd = rs →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.bypMem = 1#1 := by
    intro rs hNotU hV hRf hRd
    obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hV)
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨i, hi, hW⟩ := hWordAt m.pc hMs.pcAligned (hMemIn m hMG)
    have hM := hMs.stageMatch
    rw [hM.2.2.2.2.2.2.2.2.2.1] at hRf; rw [hM.2.2.1] at hRd; rw [hM.2.2.2.2.2.2.2.2.2.2.1]
    exact (hStageSafe m.inst ⟨i, hi, hMs.fetchedCode.symm.trans hW⟩ hRf (hRd ▸ hNotU)).2
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hF := hDecSafe.1.2.resolve_left (fun hNe => absurd hU hNe)
    exact ⟨hExOne _ hF, hMemOne _ hF⟩
  · have hF := hDecSafe.2.resolve_left (fun hNe => absurd hU hNe)
    exact ⟨hExOne _ hF, hMemOne _ hF⟩

private theorem wb_none_of_mem_none_and_wb_noMem_ctAm
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost} {wb : StageGhostEntry}
    (hFull : FullCoreInv img baseAddr s env g) (hFull' : FullCoreInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hGuard : CoreStepGuard img baseAddr s env g)
    (hWG : g.wbG = some wb) (hNoMem : wb.ctrl.memEn = 0#1) (hMG : g.memG = none) :
    g'.wbG = none := by
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v0⟩ := stepCpuAclk_fetchStageView s.1 effIn
  have v : FetchStageViewAt s.1 effIn s'.1 := hStep.1.1 ▸ v0
  have w := fetchStageView_wave123 hFull hNoRst hDbgIdle hGuard.decInImg hGuard.btfnAligned v
  have hPtwW0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hFull.pipe.bareMMode.ptwShareZero.2
  have hWbEn0 : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1 :=
    (hFull.pipe.stageSpec.wbSpec wb hWG).ctrlMatch.2.2.2.1.trans hNoMem
  have hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := by
    rw [w.wbStuckEq, v.hLookup.2.2.2.2.2]
    exact ((wbCommit_eval_props _).2.2.1 hWbEn0).2.2 hPtwW0
  have hMemV0 : (cpuStages s.1).2.1.1 = 0#1 := by
    rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1
    · exact h0
    · have := hFull.pipe.memPresence.mpr h1; simp [hMG] at this
  have hWbV0' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid = 0#1 := by
    change (cpuStages s'.1).2.2.1.1 = 0#1
    rw [v.hStgIc.1, w.effRst0, hWS0]
    rcases hSt : cpuStages s.1 with ⟨ex, ⟨mV, mRest⟩, wbSt, ptw, ⟨⟩⟩
    rw [hSt] at hMemV0; change mV = 0#1 at hMemV0; subst hMemV0
    dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
      StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
      StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage,
      StageRegs.MemStageRec.qtype, StageRegs.WbStage, StageRegs.WbStageRec.qtype,
      StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
      StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
      StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    simp
  cases hWG' : g'.wbG with
  | none => rfl
  | some _ =>
    have := hFull'.pipe.wbPresence.mp (by simp [hWG']); rw [hWbV0'] at this; cases this

private theorem pcInImage_of_ev_ne_ctAm {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : Kraken.RISCV.MachineState 32 → Prop} {ks : Kraken.RISCV.MachineState 32}
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) : Kraken.RISCV.pcInImage baseAddr img.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : Kraken.RISCV.pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hs
        simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

private theorem addrInRange_of_pcInImage_ctAm {baseAddr pc : BitVec 32} {len : Nat}
    (h : Kraken.RISCV.pcInImage baseAddr len (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr len pc := by
  have hNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by
    change (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.toNat = pc.toNat
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := pc.isLt; omega : pc.toNat < 2 ^ 64)]
  rcases h with ⟨_, hLo, hHi⟩; rw [hNat] at hLo hHi; exact ⟨hLo, hHi⟩

private theorem int64_ze_ne_ctAm {a b : BitVec 32} (h : a ≠ b) :
    Int64.ofBitVec (a.zeroExtend 64) ≠ Int64.ofBitVec (b.zeroExtend 64) := by
  intro heq; apply h
  have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) heq
  have hSW : ∀ x : BitVec 32, (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt x.isLt]
  simpa [hSW] using h32

end PrivateAddMulCtHelpers

@[expose] public section

open Kraken.RISCV

/-- Extra pipeline-PC invariant for `addMul32Bytes ++ nopPad16`. -/
def AddMulCtExtraInv (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (_env : Bao1xBusEnvState) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 68 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 68 m.pc) ∧
  (∀ e, g.exG = some e →
    AddrInRange baseAddr 68 e.pc ∨
    ((∃ m, g.memG = some m ∧ m.pc = baseAddr + 64#32) ∧ e.pc = baseAddr + 68#32)) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 64#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)

private theorem decodePc_range68_of_exNone_ctAm {baseAddr ra : BitVec 32}
    {P : Kraken.RISCV.MachineState 32 → Prop}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {ks : Kraken.RISCV.MachineState 32}
    (hFull : FullCoreInv addMul32CtPadded baseAddr s env g)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hExt : AddMulCtExtraInv baseAddr s env g) (hRel : Bao1xKrakenRel s env g ks)
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im addMul32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hNe : absPc s.1 ≠ ra) (hEG : g.exG = none)
    (hMemNot64 : ∀ m, g.memG = some m → m.pc ≠ baseAddr + 64#32)
    (hWbNot64 : ∀ w, g.wbG = some w → w.pc ≠ baseAddr + 64#32) :
    AddrInRange baseAddr 68 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
  cases hMG : g.memG with
  | some m =>
    have hm64 := range64_of_range68_ne64_ctAm hM2Pad hBase4
      (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) (hMemNot64 m hMG)
    have hmP := mem_branchDo_zero_of_range64_ctAm hFull hM2Pad hBase4 hMG hm64
    have hCh := hFull.pipe.stageSpec.pcChain.memToNext m hMG hmP.1
    simp only [hEG] at hCh; rw [hCh, hmP.2]
    exact range68_add4_of_range64_ctAm hM2Pad hm64
  | none =>
    cases hWG : g.wbG with
    | some w =>
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hw64 := range64_of_range68_ne64_ctAm hM2Pad hBase4 hWs.pcAligned
        (hExt.1 w hWG) (hWbNot64 w hWG)
      have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2Pad hBase4 hWs.pcAligned hw64
      rw [hWs.fetchedCode] at hCtrl
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG
      simp only [hMG, hEG] at hCh
      rw [hCh, nextPc_eq_add4_of_inc_ctAm hWs.execMatch hCtrl.1]
      exact range68_add4_of_range64_ctAm hM2Pad hw64
    | none =>
      have hPcOld : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = absPc s.1 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG]
      rw [hPcOld]
      exact addrInRange_of_pcInImage_ctAm
        (hRel.pcEq ▸ pcInImage_of_ev_ne_ctAm hev (hRel.pcEq ▸ int64_ze_ne_ctAm hNe))

/-- **CT-3 Guard Policy for `addMul32Bytes` (`<= std3`):**
Discharges all 5 `CoreStepGuard` fields and `execEbreak = 0#1` unconditionally for `addMul32Bytes`.
-/
def addMul32CtGuardPolicy (baseAddr ra : BitVec 32)
    (ks0 : Kraken.RISCV.MachineState 32) (P : Kraken.RISCV.MachineState 32 → Prop)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    Bao1xProgGuardPolicy addMul32Bytes baseAddr baseAddr ra ks0 P where
  ExtraInv := AddMulCtExtraInv baseAddr
  init_extra _ _ _ _ _ _ hW0 hM0 hE0 _ _ :=
    ⟨fun _ h => by simp [hW0] at h, fun _ h => by simp [hM0] at h,
     fun _ h => by simp [hE0] at h, fun _ h => by simp [hW0] at h⟩
  guard_of_inv s env g ks hFull hLock hSpec hExt hRel hDom hev hNe := by
    change FullCoreInv addMul32CtPadded baseAddr s env g at hFull
    have hM2Img : InM2Aperture baseAddr addMul32Bytes.size :=
      ⟨hM2Pad.1, by have := hM2Pad.2; rw [addMul32Bytes_size]; omega⟩
    have hM2P : InM2Aperture baseAddr addMul32CtPadded.size := by rwa [addMul32CtPadded_size]
    have hExIn84 : ∀ e, g.exG = some e → AddrInRange baseAddr 84 e.pc := fun e hEG => by
      rcases hExt.2.2.1 e hEG with h68 | ⟨_, h68Eq⟩
      · exact addrInRange_weaken_ctAm h68 (by decide)
      · rw [h68Eq]; exact addrInRange_of_eq_offset_ctAm hM2Pad (by decide)
    have hMemIn84 : ∀ m, g.memG = some m → AddrInRange baseAddr 84 m.pc := fun m hMG =>
      addrInRange_weaken_ctAm (hExt.2.1 m hMG) (by decide)
    have hWbIn84 : ∀ w, g.wbG = some w → w.isStore = true →
        AddrInRange baseAddr addMul32CtPadded.size w.pc := fun w hWG _ => by
      rw [addMul32CtPadded_size]; exact addrInRange_weaken_ctAm (hExt.1 w hWG) (by decide)
    have hDecClassify : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        (let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
         ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
           (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1) ∧
         (∀ e, g.exG = some e → AddrInRange baseAddr 68 e.pc ∧ e.nextPc = pc) ∧
         AddrInRange baseAddr 68 pc) ∨
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 68#32 ∨
         (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 72#32) := by
      intro hS2
      by_cases hMem64 : ∃ m, g.memG = some m ∧ m.pc = baseAddr + 64#32
      · right; rcases hMem64 with ⟨m, hMG, hm64⟩
        have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hm64
        have hSp := hSpec m hMG hmP.2.1
        have hDec := hSp.2 hS2
        cases hEG : g.exG with
        | none => simp only [hEG] at hDec; exact Or.inl (hDec.trans hmP.2.2.2)
        | some e =>
          simp only [hEG] at hDec
          have hEPc : e.pc = baseAddr + 68#32 := (hSp.1 e hEG).trans hmP.2.2.2
          have hEInst : e.inst = 0x00000013#32 := by
            rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hEPc]
            exact (word_at_nop_ctAm hFull.pipe.codeMemHasImg hM2Pad).1
          rw [hEPc, hEInst, btfn_eq_add4_of_pred0_ctAm decode_nop_props_ctAm.2.1,
            BitVec.add_assoc] at hDec
          exact Or.inr hDec
      · have hNoMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
          intro hMV1
          obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMV1)
          have hmNe : m.pc ≠ baseAddr + 64#32 := fun heq => hMem64 ⟨m, hMG, heq⟩
          have hm64 := range64_of_range68_ne64_ctAm hM2Pad hBase4
            (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) hmNe
          exact (mem_branchDo_zero_of_range64_ctAm hFull hM2Pad hBase4 hMG hm64).1
        have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun h =>
          absurd ((hNoMB h.1).symm.trans h.2) (by decide)
        have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
            ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
          rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid with h0 | h1
          · simp [h0]
          · simp [h1, hNoMB h1]
        cases hEG : g.exG with
        | some e =>
          have hE68 : AddrInRange baseAddr 68 e.pc := by
            rcases hExt.2.2.1 e hEG with h68 | ⟨hm, _⟩
            · exact h68
            · exact absurd hm hMem64
          have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hNotMB
          by_cases hE64 : e.pc = baseAddr + 64#32
          · right; left
            have hEInst : e.inst = 0x00008067#32 := by
              rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hE64]
              exact (word_at_60_64_ctAm hFull.pipe.codeMemHasImg hM2Pad).2
            rw [hDecEq, hE64, hEInst, btfn_eq_add4_of_pred0_ctAm decode_word64_props_ctAm.2.1,
              BitVec.add_assoc]; rfl
          · left
            have hEs := hFull.pipe.stageSpec.exSpec e hEG
            have hER64 := range64_of_range68_ne64_ctAm hM2Pad hBase4 hEs.pcAligned hE68 hE64
            have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2Pad hBase4
              hEs.pcAligned hER64
            rw [hEs.fetchedCode] at hCtrl
            have hDecAdd4 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = e.pc + 4#32 :=
              hDecEq.trans (btfn_eq_add4_of_pred0_ctAm hCtrl.2)
            have hENpc : e.nextPc = (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
              rw [nextPc_eq_add4_of_inc_ctAm (hEs.nonSpecMatch hNonSpec).2.2.2.2 hCtrl.1, hDecAdd4]
            refine ⟨hNoMB, fun e' hEG' => ?_,
              hDecAdd4 ▸ range68_add4_of_range64_ctAm hM2Pad hER64⟩
            cases hEG'; exact ⟨hE68, hENpc⟩
        | none =>
          left
          exact ⟨hNoMB, fun _ h => by simp at h,
            decodePc_range68_of_exNone_ctAm hFull hM2Pad hBase4 hExt hRel hev hNe hEG
              (fun m hMG heq => hMem64 ⟨m, hMG, heq⟩)
              (fun w hWG heq => absurd ((hExt.2.2.2 w hWG heq).2.2.symm.trans hS2) (by decide))⟩
    have hDecIn84 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        AddrInRange baseAddr addMul32CtPadded.size
          (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := fun hS2 => by
      rw [addMul32CtPadded_size]
      rcases hDecClassify hS2 with ⟨_, _, h68⟩ | (h68 | h72)
      · exact addrInRange_weaken_ctAm h68 (by decide)
      · rw [h68]; exact addrInRange_of_eq_offset_ctAm hM2Pad (by decide)
      · rw [h72]; exact addrInRange_of_eq_offset_ctAm hM2Pad (by decide)
    have hDecWord : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
        let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        let inst := qget((icDecode (cpuICache s.1)) .fetchData)
        pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧
        IsBareMModeRv32imInst inst ∧ (btfnPredNextPc pc inst).extractLsb' 0 2 = 0#2 := by
      intro hS2 hHv
      have hW := decodeWord_eq_codeMem_of_fetchLockstep hFull hLock hM2P hBase4
        (by rw [addMul32CtPadded_size]) hS2 hHv (hDecIn84 hS2)
      have hB := imgAllBareMModeBool_word_ok hFull.pipe.codeMemHasImg hM2P hBase4
        addMul32CtPadded_bareMMode hW.1 (hDecIn84 hS2)
      rw [hW.2] at hB
      exact ⟨hW.1, hW.2, hB.1, hB.2⟩
    refine
      { decInImg := fun h1 h2 => ⟨(hDecWord h1 h2).1, (hDecWord h1 h2).2.1, (hDecWord h1 h2).2.2.1⟩
        decAccessOk := fun h1 h2 => by
          have hW := hDecWord h1 h2
          rcases hDecClassify h1 with ⟨hNoMB, hExIn, hDec68⟩ | (h68 | h72)
          · exact decAccessOk_of_nonSpec_lookahead hFull hM2Img hRaOut hRel hDom hev hNoMB
              (fun w hWG => hExt.1 w hWG) (fun m hMG => hExt.2.1 m hMG)
              hExIn hDec68 hW.2.1 hW.2.2.1
          · have hInst : qget((icDecode (cpuICache s.1)) .fetchData) = 0x00000013#32 := by
              rw [← hW.2.1, h68]; exact (word_at_nop_ctAm hFull.pipe.codeMemHasImg hM2Pad).1
            dsimp only; rw [hInst]; exact decAccessOk_nop_ctAm _ g
          · have hInst : qget((icDecode (cpuICache s.1)) .fetchData) = 0x00000013#32 := by
              rw [← hW.2.1, h72]; exact (word_at_nop_ctAm hFull.pipe.codeMemHasImg hM2Pad).2
            dsimp only; rw [hInst]; exact decAccessOk_nop_ctAm _ g
        decUnusedReg := fun h1 h2 =>
          decUnusedReg_of_static_ctAm hFull hM2Pad hBase4 (hDecWord h1 h2).2.1
            (by simpa [addMul32CtPadded_size] using hDecIn84 h1) hExIn84 hMemIn84
        fullWord := fullWord_of_fullCoreInv_static hFull hM2P hBase4
          addMul32CtPadded_fullWord hWbIn84
        btfnAligned := fun h1 h2 => (hDecWord h1 h2).2.2.2 }
  preserve_extra s s' env env' inp g g' ks hFull hFull' hLock _ _ _ hExt hRel _ hev
      hStep hNoRst hDbgIdle hGuard hNe _ hCm hSt := by
    change FullCoreInv addMul32CtPadded baseAddr s env g at hFull
    change FullCoreInv addMul32CtPadded baseAddr s' env' g' at hFull'
    have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hStep hNoRst hDbgIdle
      hGuard.decInImg hGuard.btfnAligned
    obtain ⟨_, _, hWbP, hMemP, hExP, hBrFl⟩ := hLS
    by_cases hWb64 : ∃ w, g.wbG = some w ∧ w.pc = baseAddr + 64#32
    · rcases hWb64 with ⟨w, hWG, hw64⟩
      obtain ⟨hMG0, hEG0, hS20⟩ := hExt.2.2.2 w hWG hw64
      have hWInst : w.inst = 0x00008067#32 := by
        rw [← (hFull.pipe.stageSpec.wbSpec w hWG).fetchedCode, hw64]
        exact (word_at_60_64_ctAm hFull.pipe.codeMemHasImg hM2Pad).2
      have hWNoMem : w.ctrl.memEn = 0#1 := by
        change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn = 0#1
        rw [hWInst]; exact decode_word64_props_ctAm.2.2.1
      have hWG0' := wb_none_of_mem_none_and_wb_noMem_ctAm hFull hFull' hStep hNoRst hDbgIdle hGuard
        hWG hWNoMem hMG0
      have hMG0' : g'.memG = none := by
        cases h : g'.memG with
        | none => rfl
        | some m' =>
          rcases hMemP m' h with ⟨_, hE, _⟩ | ⟨_, hM, _⟩
          · simp [hEG0] at hE
          · simp [hMG0] at hM
      have hEG0' : g'.exG = none := by
        cases h : g'.exG with
        | none => rfl
        | some e' =>
          rcases hExP e' h with ⟨_, hS2, _⟩ | ⟨_, hE, _⟩
          · exact absurd (hS20.symm.trans hS2) (by decide)
          · simp [hEG0] at hE
      exact ⟨fun _ h => by simp [hWG0'] at h, fun _ h => by simp [hMG0'] at h,
             fun _ h => by simp [hEG0'] at h, fun _ h => by simp [hWG0'] at h⟩
    have hWbIn68' : ∀ w', g'.wbG = some w' → AddrInRange baseAddr 68 w'.pc := fun w' hWG' => by
      rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨wb, hWG, hEq⟩
      · rw [hEq]; exact hExt.2.1 m hMG
      · rw [hEq]; exact hExt.1 wb hWG
    have hMemIn68' : ∀ m', g'.memG = some m' → AddrInRange baseAddr 68 m'.pc := fun m' hMG' => by
      rcases hMemP m' hMG' with ⟨e, hEG, hEq, hNoMB⟩ | ⟨m, hMG, hEq⟩
      · rw [hEq]
        rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
        · exact h68
        · have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hm64
          have hMV1 := hFull.pipe.memPresence.mp (by simp [hMG])
          exact absurd ((hNoMB hMV1).symm.trans hmP.2.1) (by decide)
      · rw [hEq]; exact hExt.2.1 m hMG
    have hExInv' : ∀ e', g'.exG = some e' →
        AddrInRange baseAddr 68 e'.pc ∨
        ((∃ m', g'.memG = some m' ∧ m'.pc = baseAddr + 64#32) ∧ e'.pc = baseAddr + 68#32) := by
      intro e' hEG'
      rcases hExP e' hEG' with ⟨hPcEq, _, _, hNoMB⟩ | ⟨e, hEG, hEq, hNoMB⟩
      · have hMemNot64 : ∀ m, g.memG = some m → m.pc ≠ baseAddr + 64#32 := fun m hMG hm64 => by
          have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hm64
          exact absurd ((hNoMB (hFull.pipe.memPresence.mp (by simp [hMG]))).symm.trans hmP.2.1)
            (by decide)
        have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun h =>
          absurd ((hNoMB h.1).symm.trans h.2) (by decide)
        cases hEG : g.exG with
        | some e =>
          have hE68 : AddrInRange baseAddr 68 e.pc := by
            rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
            · exact h68
            · exact absurd hm64 (hMemNot64 m hMG)
          have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hNotMB
          by_cases hE64 : e.pc = baseAddr + 64#32
          · right
            have hEInst : e.inst = 0x00008067#32 := by
              rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hE64]
              exact (word_at_60_64_ctAm hFull.pipe.codeMemHasImg hM2Pad).2
            have hE'68 : e'.pc = baseAddr + 68#32 := by
              rw [hPcEq, hDecEq, hE64, hEInst,
                btfn_eq_add4_of_pred0_ctAm decode_word64_props_ctAm.2.1, BitVec.add_assoc]; rfl
            refine ⟨?_, hE'68⟩
            cases hMG' : g'.memG with
            | some m' =>
              refine ⟨m', rfl, ?_⟩
              by_cases hmEq : m'.pc = baseAddr + 64#32
              · exact hmEq
              · exfalso
                have hm64' := range64_of_range68_ne64_ctAm hM2Pad hBase4
                  (hFull'.pipe.stageSpec.memSpec m' hMG').pcAligned (hMemIn68' m' hMG') hmEq
                have hmP' := mem_branchDo_zero_of_range64_ctAm hFull' hM2Pad hBase4 hMG' hm64'
                have hCh' := hFull'.pipe.stageSpec.pcChain.memToNext m' hMG' hmP'.1
                simp only [hEG'] at hCh'
                have hR68' := range68_add4_of_range64_ctAm hM2Pad hm64'
                rw [← hmP'.2, ← hCh', hE'68] at hR68'
                have hSub := offset_sub_toNat_ctAm hM2Pad (show 68 < 84 by decide)
                have := hR68'.2; omega
            | none =>
              exfalso
              cases hWG' : g'.wbG with
              | some w' =>
                have hwNe' : w'.pc ≠ baseAddr + 64#32 := fun heq => by
                  rcases hWbP w' hWG' with ⟨m, hMG, hE⟩ | ⟨wb, hWG, hE⟩
                  · exact hMemNot64 m hMG (hE.symm.trans heq)
                  · exact hWb64 ⟨wb, hWG, hE.symm.trans heq⟩
                have hWs' := hFull'.pipe.stageSpec.wbSpec w' hWG'
                have hw64' := range64_of_range68_ne64_ctAm hM2Pad hBase4 hWs'.pcAligned
                  (hWbIn68' w' hWG') hwNe'
                have hCtrl' := prefix16_ctrl_ctAm hFull'.pipe.codeMemHasImg hM2Pad hBase4
                  hWs'.pcAligned hw64'
                rw [hWs'.fetchedCode] at hCtrl'
                have hCh' := hFull'.pipe.stageSpec.pcChain.wbToNext w' hWG'
                simp only [hMG', hEG'] at hCh'
                have hR68' := range68_add4_of_range64_ctAm hM2Pad hw64'
                rw [← nextPc_eq_add4_of_inc_ctAm hWs'.execMatch hCtrl'.1, ← hCh', hE'68] at hR68'
                have hSub := offset_sub_toNat_ctAm hM2Pad (show 68 < 84 by decide)
                have := hR68'.2; omega
              | none =>
                have hAbs' : absPc s'.1 = baseAddr + 68#32 := by
                  rw [hFull'.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG', hMG', hEG', hE'68]
                rcases bv1_cases qget((coreWbCommit s.1) .fire) with hF0 | hF1
                · have hR68 : AddrInRange baseAddr 68 (absPc s.1) :=
                    addrInRange_of_pcInImage_ctAm
                      (hRel.pcEq ▸ pcInImage_of_ev_ne_ctAm hev (hRel.pcEq ▸ int64_ze_ne_ctAm hNe))
                  rw [← (hSt hF0).2.2, hAbs'] at hR68
                  have hSub := offset_sub_toNat_ctAm hM2Pad (show 68 < 84 by decide)
                  have := hR68.2; omega
                · obtain ⟨w, hWG, _, _, hAbsEq⟩ := hCm hF1
                  have hwNe : w.pc ≠ baseAddr + 64#32 := fun heq => hWb64 ⟨w, hWG, heq⟩
                  have hWs := hFull.pipe.stageSpec.wbSpec w hWG
                  have hw64 := range64_of_range68_ne64_ctAm hM2Pad hBase4 hWs.pcAligned
                    (hExt.1 w hWG) hwNe
                  have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2Pad hBase4
                    hWs.pcAligned hw64
                  rw [hWs.fetchedCode] at hCtrl
                  have hR68 := range68_add4_of_range64_ctAm hM2Pad hw64
                  rw [← nextPc_eq_add4_of_inc_ctAm hWs.execMatch hCtrl.1, ← hAbsEq, hAbs'] at hR68
                  have hSub := offset_sub_toNat_ctAm hM2Pad (show 68 < 84 by decide)
                  have := hR68.2; omega
          · left
            have hEs := hFull.pipe.stageSpec.exSpec e hEG
            have hER64 := range64_of_range68_ne64_ctAm hM2Pad hBase4 hEs.pcAligned hE68 hE64
            have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2Pad hBase4
              hEs.pcAligned hER64
            rw [hEs.fetchedCode] at hCtrl
            rw [hPcEq, hDecEq, btfn_eq_add4_of_pred0_ctAm hCtrl.2]
            exact range68_add4_of_range64_ctAm hM2Pad hER64
        | none =>
          left; rw [hPcEq]
          exact decodePc_range68_of_exNone_ctAm hFull hM2Pad hBase4 hExt hRel hev hNe hEG
            hMemNot64 (fun w hWG heq => hWb64 ⟨w, hWG, heq⟩)
      · left; rw [hEq]
        rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
        · exact h68
        · have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hm64
          exact absurd ((hNoMB (hFull.pipe.memPresence.mp (by simp [hMG]))).symm.trans hmP.2.1)
            (by decide)
    have hWb64Inv' : ∀ w', g'.wbG = some w' → w'.pc = baseAddr + 64#32 →
        g'.memG = none ∧ g'.exG = none ∧
        (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 := by
      intro w' hWG' hw'64
      rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨wb, hWG, hEq⟩
      · have hm64 : m.pc = baseAddr + 64#32 := hEq.symm.trans hw'64
        have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hm64
        have hFl := hBrFl m hMG hmP.2.1
        have hWbNoMem : ∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1 := by
          intro wb hWG
          have hwNe : wb.pc ≠ baseAddr + 64#32 := fun heq => hWb64 ⟨wb, hWG, heq⟩
          have hWs := hFull.pipe.stageSpec.wbSpec wb hWG
          have hw64 := range64_of_range68_ne64_ctAm hM2Pad hBase4 hWs.pcAligned (hExt.1 wb hWG) hwNe
          have hCtrl := prefix16_ctrl_ctAm hFull.pipe.codeMemHasImg hM2Pad hBase4
            hWs.pcAligned hw64
          rw [hWs.fetchedCode] at hCtrl
          have hCh := hFull.pipe.stageSpec.pcChain.wbToNext wb hWG
          simp only [hMG] at hCh
          have hWAdd4 : wb.pc + 4#32 = baseAddr + 64#32 :=
            (nextPc_eq_add4_of_inc_ctAm hWs.execMatch hCtrl.1).symm.trans (hCh.symm.trans hm64)
          have hW60 : wb.pc = baseAddr + 60#32 := by
            have := congrArg (· - 4#32) hWAdd4
            rw [BitVec.add_sub_cancel] at this
            rw [this, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hInst60 : wb.inst = 0x02010113#32 := by
            rw [← hWs.fetchedCode, hW60]
            exact (word_at_60_64_ctAm hFull.pipe.codeMemHasImg hM2Pad).1
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wb.inst)).ctrl.memEn = 0#1
          rw [hInst60]; exact decode_word60_noMem_ctAm
        exact ⟨(hFl.2.2 hmP.2.2.1 hWbNoMem).1, hFl.1, hFl.2.1⟩
      · exact absurd ⟨wb, hWG, hEq.symm.trans hw'64⟩ hWb64
    exact ⟨hWbIn68', hMemIn68', hExInv', hWb64Inv'⟩

/-- **Speculative-Shadow Safety for `addMul32Bytes` (`<= std3`):**
Every speculative or post-image `Ex`-stage instruction in `addMul32Bytes` is the `nop`
(`0x00000013`) at `baseAddr + 68`, so `SpecExCtSafe addMul32Bytes baseAddr ra s` holds
unconditionally! -/
theorem addMul32_specExCtSafe_of_extraInv
    {baseAddr ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv (addMul32Bytes ++ nopPad16) baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : AddMulCtExtraInv baseAddr s env g)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    SpecExCtSafe addMul32Bytes baseAddr ra s := by
  change FullCoreInv addMul32CtPadded baseAddr s env g at hFull
  intro hExV hCond
  obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV)
  have hEs := hFull.pipe.stageSpec.exSpec e hEG
  have hEx68 : e.pc = baseAddr + 68#32 := by
    rcases hCond with ⟨hMemV, hBD | hMemRa⟩ | hNotIn
    · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hM64 : m.pc = baseAddr + 64#32 :=
        Classical.byContradiction fun hNe => by
          have hm64 := range64_of_range68_ne64_ctAm hM2Pad hBase4
            (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) hNe
          have hBD0 := (mem_branchDo_zero_of_range64_ctAm hFull hM2Pad hBase4 hMG hm64).1
          exact absurd (hBD0.symm.trans hBD) (by decide)
      have hmP := mem_at64_props_ctAm hFull hM2Pad hMG hM64
      exact ((hSpec m hMG hBD).1 e hEG).trans hmP.2.2.2
    · exfalso
      obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hMIn := hExt.2.1 m hMG
      have hMPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.pc = m.pc :=
        (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1
      rw [hMPcEq] at hMemRa
      rw [hMemRa] at hMIn
      rw [addMul32Bytes_size] at hRaOut
      rcases hRaOut with hLt | hGe
      · exact absurd hMIn.1 (by omega)
      · exact absurd hMIn.2 (by omega)
    · rcases hExt.2.2.1 e hEG with hIn68 | ⟨_, h68⟩
      · exfalso
        have hEPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.pc = e.pc :=
          hEs.stageMatch.1
        rw [hEPcEq, addMul32Bytes_size] at hNotIn
        exact hNotIn hIn68
      · exact h68
  have hEInst : e.inst = 0x00000013#32 := by
    rw [← hEs.fetchedCode, hEx68]
    exact (word_at_nop_ctAm hFull.pipe.codeMemHasImg hM2Pad).1
  have hCtrlEq := hEs.stageMatch.2.2.2.1
  have hMem0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.memEn = 0#1 := by
    rw [hCtrlEq, hEInst]; rfl
  have hBrInc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.branchCtrl =
      BranchCtrl.inc.toQ := by
    rw [hCtrlEq, hEInst]; rfl
  exact ⟨hMem0, hBrInc⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
