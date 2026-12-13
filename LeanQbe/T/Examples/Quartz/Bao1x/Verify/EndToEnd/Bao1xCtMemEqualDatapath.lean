/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xSumArrayDatapath
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Static & Datapath Lemmas for `ctMemEqual32Bytes`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath`)

Internal helper module for `Bao1xCtMemEqualPolicy.lean`. Provides kernel-decidable static
certificates on `ctMemEqual32Bytes ++ nopPad16` (`408 + 16 = 424` bytes, 102 RV32IM words,
96-byte stack frame) and per-instruction datapath / BTFN / `sp`-`ra` lemmas.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open Kraken.RISCV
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

/-! ## 1. Static Kernel-Checked Properties of `ctMemEqual32Bytes` -/

@[expose] def ctMemEqualWord (i : Nat) : BitVec 32 :=
  readU32LE ctMemEqual32Bytes (4 * i)

@[expose] def ctMemEqualPadded : ByteArray :=
  ctMemEqual32Bytes ++ nopPad16

theorem ctMemEqualPadded_size : ctMemEqualPadded.size = 424 := rfl

private def bytesToWordsCt : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) :: bytesToWordsCt rest
  | _ => []

private theorem bytesToWordsCt_length :
    ∀ bs : List UInt8, bs.length % 4 = 0 → (bytesToWordsCt bs).length = bs.length / 4
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: rest, h => by
    simp only [bytesToWordsCt, List.length_cons] at h ⊢
    have hrest : rest.length % 4 = 0 := by omega
    rw [bytesToWordsCt_length rest hrest]; omega

private theorem bv8_append4_eq_ct (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = b3 ++ (b2 ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]; grind

private theorem byteAt_mk_toArray_ct (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    byteAt (ByteArray.mk bs.toArray) i = bs[i] := by
  unfold byteAt
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  simp only [hsz, hi, ↓reduceDIte]
  rfl

private theorem readU32LE_mk_eq_bytesToWordsCt :
    ∀ (bs : List UInt8) (h4 : bs.length % 4 = 0) (k : Nat) (hk : k < bs.length / 4),
      readU32LE (ByteArray.mk bs.toArray) (4 * k) =
        (bytesToWordsCt bs)[k]'(by rw [bytesToWordsCt_length bs h4]; exact hk)
  | [], _, _, hk => by simp at hk
  | [_], h, _, _ | [_, _], h, _, _ | [_, _, _], h, _, _ => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h, 0, hk => by
    simp only [bytesToWordsCt, List.getElem_cons_zero, Nat.mul_zero]
    unfold readU32LE
    rw [byteAt_mk_toArray_ct _ 0 (by simp), byteAt_mk_toArray_ct _ 1 (by simp),
      byteAt_mk_toArray_ct _ 2 (by simp), byteAt_mk_toArray_ct _ 3 (by simp)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact (bv8_append4_eq_ct _ _ _ _).symm
  | b0 :: b1 :: b2 :: b3 :: rest, h, k + 1, hk => by
    have hrest : rest.length % 4 = 0 := by simp at h; omega
    have hk' : k < rest.length / 4 := by simp at hk; omega
    simp only [bytesToWordsCt, List.getElem_cons_succ]
    rw [← readU32LE_mk_eq_bytesToWordsCt rest hrest k hk']
    unfold readU32LE
    have h0 : 4 * (k + 1) < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h1 : 4 * (k + 1) + 1 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h2 : 4 * (k + 1) + 2 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    have h3 : 4 * (k + 1) + 3 < (b0 :: b1 :: b2 :: b3 :: rest).length := by simp; omega
    rw [byteAt_mk_toArray_ct _ _ h0, byteAt_mk_toArray_ct _ _ h1,
      byteAt_mk_toArray_ct _ _ h2, byteAt_mk_toArray_ct _ _ h3,
      byteAt_mk_toArray_ct rest (4 * k) (by omega),
      byteAt_mk_toArray_ct rest (4 * k + 1) (by omega),
      byteAt_mk_toArray_ct rest (4 * k + 2) (by omega),
      byteAt_mk_toArray_ct rest (4 * k + 3) (by omega)]
    have e3 : 4 * (k + 1) + 3 = 4 * k + 7 := by omega
    simp only [e3]
    rfl

private def ctMemEqualWordList : List (BitVec 32) :=
  bytesToWordsCt ctMemEqual32ByteList

private theorem ctMemEqualWordList_length : ctMemEqualWordList.length = 102 := by
  rw [ctMemEqualWordList, bytesToWordsCt_length ctMemEqual32ByteList
    (by rw [ctMemEqual32ByteList_length]), ctMemEqual32ByteList_length]

private theorem ctMemEqualWord_eq_list (i : Nat) (hi : i < 102) :
    ctMemEqualWord i = ctMemEqualWordList[i]'(by rw [ctMemEqualWordList_length]; exact hi) := by
  unfold ctMemEqualWord ctMemEqual32Bytes
  exact readU32LE_mk_eq_bytesToWordsCt ctMemEqual32ByteList
    (by rw [ctMemEqual32ByteList_length]) i (by rw [ctMemEqual32ByteList_length]; exact hi)

private theorem imgAllWordsLoop_of_forall_ct {p : BitVec 32 → Bool} {img : ByteArray} :
    ∀ n, (∀ k < n, p (readU32LE img (4 * k)) = true) → imgAllWordsLoop p img n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold imgAllWordsLoop
    rw [h n (Nat.lt_succ_self n),
      imgAllWordsLoop_of_forall_ct n (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    rfl

private theorem byteAt_append_left_ct {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  unfold byteAt
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hi' : i < (a ++ b).size := by omega
  simp only [hi, hi', ↓reduceDIte]
  exact ByteArray.getElem_append_left hi

private theorem byteAt_append_right_ct {a b : ByteArray} {i : Nat}
    (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    byteAt (a ++ b) i = byteAt b (i - a.size) := by
  unfold byteAt
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hi' : i < (a ++ b).size := by omega
  have hsub : i - a.size < b.size := by omega
  simp only [hi', hsub, ↓reduceDIte]
  exact ByteArray.getElem_append_right hge

private theorem imgAllWordsBool_append_ct {p : BitVec 32 → Bool} {a b : ByteArray}
    (ha : imgAllWordsBool p a = true) (hb : imgAllWordsBool p b = true) :
    imgAllWordsBool p (a ++ b) = true := by
  have ⟨ha4, haAll⟩ := imgAllWordsBool_spec ha
  have ⟨hb4, hbAll⟩ := imgAllWordsBool_spec hb
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  unfold imgAllWordsBool
  rw [Bool.and_eq_true, beq_iff_eq]
  refine ⟨by omega, imgAllWordsLoop_of_forall_ct _ fun k hk => ?_⟩
  by_cases hka : 4 * k < a.size
  · have h4 : 4 * k + 4 ≤ a.size := by omega
    have hEq : readU32LE (a ++ b) (4 * k) = readU32LE a (4 * k) := by
      unfold readU32LE
      rw [byteAt_append_left_ct (by omega), byteAt_append_left_ct (by omega),
        byteAt_append_left_ct (by omega), byteAt_append_left_ct (by omega)]
    rw [hEq]; exact haAll (4 * k) (by omega) h4
  · have hge : a.size ≤ 4 * k := by omega
    have hlt : 4 * k + 4 ≤ a.size + b.size := by omega
    have hEq : readU32LE (a ++ b) (4 * k) = readU32LE b (4 * k - a.size) := by
      unfold readU32LE
      rw [byteAt_append_right_ct (by omega) (by omega),
        byteAt_append_right_ct (by omega) (by omega),
        byteAt_append_right_ct (by omega) (by omega),
        byteAt_append_right_ct (by omega) (by omega)]
      have e1 : 4 * k + 1 - a.size = 4 * k - a.size + 1 := by omega
      have e2 : 4 * k + 2 - a.size = 4 * k - a.size + 2 := by omega
      have e3 : 4 * k + 3 - a.size = 4 * k - a.size + 3 := by omega
      rw [e1, e2, e3]
    rw [hEq]; exact hbAll (4 * k - a.size) (by omega) (by omega)

private def listAllTrueCt (p : BitVec 32 → Bool) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => p w && listAllTrueCt p ws

private theorem listAllTrueCt_spec {p : BitVec 32 → Bool} :
    ∀ (ws : List (BitVec 32)), listAllTrueCt p ws = true →
      ∀ (k : Nat) (hk : k < ws.length), p ws[k] = true
  | [], _, _, hk => nomatch hk
  | _ :: _, h, 0, _ => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: ws, h, k + 1, hk =>
    listAllTrueCt_spec ws (Bool.and_eq_true _ _ |>.mp h).2 k (Nat.lt_of_succ_lt_succ hk)

private theorem listAllTrueCt_slice_spec {p : BitVec 32 → Bool}
    {ws : List (BitVec 32)} {lo n : Nat}
    (h : listAllTrueCt p ((ws.drop lo).take n) = true)
    (i : Nat) (hlo : lo ≤ i) (hhi : i < lo + n) (hlt : i < ws.length) :
    p ws[i] = true := by
  have hk : i - lo < ((ws.drop lo).take n).length := by
    simp only [List.length_take, List.length_drop]; omega
  have h1 := listAllTrueCt_spec ((ws.drop lo).take n) h (i - lo) hk
  simp only [List.getElem_take, List.getElem_drop] at h1
  have heq : lo + (i - lo) = i := by omega
  simpa [heq] using h1

private theorem imgAllWordsBool_of_ctSlices {p : BitVec 32 → Bool}
    (h0 : listAllTrueCt p ((ctMemEqualWordList.drop 0).take 12) = true)
    (h1 : listAllTrueCt p ((ctMemEqualWordList.drop 12).take 12) = true)
    (h2 : listAllTrueCt p ((ctMemEqualWordList.drop 24).take 12) = true)
    (h3 : listAllTrueCt p ((ctMemEqualWordList.drop 36).take 12) = true)
    (h4 : listAllTrueCt p ((ctMemEqualWordList.drop 48).take 12) = true)
    (h5 : listAllTrueCt p ((ctMemEqualWordList.drop 60).take 12) = true)
    (h6 : listAllTrueCt p ((ctMemEqualWordList.drop 72).take 12) = true)
    (h7 : listAllTrueCt p ((ctMemEqualWordList.drop 84).take 12) = true)
    (h8 : listAllTrueCt p ((ctMemEqualWordList.drop 96).take 6) = true) :
    imgAllWordsBool p ctMemEqual32Bytes = true := by
  unfold imgAllWordsBool
  rw [ctMemEqual32Bytes_size, Bool.and_eq_true, beq_iff_eq]
  refine ⟨by decide, imgAllWordsLoop_of_forall_ct _ fun k hk => ?_⟩
  have hlt : k < 102 := by omega
  have hlen : k < ctMemEqualWordList.length := by rw [ctMemEqualWordList_length]; exact hlt
  have hw : readU32LE ctMemEqual32Bytes (4 * k) = ctMemEqualWordList[k]'hlen :=
    ctMemEqualWord_eq_list k hlt
  rw [hw]
  by_cases c0 : k < 12
  · exact listAllTrueCt_slice_spec h0 k (by omega) c0 hlen
  · by_cases c1 : k < 24
    · exact listAllTrueCt_slice_spec h1 k (by omega) c1 hlen
    · by_cases c2 : k < 36
      · exact listAllTrueCt_slice_spec h2 k (by omega) c2 hlen
      · by_cases c3 : k < 48
        · exact listAllTrueCt_slice_spec h3 k (by omega) c3 hlen
        · by_cases c4 : k < 60
          · exact listAllTrueCt_slice_spec h4 k (by omega) c4 hlen
          · by_cases c5 : k < 72
            · exact listAllTrueCt_slice_spec h5 k (by omega) c5 hlen
            · by_cases c6 : k < 84
              · exact listAllTrueCt_slice_spec h6 k (by omega) c6 hlen
              · by_cases c7 : k < 96
                · exact listAllTrueCt_slice_spec h7 k (by omega) c7 hlen
                · exact listAllTrueCt_slice_spec h8 k (by omega) hlt hlen

private def wordBareMModeBoolCt (w : BitVec 32) : Bool :=
  isBareMModeRv32imInstBool w && btfnOffsetAlignedBool w

private theorem ctMemEqual32_bareMMode_c0 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 0).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c1 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 12).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c2 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 24).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c3 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 36).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c4 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 48).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c5 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 60).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c6 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 72).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c7 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 84).take 12) = true := by decide
private theorem ctMemEqual32_bareMMode_c8 :
    listAllTrueCt wordBareMModeBoolCt ((ctMemEqualWordList.drop 96).take 6) = true := by decide

theorem ctMemEqual32_padded_bareMMode :
    imgAllBareMModeBool ctMemEqualPadded = true :=
  imgAllWordsBool_append_ct
    (imgAllWordsBool_of_ctSlices
      ctMemEqual32_bareMMode_c0 ctMemEqual32_bareMMode_c1 ctMemEqual32_bareMMode_c2
      ctMemEqual32_bareMMode_c3 ctMemEqual32_bareMMode_c4 ctMemEqual32_bareMMode_c5
      ctMemEqual32_bareMMode_c6 ctMemEqual32_bareMMode_c7 ctMemEqual32_bareMMode_c8)
    (by decide)

private theorem ctMemEqual32_fullWord_c0 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 0).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c1 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 12).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c2 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 24).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c3 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 36).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c4 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 48).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c5 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 60).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c6 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 72).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c7 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 84).take 12) = true := by decide
private theorem ctMemEqual32_fullWord_c8 :
    listAllTrueCt isFullWordIfStoreBool ((ctMemEqualWordList.drop 96).take 6) = true := by decide

theorem ctMemEqual32_padded_fullWord :
    imgAllStoresFullWordBool ctMemEqualPadded = true :=
  imgAllWordsBool_append_ct
    (imgAllWordsBool_of_ctSlices
      ctMemEqual32_fullWord_c0 ctMemEqual32_fullWord_c1 ctMemEqual32_fullWord_c2
      ctMemEqual32_fullWord_c3 ctMemEqual32_fullWord_c4 ctMemEqual32_fullWord_c5
      ctMemEqual32_fullWord_c6 ctMemEqual32_fullWord_c7 ctMemEqual32_fullWord_c8)
    (by decide)

theorem ctMemEqualWord_0   : ctMemEqualWord 0   = 0xfa010113#32 :=
  (ctMemEqualWord_eq_list 0 (by decide)).trans rfl
theorem ctMemEqualWord_1   : ctMemEqualWord 1   = 0x04112823#32 :=
  (ctMemEqualWord_eq_list 1 (by decide)).trans rfl
theorem ctMemEqualWord_17  : ctMemEqualWord 17  = 0x0040006f#32 :=
  (ctMemEqualWord_eq_list 17 (by decide)).trans rfl
theorem ctMemEqualWord_23  : ctMemEqualWord 23  = 0x04029463#32 :=
  (ctMemEqualWord_eq_list 23 (by decide)).trans rfl
theorem ctMemEqualWord_24  : ctMemEqualWord 24  = 0x01812283#32 :=
  (ctMemEqualWord_eq_list 24 (by decide)).trans rfl
theorem ctMemEqualWord_25  : ctMemEqualWord 25  = 0x00000313#32 :=
  (ctMemEqualWord_eq_list 25 (by decide)).trans rfl
theorem ctMemEqualWord_38  : ctMemEqualWord 38  = 0x05012083#32 :=
  (ctMemEqualWord_eq_list 38 (by decide)).trans rfl
theorem ctMemEqualWord_39  : ctMemEqualWord 39  = 0x06010113#32 :=
  (ctMemEqualWord_eq_list 39 (by decide)).trans rfl
theorem ctMemEqualWord_40  : ctMemEqualWord 40  = 0x00008067#32 :=
  (ctMemEqualWord_eq_list 40 (by decide)).trans rfl
theorem ctMemEqualWord_41  : ctMemEqualWord 41  = 0x01412283#32 :=
  (ctMemEqualWord_eq_list 41 (by decide)).trans rfl
theorem ctMemEqualWord_42  : ctMemEqualWord 42  = 0x00200313#32 :=
  (ctMemEqualWord_eq_list 42 (by decide)).trans rfl
theorem ctMemEqualWord_101 : ctMemEqualWord 101 = 0xeb5ff06f#32 :=
  (ctMemEqualWord_eq_list 101 (by decide)).trans rfl

@[expose] def ctMemEqualInstOkWordBool (i : Nat) (w : BitVec 32) : Bool :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  let brOk :=
    if i == 17 || i == 101 then isBrJal c.branchCtrl && c.predBranched == 1#1 && c.memEn == 0#1
    else if i == 23 then isBrB c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else if i == 40 then isBrJalr c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else isBrInc c.branchCtrl && c.predBranched == 0#1
  let spOk := (i == 0 || i == 39) || !(c.rfWe == 1#1) || (w.extractLsb' 7 5 != 2#5)
  let stOk :=
    !(c.memEn == 1#1 && c.memWr == 1#1) || i == 1 ||
      (isSrc1Rs1 c.src1Ctrl && isSrc2Ims c.src2Ctrl && c.src2ForceZero == 0#1 &&
       c.srcUseSubLess == 0#1 && w.extractLsb' 15 5 == 2#5 &&
       let immS := ((w.extractLsb' 25 7) ++ (w.extractLsb' 7 5))
       immS.toNat ≤ 76 && immS.toNat % 4 == 0)
  c.isDiv == 0#1 && brOk && spOk && stOk

@[expose] def ctMemEqualInstOkBool (i : Nat) : Bool :=
  ctMemEqualInstOkWordBool i (ctMemEqualWord i)

private def listAllIdxCt (p : Nat → BitVec 32 → Bool) : Nat → List (BitVec 32) → Bool
  | _, [] => true
  | base, w :: ws => p base w && listAllIdxCt p (base + 1) ws

private theorem listAllIdxCt_spec {p : Nat → BitVec 32 → Bool} :
    ∀ (base : Nat) (ws : List (BitVec 32)), listAllIdxCt p base ws = true →
      ∀ (k : Nat) (hk : k < ws.length), p (base + k) ws[k] = true
  | _, [], _, _, hk => nomatch hk
  | base, _ :: _, h, 0, _ => by simpa using (Bool.and_eq_true _ _ |>.mp h).1
  | base, _ :: ws, h, k + 1, hk => by
    have h1 := listAllIdxCt_spec (base + 1) ws (Bool.and_eq_true _ _ |>.mp h).2 k
      (Nat.lt_of_succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem listAllIdxCt_slice_spec {p : Nat → BitVec 32 → Bool}
    {ws : List (BitVec 32)} {lo n : Nat}
    (h : listAllIdxCt p lo ((ws.drop lo).take n) = true)
    (i : Nat) (hlo : lo ≤ i) (hhi : i < lo + n) (hlt : i < ws.length) :
    p i ws[i] = true := by
  have hk : i - lo < ((ws.drop lo).take n).length := by
    simp only [List.length_take, List.length_drop]; omega
  have h1 := listAllIdxCt_spec lo ((ws.drop lo).take n) h (i - lo) hk
  simp only [List.getElem_take, List.getElem_drop] at h1
  have heq : lo + (i - lo) = i := by omega
  simpa [heq] using h1

private theorem checkAll102Idx_of_chunks {p : Nat → BitVec 32 → Bool}
    (h0 : listAllIdxCt p 0 ((ctMemEqualWordList.drop 0).take 10) = true)
    (h1 : listAllIdxCt p 10 ((ctMemEqualWordList.drop 10).take 10) = true)
    (h2 : listAllIdxCt p 20 ((ctMemEqualWordList.drop 20).take 10) = true)
    (h3 : listAllIdxCt p 30 ((ctMemEqualWordList.drop 30).take 10) = true)
    (h4 : listAllIdxCt p 40 ((ctMemEqualWordList.drop 40).take 10) = true)
    (h5 : listAllIdxCt p 50 ((ctMemEqualWordList.drop 50).take 10) = true)
    (h6 : listAllIdxCt p 60 ((ctMemEqualWordList.drop 60).take 10) = true)
    (h7 : listAllIdxCt p 70 ((ctMemEqualWordList.drop 70).take 10) = true)
    (h8 : listAllIdxCt p 80 ((ctMemEqualWordList.drop 80).take 10) = true)
    (h9 : listAllIdxCt p 90 ((ctMemEqualWordList.drop 90).take 10) = true)
    (h10 : listAllIdxCt p 100 ((ctMemEqualWordList.drop 100).take 2) = true) :
    ∀ i < 102, p i (ctMemEqualWord i) = true := by
  intro i hi
  have hlen : i < ctMemEqualWordList.length := by rw [ctMemEqualWordList_length]; exact hi
  rw [ctMemEqualWord_eq_list i hi]
  by_cases c0 : i < 10
  · exact listAllIdxCt_slice_spec h0 i (by omega) c0 hlen
  · by_cases c1 : i < 20
    · exact listAllIdxCt_slice_spec h1 i (by omega) c1 hlen
    · by_cases c2 : i < 30
      · exact listAllIdxCt_slice_spec h2 i (by omega) c2 hlen
      · by_cases c3 : i < 40
        · exact listAllIdxCt_slice_spec h3 i (by omega) c3 hlen
        · by_cases c4 : i < 50
          · exact listAllIdxCt_slice_spec h4 i (by omega) c4 hlen
          · by_cases c5 : i < 60
            · exact listAllIdxCt_slice_spec h5 i (by omega) c5 hlen
            · by_cases c6 : i < 70
              · exact listAllIdxCt_slice_spec h6 i (by omega) c6 hlen
              · by_cases c7 : i < 80
                · exact listAllIdxCt_slice_spec h7 i (by omega) c7 hlen
                · by_cases c8 : i < 90
                  · exact listAllIdxCt_slice_spec h8 i (by omega) c8 hlen
                  · by_cases c9 : i < 100
                    · exact listAllIdxCt_slice_spec h9 i (by omega) c9 hlen
                    · exact listAllIdxCt_slice_spec h10 i (by omega) hi hlen

private theorem ctMemEqualInstOk_c0 :
    listAllIdxCt ctMemEqualInstOkWordBool 0 ((ctMemEqualWordList.drop 0).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c1 :
    listAllIdxCt ctMemEqualInstOkWordBool 10 ((ctMemEqualWordList.drop 10).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c2 :
    listAllIdxCt ctMemEqualInstOkWordBool 20 ((ctMemEqualWordList.drop 20).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c3 :
    listAllIdxCt ctMemEqualInstOkWordBool 30 ((ctMemEqualWordList.drop 30).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c4 :
    listAllIdxCt ctMemEqualInstOkWordBool 40 ((ctMemEqualWordList.drop 40).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c5 :
    listAllIdxCt ctMemEqualInstOkWordBool 50 ((ctMemEqualWordList.drop 50).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c6 :
    listAllIdxCt ctMemEqualInstOkWordBool 60 ((ctMemEqualWordList.drop 60).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c7 :
    listAllIdxCt ctMemEqualInstOkWordBool 70 ((ctMemEqualWordList.drop 70).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c8 :
    listAllIdxCt ctMemEqualInstOkWordBool 80 ((ctMemEqualWordList.drop 80).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c9 :
    listAllIdxCt ctMemEqualInstOkWordBool 90 ((ctMemEqualWordList.drop 90).take 10) = true := by
  decide
private theorem ctMemEqualInstOk_c10 :
    listAllIdxCt ctMemEqualInstOkWordBool 100 ((ctMemEqualWordList.drop 100).take 2) = true := by
  decide

theorem ctMemEqualInstOk_all :
    ∀ i < 102, ctMemEqualInstOkBool i = true :=
  checkAll102Idx_of_chunks
    ctMemEqualInstOk_c0 ctMemEqualInstOk_c1 ctMemEqualInstOk_c2 ctMemEqualInstOk_c3
    ctMemEqualInstOk_c4 ctMemEqualInstOk_c5 ctMemEqualInstOk_c6 ctMemEqualInstOk_c7
    ctMemEqualInstOk_c8 ctMemEqualInstOk_c9 ctMemEqualInstOk_c10

abbrev noUnbypPairBoolCt : BitVec 32 → BitVec 32 → Bool := noUnbypPairBool

/-- Registers written by non-bypassed (`lw`/`lbu`/shift) instructions in `ctMemEqual32` for
`i ≠ 38`: `{x5, x6, x7, x10}`. Disjoint from every unused `rs1`/`rs2` field across all `102`
words. -/
private def isCtMemEqualUnbypRd (r : BitVec 5) : Bool :=
  r == 5#5 || r == 6#5 || r == 7#5 || r == 10#5

private def ctMemEqualUnbypWordOk (i : Nat) (w : BitVec 32) : Bool :=
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)
  let c := d.ctrl
  let rd := w.extractLsb' 7 5
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let stageOk := (i == 38) ||
    !(c.rfWe == 1#1 && !(c.bypEx == 1#1 && c.bypMem == 1#1)) || isCtMemEqualUnbypRd rd
  let dec1Ok := !(d.rs1Use == 0#1) || !isCtMemEqualUnbypRd rs1
  let dec2Ok := !(d.rs2Use == 0#1) || !isCtMemEqualUnbypRd rs2
  stageOk && dec1Ok && dec2Ok

private theorem ctMemEqualUnbypWords_c0 :
    listAllIdxCt ctMemEqualUnbypWordOk 0 ((ctMemEqualWordList.drop 0).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c1 :
    listAllIdxCt ctMemEqualUnbypWordOk 10 ((ctMemEqualWordList.drop 10).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c2 :
    listAllIdxCt ctMemEqualUnbypWordOk 20 ((ctMemEqualWordList.drop 20).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c3 :
    listAllIdxCt ctMemEqualUnbypWordOk 30 ((ctMemEqualWordList.drop 30).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c4 :
    listAllIdxCt ctMemEqualUnbypWordOk 40 ((ctMemEqualWordList.drop 40).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c5 :
    listAllIdxCt ctMemEqualUnbypWordOk 50 ((ctMemEqualWordList.drop 50).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c6 :
    listAllIdxCt ctMemEqualUnbypWordOk 60 ((ctMemEqualWordList.drop 60).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c7 :
    listAllIdxCt ctMemEqualUnbypWordOk 70 ((ctMemEqualWordList.drop 70).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c8 :
    listAllIdxCt ctMemEqualUnbypWordOk 80 ((ctMemEqualWordList.drop 80).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c9 :
    listAllIdxCt ctMemEqualUnbypWordOk 90 ((ctMemEqualWordList.drop 90).take 10) = true := by decide
private theorem ctMemEqualUnbypWords_c10 :
    listAllIdxCt ctMemEqualUnbypWordOk 100 ((ctMemEqualWordList.drop 100).take 2) = true := by
  decide

private theorem ctMemEqualUnbypWords_all :
    ∀ i < 102, ctMemEqualUnbypWordOk i (ctMemEqualWord i) = true :=
  checkAll102Idx_of_chunks
    ctMemEqualUnbypWords_c0 ctMemEqualUnbypWords_c1 ctMemEqualUnbypWords_c2
    ctMemEqualUnbypWords_c3 ctMemEqualUnbypWords_c4 ctMemEqualUnbypWords_c5
    ctMemEqualUnbypWords_c6 ctMemEqualUnbypWords_c7 ctMemEqualUnbypWords_c8
    ctMemEqualUnbypWords_c9 ctMemEqualUnbypWords_c10

private theorem ctMemEqualUnbyp_38_39 :
    noUnbypPairBoolCt (ctMemEqualWord 38) (ctMemEqualWord 39) = true := by
  rw [ctMemEqualWord_38, ctMemEqualWord_39]; decide

private theorem ctMemEqualUnbyp_38_40 :
    noUnbypPairBoolCt (ctMemEqualWord 38) (ctMemEqualWord 40) = true := by
  rw [ctMemEqualWord_38, ctMemEqualWord_40]; decide

theorem ctMemEqualUnbyp_all :
    ∀ i < 102, ∀ j < 102, (i ≠ 38 ∨ j = 39 ∨ j = 40) →
      noUnbypPairBoolCt (ctMemEqualWord i) (ctMemEqualWord j) = true := by
  intro i hi j hj hCond
  by_cases hi38 : i = 38
  · subst hi38
    rcases hCond with hne | rfl | rfl
    · exact absurd rfl hne
    · exact ctMemEqualUnbyp_38_39
    · exact ctMemEqualUnbyp_38_40
  · have hiOk := ctMemEqualUnbypWords_all i hi
    have hjOk := ctMemEqualUnbypWords_all j hj
    unfold ctMemEqualUnbypWordOk at hiOk hjOk
    unfold noUnbypPairBoolCt noUnbypPairBool
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne] at hiOk hjOk ⊢
    let ci := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl
    have hStage :
        ci.rfWe ≠ 1#1 ∨ (ci.bypEx = 1#1 ∧ ci.bypMem = 1#1) ∨
        isCtMemEqualUnbypRd ((ctMemEqualWord i).extractLsb' 7 5) = true := by
      rcases hiOk.1.1 with (h38 | hNeg) | hRd
      · exact absurd h38 hi38
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false',
          Bool.and_eq_true, beq_iff_eq] at hNeg
        rcases hNeg with hWe | hByp
        · exact Or.inl hWe
        · exact Or.inr (Or.inl hByp)
      · exact Or.inr (Or.inr hRd)
    constructor
    · rcases hStage with hWe | hByp | hRd
      · left; left; right; exact hWe
      · right; exact hByp
      · rcases hjOk.1.2 with hUse | hNotRd
        · left; left; left; exact hUse
        · left; right; intro hEq; rw [← hEq] at hNotRd; rw [hRd] at hNotRd; cases hNotRd
    · rcases hStage with hWe | hByp | hRd
      · left; left; right; exact hWe
      · right; exact hByp
      · rcases hjOk.2 with hUse | hNotRd
        · left; left; left; exact hUse
        · left; right; intro hEq; rw [← hEq] at hNotRd; rw [hRd] at hNotRd; cases hNotRd

theorem readWord32_ctMemEqualWord {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr ctMemEqualPadded)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hRange : AddrInRange baseAddr 408 pc) :
    let i := (pc.toNat - baseAddr.toNat) / 4
    i < 102 ∧ pc = baseAddr + BitVec.ofNat 32 (4 * i) ∧
    codeMem.readWord32 pc = ctMemEqualWord i := by
  have hMod4 : pc.toNat % 4 = 0 := by
    simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
  have hnw := hM2.no_wrap
  have hLo := hRange.1; have hHi := hRange.2
  let i := (pc.toNat - baseAddr.toNat) / 4
  have hiLt : i < 102 := by omega
  have h4i : 4 * i = pc.toNat - baseAddr.toNat := by omega
  have hPcEq : pc = baseAddr + BitVec.ofNat 32 (4 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hSz : ctMemEqualPadded.size = 424 := ctMemEqualPadded_size
    omega
  have hImg408 : PhysMemHasBytes codeMem baseAddr ctMemEqual32Bytes :=
    physMemHasBytes_append_left hImg
  have hByte : ∀ k < 4, codeMem (pc + BitVec.ofNat 32 k) =
      (byteAt ctMemEqual32Bytes (4 * i + k)).toBitVec := by
    intro k hk
    have hlt : 4 * i + k < ctMemEqual32Bytes.size := by rw [ctMemEqual32Bytes_size]; omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hSz : ctMemEqualPadded.size = 424 := ctMemEqualPadded_size
      omega
    rw [hAddr, hImg408 (4 * i + k) hlt]
    simp [byteAt, hlt]
  refine ⟨hiLt, hPcEq, ?_⟩
  unfold PhysMem.readWord32 ctMemEqualWord readU32LE
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_append]
  grind

/-! ## 2. BTFN, Branch-Unit, and Datapath Effect Lemmas -/

theorem btfn_ct_word101 (pc : BitVec 32) :
    btfnPredNextPc pc 0xeb5ff06f#32 = pc - 332#32 := by
  unfold btfnPredNextPc
  have hP1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xeb5ff06f#32)).ctrl.predBranched = 1#1 := by decide
  have hBr : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xeb5ff06f#32)).ctrl.branchCtrl = .jal := by decide
  have hImm : (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var ((0xeb5ff06f#32).extractLsb' 7 25))).interp = (-332#32) := by decide
  dsimp only; rw [hP1, hBr]; simp only [↓reduceIte]; rw [hImm]; bv_omega

theorem btfn_ctMemEqual_closed {baseAddr : BitVec 32} {i : Nat} (hi : i < 102)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) :
    let pc := baseAddr + BitVec.ofNat 32 (4 * i)
    let next := btfnPredNextPc pc (ctMemEqualWord i)
    (i < 101 → next = baseAddr + BitVec.ofNat 32 (4 * (i + 1))) ∧
    (i = 101 → next = baseAddr + 72#32) ∧
    AddrInRange baseAddr 408 next := by
  have hnw := hM2.no_wrap; have hSz : ctMemEqualPadded.size = 424 := ctMemEqualPadded_size
  have hAddEq : ∀ a b : Nat, a + b < 408 →
      baseAddr + BitVec.ofNat 32 a + BitVec.ofNat 32 b = baseAddr + BitVec.ofNat 32 (a + b) := by
    intro a b hab; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hInOf : ∀ off < 408, AddrInRange baseAddr 408 (baseAddr + BitVec.ofNat 32 off) := by
    intro off hoff; unfold AddrInRange
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h101 : i = 101
  · subst h101
    have hBt : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * 101)) (ctMemEqualWord 101) =
        baseAddr + 72#32 := by
      rw [ctMemEqualWord_101, btfn_ct_word101]; bv_omega
    exact ⟨fun h => absurd rfl (Nat.ne_of_lt h), fun _ => hBt, hBt ▸ hInOf 72 (by decide)⟩
  · have hi101 : i < 101 := by omega
    have hBt : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (ctMemEqualWord i) =
        baseAddr + BitVec.ofNat 32 (4 * (i + 1)) := by
      by_cases h17 : i = 17
      · subst h17; rw [ctMemEqualWord_17, btfn_word12]; exact hAddEq 68 4 (by decide)
      · have hOk := ctMemEqualInstOk_all i hi
        simp only [ctMemEqualInstOkBool, ctMemEqualInstOkWordBool, Bool.and_eq_true] at hOk
        have hP0 : (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.predBranched = 0#1 := by
          have hBr := hOk.1.1.2
          have h17' : (i == 17 || i == 101) = false := by simp [h17, h101]
          rw [h17'] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
          by_cases h23 : i = 23
          · subst h23; decide
          · by_cases h40 : i = 40
            · subst h40; decide
            · simp only [h23, h40, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hBr
              exact hBr.2
        rw [btfn_of_pred0 _ _ hP0]
        simpa [Nat.mul_add] using hAddEq (4 * i) 4 (by omega)
    exact ⟨fun _ => hBt, fun h => absurd h h101, hBt ▸ hInOf (4 * (i + 1)) (by omega)⟩

abbrev branchDo_one_of_jalr_ct := branchDo_one_of_jalr

theorem mem_branchDo_one_implies_23_or_40
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m) (hMIn : AddrInRange baseAddr 408 m.pc)
    (hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) :
    m.pc = baseAddr + 92#32 ∨ m.pc = baseAddr + 160#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  obtain ⟨hiLt, hPcEq, hWord⟩ :=
    readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned hMIn
  have hInst : m.inst = ctMemEqualWord ((m.pc.toNat - baseAddr.toNat) / 4) :=
    hMs.fetchedCode.symm.trans hWord
  let i := (m.pc.toNat - baseAddr.toNat) / 4
  by_cases h23 : i = 23
  · exact Or.inl (by simpa [i, h23] using hPcEq)
  · by_cases h40 : i = 40
    · exact Or.inr (by simpa [i, h40] using hPcEq)
    · exfalso
      have hOk := ctMemEqualInstOk_all i hiLt
      simp only [ctMemEqualInstOkBool, ctMemEqualInstOkWordBool, Bool.and_eq_true] at hOk
      have hBr := hOk.1.1.2
      have hBrCase :
          (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.branchCtrl = .inc ∧
          (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.predBranched = 0#1 ∨
          (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.branchCtrl = .jal ∧
          (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.predBranched = 1#1 := by
        rw [hInst]
        by_cases hJ : i = 17 ∨ i = 101
        · have hJt : (i == 17 || i == 101) = true := by
            rcases hJ with h17 | h101
            · rw [h17]; decide
            · rw [h101]; decide
          rw [hJt] at hBr; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBr
          exact Or.inr ⟨eq_jal_of_isBrJal hBr.1.1, hBr.1.2⟩
        · have hJf : (i == 17 || i == 101) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
          rw [hJf] at hBr
          simp only [Bool.false_eq_true, ↓reduceIte, h23, h40, beq_iff_eq,
            Bool.and_eq_true] at hBr
          exact Or.inl ⟨eq_inc_of_isBrInc hBr.1, hBr.2⟩
      have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hBD1] at hEq
      have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
      rw [hCtrlEq] at hEq
      have hDo0 := branchDo_zero_of_inc_or_jal m.pc m.inst m.rs1Val
        (evalQFns AluBranchShift.srcPluginFn (0#1, m.rs1Val, m.rs2Val, m.pc,
          m.inst.extractLsb' 7 25,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src1Ctrl.toQ,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2Ctrl.toQ,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2ForceZero,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcLessUns,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcUseSubLess, ()))
        hBrCase
      exact absurd (hEq.trans hDo0) (by decide)

theorem exec_nextPc_range_ct
    {baseAddr : BitVec 32} {i : Nat} (hi : i < 102) (hNot40 : i ≠ 40)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    {regs : Fin 32 → BitVec 32} {mem : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32} {mem' : PhysMem}
    (hExec : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * i))
      (ctMemEqualWord i) regs mem rd wbData nextPc mem') :
    (i ≠ 23 → nextPc = btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (ctMemEqualWord i)) ∧
    (i = 23 → nextPc = baseAddr + 96#32 ∨ nextPc = baseAddr + 164#32) ∧
    AddrInRange baseAddr 408 nextPc := by
  have hnw := hM2.no_wrap; have hSz : ctMemEqualPadded.size = 424 := ctMemEqualPadded_size
  have hPcAl : (baseAddr + BitVec.ofNat 32 (4 * i)).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hBtCl := btfn_ctMemEqual_closed hi hM2
  by_cases h23 : i = 23
  · subst h23
    unfold InstExecMatchesDatapath at hExec
    have hMem0 : (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (ctMemEqualWord 23))).ctrl.memEn = 0#1 := by decide
    have hBr : (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (ctMemEqualWord 23))).ctrl.branchCtrl = .b := by decide
    dsimp only at hExec
    simp only [hMem0, hBr, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    rcases hExec with ⟨_, _, _, hNpc, _⟩
    have hCases : nextPc = baseAddr + 96#32 ∨ nextPc = baseAddr + 164#32 := by
      rw [hNpc, ctMemEqualWord_23]
      split
      · right
        have hTgt : ∀ (pcHi : BitVec 31) (rs1 : BitVec 32)
            (srcOut : AluBranchShift.SrcOut.qtype.interp),
            ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
              (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pcHi, (0x04029463#32).extractLsb' 7 25,
               srcOut, ()))).targetPcHi ++ 0#1).cast (by decide : 31 + 1 = 32) =
              ((pcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) + 72#32 := by
          intro pcHi rs1 srcOut
          have hOff : (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
              (.var ((0x04029463#32).extractLsb' 7 25))).interp = 72#32 := by decide
          change ((BitVec.extractLsb' 1 31
            ((BitVec.cast (by decide : 31 + 1 = 32) (pcHi ++ 0#1)) +
              (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                (.var ((0x04029463#32).extractLsb' 7 25))).interp)) ++ 0#1).cast _ = _
          rw [hOff]
          have hP72 : ∀ (x : BitVec 31),
              ((BitVec.extractLsb' 1 31 ((BitVec.cast (by decide : 31 + 1 = 32) (x ++ 0#1)) +
                72#32)) ++ 0#1).cast (by decide : 31 + 1 = 32) =
                ((x ++ 0#1).cast (by decide : 31 + 1 = 32)) + 72#32 := by
            intro x
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
              BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow]
            have := x.isLt; omega
          exact hP72 pcHi
        rw [hTgt]
        have hPcCast : (((baseAddr + BitVec.ofNat 32 (4 * 23)).extractLsb' 1 31 ++ 0#1).cast
            (by decide : 31 + 1 = 32)) = baseAddr + 92#32 := by
          have hEv : (baseAddr + BitVec.ofNat 32 (4 * 23)).toNat % 2 = 0 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hCast : ∀ x : BitVec 32, x.toNat % 2 = 0 →
              ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x := by
            intro x hx; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
              BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow]
            have := x.isLt; omega
          exact hCast _ hEv
        rw [hPcCast]; bv_omega
      · left
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨fun h => absurd rfl h, fun _ => hCases, ?_⟩
    rcases hCases with rfl | rfl <;> (unfold AddrInRange; simp [BitVec.toNat_add]; omega)
  · have hOk := ctMemEqualInstOk_all i hi
    simp only [ctMemEqualInstOkBool, ctMemEqualInstOkWordBool, Bool.and_eq_true] at hOk
    have hBr := hOk.1.1.2
    have hBrCase :
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.branchCtrl = .inc ∧
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.predBranched = 0#1 ∨
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.branchCtrl = .jal ∧
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.predBranched = 1#1 := by
      by_cases hJ : i = 17 ∨ i = 101
      · have hJt : (i == 17 || i == 101) = true := by rcases hJ with rfl | rfl <;> decide
        rw [hJt] at hBr; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBr
        exact Or.inr ⟨eq_jal_of_isBrJal hBr.1.1, hBr.1.2⟩
      · have hJf : (i == 17 || i == 101) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
        rw [hJf] at hBr
        simp only [Bool.false_eq_true, ↓reduceIte, h23, hNot40, beq_iff_eq,
          Bool.and_eq_true] at hBr
        exact Or.inl ⟨eq_inc_of_isBrInc hBr.1, hBr.2⟩
    let w := ctMemEqualWord i
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let rs1 := regs ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, baseAddr + BitVec.ofNat 32 (4 * i), w.extractLsb' 7 25,
       c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    have hSpec := branchUnit_pred_spec (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
      hExec.1 hPcAl
    have hDo0 := branchDo_zero_of_inc_or_jal (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
      hBrCase
    have hEqBtfn : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (ctMemEqualWord i) =
        nextPc := by
      have h1 := hSpec.2 hDo0
      dsimp only [w, c, rs1, rs2, srcOut] at h1
      unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.memEn with hMe0 | hMe1
      · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec h1
        exact h1.trans hExec.2.2.2.1.symm
      · simp only [hMe1, ↓reduceIte] at hExec h1
        exact h1.trans hExec.2.2.2.1.symm
    exact ⟨fun _ => hEqBtfn.symm, fun h => absurd h h23, hEqBtfn ▸ hBtCl.2.2⟩

theorem decAccessOk_spec_lw_ct
    {pc : BitVec 32} (inst : BitVec 32) (off : BitVec 32)
    {regs : Fin 32 → BitVec 32}
    (hCase : (inst = 0x01812283#32 ∧ off = 24#32) ∨
             (inst = 0x01412283#32 ∧ off = 20#32))
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hAddrM2 : InM2Addr (regs ⟨2, by decide⟩ + off)) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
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
      (BitVec.cast (by decide : 31 + 1 = 32)
        (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) :=
  decAccessOk_spec_lw_sp inst off
    (by rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hSpMod4 hAddrM2

theorem decAccessOk_spec_addi_ct (pc inst : BitVec 32) (regs : Fin 32 → BitVec 32)
    (hCase : inst = 0x00000313#32 ∨ inst = 0x00200313#32) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := regs ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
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
      (BitVec.cast (by decide : 31 + 1 = 32)
        (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) :=
  decAccessOk_spec_inc_noMem pc inst regs (by rcases hCase with rfl | rfl <;> decide)

theorem exec_ct_word0_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0xfa010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ - 96#32 ∧ mem' = mem := by
  obtain ⟨hRd, hWb, hMem⟩ := exec_addi_sp_effect 0xfa010113#32 (-96#32) (by decide) hExec
  exact ⟨hRd, hWb.trans (by bv_omega), hMem⟩

theorem exec_ct_word39_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0x06010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ + 96#32 ∧ mem' = mem :=
  exec_addi_sp_effect 0x06010113#32 96#32 (by decide) hExec

theorem exec_ct_word1_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x04112823#32 regs mem rd wbData nextPc mem') :
    rd = ⟨0, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + 80#32) = regs ⟨1, by decide⟩ :=
  exec_sw_ra_sp_effect 0x04112823#32 80#32 (by decide) hSpMod4 hExec

theorem exec_ct_word38_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x05012083#32 regs mem rd wbData nextPc mem') :
    rd = ⟨1, by decide⟩ ∧
    wbData = mem.readWord32 (regs ⟨2, by decide⟩ + 80#32) ∧ mem' = mem :=
  exec_lw_ra_sp_effect 0x05012083#32 80#32 (by decide) hSpMod4 hExec

abbrev exec_ct_word40_nextPc := @exec_word22_nextPc

theorem exec_body_preserves_sp_and_raSlot_ct
    {pc : BitVec 32} {i : Nat} (hi : i < 102) (hNe0 : i ≠ 0) (hNe1 : i ≠ 1) (hNe39 : i ≠ 39)
    {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc (ctMemEqualWord i) regs mem rd wbData nextPc mem') :
    rd ≠ ⟨2, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + 80#32) =
      mem.readWord32 (regs ⟨2, by decide⟩ + 80#32) := by
  have hOk := ctMemEqualInstOk_all i hi
  simp only [ctMemEqualInstOkBool, ctMemEqualInstOkWordBool, Bool.and_eq_true] at hOk
  have hSpOk := hOk.1.2
  have hStOk := hOk.2
  have h039 : (i == 0 || i == 39) = false := by simp [hNe0, hNe39]
  have h1 : (i == 1) = false := by simp [hNe1]
  rw [h039, Bool.false_or] at hSpOk
  rw [h1, Bool.or_false] at hStOk
  refine exec_body_preserves_sp_and_raSlot_gen (ctMemEqualWord i) 80 76 (by decide)
    (fun hW1 => ?_) (fun hMe1 hWr1 => ?_) hSpMod4 hExec
  · simp only [hW1, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne] at hSpOk
    exact hSpOk
  · simp only [hMe1, hWr1, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hStOk
    exact ⟨eq_rs1_of_isSrc1Rs1 hStOk.1.1.1.1.1, eq_ims_of_isSrc2Ims hStOk.1.1.1.1.2,
      beq_iff_eq.mp hStOk.1.1.1.2, beq_iff_eq.mp hStOk.1.1.2, beq_iff_eq.mp hStOk.1.2,
      of_decide_eq_true hStOk.2.1, beq_iff_eq.mp hStOk.2.2⟩

/-! ## 3. `CtMemEqualExtraInv` & Pipeline `sp` Tracking Helpers -/

@[expose] def CtMemEqualExtraInv (baseAddr sp0 ra : BitVec 32)
    (s : CoreBridge.CoreWithRams) (_env : Bao1xBusEnvState) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 408 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 408 m.pc) ∧
  (∀ e, g.exG = some e → AddrInRange baseAddr 408 e.pc) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 160#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1) ∧
  ((absPc s.1 = baseAddr ∨ absPc s.1 = baseAddr + 160#32) →
    g.archReg0 ⟨2, by decide⟩ = sp0 ∧ g.archReg0 ⟨1, by decide⟩ = ra) ∧
  ((absPc s.1 = baseAddr + 4#32 ∨ absPc s.1 = baseAddr + 156#32) →
    g.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 ∧ g.archReg0 ⟨1, by decide⟩ = ra) ∧
  (absPc s.1 ≠ baseAddr → absPc s.1 ≠ baseAddr + 4#32 →
   absPc s.1 ≠ baseAddr + 156#32 → absPc s.1 ≠ baseAddr + 160#32 →
    g.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 ∧ g.archMem0.readWord32 (sp0 - 16#32) = ra)

theorem offset_eq_iff_ct {baseAddr : BitVec 32} {a b : Nat}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (ha : a < 408) (hb : b < 408) :
    baseAddr + BitVec.ofNat 32 a = baseAddr + BitVec.ofNat 32 b ↔ a = b := by
  have hnw := hM2.no_wrap; have hSz : ctMemEqualPadded.size = 424 := ctMemEqualPadded_size
  constructor
  · intro heq
    have hN := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega
  · rintro rfl; rfl

theorem offset_ne_ct {baseAddr : BitVec 32} {a b : Nat}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (ha : a < 408) (hb : b < 408)
    (hne : a ≠ b) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr + BitVec.ofNat 32 b := fun h =>
  hne ((offset_eq_iff_ct hM2 ha hb).mp h)

theorem offset_ne_zero_ct {baseAddr : BitVec 32} {a : Nat}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (ha : a < 408) (hne : a ≠ 0) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr := by
  have h := offset_ne_ct hM2 ha (b := 0) (by decide) hne
  simpa using h

theorem pred_idx_of_nextPc_ct
    {baseAddr : BitVec 32} {codeMem : PhysMem} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {pc inst : BitVec 32} {rd : Fin 32} {wbData nextPc : BitVec 32} {k : Nat}
    (hImg : PhysMemHasBytes codeMem baseAddr ctMemEqualPadded)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (hRange : AddrInRange baseAddr 408 pc)
    (hFetch : codeMem.readWord32 pc = inst)
    (hNot40 : (pc.toNat - baseAddr.toNat) / 4 ≠ 40)
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem')
    (hk : k = 22 ∨ k = 23 ∨ k = 39 ∨ k = 40)
    (hNpc : nextPc = baseAddr + BitVec.ofNat 32 (4 * k)) :
    (pc.toNat - baseAddr.toNat) / 4 = k - 1 := by
  obtain ⟨hi, hPc, hW⟩ := readWord32_ctMemEqualWord hImg hM2 hBase4 hAl hRange
  have hEx := hExec; rw [hPc, ← hFetch, hW] at hEx
  have hNp := exec_nextPc_range_ct hi hNot40 hM2 hBase4 hEx
  have hBt := btfn_ctMemEqual_closed hi hM2
  let i := (pc.toNat - baseAddr.toNat) / 4
  by_cases h23 : i = 23
  · rcases hNp.2.1 h23 with h96 | h164
    · have := (offset_eq_iff_ct hM2 (by decide) (by omega)).mp (h96.symm.trans hNpc); omega
    · have := (offset_eq_iff_ct hM2 (by decide) (by omega)).mp (h164.symm.trans hNpc); omega
  · have hEq := (hNp.1 h23).symm.trans hNpc
    by_cases h101 : i = 101
    · rw [hBt.2.1 h101] at hEq
      have := (offset_eq_iff_ct hM2 (by decide) (by omega)).mp hEq; omega
    · rw [hBt.1 (by omega)] at hEq
      have := (offset_eq_iff_ct hM2 (by omega) (by omega)).mp hEq; omega

theorem stageRd_ne2_of_inst_ct (e : StageGhostEntry)
    (h : e.inst = 0x04029463#32 ∨ e.inst = 0x01812283#32 ∨ e.inst = 0x00008067#32 ∨
         e.inst = 0x01412283#32 ∨ e.inst = ctMemEqualWord 21 ∨ e.inst = ctMemEqualWord 22 ∨
         e.inst = ctMemEqualWord 38) :
    e.rd ≠ ⟨2, by decide⟩ := by
  have hAux : ∀ inst : BitVec 32,
      (inst = 0x04029463#32 ∨ inst = 0x01812283#32 ∨ inst = 0x00008067#32 ∨
       inst = 0x01412283#32 ∨ inst = ctMemEqualWord 21 ∨ inst = ctMemEqualWord 22 ∨
       inst = ctMemEqualWord 38) →
      (if (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe = 1#1
        then ⟨(inst.extractLsb' 7 5).toNat, by have := (inst.extractLsb' 7 5).isLt; omega⟩
        else (⟨0, by decide⟩ : Fin 32)) ≠ ⟨2, by decide⟩ := by
    intro inst hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hAux e.inst h

theorem ctMemEqual_archReg3_sp_of_mem_branchDo1
    {baseAddr sp0 ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : CtMemEqualExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m)
    (hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) :
    (m.pc = baseAddr + 92#32 → g.archReg3 ⟨2, by decide⟩ = sp0 - 96#32) ∧
    (m.pc = baseAddr + 160#32 → g.archReg3 ⟨2, by decide⟩ = sp0) := by
  have hRegWriteNe : ∀ (regs : Fin 32 → BitVec 32) (rd : Fin 32) (v : BitVec 32),
      rd ≠ ⟨2, by decide⟩ → regFileWrite regs rd v ⟨2, by decide⟩ = regs ⟨2, by decide⟩ := by
    intro regs rd v hne; unfold regFileWrite
    split
    · rename_i hc; exact absurd hc.1 hne.symm
    · rfl
  have hMInstSp : (m.pc = baseAddr + 92#32 ∨ m.pc = baseAddr + 160#32) →
      g.archReg3 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
    intro hCase
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨hiM, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
      hMs.pcAligned (hExt.2.1 m hMG)
    have hMRdNe : m.rd ≠ ⟨2, by decide⟩ := by
      rcases hCase with h92 | h160
      · have hi23 : (m.pc.toNat - baseAddr.toNat) / 4 = 23 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h92); omega
        exact stageRd_ne2_of_inst_ct m (Or.inl (by rw [← hMs.fetchedCode, hWM, hi23]; rfl))
      · have hi40 : (m.pc.toNat - baseAddr.toNat) / 4 = 40 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h160); omega
        exact stageRd_ne2_of_inst_ct m
          (Or.inr (Or.inr (Or.inl (by rw [← hMs.fetchedCode, hWM, hi40]; rfl))))
    have hR2 : g.archReg2 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
      exact hRegWriteNe _ _ _ hMRdNe
    cases hEG : g.exG with
    | none => simp only [PipeGhost.archReg3, hEG, Option.elim]; exact hR2
    | some e =>
      have hEPc := (hSpec m hMG hBD1).1 e hEG
      have hEs := hFull.pipe.stageSpec.exSpec e hEG
      obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
        hEs.pcAligned (hExt.2.2.1 e hEG)
      have hERdNe : e.rd ≠ ⟨2, by decide⟩ := by
        rcases hCase with h92 | h160
        · have hi23 : (m.pc.toNat - baseAddr.toNat) / 4 = 23 := by
            have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h92); omega
          have hE96 : e.pc = baseAddr + 96#32 := by
            rw [hEPc, hPcM, ← hMs.fetchedCode, hWM, hi23]
            exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2).1 (by decide)
          have hi24 : (e.pc.toNat - baseAddr.toNat) / 4 = 24 := by
            have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE96); omega
          exact stageRd_ne2_of_inst_ct e
            (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi24]; rfl)))
        · have hi40 : (m.pc.toNat - baseAddr.toNat) / 4 = 40 := by
            have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h160); omega
          have hE164 : e.pc = baseAddr + 164#32 := by
            rw [hEPc, hPcM, ← hMs.fetchedCode, hWM, hi40]
            exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2).1 (by decide)
          have hi41 : (e.pc.toNat - baseAddr.toNat) / 4 = 41 := by
            have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE164); omega
          exact stageRd_ne2_of_inst_ct e
            (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi41]; rfl)))))
      simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
      rw [hRegWriteNe _ _ _ hERdNe, hR2]
  have hWbNot40 : ∀ w, g.wbG = some w → (w.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
    intro w hWG h40
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, _⟩ :=
      readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
    have := (hExt.2.2.2.1 w hWG (by simpa [h40] using hPcW)).1; simp [hMG] at this
  constructor
  · intro h92
    rw [hMInstSp (Or.inl h92)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 92#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h92]
      have hBody := hExt.2.2.2.2.2.2
        (hAbs ▸ offset_ne_zero_ct hM2 (a := 92) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 92) (b := 4) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 92) (b := 156) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 92) (b := 160) (by decide) (by decide) (by decide))
      simp only [PipeGhost.archReg1, hWG, Option.elim]; exact hBody.1
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hi22 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
        (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch (Or.inr (Or.inl rfl))
        (hCh.symm.trans h92)
      obtain ⟨_, hPcW, hWW⟩ :=
        readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
      have hW88 : w.pc = baseAddr + 88#32 := by simpa [hi22] using hPcW
      have hAbs : absPc s.1 = baseAddr + 88#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW88]
      have hBody := hExt.2.2.2.2.2.2
        (hAbs ▸ offset_ne_zero_ct hM2 (a := 88) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 88) (b := 4) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 88) (b := 156) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_ct hM2 (a := 88) (b := 160) (by decide) (by decide) (by decide))
      have hWRdNe := stageRd_ne2_of_inst_ct w
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hWs.fetchedCode, hWW, hi22])))))))
      simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
      rw [hRegWriteNe _ _ _ hWRdNe, hBody.1]
  · intro h160
    rw [hMInstSp (Or.inr h160)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 160#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h160]
      simp only [PipeGhost.archReg1, hWG, Option.elim]
      exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hi39 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
        (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch
        (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans h160)
      obtain ⟨_, hPcW, hWW⟩ :=
        readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
      have hW156 : w.pc = baseAddr + 156#32 := by simpa [hi39] using hPcW
      have hAbs : absPc s.1 = baseAddr + 156#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW156]
      have hSp0 := (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
      have hEx := hWs.execMatch
      rw [← hWs.fetchedCode, hWW, hi39, ctMemEqualWord_39] at hEx
      obtain ⟨hRd2, hWbV, _⟩ := exec_ct_word39_effect hEx
      simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
        regFileWrite, hSp0]
      split
      · bv_omega
      · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc

theorem ctMemEqual_archReg3_sp_of_ex_23_or_40
    {baseAddr sp0 ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {e : StageGhostEntry}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hExt : CtMemEqualExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hEG : g.exG = some e)
    (hNonSpec : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1) :
    (e.pc = baseAddr + 92#32 → g.archReg3 ⟨2, by decide⟩ = sp0 - 96#32) ∧
    (e.pc = baseAddr + 160#32 → g.archReg3 ⟨2, by decide⟩ = sp0) := by
  have hRegWriteNe : ∀ (regs : Fin 32 → BitVec 32) (rd : Fin 32) (v : BitVec 32),
      rd ≠ ⟨2, by decide⟩ → regFileWrite regs rd v ⟨2, by decide⟩ = regs ⟨2, by decide⟩ := by
    intro regs rd v hne; unfold regFileWrite
    split
    · rename_i hc; exact absurd hc.1 hne.symm
    · rfl
  have hEInstSp : (e.pc = baseAddr + 92#32 ∨ e.pc = baseAddr + 160#32) →
      g.archReg3 ⟨2, by decide⟩ = g.archReg2 ⟨2, by decide⟩ := by
    intro hCase
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
      hEs.pcAligned (hExt.2.2.1 e hEG)
    have hERdNe : e.rd ≠ ⟨2, by decide⟩ := by
      rcases hCase with h92 | h160
      · have hi23 : (e.pc.toNat - baseAddr.toNat) / 4 = 23 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans h92); omega
        exact stageRd_ne2_of_inst_ct e (Or.inl (by rw [← hEs.fetchedCode, hWE, hi23]; rfl))
      · have hi40 : (e.pc.toNat - baseAddr.toNat) / 4 = 40 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans h160); omega
        exact stageRd_ne2_of_inst_ct e
          (Or.inr (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi40]; rfl))))
    simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
    exact hRegWriteNe _ _ _ hERdNe
  have hMemNot40 : ∀ m, g.memG = some m → (m.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
    intro m hMG h40
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨_, _, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
      hMs.pcAligned (hExt.2.1 m hMG)
    have hMInst : m.inst = 0x00008067#32 := by
      rw [← hMs.fetchedCode, hWM, h40]; exact ctMemEqualWord_40
    have hBD0 := hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG]))
    have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hBD0] at hEq
    have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl :=
      rfl
    rw [hCtrlEq, hMInst] at hEq
    exact absurd (hEq.trans (branchDo_one_of_jalr_ct m.pc m.rs1Val _)) (by decide)
  have hWbNot40 : ∀ w, g.wbG = some w → (w.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
    intro w hWG h40
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, _⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
      hWs.pcAligned (hExt.1 w hWG)
    have := (hExt.2.2.2.1 w hWG (by simpa [h40] using hPcW)).2.1; simp [hEG] at this
  have hSpAtBody : ∀ off : Nat, off = 84 ∨ off = 88 ∨ off = 92 ∨ off = 152 →
      absPc s.1 = baseAddr + BitVec.ofNat 32 off → g.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 := by
    intro off hoff hAbs
    exact (hExt.2.2.2.2.2.2
      (hAbs ▸ offset_ne_zero_ct hM2 (a := off) (by omega) (by omega))
      (hAbs ▸ offset_ne_ct hM2 (a := off) (b := 4) (by omega) (by decide) (by omega))
      (hAbs ▸ offset_ne_ct hM2 (a := off) (b := 156) (by omega) (by decide) (by omega))
      (hAbs ▸ offset_ne_ct hM2 (a := off) (b := 160) (by omega) (by decide) (by omega))).1
  constructor
  · intro h92
    rw [hEInstSp (Or.inl h92)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 92#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h92]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact hSpAtBody 92 (by omega) hAbs
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi22 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch (Or.inr (Or.inl rfl))
          (hCh.symm.trans h92)
        obtain ⟨_, hPcW, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
          hWs.pcAligned (hExt.1 w hWG)
        have hW88 : w.pc = baseAddr + 88#32 := by simpa [hi22] using hPcW
        have hAbs : absPc s.1 = baseAddr + 88#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW88]
        have hWRdNe := stageRd_ne2_of_inst_ct w
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by rw [← hWs.fetchedCode, hWW, hi22])))))))
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
        rw [hRegWriteNe _ _ _ hWRdNe, hSpAtBody 88 (by omega) hAbs]
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hi22 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned
        (hExt.2.1 m hMG) hMs.fetchedCode (hMemNot40 m hMG) hMs.execMatch (Or.inr (Or.inl rfl))
        (hChM.symm.trans h92)
      obtain ⟨_, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
        hMs.pcAligned (hExt.2.1 m hMG)
      have hM88 : m.pc = baseAddr + 88#32 := by simpa [hi22] using hPcM
      have hMRdNe := stageRd_ne2_of_inst_ct m
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hMs.fetchedCode, hWM, hi22])))))))
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
      rw [hRegWriteNe _ _ _ hMRdNe]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 88#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hM88]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact hSpAtBody 88 (by omega) hAbs
      | some w =>
        have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi21 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch (Or.inl rfl)
          (hChW.symm.trans hM88)
        obtain ⟨_, hPcW, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
          hWs.pcAligned (hExt.1 w hWG)
        have hW84 : w.pc = baseAddr + 84#32 := by simpa [hi21] using hPcW
        have hAbs : absPc s.1 = baseAddr + 84#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW84]
        have hWRdNe := stageRd_ne2_of_inst_ct w
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hWs.fetchedCode, hWW, hi21]))))))
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
        rw [hRegWriteNe _ _ _ hWRdNe, hSpAtBody 84 (by omega) hAbs]
  · intro h160
    rw [hEInstSp (Or.inr h160)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 160#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h160]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi39 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch
          (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans h160)
        obtain ⟨_, hPcW, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
          hWs.pcAligned (hExt.1 w hWG)
        have hW156 : w.pc = baseAddr + 156#32 := by simpa [hi39] using hPcW
        have hAbs : absPc s.1 = baseAddr + 156#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW156]
        have hSp0 := (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
        have hEx := hWs.execMatch; rw [← hWs.fetchedCode, hWW, hi39, ctMemEqualWord_39] at hEx
        obtain ⟨hRd2, hWbV, _⟩ := exec_ct_word39_effect hEx
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
          regFileWrite, hSp0]
        split
        · bv_omega
        · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hi39 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned
        (hExt.2.1 m hMG) hMs.fetchedCode (hMemNot40 m hMG) hMs.execMatch
        (Or.inr (Or.inr (Or.inr rfl))) (hChM.symm.trans h160)
      obtain ⟨_, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
        hMs.pcAligned (hExt.2.1 m hMG)
      have hM156 : m.pc = baseAddr + 156#32 := by simpa [hi39] using hPcM
      have hExM := hMs.execMatch; rw [← hMs.fetchedCode, hWM, hi39, ctMemEqualWord_39] at hExM
      obtain ⟨hRd2, hWbV, _⟩ := exec_ct_word39_effect hExM
      have hR1Sp : g.archReg1 ⟨2, by decide⟩ = sp0 - 96#32 := by
        cases hWG : g.wbG with
        | none =>
          have hAbs : absPc s.1 = baseAddr + 156#32 := by
            rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hM156]
          simp only [PipeGhost.archReg1, hWG, Option.elim]
          exact (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
        | some w =>
          have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
          have hWs := hFull.pipe.stageSpec.wbSpec w hWG
          have hi38 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
            (hExt.1 w hWG) hWs.fetchedCode (hWbNot40 w hWG) hWs.execMatch
            (Or.inr (Or.inr (Or.inl rfl))) (hChW.symm.trans hM156)
          obtain ⟨_, hPcW, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
            hWs.pcAligned (hExt.1 w hWG)
          have hW152 : w.pc = baseAddr + 152#32 := by simpa [hi38] using hPcW
          have hAbs : absPc s.1 = baseAddr + 152#32 := by
            rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW152]
          have hWRdNe := stageRd_ne2_of_inst_ct w
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (by rw [← hWs.fetchedCode, hWW, hi38])))))))
          simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
          rw [hRegWriteNe _ _ _ hWRdNe, hSpAtBody 152 (by omega) hAbs]
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
        regFileWrite, hR1Sp]
      split
      · bv_omega
      · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc

abbrev wb_none_of_mem_none_and_wb_noMem_ct := @wb_none_of_mem_none_and_wb_noMem_sa

/-- Single-run in-image PC invariant for `ctMemEqual32Bytes` (408 bytes). -/
@[expose] def StageIn408 (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 408 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 408 m.pc) ∧
  (∀ e, g.exG = some e → AddrInRange baseAddr 408 e.pc) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 160#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)

private theorem pcInImage_of_ev_ne_dp {baseAddr : BitVec 32} {ra : Int64}
    {P : MachineState 32 → Prop} {ks : MachineState 32}
    (hev : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = ra ∧ P st) ks) (hne : ks.pc ≠ ra) :
    pcInImage baseAddr ctMemEqual32Bytes.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr ctMemEqual32Bytes.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs; simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

private theorem addrInRange_of_pcInImage_dp {baseAddr pc : BitVec 32}
    (h : pcInImage baseAddr ctMemEqual32Bytes.size (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr 408 pc := by
  have hNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by
    change (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.toNat = pc.toNat
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := pc.isLt; omega : pc.toNat < 2 ^ 64)]
  rcases h with ⟨_, hLo, hHi⟩
  rw [hNat] at hLo hHi
  rw [ctMemEqual32Bytes_size] at hHi
  exact ⟨hLo, hHi⟩

private theorem int64_ze_ne_dp {a b : BitVec 32} (h : a ≠ b) :
    Int64.ofBitVec (a.zeroExtend 64) ≠ Int64.ofBitVec (b.zeroExtend 64) := by
  intro heq; apply h
  have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) heq
  have hSW : ∀ x : BitVec 32, (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt x.isLt]
  simpa [hSW] using h32

theorem decodePc_in408_of_stageIn408
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {ks : MachineState 32}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hIn : StageIn408 baseAddr s g)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRel : Bao1xKrakenRel s env g ks)
    (hev : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hNe : absPc s.1 ≠ ra)
    (hS2 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1) :
    AddrInRange baseAddr 408 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
  by_cases hMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1
  · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMB.1)
    have hSp := (hSpec m hMG hMB.2).2 hS2
    cases hEG : g.exG with
    | none =>
      simp only [hEG] at hSp
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
      obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
        hBase4 hMs.pcAligned (hIn.2.1 m hMG)
      rw [hSp, hPcEq, ← hMs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
    | some e =>
      simp only [hEG] at hSp
      have hEs := hFull.pipe.stageSpec.exSpec e hEG
      obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
        hBase4 hEs.pcAligned (hIn.2.2.1 e hEG)
      rw [hSp, hPcEq, ← hEs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
  · cases hEG : g.exG with
    | some e =>
      have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hMB
      have hEs := hFull.pipe.stageSpec.exSpec e hEG
      obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
        hBase4 hEs.pcAligned (hIn.2.2.1 e hEG)
      rw [hDecEq, hPcEq, ← hEs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
    | none =>
      cases hMG : g.memG with
      | some m =>
        have hBD0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
          rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo with
            h0 | h1; exact h0
          exact absurd ⟨hFull.pipe.memPresence.mp (by simp [hMG]), h1⟩ hMB
        have hCh := hFull.pipe.stageSpec.pcChain.memToNext m hMG hBD0
        simp only [hEG] at hCh
        have hMs := hFull.pipe.stageSpec.memSpec m hMG
        obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
          hBase4 hMs.pcAligned (hIn.2.1 m hMG)
        have hNot40 : (m.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
          intro h40
          have hMInst : m.inst = 0x00008067#32 := by
            rw [← hMs.fetchedCode, hWord, h40]; exact ctMemEqualWord_40
          have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hBD0] at hEq
          have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
              (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
          rw [hCtrlEq, hMInst] at hEq
          exact absurd (hEq.trans (branchDo_one_of_jalr_ct m.pc m.rs1Val _)) (by decide)
        rw [hCh]
        have hEx := hMs.execMatch; rw [hPcEq, ← hMs.fetchedCode, hWord] at hEx
        exact (exec_nextPc_range_ct hiLt hNot40 hM2 hBase4 hEx).2.2
      | none =>
        cases hWG : g.wbG with
        | some w =>
          have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG
          simp only [hMG, hEG] at hCh
          have hWs := hFull.pipe.stageSpec.wbSpec w hWG
          obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
            hBase4 hWs.pcAligned (hIn.1 w hWG)
          have hNot40 : (w.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
            intro h40
            have hW160 : w.pc = baseAddr + 160#32 := by simpa [h40] using hPcEq
            exact absurd ((hIn.2.2.2 w hWG hW160).2.2.symm.trans hS2) (by decide)
          rw [hCh]
          have hEx := hWs.execMatch; rw [hPcEq, ← hWs.fetchedCode, hWord] at hEx
          exact (exec_nextPc_range_ct hiLt hNot40 hM2 hBase4 hEx).2.2
        | none =>
          have hPcOld : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = absPc s.1 := by
            rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG]
          rw [hPcOld]
          exact addrInRange_of_pcInImage_dp
            (hRel.pcEq ▸ pcInImage_of_ev_ne_dp hev (hRel.pcEq ▸ int64_ze_ne_dp hNe))

theorem stageIn408_preserve
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost} {ks : MachineState 32}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hFull' : FullCoreInv ctMemEqualPadded baseAddr s' env' g')
    (hLock : FetchPcLockstepInv s) (hSpec : SpecDecodeBoundInv s g)
    (hIn : StageIn408 baseAddr s g) (hRel : Bao1xKrakenRel s env g ks)
    (hev : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hGuard : CoreStepGuard ctMemEqualPadded baseAddr s env g)
    (hNe : absPc s.1 ≠ ra) :
    StageIn408 baseAddr s' g' := by
  have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hStep hNoRst hDbgIdle
    hGuard.decInImg hGuard.btfnAligned
  obtain ⟨_, _, hWbP, hMemP, hExP, hBrFl⟩ := hLS
  by_cases hWb160 : ∃ w, g.wbG = some w ∧ w.pc = baseAddr + 160#32
  · rcases hWb160 with ⟨w, hWG, hw160⟩
    obtain ⟨hMG0, hEG0, hS20⟩ := hIn.2.2.2 w hWG hw160
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, hWW⟩ :=
      readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hIn.1 w hWG)
    have hi40 : (w.pc.toNat - baseAddr.toNat) / 4 = 40 := by
      have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcW.symm.trans hw160); omega
    have hWNoMem : w.ctrl.memEn = 0#1 := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn = 0#1
      rw [← hWs.fetchedCode, hWW, hi40, ctMemEqualWord_40]; decide
    have hWG0' := wb_none_of_mem_none_and_wb_noMem_ct hFull hFull' hStep hNoRst hDbgIdle hGuard
      hWG hWNoMem hMG0
    have hMG0' : g'.memG = none := by
      cases h : g'.memG with
      | none => rfl
      | some m' => rcases hMemP m' h with ⟨_, hE, _⟩ | ⟨_, hM, _⟩ <;> simp [hEG0, hMG0] at *
    have hEG0' : g'.exG = none := by
      cases h : g'.exG with
      | none => rfl
      | some e' =>
        rcases hExP e' h with ⟨_, hS2, _⟩ | ⟨_, hE, _⟩
        · exact absurd (hS20.symm.trans hS2) (by decide)
        · simp [hEG0] at hE
    exact ⟨fun _ h => by simp [hWG0'] at h, fun _ h => by simp [hMG0'] at h,
           fun _ h => by simp [hEG0'] at h, fun _ h => by simp [hWG0'] at h⟩
  · refine ⟨fun w' hWG' => ?_, fun m' hMG' => ?_, fun e' hEG' => ?_, fun w' hWG' hw160 => ?_⟩
    · rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨w, hWG, hEq⟩
      · rw [hEq]; exact hIn.2.1 m hMG
      · rw [hEq]; exact hIn.1 w hWG
    · rcases hMemP m' hMG' with ⟨e, hEG, hEq, _⟩ | ⟨m, hMG, hEq⟩
      · rw [hEq]; exact hIn.2.2.1 e hEG
      · rw [hEq]; exact hIn.2.1 m hMG
    · rcases hExP e' hEG' with ⟨hPcEq, hS2, _⟩ | ⟨e, hEG, hEq, _⟩
      · rw [hPcEq]
        exact decodePc_in408_of_stageIn408 hFull hSpec hIn hM2 hBase4 hRel hev hNe hS2
      · rw [hEq]; exact hIn.2.2.1 e hEG
    · rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨w, hWG, hEq⟩
      · have hm160 : m.pc = baseAddr + 160#32 := hEq.symm.trans hw160
        have hMs := hFull.pipe.stageSpec.memSpec m hMG
        obtain ⟨_, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
          hMs.pcAligned (hIn.2.1 m hMG)
        have hi40 : (m.pc.toNat - baseAddr.toNat) / 4 = 40 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans hm160); omega
        have hMInst : m.inst = 0x00008067#32 := by
          rw [← hMs.fetchedCode, hWM, hi40]; exact ctMemEqualWord_40
        have hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 := by
          rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
              (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
          rw [hCtrlEq, hMInst]; exact branchDo_one_of_jalr_ct m.pc m.rs1Val _
        have hDiv0 : m.ctrl.isDiv = 0#1 := by
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv = 0#1
          rw [hMInst]; decide
        have hWbNoMem : ∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1 := by
          intro wb hWG
          have hWs := hFull.pipe.stageSpec.wbSpec wb hWG
          have hCh := hFull.pipe.stageSpec.pcChain.wbToNext wb hWG; simp only [hMG] at hCh
          have hNot40 : (wb.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
            intro h40
            obtain ⟨_, hPcW, _⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
              hWs.pcAligned (hIn.1 wb hWG)
            exact hWb160 ⟨wb, hWG, by simpa [h40] using hPcW⟩
          have hi39 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
            (hIn.1 wb hWG) hWs.fetchedCode hNot40 hWs.execMatch
            (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans hm160)
          obtain ⟨_, _, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
            hWs.pcAligned (hIn.1 wb hWG)
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wb.inst)).ctrl.memEn = 0#1
          rw [← hWs.fetchedCode, hWW, hi39, ctMemEqualWord_39]; decide
        have hFl := hBrFl m hMG hBD1
        exact ⟨(hFl.2.2 hDiv0 hWbNoMem).1, hFl.1, hFl.2.1⟩
      · exact absurd ⟨w, hWG, hEq.symm.trans hw160⟩ hWb160

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
