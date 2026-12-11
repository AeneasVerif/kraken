/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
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

def isBrIncCt : BranchCtrl → Bool | .inc => true | _ => false
def isBrJalCt : BranchCtrl → Bool | .jal => true | _ => false
def isBrBCt   : BranchCtrl → Bool | .b   => true | _ => false
def isBrJalrCt : BranchCtrl → Bool | .jalr => true | _ => false
def isSrc1Rs1Ct : Src1Ctrl → Bool | .rs1 => true | _ => false
def isSrc2ImsCt : Src2Ctrl → Bool | .ims => true | _ => false

private theorem eq_inc_of_isBrIncCt {bc : BranchCtrl} (h : isBrIncCt bc = true) : bc = .inc := by
  cases bc <;> simp [isBrIncCt] at h ⊢
private theorem eq_jal_of_isBrJalCt {bc : BranchCtrl} (h : isBrJalCt bc = true) : bc = .jal := by
  cases bc <;> simp [isBrJalCt] at h ⊢
private theorem eq_rs1_of_isSrc1Rs1Ct {s : Src1Ctrl} (h : isSrc1Rs1Ct s = true) : s = .rs1 := by
  cases s <;> simp [isSrc1Rs1Ct] at h ⊢
private theorem eq_ims_of_isSrc2ImsCt {s : Src2Ctrl} (h : isSrc2ImsCt s = true) : s = .ims := by
  cases s <;> simp [isSrc2ImsCt] at h ⊢

@[expose] def ctMemEqualInstOkWordBool (i : Nat) (w : BitVec 32) : Bool :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  let brOk :=
    if i == 17 || i == 101 then isBrJalCt c.branchCtrl && c.predBranched == 1#1 && c.memEn == 0#1
    else if i == 23 then isBrBCt c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else if i == 40 then isBrJalrCt c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else isBrIncCt c.branchCtrl && c.predBranched == 0#1
  let spOk := (i == 0 || i == 39) || !(c.rfWe == 1#1) || (w.extractLsb' 7 5 != 2#5)
  let stOk :=
    !(c.memEn == 1#1 && c.memWr == 1#1) || i == 1 ||
      (isSrc1Rs1Ct c.src1Ctrl && isSrc2ImsCt c.src2Ctrl && c.src2ForceZero == 0#1 &&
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

@[expose] def noUnbypPairBoolCt (wi wj : BitVec 32) : Bool :=
  let di := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wi)
  let dj := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wj)
  let ci := di.ctrl
  let rdi := wi.extractLsb' 7 5
  let rs1j := wj.extractLsb' 15 5
  let rs2j := wj.extractLsb' 20 5
  let ok1 := !(dj.rs1Use == 0#1) || !(ci.rfWe == 1#1) || !(rdi == rs1j) ||
    (ci.bypEx == 1#1 && ci.bypMem == 1#1)
  let ok2 := !(dj.rs2Use == 0#1) || !(ci.rfWe == 1#1) || !(rdi == rs2j) ||
    (ci.bypEx == 1#1 && ci.bypMem == 1#1)
  ok1 && ok2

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
    unfold noUnbypPairBoolCt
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

private theorem srcPlugin_addOut_rs1_imi_ct (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (slu : BitVec 1) :
    (evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, slu, 0#1, ())).2.2.1 =
    rs1 + (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp := rfl

private theorem srcPlugin_addOut_rs1_ims_ct (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (slu : BitVec 1) :
    (evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.ims.toQ, 0#1, slu, 0#1, ())).2.2.1 =
    rs1 + (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp := rfl

private theorem intAlu_addSub_eq_ct (bw : AluBitwiseCtrl)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bw.toQ, srcOut, ()) = srcOut.2.2.1 := by
  cases bw <;> rfl

private theorem memResultMux_alu_eq_ct (sh1 exRf divR : BitVec 32) :
    evalQFns AluBranchShift.memResultMuxFn
      (({ memValid := 1#1, shCtrl := ShiftCtrl.disable, isDiv := 0#1, isCsr := 0#1,
          shiftRight := sh1, exRfData := exRf, divResult := divR, csrRead := 0#32 } :
          AluBranchShift.MemResultMuxIn)).toQ = exRf := rfl

private theorem wordAlign32_of_mod4_ct (x : BitVec 32) (hx : x.toNat % 4 = 0) :
    wordAlign32 x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordAlign32, BitVec.getLsbD_and]
  have h0 : x[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
  have h1 : x[1] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_false (by omega)
  by_cases hi0 : i = 0
  · subst hi0; simp [h0]
  · by_cases hi1 : i = 1
    · subst hi1; simp [h1]
    · have hMask : (0xFFFF_FFFC#32).getLsbD i = true := by
        have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
            i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
            i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
            i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> decide
      simp [hMask]

private theorem lsuStoreAlign_word_ct (v : BitVec 32) :
    Lsu.lsuStoreAlignMod.eval (2#2, v, ()) = v := by
  rw [Rv32DatapathRef.lsuStoreAlign_spec]; rfl

private theorem lsuLoadFormat_word_ct (w : BitVec 32) :
    Lsu.lsuLoadFormatMod.eval (w, 0#2, 2#3, ()) = w := by
  rw [Rv32DatapathRef.lsuLoadFormat_spec w 0#2 2#3 (Or.inr (Or.inr (Or.inl rfl))) rfl]; rfl

theorem btfn_of_pred0_ct (pc inst : BitVec 32)
    (hP0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 0#1) :
    btfnPredNextPc pc inst = pc + 4#32 := by
  unfold btfnPredNextPc; simp [hP0]

theorem btfn_ct_word17 (pc : BitVec 32) :
    btfnPredNextPc pc 0x0040006f#32 = pc + 4#32 := by
  unfold btfnPredNextPc
  have hP1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x0040006f#32)).ctrl.predBranched = 1#1 := by decide
  have hBr : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x0040006f#32)).ctrl.branchCtrl = .jal := by decide
  have hImm : (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x0040006f#32).extractLsb' 7 25))).interp = 4#32 := by decide
  dsimp only; rw [hP1, hBr]; simp only [↓reduceIte]; rw [hImm]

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
      · subst h17; rw [ctMemEqualWord_17, btfn_ct_word17]; exact hAddEq 68 4 (by decide)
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
        rw [btfn_of_pred0_ct _ _ hP0]
        simpa [Nat.mul_add] using hAddEq (4 * i) 4 (by omega)
    exact ⟨fun _ => hBt, fun h => absurd h h101, hBt ▸ hInOf (4 * (i + 1)) (by omega)⟩

theorem branchDo_zero_of_inc_or_jal_ct
    (pc inst rs1 : BitVec 32) (srcOut : AluBranchShift.SrcOut.qtype.interp)
    (hBr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl = .inc ∧
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 0#1 ∨
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl = .jal ∧
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 1#1) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1, pc.extractLsb' 1 31,
       inst.extractLsb' 7 25, srcOut, ()))).branchDo = 0#1 := by
  dsimp only
  rcases hBr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; change (0#1 ^^^ 0#1) = 0#1; decide
  · rw [h1, h2]; change (1#1 ^^^ 1#1) = 0#1; decide

theorem branchDo_one_of_jalr_ct (pc rs1 : BitVec 32)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1, pc.extractLsb' 1 31,
       (0x00008067#32).extractLsb' 7 25, srcOut, ()))).branchDo = 1#1 := by
  have h1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.branchCtrl = .jalr := by decide
  have h2 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.predBranched = 0#1 := by decide
  dsimp only; rw [h1, h2]; change (1#1 ^^^ 0#1) = 1#1; decide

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
          exact Or.inr ⟨eq_jal_of_isBrJalCt hBr.1.1, hBr.1.2⟩
        · have hJf : (i == 17 || i == 101) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
          rw [hJf] at hBr
          simp only [Bool.false_eq_true, ↓reduceIte, h23, h40, beq_iff_eq,
            Bool.and_eq_true] at hBr
          exact Or.inl ⟨eq_inc_of_isBrIncCt hBr.1, hBr.2⟩
      have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hBD1] at hEq
      have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
      rw [hCtrlEq] at hEq
      have hDo0 := branchDo_zero_of_inc_or_jal_ct m.pc m.inst m.rs1Val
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
        exact Or.inr ⟨eq_jal_of_isBrJalCt hBr.1.1, hBr.1.2⟩
      · have hJf : (i == 17 || i == 101) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
        rw [hJf] at hBr
        simp only [Bool.false_eq_true, ↓reduceIte, h23, hNot40, beq_iff_eq,
          Bool.and_eq_true] at hBr
        exact Or.inl ⟨eq_inc_of_isBrIncCt hBr.1, hBr.2⟩
    let w := ctMemEqualWord i
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let rs1 := regs ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, baseAddr + BitVec.ofNat 32 (4 * i), w.extractLsb' 7 25,
       c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    have hSpec := branchUnit_pred_spec (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
      hExec.1 hPcAl
    have hDo0 := branchDo_zero_of_inc_or_jal_ct (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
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
        (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) := by
  have hDec :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      c.memEn = 1#1 ∧ c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
      c.srcUseSubLess = 0#1 ∧ inst.extractLsb' 15 5 = 2#5 ∧ inst.extractLsb' 12 2 = 2#2 ∧
      (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
        (.var (inst.extractLsb' 7 25))).interp = off := by
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rcases hDec with ⟨hMem1, hS1, hS2, hS2Z, hSUS, hRs1, hSz2, hImm⟩
  have hRs1Fin : (⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs1
  dsimp only
  refine ⟨fun _ => ?_, fun h0 => absurd (hMem1.symm.trans h0) (by decide)⟩
  rw [hRs1Fin, hS1, hS2, hS2Z, hSUS, srcPlugin_addOut_rs1_imi_ct, hImm, hSz2]
  have hOffMod4 : off.toNat % 4 = 0 := by
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hAl2 : (regs ⟨2, by decide⟩ + off).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
  exact ⟨by rw [hAl2]; decide, hAddrM2⟩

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
        (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) := by
  have hDec :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 0#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl = .inc := by
    rcases hCase with rfl | rfl <;> decide
  dsimp only
  refine ⟨fun h1 => absurd (hDec.1.symm.trans h1) (by decide), fun _ hDo => ?_⟩
  rw [hDec.2] at hDo
  have hDo0 : ∀ (rs1 : BitVec 32) (srcOut : AluBranchShift.SrcOut.qtype.interp),
      (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31,
         inst.extractLsb' 7 25, srcOut, ()))).branchDo = 0#1 := fun _ _ => by
    change (0#1 ^^^ 0#1) = 0#1; decide
  exact absurd (hDo.symm.trans (hDo0 _ _)) (by decide)

theorem exec_ct_word0_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0xfa010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ - 96#32 ∧ mem' = mem := by
  unfold InstExecMatchesDatapath at hExec
  have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.memEn
      = 0#1 := by decide
  have hWe : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.rfWe
      = 1#1 := by decide
  have hMul : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.isMul
      = 0#1 := by decide
  have hS1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.src1Ctrl
      = .rs1 := by decide
  have hS2 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.src2Ctrl
      = .imi := by decide
  have hS2Z : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.src2ForceZero = 0#1 := by decide
  have hSUS : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.srcUseSubLess = 0#1 := by decide
  have hAlu : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.aluCtrl
      = .addSub := by decide
  have hSh : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.shiftCtrl
      = .disable := by decide
  have hDiv : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0xfa010113#32)).ctrl.isDiv
      = 0#1 := by decide
  have hImm : (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var ((0xfa010113#32).extractLsb' 7 25))).interp = (-96#32) := by decide
  dsimp only at hExec
  simp only [hM0, hWe, hMul, hS1, hS2, hS2Z, hSUS, hAlu, hSh, hDiv,
    show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
  rcases hExec with ⟨_, hRd, hWb, _, hMem⟩
  refine ⟨by simpa using hRd, ?_, hMem⟩
  rw [hWb, memResultMux_alu_eq_ct, intAlu_addSub_eq_ct, srcPlugin_addOut_rs1_imi_ct, hImm]
  change regs ⟨2, by decide⟩ + (-96#32) = regs ⟨2, by decide⟩ - 96#32; bv_omega

theorem exec_ct_word39_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0x06010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ + 96#32 ∧ mem' = mem := by
  unfold InstExecMatchesDatapath at hExec
  have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.memEn
      = 0#1 := by decide
  have hWe : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.rfWe
      = 1#1 := by decide
  have hMul : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.isMul
      = 0#1 := by decide
  have hS1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.src1Ctrl
      = .rs1 := by decide
  have hS2 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.src2Ctrl
      = .imi := by decide
  have hS2Z : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.src2ForceZero = 0#1 := by decide
  have hSUS : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.srcUseSubLess = 0#1 := by decide
  have hAlu : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.aluCtrl
      = .addSub := by decide
  have hSh : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.shiftCtrl
      = .disable := by decide
  have hDiv : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x06010113#32)).ctrl.isDiv
      = 0#1 := by decide
  have hImm : (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x06010113#32).extractLsb' 7 25))).interp = 96#32 := by decide
  dsimp only at hExec
  simp only [hM0, hWe, hMul, hS1, hS2, hS2Z, hSUS, hAlu, hSh, hDiv,
    show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
  rcases hExec with ⟨_, hRd, hWb, _, hMem⟩
  refine ⟨by simpa using hRd, ?_, hMem⟩
  rw [hWb, memResultMux_alu_eq_ct, intAlu_addSub_eq_ct, srcPlugin_addOut_rs1_imi_ct, hImm]; rfl

theorem exec_ct_word1_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x04112823#32 regs mem rd wbData nextPc mem') :
    rd = ⟨0, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + 80#32) = regs ⟨1, by decide⟩ := by
  unfold InstExecMatchesDatapath at hExec
  have hM1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.memEn
      = 1#1 := by decide
  have hWr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.memWr
      = 1#1 := by decide
  have hS1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.src1Ctrl
      = .rs1 := by decide
  have hS2 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.src2Ctrl
      = .ims := by decide
  have hS2Z : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.src2ForceZero = 0#1 := by decide
  have hSUS : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x04112823#32)).ctrl.srcUseSubLess = 0#1 := by decide
  have hImm : (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x04112823#32).extractLsb' 7 25))).interp = 80#32 := by decide
  dsimp only at hExec
  simp only [hM1, hWr, hS1, hS2, hS2Z, hSUS, ↓reduceIte] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hMem⟩
  rw [srcPlugin_addOut_rs1_ims_ct, hImm] at hMem
  have hAl2 : (regs ⟨2, by decide⟩ + 80#32).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
  have hWa : wordAlign32 (regs ⟨2, by decide⟩ + 80#32) = regs ⟨2, by decide⟩ + 80#32 :=
    wordAlign32_of_mod4_ct _ (by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl2)
  have hMask : Lsu.lsuByteMaskMod.eval
      ((regs ⟨2, by decide⟩ + 80#32).extractLsb' 0 2, 2#2, ()) = 0xF#4 := by
    rw [hAl2]; decide
  refine ⟨hRd, ?_⟩
  rw [hMem]
  change (mem.writeMasked32 (wordAlign32 (regs ⟨2, by decide⟩ + 80#32))
    (Lsu.lsuStoreAlignMod.eval (2#2, regs ⟨1, by decide⟩, ()))
    (Lsu.lsuByteMaskMod.eval ((regs ⟨2, by decide⟩ + 80#32).extractLsb' 0 2, 2#2, ()))).readWord32
    (regs ⟨2, by decide⟩ + 80#32) = _
  rw [hWa, hMask, lsuStoreAlign_word_ct]
  exact readWord32_writeMasked32_full mem (regs ⟨2, by decide⟩ + 80#32)
    (regs ⟨1, by decide⟩)

theorem exec_ct_word38_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x05012083#32 regs mem rd wbData nextPc mem') :
    rd = ⟨1, by decide⟩ ∧
    wbData = mem.readWord32 (regs ⟨2, by decide⟩ + 80#32) ∧ mem' = mem := by
  unfold InstExecMatchesDatapath at hExec
  have hM1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.memEn
      = 1#1 := by decide
  have hWr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.memWr
      = 0#1 := by decide
  have hWe : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.rfWe
      = 1#1 := by decide
  have hS1 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.src1Ctrl
      = .rs1 := by decide
  have hS2 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.src2Ctrl
      = .imi := by decide
  have hS2Z : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.src2ForceZero = 0#1 := by decide
  have hSUS : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x05012083#32)).ctrl.srcUseSubLess = 0#1 := by decide
  have hImm : (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x05012083#32).extractLsb' 7 25))).interp = 80#32 := by decide
  dsimp only at hExec
  simp only [hM1, hWr, hWe, hS1, hS2, hS2Z, hSUS, ↓reduceIte,
    show (0#1 = 1#1) = False by decide] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hWb, hMem⟩
  rw [srcPlugin_addOut_rs1_imi_ct, hImm] at hWb
  have hAl2 : (regs ⟨2, by decide⟩ + 80#32).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
  have hWa : wordAlign32 (regs ⟨2, by decide⟩ + 80#32) = regs ⟨2, by decide⟩ + 80#32 :=
    wordAlign32_of_mod4_ct _ (by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl2)
  refine ⟨by simpa using hRd, ?_, hMem⟩
  rw [hWb]
  change Lsu.lsuLoadFormatMod.eval (mem.readWord32 (wordAlign32 (regs ⟨2, by decide⟩ + 80#32)),
    (regs ⟨2, by decide⟩ + 80#32).extractLsb' 0 2, 2#3, ()) = _
  rw [hWa, hAl2, lsuLoadFormat_word_ct]

theorem exec_ct_word40_nextPc {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hRaAl : (regs ⟨1, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x00008067#32 regs mem rd wbData nextPc mem') :
    nextPc = regs ⟨1, by decide⟩ := by
  unfold InstExecMatchesDatapath at hExec
  have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.memEn
      = 0#1 := by decide
  have hBr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.branchCtrl
      = .jalr := by decide
  dsimp only at hExec
  simp only [hM0, hBr, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
  rcases hExec with ⟨_, _, _, hNpc, _⟩
  rw [hNpc]
  have hDo1 : ∀ (rs1 : BitVec 32) (srcOut : AluBranchShift.SrcOut.qtype.interp),
      (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31,
         (0x00008067#32).extractLsb' 7 25, srcOut, ()))).branchDo = 1#1 := fun _ _ => by
    change (1#1 ^^^ 0#1) = 1#1; decide
  have hImm0 : (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x00008067#32).extractLsb' 7 25))).interp = 0#32 := by decide
  have hTgt : ∀ (rs1 : BitVec 32) (pcHi : BitVec 31)
      (srcOut : AluBranchShift.SrcOut.qtype.interp),
      ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pcHi, (0x00008067#32).extractLsb' 7 25,
         srcOut, ()))).targetPcHi ++ 0#1).cast (by decide : 31 + 1 = 32) =
      ((BitVec.extractLsb' 1 31 (rs1 + 0#32)) ++ 0#1).cast (by decide : 31 + 1 = 32) := by
    intro rs1 pcHi srcOut
    change ((BitVec.extractLsb' 1 31 (rs1 +
      (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
        (.var ((0x00008067#32).extractLsb' 7 25))).interp)) ++ 0#1).cast _ = _
    rw [hImm0]
  rw [hDo1, ite_eq_left_iff.mpr (fun h => absurd rfl h), hTgt]
  have hRs1 : (⟨((0x00008067#32).extractLsb' 15 5).toNat,
      ((0x00008067#32).extractLsb' 15 5).isLt⟩ : Fin 32) = ⟨1, by decide⟩ := rfl
  rw [hRs1]
  have hEv : ∀ x : BitVec 32, x.toNat % 4 = 0 →
      ((BitVec.extractLsb' 1 31 (x + 0#32)) ++ 0#1).cast (by decide : 31 + 1 = 32) = x := by
    intro x hx; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.add_zero,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := x.isLt; omega
  exact hEv _ hRaAl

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
  rw [h039] at hSpOk; simp only [Bool.false_or] at hSpOk
  have hRdNe2 : rd ≠ ⟨2, by decide⟩ := by
    unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.memEn with hMe0 | hMe1
    · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
      rw [hExec.2.1]
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe with hW0 | hW1
      · simp [hW0]
      · simp only [hW1, ↓reduceIte]
        simp only [hW1, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hSpOk
        intro heq; apply hSpOk; apply BitVec.eq_of_toNat_eq
        have := congrArg Fin.val heq; simpa using this
    · simp only [hMe1, ↓reduceIte] at hExec
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.memWr with hWr0 | hWr1
      · simp only [hWr0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
        rw [hExec.2.2.2.2.1]
        rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe with hW0 | hW1
        · simp [hW0]
        · simp only [hW1, ↓reduceIte]
          simp only [hW1, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne,
            ne_eq] at hSpOk
          intro heq; apply hSpOk; apply BitVec.eq_of_toNat_eq
          have := congrArg Fin.val heq; simpa using this
      · simp only [hWr1, ↓reduceIte] at hExec
        rw [hExec.2.2.2.2.1]; decide
  refine ⟨hRdNe2, ?_⟩
  unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
  rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.memEn with hMe0 | hMe1
  · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    rw [hExec.2.2.2.2]
  · simp only [hMe1, ↓reduceIte] at hExec
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.memWr with hWr0 | hWr1
    · simp only [hWr0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
      rw [hExec.2.2.2.2.2.2]
    · simp only [hWr1, ↓reduceIte] at hExec
      simp only [hMe1, hWr1, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
        show (i == 1) = false by simp [hNe1], Bool.and_eq_true] at hStOk
      have hS1 := eq_rs1_of_isSrc1Rs1Ct hStOk.1.1.1.1.1
      have hS2 := eq_ims_of_isSrc2ImsCt hStOk.1.1.1.1.2
      have hS2Z : (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.src2ForceZero = 0#1 :=
        beq_iff_eq.mp hStOk.1.1.1.2
      have hSUS : (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.srcUseSubLess = 0#1 :=
        beq_iff_eq.mp hStOk.1.1.2
      have hRs1 : (ctMemEqualWord i).extractLsb' 15 5 = 2#5 := beq_iff_eq.mp hStOk.1.2
      have hLe76 : ((ctMemEqualWord i).extractLsb' 25 7 ++
          (ctMemEqualWord i).extractLsb' 7 5).toNat ≤ 76 := of_decide_eq_true hStOk.2.1
      have hMod4 : ((ctMemEqualWord i).extractLsb' 25 7 ++
          (ctMemEqualWord i).extractLsb' 7 5).toNat % 4 = 0 := beq_iff_eq.mp hStOk.2.2
      let immNat := ((ctMemEqualWord i).extractLsb' 25 7 ++
        (ctMemEqualWord i).extractLsb' 7 5).toNat
      have hImmS : (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
          (.var ((ctMemEqualWord i).extractLsb' 7 25))).interp = BitVec.ofNat 32 immNat := by
        have hMsb : immNat < 2048 := by omega
        dsimp only [AluBranchShift.immS, QExpr.interp, QUnop.interp, QBinop.interp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_signExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          BitVec.toNat_cast]
        have hEq12 : (BitVec.extractLsb' 18 7 ((ctMemEqualWord i).extractLsb' 7 25) ++
            BitVec.extractLsb' 0 5 ((ctMemEqualWord i).extractLsb' 7 25)).toNat = immNat := by
          have hBv : BitVec.extractLsb' 18 7 ((ctMemEqualWord i).extractLsb' 7 25) ++
              BitVec.extractLsb' 0 5 ((ctMemEqualWord i).extractLsb' 7 25) =
              (ctMemEqualWord i).extractLsb' 25 7 ++ (ctMemEqualWord i).extractLsb' 7 5 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind
          exact congrArg BitVec.toNat hBv
        have hMsbF : (BitVec.cast (by decide : 7 + 5 = 12)
            (BitVec.extractLsb' 18 7 ((ctMemEqualWord i).extractLsb' 7 25) ++
              BitVec.extractLsb' 0 5 ((ctMemEqualWord i).extractLsb' 7 25))).msb = false := by
          rw [BitVec.msb_eq_decide]
          simp only [BitVec.toNat_cast, hEq12]
          exact decide_eq_false (by omega)
        rw [hEq12, hMsbF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hEff : (evalQFns AluBranchShift.srcPluginFn
          (0#1, regs ⟨((ctMemEqualWord i).extractLsb' 15 5).toNat,
                      ((ctMemEqualWord i).extractLsb' 15 5).isLt⟩,
           regs ⟨((ctMemEqualWord i).extractLsb' 20 5).toNat,
                 ((ctMemEqualWord i).extractLsb' 20 5).isLt⟩, pc,
           (ctMemEqualWord i).extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ
             (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ
             (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ
             (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ
             (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ
             (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.srcUseSubLess,
           ())).2.2.1 = regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat := by
        have hR1 : (⟨((ctMemEqualWord i).extractLsb' 15 5).toNat,
            ((ctMemEqualWord i).extractLsb' 15 5).isLt⟩ : Fin 32) = ⟨2, by decide⟩ := by
          ext; exact congrArg BitVec.toNat hRs1
        rw [hR1, hS1, hS2, hS2Z, hSUS, srcPlugin_addOut_rs1_ims_ct, hImmS]
      rw [hExec.2.2.2.2.2]
      change (mem.writeMasked32 (wordAlign32 _) _ _).readWord32 (regs ⟨2, by decide⟩ + 80#32) = _
      rw [hEff]
      have hWa : wordAlign32 (regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat) =
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat :=
        wordAlign32_of_mod4_ct _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      rw [hWa]
      apply readWord32_congr
      intro k hk
      have hNe : ∀ j < 4, regs ⟨2, by decide⟩ + 80#32 + BitVec.ofNat 32 k ≠
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat + BitVec.ofNat 32 j := by
        intro j hj heq
        have hSub := congrArg (· - regs ⟨2, by decide⟩) heq
        have h1 : regs ⟨2, by decide⟩ + 80#32 + BitVec.ofNat 32 k - regs ⟨2, by decide⟩ =
            BitVec.ofNat 32 (80 + k) := by
          rw [BitVec.add_assoc, BitVec.add_comm (regs ⟨2, by decide⟩), BitVec.add_sub_cancel]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        have h2 : regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat + BitVec.ofNat 32 j -
            regs ⟨2, by decide⟩ = BitVec.ofNat 32 (immNat + j) := by
          rw [BitVec.add_assoc, BitVec.add_comm (regs ⟨2, by decide⟩), BitVec.add_sub_cancel]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [h1, h2] at hSub
        have hN := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hN; omega
      have hNe0 : regs ⟨2, by decide⟩ + 80#32 + BitVec.ofNat 32 k ≠
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat := by
        simpa using hNe 0 (by decide)
      have hWrNe : ∀ (base data : BitVec 32) (mask : BitVec 4) (a : BitVec 32),
          a ≠ base → a ≠ base + 1#32 → a ≠ base + 2#32 → a ≠ base + 3#32 →
          (mem.writeMasked32 base data mask) a = mem a := by
        intro base data mask a h0 h1 h2 h3
        have hB : ∀ (m : PhysMem) (p : BitVec 32) (v : BitVec 8),
            a ≠ p → m.writeByte p v a = m a := fun m p v h => by
          unfold PhysMem.writeByte; simp [h]
        unfold PhysMem.writeMasked32
        cases mask.getLsbD 3 <;> cases mask.getLsbD 2 <;>
          cases mask.getLsbD 1 <;> cases mask.getLsbD 0 <;>
          simp [hB, h0, h1, h2, h3]
      exact hWrNe _ _ _ _ hNe0 (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))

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

theorem wb_none_of_mem_none_and_wb_noMem_ct
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost} {wb : StageGhostEntry}
    (hFull : FullCoreInv img baseAddr s env g)
    (hFull' : FullCoreInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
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
    rw [hSt] at hMemV0
    change mV = 0#1 at hMemV0; subst hMemV0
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

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
