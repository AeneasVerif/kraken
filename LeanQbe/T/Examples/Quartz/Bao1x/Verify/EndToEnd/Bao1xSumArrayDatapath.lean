/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Static & Datapath Lemmas for `sumArray32Bytes`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xSumArrayDatapath`)

Internal helper module for `Bao1xEndToEndSumArray.lean` (NOT publicly imported by
`Bao1xEndToEnd.lean`). Provides kernel-decidable static certificates on
`sumArray32Bytes ++ nopPad16` and per-instruction datapath / BTFN / `sp`-`ra` lemmas.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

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

/-! ## 1. Static Kernel-Checked Properties of `sumArray32Bytes` -/

@[expose] def sumArrayWord (i : Nat) : BitVec 32 :=
  readU32LE sumArray32Bytes (4 * i)

@[expose] def sumArrayPadded : ByteArray :=
  sumArray32Bytes ++ nopPad16

theorem sumArrayPadded_size : sumArrayPadded.size = 264 := rfl

private def isSimpleRv32i (w : BitVec 32) : Bool :=
  let op := w.extractLsb' 0 7; let f3 := w.extractLsb' 12 3; let f7 := w.extractLsb' 25 7
  (op == 0x03#7 && (f3 == 2#3 || f3 == 4#3)) || (op == 0x23#7 && f3 == 2#3) ||
  (op == 0x13#7 && (f3 == 0#3 || (f3 == 1#3 && f7 == 0#7))) || (op == 0x33#7 && f7 == 0#7) ||
  (op == 0x63#7 && f3 == 1#3) || (op == 0x67#7 && f3 == 0#3) || (op == 0x6f#7)

private def fastSimpleDecOf (w : BitVec 32)
    (isLoad isStore isOpi isOpr isJal isJalr isBr : Bool) : Decode.Rv32DecodedRec :=
  let f3 := w.extractLsb' 12 3; let rd := w.extractLsb' 7 5
  let isAlu := isOpi || isOpr; let isJ := isJal || isJalr
  { legal  := 1#1
    rs1Use := BitVec.ofBool (isLoad || isStore || isAlu || isBr || isJalr)
    rs2Use := BitVec.ofBool (isStore || isOpr || isBr)
    ctrl   :=
      { aluBwCtrl     := if f3.getLsbD 0 then .andOp else if f3.getLsbD 1 then .orOp else .xorOp
        aluCtrl       := if isAlu && f3.getLsbD 2 then .bitwise
                         else if isAlu && f3.getLsbD 1 then .sltSltu else .addSub
        branchCtrl    := if isJalr then .jalr else if isJal then .jal else if isBr then .b else .inc
        bypEx         := BitVec.ofBool (isJalr || (isAlu && !(f3 == 1#3 || f3 == 5#3)) ||
                           ((isStore || isBr || isJal) && !w.getLsbD 25 &&
                             ((f3.extractLsb' 0 2 == 0#2) || (isStore && f3.getLsbD 1))))
        bypMem        := BitVec.ofBool (isJ || isAlu || isBr || (isStore && f3.getLsbD 2))
        csrRdOp       := BitVec.ofBool (!(w.extractLsb' 7 7 == 0x20#7))
        csrWrOp       := BitVec.ofBool (!(w.getLsbD 13 && (w.extractLsb' 15 5 == 0#5)))
        doEbreak      := 0#1, envCtrl := .none, isAes := 0#1
        isCsr         := 0#1, isDiv := 0#1, isMul := 0#1
        isRs1Signed   := BitVec.ofBool (!w.getLsbD 12), isRs2Signed := BitVec.ofBool (!w.getLsbD 12)
        isSfenceVma   := 0#1, isSfenceVma2 := 0#1
        memAmo        := BitVec.ofBool (isJal && !w.getLsbD 28)
        memEn         := BitVec.ofBool (isLoad || isStore)
        memForceCons  := BitVec.ofBool
          (w.getLsbD 25 && ((isJal && w.getLsbD 28) || (isJal && !w.getLsbD 28)))
        memLrsc       := BitVec.ofBool (isJal && w.getLsbD 28), memMgmt := 0#1
        memWr         := BitVec.ofBool (isStore || isOpr || isBr || isJalr ||
                           (isJal && (!w.getLsbD 28 || w.getLsbD 27)))
        predBranched  := BitVec.ofBool (if isJalr then false else if isJal then true
                           else if isBr then w.getLsbD 31 else false)
        rfWe          := BitVec.ofBool ((isJ || isLoad || isAlu) && !(rd == 0#5))
        shiftCtrl     := if !isAlu then .disable else if f3 == 1#3 then .sll
                         else if f3 == 5#3 then (if w.getLsbD 30 then .sra else .srl) else .disable
        src1Ctrl      := if isJ then .pcInc else .rs1
        src2Ctrl      := if isJ then .pc else if isStore then .ims
                         else if isLoad || isOpi then .imi else .rs2
        src2ForceZero := 0#1
        srcLessUns    := BitVec.ofBool ((!f3.getLsbD 2 && f3.getLsbD 0) || (f3.getLsbD 1 && !isAlu))
        srcUseSubLess :=
          BitVec.ofBool (isBr || (isOpr && w.getLsbD 30) || (isAlu && f3.getLsbD 1)) } }

private def fastSimpleDec (w : BitVec 32) : Decode.Rv32DecodedRec :=
  let op := w.extractLsb' 0 7
  fastSimpleDecOf w (op == 0x03#7) (op == 0x23#7) (op == 0x13#7) (op == 0x33#7)
    (op == 0x6f#7) (op == 0x67#7) (op == 0x63#7)

private theorem bv32_ne_of_op_ne {w c : BitVec 32} (h : w.extractLsb' 0 7 ≠ c.extractLsb' 0 7) :
    (w == c) = false := by rw [beq_eq_false_iff_ne]; intro heq; exact h (by rw [heq])

private theorem rv32Classify_of_simple (w : BitVec 32) (h : isSimpleRv32i w = true) :
    DecodeSpecs.rv32ClassifyEval w =
      ({ isLoad := BitVec.ofBool (w.extractLsb' 0 7 == 0x03#7)
         isStore := BitVec.ofBool (w.extractLsb' 0 7 == 0x23#7)
         isOpi := BitVec.ofBool (w.extractLsb' 0 7 == 0x13#7)
         isOpr := BitVec.ofBool (w.extractLsb' 0 7 == 0x33#7)
         isM := 0#1, isAes := 0#1, isLr := 0#1, isSc := 0#1, isAmo := 0#1
         isCsr := 0#1, isSf := 0#1, isLui := 0#1, isAuipc := 0#1
         isJal := BitVec.ofBool (w.extractLsb' 0 7 == 0x6f#7)
         isJalr := BitVec.ofBool (w.extractLsb' 0 7 == 0x67#7)
         isBr := BitVec.ofBool (w.extractLsb' 0 7 == 0x63#7)
         isEcall := 0#1, isEbreak := 0#1, isXret := 0#1, isWfi := 0#1
         isFence := 0#1, isFenceD := 0#1 : Decode.Rv32ClassRec }).toQ := by
  unfold isSimpleRv32i at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have hOpNe73 : w.extractLsb' 0 7 ≠ 0x73#7 := by
    rcases h with (((((⟨ho, _⟩ | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ho <;>
      rw [ho] <;> decide
  unfold DecodeSpecs.rv32ClassifyEval Decode.rv32Classify
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32ClassRec.toQ, QExpr.btrue, QExpr.bfalse]
  simp only [bv32_ne_of_op_ne (c := 0x00000073#32) hOpNe73,
    bv32_ne_of_op_ne (c := 0x00100073#32) hOpNe73,
    bv32_ne_of_op_ne (c := 0x30200073#32) hOpNe73, bv32_ne_of_op_ne (c := 0x10200073#32) hOpNe73,
    bv32_ne_of_op_ne (c := 0x10500073#32) hOpNe73, bv1_extract_eq_ofBool, bv1_ofBool_or,
    bv1_ofBool_and, bv1_ofBool_ne_zero, bv1_if_ofBool_eq, bv1_isZero_ofBool]
  have hb25_of : w.extractLsb' 25 7 = 0#7 → w[25] = false := fun hf7 => by
    have := congrArg (fun v => v.getLsbD 0) hf7; simpa [BitVec.getLsbD_extractLsb'] using this
  rcases h with (((((⟨ho, hf3 | hf3⟩ | ⟨ho, hf3⟩) | ⟨ho, hf3 | ⟨hf3, hf7⟩⟩) | ⟨ho, hf7⟩) |
    ⟨ho, hf3⟩) | ⟨ho, hf3⟩) | ho
  all_goals first
    | (have hb25 := hb25_of hf7; simp [*, Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg,
        Decode.opAmo, Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
        Decode.opBranch, Decode.opMiscMem, Decode.f3Lw]; rfl)
    | (simp [*, Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
        Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
        Decode.opBranch, Decode.opMiscMem, Decode.f3Lw]; rfl)

private theorem ctrlOf_of_simple (w : BitVec 32)
    (isLoad isStore isOpi isOpr isJal isJalr isBr : Bool) :
    Decode.Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w
      ({ isLoad := BitVec.ofBool isLoad, isStore := BitVec.ofBool isStore
         isOpi := BitVec.ofBool isOpi, isOpr := BitVec.ofBool isOpr
         isM := 0#1, isAes := 0#1, isLr := 0#1, isSc := 0#1, isAmo := 0#1
         isCsr := 0#1, isSf := 0#1, isLui := 0#1, isAuipc := 0#1
         isJal := BitVec.ofBool isJal, isJalr := BitVec.ofBool isJalr, isBr := BitVec.ofBool isBr
         isEcall := 0#1, isEbreak := 0#1, isXret := 0#1, isWfi := 0#1
         isFence := 0#1, isFenceD := 0#1 : Decode.Rv32ClassRec }).toQ) =
    fastSimpleDecOf w isLoad isStore isOpi isOpr isJal isJalr isBr := by
  unfold DecodeSpecs.ctrlOfEval Decode.ctrlOf fastSimpleDecOf
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32ClassRec.toQ,
    Decode.Rv32Decoded, Decode.Rv32DecodedRec.qtype, Decode.Rv32DecodedRec.ofQ,
    Decode.DecodedCtrl, Decode.DecodedCtrlRec.qtype, Decode.DecodedCtrlRec.ofQ,
    QExpr.btrue, QExpr.bfalse]
  have hAndNot : ∀ a b : Bool, (a && !(a && b)) = (a && !b) := by
    intro a b; cases a <;> cases b <;> rfl
  simp only [bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_ofBool_or, bv1_ofBool_and,
    bv1_ofBool_ne_zero, bv1_or_zero, bv1_zero_or, bv1_and_zero, bv1_zero_and,
    Bool.or_assoc, Bool.and_assoc, hAndNot, show (0#1 != 0#1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  congr 1; congr 1
  · by_cases h0 : w[12] = true; · simp [h0]; rfl
    · by_cases h1 : w[13] = true <;> simp [h0, h1] <;> rfl
  · by_cases h2 : ((isOpi || isOpr) && w[14]) = true; · simp [h2]; rfl
    · by_cases h1 : ((isOpi || isOpr) && w[13]) = true <;> simp [h2, h1] <;> rfl
  · cases isJalr <;> cases isJal <;> cases isBr <;> rfl
  · cases isJalr <;> cases isJal <;> cases isBr <;> rfl
  · by_cases ha : (!(isOpi || isOpr)) = true; · simp [ha]; rfl
    · by_cases h1 : (w.extractLsb' 12 3 == 1#3) = true; · simp [ha, h1]; rfl
      · by_cases h5 : (w.extractLsb' 12 3 == 5#3) = true
        · by_cases h30 : w[30] = true <;> simp [ha, h1, h5, h30] <;> rfl
        · simp [ha, h1, h5]; rfl
  · by_cases hj : (isJal || isJalr) = true <;> simp [hj] <;> rfl
  · by_cases hj : (isJal || isJalr) = true; · simp [hj]; rfl
    · by_cases hs : isStore = true; · simp [hj, hs]; rfl
      · by_cases hl : (isLoad || isOpi) = true <;> simp [hj, hs, hl] <;> rfl

private theorem rv32DecodeRec_eq_fast (w : BitVec 32) (h : isSimpleRv32i w = true) :
    Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = fastSimpleDec w := by
  have hIsa : Rv32DecodeRef.Rv32IsaLegal w = true := by
    unfold isSimpleRv32i at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    unfold Rv32DecodeRef.Rv32IsaLegal
    rcases h with (((((⟨ho, hf3 | hf3⟩ | ⟨ho, hf3⟩) | ⟨ho, hf3 | ⟨hf3, hf7⟩⟩) | ⟨ho, hf7⟩) |
      ⟨ho, hf3⟩) | ⟨ho, hf3⟩) | ho <;>
      simp [*, Rv32DecodeRef.opLoad, Rv32DecodeRef.opStore, Rv32DecodeRef.opImm,
        Rv32DecodeRef.opReg, Rv32DecodeRef.opBranch, Rv32DecodeRef.opJalr, Rv32DecodeRef.opJal]
  rw [DecodeSpecs.rv32Decode_legal_eq_ctrlOf_full w
        ((DecodeSpecs.rv32Legal_eq_isa w).mpr (Or.inl hIsa)),
      rv32Classify_of_simple w h]
  exact ctrlOf_of_simple w _ _ _ _ _ _ _

private theorem isBareMMode_of_simple (w : BitVec 32) (h : isSimpleRv32i w = true) :
    isBareMModeRv32imInstBool w = true := by
  have hOp := h
  unfold isSimpleRv32i at hOp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hOp
  have hlo2 : w.extractLsb' 0 2 = 3#2 := by
    have hE : w.extractLsb' 0 2 = (w.extractLsb' 0 7).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, show i < 7 by omega,
        decide_true, Bool.true_and, Nat.zero_add]
    rw [hE]
    rcases hOp with (((((⟨ho, _⟩ | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ho <;>
      rw [ho] <;> rfl
  have hFenceI : DecodeSpecs.isFenceI w = 0#1 := by
    have gBit : ∀ k < 7, w.getLsbD k = (w.extractLsb' 0 7).getLsbD k := fun k hk => by
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    unfold DecodeSpecs.isFenceI Decode.isFenceI
    dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
    simp only [bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_ofBool_and]
    rcases hOp with (((((⟨ho, _⟩ | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ho
    all_goals first
      | (rw [gBit 3 (by decide), ho]; simp; done)
      | (rw [gBit 6 (by decide), ho]; simp; done)
  unfold isBareMModeRv32imInstBool; rw [rv32DecodeRec_eq_fast w h, hFenceI]
  unfold fastSimpleDec fastSimpleDecOf; dsimp only
  simp only [hlo2, beq_self_eq_true, Bool.true_and, Bool.and_true,
    bv1_ofBool_eq_one, bv1_ofBool_eq_zero]
  rcases hOp with (((((⟨ho, _⟩ | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ho <;>
    simp [ho]

private theorem isFullWordIfStore_of_simple (w : BitVec 32) (h : isSimpleRv32i w = true) :
    isFullWordIfStoreBool w = true := by
  unfold isFullWordIfStoreBool; rw [rv32DecodeRec_eq_fast w h]
  unfold fastSimpleDec fastSimpleDecOf; dsimp only; simp only [bv1_ofBool_eq_one]
  unfold isSimpleRv32i at h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((⟨ho, _⟩ | ⟨ho, hf3⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ⟨ho, _⟩) | ho <;>
    simp [*]

private def btfnAlignedFast (w : BitVec 32) : Bool :=
  let c := (fastSimpleDec w).ctrl
  if c.predBranched == 1#1 then
    let instHi := w.extractLsb' 7 25
    let off := match c.branchCtrl with
      | .jal =>
        (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
      | _ =>
        (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp
    off.extractLsb' 0 2 == 0#2
  else true

private theorem btfnAligned_of_fast (w : BitVec 32) (h : isSimpleRv32i w = true)
    (ha : btfnAlignedFast w = true) : btfnOffsetAlignedBool w = true := by
  unfold btfnOffsetAlignedBool; rw [rv32DecodeRec_eq_fast w h]; exact ha

private def bytesToWordsLE : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    (b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))) :: bytesToWordsLE rest
  | _ => []

private theorem byteAt_mk_toArray (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    byteAt (ByteArray.mk bs.toArray) i = bs[i] := by
  unfold byteAt; split; · rfl
  · rename_i h; exfalso; exact h (by simpa [ByteArray.size] using hi)

private theorem readU32LE_of_bytesToWordsLE : ∀ (bs : List UInt8) (k : Nat),
    4 * k + 3 < bs.length →
    readU32LE (ByteArray.mk bs.toArray) (4 * k) = (bytesToWordsLE bs).getD k 0#32
  | b0 :: b1 :: b2 :: b3 :: rest, 0, _ => by
    unfold readU32LE bytesToWordsLE
    rw [byteAt_mk_toArray _ 0 (by simp), byteAt_mk_toArray _ 1 (by simp),
        byteAt_mk_toArray _ 2 (by simp), byteAt_mk_toArray _ 3 (by simp)]; rfl
  | b0 :: b1 :: b2 :: b3 :: rest, k + 1, hk => by
    have hlen : (b0 :: b1 :: b2 :: b3 :: rest).length = rest.length + 4 := rfl
    have hrec := readU32LE_of_bytesToWordsLE rest k (by omega)
    unfold readU32LE at hrec ⊢; simp only [bytesToWordsLE, List.getD_cons_succ]
    rw [byteAt_mk_toArray _ (4 * (k + 1)) (by omega),
        byteAt_mk_toArray _ (4 * (k + 1) + 1) (by omega),
        byteAt_mk_toArray _ (4 * (k + 1) + 2) (by omega),
        byteAt_mk_toArray _ (4 * (k + 1) + 3) (by omega)]
    rw [byteAt_mk_toArray _ (4 * k) (by omega), byteAt_mk_toArray _ (4 * k + 1) (by omega),
        byteAt_mk_toArray _ (4 * k + 2) (by omega),
        byteAt_mk_toArray _ (4 * k + 3) (by omega)] at hrec
    have hIdx : ∀ (j : Nat) (_hj : j < 4),
        (b0 :: b1 :: b2 :: b3 :: rest)[4 * (k + 1) + j]'(by omega) =
        rest[4 * k + j]'(by omega) := fun j hj => by
      have h4 : 4 * (k + 1) + j = 4 * k + j + 4 := by omega
      simp [h4]
    have h0 := hIdx 0 (by decide); simp only [Nat.add_zero] at h0
    simpa [h0, hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide)] using hrec
  | [], _, hk | [_], _, hk => by simp at hk
  | [_, _], _, hk | [_, _, _], _, hk => by simp at hk; omega

private def sumArrayWords : List (BitVec 32) := bytesToWordsLE sumArray32ByteList
private theorem sumArrayWords_length : sumArrayWords.length = 62 := by decide
private theorem sumArrayWord_eq_list (i : Nat) (hi : i < 62) :
    sumArrayWord i = sumArrayWords.getD i 0#32 :=
  readU32LE_of_bytesToWordsLE sumArray32ByteList i (by rw [sumArray32ByteList_length]; omega)

private theorem imgAllWordsLoop_of_forall {p : BitVec 32 → Bool} {img : ByteArray} :
    ∀ n, (∀ k < n, p (readU32LE img (4 * k)) = true) → imgAllWordsLoop p img n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold imgAllWordsLoop
    rw [h n (Nat.lt_succ_self n),
      imgAllWordsLoop_of_forall n (fun k hk => h k (Nat.lt_succ_of_lt hk))]; rfl

private theorem readU32LE_sumArrayPadded (k : Nat) (hk : k < 66) :
    readU32LE sumArrayPadded (4 * k) =
      if k < 62 then sumArrayWords.getD k 0#32 else 0x00000013#32 := by
  by_cases h62 : k < 62
  · simp only [h62, ↓reduceIte, ← sumArrayWord_eq_list k h62]
    have hB : ∀ j < 4, byteAt (sumArray32Bytes ++ nopPad16) (4 * k + j) =
        byteAt sumArray32Bytes (4 * k + j) := fun j hj => by
      unfold byteAt
      have h1 : 4 * k + j < sumArray32Bytes.size := by rw [sumArray32Bytes_size]; omega
      have h2 : 4 * k + j < (sumArray32Bytes ++ nopPad16).size := by
        rw [ByteArray.size_append, sumArray32Bytes_size]; omega
      simp only [h1, h2]; exact ByteArray.getElem_append_left h1
    have h0 := hB 0 (by decide); simp only [Nat.add_zero] at h0
    unfold readU32LE sumArrayWord sumArrayPadded
    rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]; rfl
  · simp only [h62, ↓reduceIte]
    have : k = 62 ∨ k = 63 ∨ k = 64 ∨ k = 65 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

private def listAllIdx (p : Nat → BitVec 32 → Bool) : Nat → List (BitVec 32) → Bool
  | _, [] => true
  | i, w :: ws => p i w && listAllIdx p (i + 1) ws

private theorem listAllIdx_getD {p : Nat → BitVec 32 → Bool} :
    ∀ (base : Nat) (l : List (BitVec 32)), listAllIdx p base l = true →
      ∀ k < l.length, p (base + k) (l.getD k 0#32) = true
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, w :: ws, h, 0, _ => by simp only [listAllIdx, Bool.and_eq_true] at h; simpa using h.1
  | base, w :: ws, h, k + 1, hk => by
    simp only [listAllIdx, Bool.and_eq_true] at h
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using
      listAllIdx_getD (base + 1) ws h.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem sumArrayWords_simple_btfn_all :
    ∀ k < 62, isSimpleRv32i (sumArrayWords.getD k 0#32) = true ∧
              btfnAlignedFast (sumArrayWords.getD k 0#32) = true := by
  have hall : listAllIdx (fun _ w => isSimpleRv32i w && btfnAlignedFast w)
      0 sumArrayWords = true := by decide
  intro k hk
  exact Bool.and_eq_true _ _ |>.mp
    (listAllIdx_getD 0 sumArrayWords hall k (sumArrayWords_length ▸ hk))

private theorem sumArrayWords_simple_all (k : Nat) (hk : k < 62) :
    isSimpleRv32i (sumArrayWords.getD k 0#32) = true := (sumArrayWords_simple_btfn_all k hk).1

theorem sumArray32_padded_bareMMode :
    imgAllBareMModeBool sumArrayPadded = true := by
  unfold imgAllBareMModeBool imgAllWordsBool; rw [sumArrayPadded_size]
  simp only [show (264 % 4 == 0) = true by rfl, Bool.true_and]
  refine imgAllWordsLoop_of_forall 66 fun k hk => ?_
  rw [readU32LE_sumArrayPadded k hk]; split
  · rename_i h62
    have ⟨hs, hb⟩ := sumArrayWords_simple_btfn_all k h62
    rw [isBareMMode_of_simple _ hs, btfnAligned_of_fast _ hs hb]; rfl
  · rw [isBareMMode_of_simple _ (by decide), btfnAligned_of_fast _ (by decide) (by decide)]; rfl

theorem sumArray32_padded_fullWord :
    imgAllStoresFullWordBool sumArrayPadded = true := by
  unfold imgAllStoresFullWordBool imgAllWordsBool; rw [sumArrayPadded_size]
  simp only [show (264 % 4 == 0) = true by rfl, Bool.true_and]
  refine imgAllWordsLoop_of_forall 66 fun k hk => ?_
  rw [readU32LE_sumArrayPadded k hk]; split
  · rename_i h62; exact isFullWordIfStore_of_simple _ (sumArrayWords_simple_all k h62)
  · exact isFullWordIfStore_of_simple _ (by decide)

theorem sumArrayWord_0  : sumArrayWord 0  = 0xfc010113#32 := rfl
theorem sumArrayWord_1  : sumArrayWord 1  = 0x02112a23#32 := rfl
private theorem sumArrayWord_12 : sumArrayWord 12 = 0x0040006f#32 := rfl
private theorem sumArrayWord_18 : sumArrayWord 18 = 0x00029a63#32 := rfl
theorem sumArrayWord_19 : sumArrayWord 19 = 0x00c12503#32 := rfl
theorem sumArrayWord_20 : sumArrayWord 20 = 0x03412083#32 := rfl
theorem sumArrayWord_21 : sumArrayWord 21 = 0x04010113#32 := rfl
theorem sumArrayWord_22 : sumArrayWord 22 = 0x00008067#32 := rfl
theorem sumArrayWord_23 : sumArrayWord 23 = 0x00812283#32 := rfl
theorem sumArrayWord_24 : sumArrayWord 24 = 0x00200313#32 := rfl
private theorem sumArrayWord_61 : sumArrayWord 61 = 0xf41ff06f#32 := rfl

@[expose] def isBrInc : BranchCtrl → Bool | .inc => true | _ => false
@[expose] def isBrJal : BranchCtrl → Bool | .jal => true | _ => false
@[expose] def isBrB   : BranchCtrl → Bool | .b   => true | _ => false
@[expose] def isBrJalr : BranchCtrl → Bool | .jalr => true | _ => false
@[expose] def isSrc1Rs1 : Src1Ctrl → Bool | .rs1 => true | _ => false
@[expose] def isSrc2Ims : Src2Ctrl → Bool | .ims => true | _ => false

theorem eq_inc_of_isBrInc {bc : BranchCtrl} (h : isBrInc bc = true) : bc = .inc := by
  cases bc <;> simp [isBrInc] at h ⊢
theorem eq_jal_of_isBrJal {bc : BranchCtrl} (h : isBrJal bc = true) : bc = .jal := by
  cases bc <;> simp [isBrJal] at h ⊢
theorem eq_rs1_of_isSrc1Rs1 {s : Src1Ctrl} (h : isSrc1Rs1 s = true) : s = .rs1 := by
  cases s <;> simp [isSrc1Rs1] at h ⊢
theorem eq_ims_of_isSrc2Ims {s : Src2Ctrl} (h : isSrc2Ims s = true) : s = .ims := by
  cases s <;> simp [isSrc2Ims] at h ⊢

private def sumArrayInstOkOf (i : Nat) (w : BitVec 32) (c : Decode.DecodedCtrlRec) : Bool :=
  let brOk :=
    if i == 12 || i == 61 then isBrJal c.branchCtrl && c.predBranched == 1#1 && c.memEn == 0#1
    else if i == 18 then isBrB c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else if i == 22 then isBrJalr c.branchCtrl && c.predBranched == 0#1 && c.memEn == 0#1
    else isBrInc c.branchCtrl && c.predBranched == 0#1
  let spOk := (i == 0 || i == 21) || !(c.rfWe == 1#1) || (w.extractLsb' 7 5 != 2#5)
  let stOk :=
    !(c.memEn == 1#1 && c.memWr == 1#1) || i == 1 ||
      (isSrc1Rs1 c.src1Ctrl && isSrc2Ims c.src2Ctrl && c.src2ForceZero == 0#1 &&
       c.srcUseSubLess == 0#1 && w.extractLsb' 15 5 == 2#5 &&
       let immS := ((w.extractLsb' 25 7) ++ (w.extractLsb' 7 5))
       immS.toNat ≤ 48 && immS.toNat % 4 == 0)
  c.isDiv == 0#1 && brOk && spOk && stOk

private def sumArrayInstOkBool (i : Nat) : Bool :=
  sumArrayInstOkOf i (sumArrayWord i)
    (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl

private theorem sumArrayInstOk_all :
    ∀ i < 62, sumArrayInstOkBool i = true := by
  have hall : listAllIdx (fun i w => sumArrayInstOkOf i w (fastSimpleDec w).ctrl)
      0 sumArrayWords = true := by decide
  intro i hi
  unfold sumArrayInstOkBool
  rw [sumArrayWord_eq_list i hi, rv32DecodeRec_eq_fast _ (sumArrayWords_simple_all i hi)]
  simpa using listAllIdx_getD 0 sumArrayWords hall i (sumArrayWords_length ▸ hi)

@[expose] def noUnbypPairBool (wi wj : BitVec 32) : Bool :=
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

/-- Registers written by non-bypassed (`lw`/`lbu`/shift) instructions in `sumArray32` for `i ≠ 20`:
`{x5, x6, x7, x10}`. Disjoint from every unused `rs1`/`rs2` field across all `62` words. -/
private def isSumArrayUnbypRd (r : BitVec 5) : Bool :=
  r == 5#5 || r == 6#5 || r == 7#5 || r == 10#5

private def sumArrayUnbypWordOf (i : Nat) (w : BitVec 32) (d : Decode.Rv32DecodedRec) : Bool :=
  let c := d.ctrl
  let stageOk := (i == 20) || !(c.rfWe == 1#1 && !(c.bypEx == 1#1 && c.bypMem == 1#1)) ||
    isSumArrayUnbypRd (w.extractLsb' 7 5)
  let dec1Ok := !(d.rs1Use == 0#1) || !isSumArrayUnbypRd (w.extractLsb' 15 5)
  let dec2Ok := !(d.rs2Use == 0#1) || !isSumArrayUnbypRd (w.extractLsb' 20 5)
  stageOk && dec1Ok && dec2Ok

private def sumArrayUnbypWordOk (i : Nat) : Bool :=
  sumArrayUnbypWordOf i (sumArrayWord i)
    (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (sumArrayWord i)))

private theorem sumArrayUnbypWords_all :
    ∀ i < 62, sumArrayUnbypWordOk i = true := by
  have hall : listAllIdx (fun i w => sumArrayUnbypWordOf i w (fastSimpleDec w))
      0 sumArrayWords = true := by decide
  intro i hi
  unfold sumArrayUnbypWordOk
  rw [sumArrayWord_eq_list i hi, rv32DecodeRec_eq_fast _ (sumArrayWords_simple_all i hi)]
  simpa using listAllIdx_getD 0 sumArrayWords hall i (sumArrayWords_length ▸ hi)

private theorem sumArrayUnbyp_20_21 :
    noUnbypPairBool (sumArrayWord 20) (sumArrayWord 21) = true := by
  unfold noUnbypPairBool
  rw [sumArrayWord_20, sumArrayWord_21, rv32DecodeRec_eq_fast _ (by decide),
    rv32DecodeRec_eq_fast _ (by decide)]
  decide

private theorem sumArrayUnbyp_20_22 :
    noUnbypPairBool (sumArrayWord 20) (sumArrayWord 22) = true := by
  unfold noUnbypPairBool
  rw [sumArrayWord_20, sumArrayWord_22, rv32DecodeRec_eq_fast _ (by decide),
    rv32DecodeRec_eq_fast _ (by decide)]
  decide

theorem sumArrayUnbyp_all :
    ∀ i < 62, ∀ j < 62, (i ≠ 20 ∨ j = 21 ∨ j = 22) →
      noUnbypPairBool (sumArrayWord i) (sumArrayWord j) = true := by
  intro i hi j hj hCond
  by_cases hi20 : i = 20
  · subst hi20; rcases hCond with hne | rfl | rfl
    · exact absurd rfl hne
    · exact sumArrayUnbyp_20_21
    · exact sumArrayUnbyp_20_22
  · have hiOk := sumArrayUnbypWords_all i hi; have hjOk := sumArrayUnbypWords_all j hj
    unfold sumArrayUnbypWordOk sumArrayUnbypWordOf at hiOk hjOk; unfold noUnbypPairBool
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne] at hiOk hjOk ⊢
    let ci := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl
    have hStage : ci.rfWe ≠ 1#1 ∨ (ci.bypEx = 1#1 ∧ ci.bypMem = 1#1) ∨
        isSumArrayUnbypRd ((sumArrayWord i).extractLsb' 7 5) = true := by
      rcases hiOk.1.1 with (h20 | hNeg) | hRd
      · exact absurd h20 hi20
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false',
          Bool.and_eq_true, beq_iff_eq] at hNeg
        rcases hNeg with hWe | hByp; exact Or.inl hWe; exact Or.inr (Or.inl hByp)
      · exact Or.inr (Or.inr hRd)
    have hSide : ∀ {u : BitVec 1} {r : BitVec 5}, (u ≠ 0#1 ∨ isSumArrayUnbypRd r = false) →
        ((u ≠ 0#1 ∨ ci.rfWe ≠ 1#1) ∨ (sumArrayWord i).extractLsb' 7 5 ≠ r) ∨
        (ci.bypEx = 1#1 ∧ ci.bypMem = 1#1) := by
      intro u r hr
      rcases hStage with hWe | hByp | hRd
      · exact Or.inl (Or.inl (Or.inr hWe))
      · exact Or.inr hByp
      · rcases hr with hUse | hNotRd
        · exact Or.inl (Or.inl (Or.inl hUse))
        · exact Or.inl (Or.inr fun hEq => by rw [← hEq, hRd] at hNotRd; cases hNotRd)
    exact ⟨hSide hjOk.1.2, hSide hjOk.2⟩

theorem readWord32_sumArrayWord {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr sumArrayPadded)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hRange : AddrInRange baseAddr 248 pc) :
    let i := (pc.toNat - baseAddr.toNat) / 4
    i < 62 ∧ pc = baseAddr + BitVec.ofNat 32 (4 * i) ∧
    codeMem.readWord32 pc = sumArrayWord i := by
  have hMod4 : pc.toNat % 4 = 0 := by
    simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
  have hnw := hM2.no_wrap; have hLo := hRange.1; have hHi := hRange.2
  have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
  let i := (pc.toNat - baseAddr.toNat) / 4
  have hiLt : i < 62 := by omega
  have h4i : 4 * i = pc.toNat - baseAddr.toNat := by omega
  have hPcEq : pc = baseAddr + BitVec.ofNat 32 (4 * i) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hImg248 := physMemHasBytes_append_left hImg
  have hByte : ∀ k < 4, codeMem (pc + BitVec.ofNat 32 k) =
      (byteAt sumArray32Bytes (4 * i + k)).toBitVec := fun k hk => by
    have hlt : 4 * i + k < sumArray32Bytes.size := by rw [sumArray32Bytes_size]; omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hAddr, hImg248 (4 * i + k) hlt]; simp [byteAt, hlt]
  refine ⟨hiLt, hPcEq, ?_⟩
  unfold PhysMem.readWord32 sumArrayWord readU32LE
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp only [BitVec.getLsbD_append]; grind

/-! ## 2. BTFN, Branch-Unit, and Datapath Effect Lemmas -/

private theorem srcPlugin_addOut_rs1_imi (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (slu : BitVec 1) :
    (evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, slu, 0#1, ())).2.2.1 =
    rs1 + (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp := rfl

private theorem srcPlugin_addOut_rs1_ims (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (slu : BitVec 1) :
    (evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.ims.toQ, 0#1, slu, 0#1, ())).2.2.1 =
    rs1 + (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp := rfl

private theorem intAlu_addSub_eq (bw : AluBitwiseCtrl)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bw.toQ, srcOut, ()) = srcOut.2.2.1 := by
  cases bw <;> rfl

private theorem memResultMux_alu_eq (sh1 exRf divR : BitVec 32) :
    evalQFns AluBranchShift.memResultMuxFn
      (({ memValid := 1#1, shCtrl := ShiftCtrl.disable, isDiv := 0#1, isCsr := 0#1,
          shiftRight := sh1, exRfData := exRf, divResult := divR, csrRead := 0#32 } :
          AluBranchShift.MemResultMuxIn)).toQ = exRf := rfl

private theorem bv32_even_cast (x : BitVec 32) (hx : x.toNat % 2 = 0) :
    ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

private theorem bv32_add_extract02_zero_of_mod4 {a b : BitVec 32}
    (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) : (a + b).extractLsb' 0 2 = 0#2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem fin32_of_bv5_eq {x : BitVec 5} {n : Nat} {hn : n < 32} (h : x = BitVec.ofNat 5 n) :
    (⟨x.toNat, x.isLt⟩ : Fin 32) = ⟨n, hn⟩ := by
  ext; simpa [Nat.mod_eq_of_lt hn] using congrArg BitVec.toNat h

theorem wordAlign32_of_mod4 (x : BitVec 32) (hx : x.toNat % 4 = 0) :
    wordAlign32 x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordAlign32, BitVec.getLsbD_and]
  have h0 : x[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
  have h1 : x[1] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_false (by omega)
  by_cases hi0 : i = 0; · subst hi0; simp [h0]
  · by_cases hi1 : i = 1; · subst hi1; simp [h1]
    · have hm : ∀ k : Fin 32, k.1 ≠ 0 → k.1 ≠ 1 → (0xFFFF_FFFC#32).getLsbD k.1 = true := by
        decide
      simp [hm ⟨i, hi⟩ hi0 hi1]

private theorem lsuStoreAlign_word (v : BitVec 32) :
    Lsu.lsuStoreAlignMod.eval (2#2, v, ()) = v := by
  rw [Rv32DatapathRef.lsuStoreAlign_spec]; rfl

private theorem lsuLoadFormat_word (w : BitVec 32) :
    Lsu.lsuLoadFormatMod.eval (w, 0#2, 2#3, ()) = w := by
  rw [Rv32DatapathRef.lsuLoadFormat_spec w 0#2 2#3 (Or.inr (Or.inr (Or.inl rfl))) rfl]; rfl

theorem btfn_of_pred0 (pc inst : BitVec 32)
    (hP0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 0#1) :
    btfnPredNextPc pc inst = pc + 4#32 := by
  unfold btfnPredNextPc; simp [hP0]

theorem btfn_word12 (pc : BitVec 32) :
    btfnPredNextPc pc 0x0040006f#32 = pc + 4#32 := by
  unfold btfnPredNextPc; rw [rv32DecodeRec_eq_fast _ (by decide)]
  simp only [show (fastSimpleDec 0x0040006f#32).ctrl.predBranched = 1#1 by decide,
    show (fastSimpleDec 0x0040006f#32).ctrl.branchCtrl = .jal by decide, ↓reduceIte]
  rw [show (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
    (.var ((0x0040006f#32).extractLsb' 7 25))).interp = 4#32 by decide]

private theorem btfn_word61 (pc : BitVec 32) :
    btfnPredNextPc pc 0xf41ff06f#32 = pc - 192#32 := by
  unfold btfnPredNextPc; rw [rv32DecodeRec_eq_fast _ (by decide)]
  simp only [show (fastSimpleDec 0xf41ff06f#32).ctrl.predBranched = 1#1 by decide,
    show (fastSimpleDec 0xf41ff06f#32).ctrl.branchCtrl = .jal by decide, ↓reduceIte]
  rw [show (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
    (.var ((0xf41ff06f#32).extractLsb' 7 25))).interp = (-192#32) by decide]
  exact (BitVec.sub_eq_add_neg pc 192#32).symm

theorem btfn_sumArray_closed {baseAddr : BitVec 32} {i : Nat} (hi : i < 62)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) :
    let pc := baseAddr + BitVec.ofNat 32 (4 * i)
    let next := btfnPredNextPc pc (sumArrayWord i)
    (i < 61 → next = baseAddr + BitVec.ofNat 32 (4 * (i + 1))) ∧
    (i = 61 → next = baseAddr + 52#32) ∧
    AddrInRange baseAddr 248 next := by
  have hnw := hM2.no_wrap; have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
  have hAddEq : ∀ a b : Nat, a + b < 248 → baseAddr + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      baseAddr + BitVec.ofNat 32 (a + b) := fun a b hab => by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hInOf : ∀ off < 248, AddrInRange baseAddr 248 (baseAddr + BitVec.ofNat 32 off) := by
    intro off hoff; unfold AddrInRange; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h61 : i = 61
  · subst h61
    have hBt : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * 61)) (sumArrayWord 61) =
        baseAddr + 52#32 := by
      rw [sumArrayWord_61, btfn_word61, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    exact ⟨fun h => absurd rfl (Nat.ne_of_lt h), fun _ => hBt, hBt ▸ hInOf 52 (by decide)⟩
  · have hi61 : i < 61 := by omega
    have hBt : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (sumArrayWord i) =
        baseAddr + BitVec.ofNat 32 (4 * (i + 1)) := by
      by_cases h12 : i = 12
      · subst h12; rw [sumArrayWord_12, btfn_word12]; exact hAddEq 48 4 (by decide)
      · have hOk := sumArrayInstOk_all i hi
        simp only [sumArrayInstOkBool, sumArrayInstOkOf, Bool.and_eq_true] at hOk
        have hP0 : (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.predBranched = 0#1 := by
          have hBr := hOk.1.1.2
          have h12' : (i == 12 || i == 61) = false := by simp [h12, h61]
          rw [h12'] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
          by_cases h18 : i = 18
          · subst h18; rw [sumArrayWord_18, rv32DecodeRec_eq_fast _ (by decide)]; decide
          · by_cases h22 : i = 22
            · subst h22; rw [sumArrayWord_22, rv32DecodeRec_eq_fast _ (by decide)]; decide
            · simp only [h18, h22, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hBr; exact hBr.2
        rw [btfn_of_pred0 _ _ hP0]; simpa [Nat.mul_add] using hAddEq (4 * i) 4 (by omega)
    exact ⟨fun _ => hBt, fun h => absurd h h61, hBt ▸ hInOf (4 * (i + 1)) (by omega)⟩

theorem branchDo_zero_of_inc_or_jal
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

theorem branchDo_one_of_jalr (pc rs1 : BitVec 32)
    (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, c.predBranched, 0#1, rs1, pc.extractLsb' 1 31,
       (0x00008067#32).extractLsb' 7 25, srcOut, ()))).branchDo = 1#1 := by
  have h1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.branchCtrl = .jalr := by
    rw [rv32DecodeRec_eq_fast _ (by decide)]; decide
  have h2 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.predBranched = 0#1 := by
    rw [rv32DecodeRec_eq_fast _ (by decide)]; decide
  dsimp only; rw [h1, h2]; change (1#1 ^^^ 0#1) = 1#1; decide

private theorem sumArrayWord_brCase {i : Nat} (hi : i < 62) (h18 : i ≠ 18) (h22 : i ≠ 22) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl
    (c.branchCtrl = .inc ∧ c.predBranched = 0#1) ∨
    (c.branchCtrl = .jal ∧ c.predBranched = 1#1) := by
  have hOk := sumArrayInstOk_all i hi
  simp only [sumArrayInstOkBool, sumArrayInstOkOf, Bool.and_eq_true] at hOk
  have hBr := hOk.1.1.2
  by_cases hJ : i = 12 ∨ i = 61
  · have hJt : (i == 12 || i == 61) = true := by rcases hJ with rfl | rfl <;> decide
    rw [hJt] at hBr; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBr
    exact Or.inr ⟨eq_jal_of_isBrJal hBr.1.1, hBr.1.2⟩
  · have hJf : (i == 12 || i == 61) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
    rw [hJf] at hBr
    simp only [Bool.false_eq_true, ↓reduceIte, h18, h22, beq_iff_eq, Bool.and_eq_true] at hBr
    exact Or.inl ⟨eq_inc_of_isBrInc hBr.1, hBr.2⟩

theorem mem_branchDo_one_implies_18_or_22
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv sumArrayPadded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m) (hMIn : AddrInRange baseAddr 248 m.pc)
    (hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) :
    m.pc = baseAddr + 72#32 ∨ m.pc = baseAddr + 88#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  obtain ⟨hiLt, hPcEq, hWord⟩ :=
    readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned hMIn
  have hInst : m.inst = sumArrayWord ((m.pc.toNat - baseAddr.toNat) / 4) :=
    hMs.fetchedCode.symm.trans hWord
  let i := (m.pc.toNat - baseAddr.toNat) / 4
  by_cases h18 : i = 18
  · exact Or.inl (by simpa [i, h18] using hPcEq)
  · by_cases h22 : i = 22
    · exact Or.inr (by simpa [i, h22] using hPcEq)
    · exfalso
      have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hBD1] at hEq
      have hCtrlEq : m.ctrl =
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
      rw [hCtrlEq] at hEq
      have hDo0 := branchDo_zero_of_inc_or_jal m.pc m.inst m.rs1Val
        (evalQFns AluBranchShift.srcPluginFn
          (0#1, m.rs1Val, m.rs2Val, m.pc, m.inst.extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcUseSubLess, ()))
        (hInst ▸ sumArrayWord_brCase hiLt h18 h22)
      exact absurd (hEq.trans hDo0) (by decide)

theorem exec_nextPc_range
    {baseAddr : BitVec 32} {i : Nat} (hi : i < 62) (hNot22 : i ≠ 22)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size)
    (hBase4 : baseAddr.toNat % 4 = 0)
    {regs : Fin 32 → BitVec 32} {mem : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32} {mem' : PhysMem}
    (hExec : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * i))
      (sumArrayWord i) regs mem rd wbData nextPc mem') :
    (i ≠ 18 → nextPc = btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (sumArrayWord i)) ∧
    (i = 18 → nextPc = baseAddr + 76#32 ∨ nextPc = baseAddr + 92#32) ∧
    AddrInRange baseAddr 248 nextPc := by
  have hnw := hM2.no_wrap; have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
  have hPcAl : (baseAddr + BitVec.ofNat 32 (4 * i)).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hBtCl := btfn_sumArray_closed hi hM2
  by_cases h18 : i = 18
  · subst h18
    unfold InstExecMatchesDatapath at hExec
    have hMem0 : (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (sumArrayWord 18))).ctrl.memEn = 0#1 := by
      rw [sumArrayWord_18, rv32DecodeRec_eq_fast _ (by decide)]; decide
    have hBr : (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (sumArrayWord 18))).ctrl.branchCtrl = .b := by
      rw [sumArrayWord_18, rv32DecodeRec_eq_fast _ (by decide)]; decide
    dsimp only at hExec
    simp only [hMem0, hBr, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    rcases hExec with ⟨_, _, _, hNpc, _⟩
    have hCases : nextPc = baseAddr + 76#32 ∨ nextPc = baseAddr + 92#32 := by
      rw [hNpc, sumArrayWord_18]
      split
      · right
        have hOff : (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
            (.var ((0x00029a63#32).extractLsb' 7 25))).interp = 20#32 := by decide
        have hTgt : ∀ (pcHi : BitVec 31) (rs1 : BitVec 32)
            (srcOut : AluBranchShift.SrcOut.qtype.interp),
            ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
              (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pcHi, (0x00029a63#32).extractLsb' 7 25,
               srcOut, ()))).targetPcHi ++ 0#1).cast (by decide : 31 + 1 = 32) =
              ((pcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) + 20#32 := fun pcHi _ _ => by
          change ((BitVec.extractLsb' 1 31 ((BitVec.cast (by decide : 31 + 1 = 32) (pcHi ++ 0#1)) +
            (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
              (.var ((0x00029a63#32).extractLsb' 7 25))).interp)) ++ 0#1).cast _ = _
          rw [hOff]
          exact bv32_even_cast _ (by
            simp only [BitVec.toNat_add, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
              Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq]; have := pcHi.isLt; omega)
        rw [hTgt, bv32_even_cast _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          BitVec.add_assoc]; rfl
      · left
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨fun h => absurd rfl h, fun _ => hCases, ?_⟩
    rcases hCases with rfl | rfl <;> (unfold AddrInRange; simp [BitVec.toNat_add]; omega)
  · let w := sumArrayWord i
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let rs1 := regs ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
    let rs2 := regs ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, baseAddr + BitVec.ofNat 32 (4 * i), w.extractLsb' 7 25,
       c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    have hSpec := branchUnit_pred_spec (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
      hExec.1 hPcAl
    have hDo0 := branchDo_zero_of_inc_or_jal (baseAddr + BitVec.ofNat 32 (4 * i)) w rs1 srcOut
      (sumArrayWord_brCase hi h18 hNot22)
    have hEqBtfn : btfnPredNextPc (baseAddr + BitVec.ofNat 32 (4 * i)) (sumArrayWord i) =
        nextPc := by
      have h1 := hSpec.2 hDo0
      dsimp only [w, c, rs1, rs2, srcOut] at h1
      unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.memEn with hMe0 | hMe1
      · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec h1
        exact h1.trans hExec.2.2.2.1.symm
      · simp only [hMe1, ↓reduceIte] at hExec h1
        exact h1.trans hExec.2.2.2.1.symm
    exact ⟨fun _ => hEqBtfn.symm, fun h => absurd h h18, hEqBtfn ▸ hBtCl.2.2⟩

theorem decAccessOk_spec_lw_sp
    {pc : BitVec 32} (inst off : BitVec 32) {regs : Fin 32 → BitVec 32}
    (hDec :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      c.memEn = 1#1 ∧ c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
      c.srcUseSubLess = 0#1 ∧ inst.extractLsb' 15 5 = 2#5 ∧ inst.extractLsb' 12 2 = 2#2 ∧
      (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
        (.var (inst.extractLsb' 7 25))).interp = off ∧ off.toNat % 4 = 0)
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
  rcases hDec with ⟨hMem1, hS1, hS2, hS2Z, hSUS, hRs1, hSz2, hImm, hOffMod4⟩
  dsimp only
  refine ⟨fun _ => ?_, fun h0 => absurd (hMem1.symm.trans h0) (by decide)⟩
  rw [fin32_of_bv5_eq (hn := by decide) hRs1, hS1, hS2, hS2Z, hSUS,
    srcPlugin_addOut_rs1_imi, hImm, hSz2]
  exact ⟨by rw [bv32_add_extract02_zero_of_mod4 hSpMod4 hOffMod4]; decide, hAddrM2⟩

theorem decAccessOk_spec_lw
    {pc : BitVec 32} (inst : BitVec 32) (off : BitVec 32)
    {regs : Fin 32 → BitVec 32}
    (hCase : (inst = 0x00c12503#32 ∧ off = 12#32) ∨
             (inst = 0x03412083#32 ∧ off = 52#32) ∨
             (inst = 0x00812283#32 ∧ off = 8#32))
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
    (by rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only; rw [rv32DecodeRec_eq_fast _ (by decide)]; decide)) hSpMod4 hAddrM2

theorem decAccessOk_spec_inc_noMem (pc inst : BitVec 32) (regs : Fin 32 → BitVec 32)
    (hDec :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 0#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl = .inc) :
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
  dsimp only
  refine ⟨fun h1 => absurd (hDec.1.symm.trans h1) (by decide), fun _ hDo => ?_⟩
  rw [hDec.2] at hDo
  have hDo0 : ∀ (rs1 : BitVec 32) (srcOut : AluBranchShift.SrcOut.qtype.interp),
      (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31,
         inst.extractLsb' 7 25, srcOut, ()))).branchDo = 0#1 := fun _ _ => by
    change (0#1 ^^^ 0#1) = 0#1; decide
  exact absurd (hDo.symm.trans (hDo0 _ _)) (by decide)

theorem decAccessOk_spec_addi2 (pc : BitVec 32) (regs : Fin 32 → BitVec 32) :
    let inst := 0x00200313#32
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
  decAccessOk_spec_inc_noMem pc 0x00200313#32 regs
    (by rw [rv32DecodeRec_eq_fast _ (by decide)]; decide)

theorem exec_addi_sp_effect (inst imm : BitVec 32)
    (hDec :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      c.memEn = 0#1 ∧ c.rfWe = 1#1 ∧ c.isMul = 0#1 ∧ c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧
      c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧ c.aluCtrl = .addSub ∧
      c.shiftCtrl = .disable ∧ c.isDiv = 0#1 ∧ inst.extractLsb' 7 5 = 2#5 ∧
      inst.extractLsb' 15 5 = 2#5 ∧
      (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
        (.var (inst.extractLsb' 7 25))).interp = imm)
    {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ + imm ∧ mem' = mem := by
  unfold InstExecMatchesDatapath at hExec
  rcases hDec with ⟨hM0, hWe, hMul, hS1, hS2, hS2Z, hSUS, hAlu, hSh, hDiv, hRd5, hRs15, hImm⟩
  dsimp only at hExec
  simp only [hM0, hWe, hMul, hS1, hS2, hS2Z, hSUS, hAlu, hSh, hDiv,
    show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
  rcases hExec with ⟨_, hRd, hWb, _, hMem⟩
  refine ⟨hRd.trans (fin32_of_bv5_eq (hn := by decide) hRd5), ?_, hMem⟩
  rw [hWb, memResultMux_alu_eq, intAlu_addSub_eq, fin32_of_bv5_eq (hn := by decide) hRs15,
    srcPlugin_addOut_rs1_imi, hImm]

theorem exec_word0_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0xfc010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ - 64#32 ∧ mem' = mem := by
  obtain ⟨hRd, hWb, hMem⟩ := exec_addi_sp_effect 0xfc010113#32 (-64#32)
    (by dsimp only; rw [rv32DecodeRec_eq_fast _ (by decide)]; decide) hExec
  exact ⟨hRd, hWb.trans (BitVec.sub_eq_add_neg _ _).symm, hMem⟩

theorem exec_word21_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0x04010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ + 64#32 ∧ mem' = mem :=
  exec_addi_sp_effect 0x04010113#32 64#32
    (by dsimp only; rw [rv32DecodeRec_eq_fast _ (by decide)]; decide) hExec

theorem exec_sw_ra_sp_effect (inst off : BitVec 32)
    (hDec :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      c.memEn = 1#1 ∧ c.memWr = 1#1 ∧ c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .ims ∧
      c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧ inst.extractLsb' 15 5 = 2#5 ∧
      inst.extractLsb' 20 5 = 1#5 ∧ (inst.extractLsb' 12 3).extractLsb' 0 2 = 2#2 ∧
      (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
        (.var (inst.extractLsb' 7 25))).interp = off ∧ off.toNat % 4 = 0)
    {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem') :
    rd = ⟨0, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + off) = regs ⟨1, by decide⟩ := by
  unfold InstExecMatchesDatapath at hExec
  rcases hDec with ⟨hM1, hWr, hS1, hS2, hS2Z, hSUS, hRs15, hRs25, hSz2, hImm, hOff4⟩
  dsimp only at hExec
  simp only [hM1, hWr, hS1, hS2, hS2Z, hSUS, ↓reduceIte] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hMem⟩
  rw [fin32_of_bv5_eq (hn := by decide) hRs15, fin32_of_bv5_eq (hn := by decide) hRs25,
    srcPlugin_addOut_rs1_ims, hImm, hSz2] at hMem
  have hAl2 := bv32_add_extract02_zero_of_mod4 hSpMod4 hOff4
  have hWa : wordAlign32 (regs ⟨2, by decide⟩ + off) = regs ⟨2, by decide⟩ + off :=
    wordAlign32_of_mod4 _ (by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl2)
  have hMask : Lsu.lsuByteMaskMod.eval
      ((regs ⟨2, by decide⟩ + off).extractLsb' 0 2, 2#2, ()) = 0xF#4 := by
    rw [hAl2]; decide
  refine ⟨hRd, ?_⟩
  rw [hMem]
  change (mem.writeMasked32 (wordAlign32 (regs ⟨2, by decide⟩ + off))
    (Lsu.lsuStoreAlignMod.eval (2#2, regs ⟨1, by decide⟩, ()))
    (Lsu.lsuByteMaskMod.eval ((regs ⟨2, by decide⟩ + off).extractLsb' 0 2, 2#2, ()))).readWord32
    (regs ⟨2, by decide⟩ + off) = _
  rw [hWa, hMask, lsuStoreAlign_word]
  exact readWord32_writeMasked32_full mem (regs ⟨2, by decide⟩ + off) (regs ⟨1, by decide⟩)

theorem exec_word1_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x02112a23#32 regs mem rd wbData nextPc mem') :
    rd = ⟨0, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + 52#32) = regs ⟨1, by decide⟩ :=
  exec_sw_ra_sp_effect 0x02112a23#32 52#32
    (by dsimp only; rw [rv32DecodeRec_eq_fast _ (by decide)]; decide) hSpMod4 hExec

theorem exec_lw_ra_sp_effect (inst off : BitVec 32)
    (hDec :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      c.memEn = 1#1 ∧ c.memWr = 0#1 ∧ c.rfWe = 1#1 ∧ c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧
      c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧ inst.extractLsb' 7 5 = 1#5 ∧
      inst.extractLsb' 15 5 = 2#5 ∧ inst.extractLsb' 12 3 = 2#3 ∧
      (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
        (.var (inst.extractLsb' 7 25))).interp = off ∧ off.toNat % 4 = 0)
    {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem') :
    rd = ⟨1, by decide⟩ ∧
    wbData = mem.readWord32 (regs ⟨2, by decide⟩ + off) ∧ mem' = mem := by
  unfold InstExecMatchesDatapath at hExec
  rcases hDec with ⟨hM1, hWr, hWe, hS1, hS2, hS2Z, hSUS, hRd5, hRs15, hF3, hImm, hOff4⟩
  dsimp only at hExec
  simp only [hM1, hWr, hWe, hS1, hS2, hS2Z, hSUS, ↓reduceIte,
    show (0#1 = 1#1) = False by decide] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hWb, hMem⟩
  rw [fin32_of_bv5_eq (hn := by decide) hRs15, hF3, srcPlugin_addOut_rs1_imi, hImm] at hWb
  have hAl2 := bv32_add_extract02_zero_of_mod4 hSpMod4 hOff4
  have hWa : wordAlign32 (regs ⟨2, by decide⟩ + off) = regs ⟨2, by decide⟩ + off :=
    wordAlign32_of_mod4 _ (by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl2)
  refine ⟨hRd.trans (fin32_of_bv5_eq (hn := by decide) hRd5), ?_, hMem⟩
  rw [hWb]
  change Lsu.lsuLoadFormatMod.eval (mem.readWord32 (wordAlign32 (regs ⟨2, by decide⟩ + off)),
    (regs ⟨2, by decide⟩ + off).extractLsb' 0 2, 2#3, ()) = _
  rw [hWa, hAl2, lsuLoadFormat_word]

theorem exec_word20_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x03412083#32 regs mem rd wbData nextPc mem') :
    rd = ⟨1, by decide⟩ ∧
    wbData = mem.readWord32 (regs ⟨2, by decide⟩ + 52#32) ∧ mem' = mem :=
  exec_lw_ra_sp_effect 0x03412083#32 52#32
    (by dsimp only; rw [rv32DecodeRec_eq_fast _ (by decide)]; decide) hSpMod4 hExec

theorem exec_word22_nextPc {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hRaAl : (regs ⟨1, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc 0x00008067#32 regs mem rd wbData nextPc mem') :
    nextPc = regs ⟨1, by decide⟩ := by
  unfold InstExecMatchesDatapath at hExec
  have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.memEn
      = 0#1 := by rw [rv32DecodeRec_eq_fast _ (by decide)]; decide
  have hBr : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.branchCtrl
      = .jalr := by rw [rv32DecodeRec_eq_fast _ (by decide)]; decide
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
  rw [hRs1, BitVec.add_zero]
  exact bv32_even_cast _ (by omega)

theorem exec_body_preserves_sp_and_raSlot_gen
    {pc : BitVec 32} (w : BitVec 32) (raSlotNat maxImm : Nat)
    (hBound : maxImm + 4 ≤ raSlotNat ∧ raSlotNat + 4 < 2048)
    (hSpOk : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.rfWe = 1#1 →
             w.extractLsb' 7 5 ≠ 2#5)
    (hStOk :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      c.memEn = 1#1 → c.memWr = 1#1 →
      c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .ims ∧ c.src2ForceZero = 0#1 ∧
      c.srcUseSubLess = 0#1 ∧ w.extractLsb' 15 5 = 2#5 ∧
      (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).toNat ≤ maxImm ∧
      (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).toNat % 4 = 0)
    {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc w regs mem rd wbData nextPc mem') :
    rd ≠ ⟨2, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat) =
      mem.readWord32 (regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat) := by
  let ctrl := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  have hRfRd : (rd = if ctrl.rfWe = 1#1
      then ⟨(w.extractLsb' 7 5).toNat, (w.extractLsb' 7 5).isLt⟩ else ⟨0, by decide⟩) →
      rd ≠ ⟨2, by decide⟩ := by
    intro hrd; rw [hrd]
    rcases bv1_cases ctrl.rfWe with hW0 | hW1
    · simp [hW0]
    · simp only [hW1, ↓reduceIte]; intro heq; apply hSpOk hW1
      apply BitVec.eq_of_toNat_eq; simpa using congrArg Fin.val heq
  unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
  rcases bv1_cases ctrl.memEn with hMe0 | hMe1
  · dsimp only [ctrl] at hMe0
    simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    exact ⟨hRfRd hExec.2.1, by rw [hExec.2.2.2.2]⟩
  · dsimp only [ctrl] at hMe1; simp only [hMe1, ↓reduceIte] at hExec
    rcases bv1_cases ctrl.memWr with hWr0 | hWr1
    · dsimp only [ctrl] at hWr0
      simp only [hWr0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
      exact ⟨hRfRd hExec.2.2.2.2.1, by rw [hExec.2.2.2.2.2.2]⟩
    · dsimp only [ctrl] at hWr1; simp only [hWr1, ↓reduceIte] at hExec
      refine ⟨by rw [hExec.2.2.2.2.1]; decide, ?_⟩
      rcases hStOk hMe1 hWr1 with ⟨hS1, hS2, hS2Z, hSUS, hRs1, hLeMax, hMod4⟩
      let immNat := (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).toNat
      have hImmS : (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
          (.var (w.extractLsb' 7 25))).interp = BitVec.ofNat 32 immNat := by
        have hMsb : immNat < 2048 := by omega
        dsimp only [AluBranchShift.immS, QExpr.interp, QUnop.interp, QBinop.interp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_signExtend, BitVec.toNat_ofNat,
          BitVec.toNat_setWidth, BitVec.toNat_cast]
        have hEq12 : (BitVec.extractLsb' 18 7 (w.extractLsb' 7 25) ++
            BitVec.extractLsb' 0 5 (w.extractLsb' 7 25)).toNat = immNat :=
          congrArg BitVec.toNat (by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind)
        have hMsbF : (BitVec.cast (by decide : 7 + 5 = 12)
            (BitVec.extractLsb' 18 7 (w.extractLsb' 7 25) ++
              BitVec.extractLsb' 0 5 (w.extractLsb' 7 25))).msb = false := by
          rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_cast, hEq12]
          exact decide_eq_false (by omega)
        rw [hEq12, hMsbF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hEff : (evalQFns AluBranchShift.srcPluginFn
          (0#1, regs ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩,
           regs ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩, pc, w.extractLsb' 7 25,
           ctrl.src1Ctrl.toQ, ctrl.src2Ctrl.toQ, ctrl.src2ForceZero, ctrl.srcLessUns,
           ctrl.srcUseSubLess, ())).2.2.1 =
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat := by
        rw [fin32_of_bv5_eq (hn := by decide) hRs1, hS1, hS2, hS2Z, hSUS,
          srcPlugin_addOut_rs1_ims, hImmS]
      rw [hExec.2.2.2.2.2]
      change (mem.writeMasked32 (wordAlign32 _) _ _).readWord32
        (regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat) = _
      rw [hEff, wordAlign32_of_mod4 _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      apply readWord32_congr; intro k hk
      have hSubOff : ∀ (a b : Nat), regs ⟨2, by decide⟩ + BitVec.ofNat 32 a + BitVec.ofNat 32 b -
          regs ⟨2, by decide⟩ = BitVec.ofNat 32 (a + b) := fun a b => by
        rw [BitVec.add_assoc, BitVec.add_comm (regs ⟨2, by decide⟩), BitVec.add_sub_cancel]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hNe : ∀ j < 4, regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat + BitVec.ofNat 32 k ≠
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat + BitVec.ofNat 32 j := fun j hj heq => by
        have hSub := congrArg (· - regs ⟨2, by decide⟩) heq
        rw [hSubOff, hSubOff] at hSub
        have hN := congrArg BitVec.toNat hSub; simp only [BitVec.toNat_ofNat] at hN; omega
      have hNe0 : regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat + BitVec.ofNat 32 k ≠
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat := by simpa using hNe 0 (by decide)
      have hWrNe : ∀ (base data : BitVec 32) (mask : BitVec 4) (a : BitVec 32),
          a ≠ base → a ≠ base + 1#32 → a ≠ base + 2#32 → a ≠ base + 3#32 →
          (mem.writeMasked32 base data mask) a = mem a := fun base data mask a h0 h1 h2 h3 => by
        have hB : ∀ (m : PhysMem) (p : BitVec 32) (v : BitVec 8), a ≠ p → m.writeByte p v a = m a :=
          fun m p v h => by unfold PhysMem.writeByte; simp [h]
        unfold PhysMem.writeMasked32
        cases mask.getLsbD 3 <;> cases mask.getLsbD 2 <;>
          cases mask.getLsbD 1 <;> cases mask.getLsbD 0 <;>
          simp [hB, h0, h1, h2, h3]
      exact hWrNe _ _ _ _ hNe0 (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))

theorem exec_body_preserves_sp_and_raSlot
    {pc : BitVec 32} {i : Nat} (hi : i < 62) (hNe0 : i ≠ 0) (hNe1 : i ≠ 1) (hNe21 : i ≠ 21)
    {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hSpMod4 : (regs ⟨2, by decide⟩).toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc (sumArrayWord i) regs mem rd wbData nextPc mem') :
    rd ≠ ⟨2, by decide⟩ ∧
    mem'.readWord32 (regs ⟨2, by decide⟩ + 52#32) =
      mem.readWord32 (regs ⟨2, by decide⟩ + 52#32) := by
  have hOk := sumArrayInstOk_all i hi
  simp only [sumArrayInstOkBool, sumArrayInstOkOf, Bool.and_eq_true] at hOk
  have hSpOk := hOk.1.2; have hStOk := hOk.2
  rw [show (i == 0 || i == 21) = false by simp [hNe0, hNe21], Bool.false_or] at hSpOk
  rw [show (i == 1) = false by simp [hNe1], Bool.or_false] at hStOk
  refine exec_body_preserves_sp_and_raSlot_gen (sumArrayWord i) 52 48 (by decide)
    (fun hW1 => by
      simp only [hW1, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne] at hSpOk
      exact hSpOk)
    (fun hMe1 hWr1 => by
      simp only [hMe1, hWr1, beq_self_eq_true, Bool.and_true, Bool.not_true,
        Bool.false_or, Bool.and_eq_true] at hStOk
      exact ⟨eq_rs1_of_isSrc1Rs1 hStOk.1.1.1.1.1, eq_ims_of_isSrc2Ims hStOk.1.1.1.1.2,
        beq_iff_eq.mp hStOk.1.1.1.2, beq_iff_eq.mp hStOk.1.1.2, beq_iff_eq.mp hStOk.1.2,
        of_decide_eq_true hStOk.2.1, beq_iff_eq.mp hStOk.2.2⟩) hSpMod4 hExec

/-! ## 5. `SumArrayExtraInv` & Pipeline `sp` Tracking Helpers -/

@[expose] def SumArrayExtraInv (baseAddr sp0 ra : BitVec 32)
    (s : CoreBridge.CoreWithRams) (_env : Bao1xBusEnvState) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 248 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 248 m.pc) ∧
  (∀ e, g.exG = some e → AddrInRange baseAddr 248 e.pc) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 88#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1) ∧
  ((absPc s.1 = baseAddr ∨ absPc s.1 = baseAddr + 88#32) →
    g.archReg0 ⟨2, by decide⟩ = sp0 ∧ g.archReg0 ⟨1, by decide⟩ = ra) ∧
  ((absPc s.1 = baseAddr + 4#32 ∨ absPc s.1 = baseAddr + 84#32) →
    g.archReg0 ⟨2, by decide⟩ = sp0 - 64#32 ∧ g.archReg0 ⟨1, by decide⟩ = ra) ∧
  (absPc s.1 ≠ baseAddr → absPc s.1 ≠ baseAddr + 4#32 →
   absPc s.1 ≠ baseAddr + 84#32 → absPc s.1 ≠ baseAddr + 88#32 →
    g.archReg0 ⟨2, by decide⟩ = sp0 - 64#32 ∧ g.archMem0.readWord32 (sp0 - 12#32) = ra)

theorem offset_eq_iff_sa {baseAddr : BitVec 32} {a b : Nat}
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (ha : a < 248) (hb : b < 248) :
    baseAddr + BitVec.ofNat 32 a = baseAddr + BitVec.ofNat 32 b ↔ a = b := by
  have hnw := hM2.no_wrap; have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
  exact ⟨fun heq => by
      have hN := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega,
    fun h => by subst h; rfl⟩

theorem offset_ne_sa {baseAddr : BitVec 32} {a b : Nat}
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (ha : a < 248) (hb : b < 248) (hne : a ≠ b) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr + BitVec.ofNat 32 b :=
  fun h => hne ((offset_eq_iff_sa hM2 ha hb).mp h)

theorem offset_ne_zero_sa {baseAddr : BitVec 32} {a : Nat}
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (ha : a < 248) (hne : a ≠ 0) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr := by
  simpa using offset_ne_sa hM2 ha (b := 0) (by decide) hne

theorem pred_idx_of_nextPc_sa
    {baseAddr : BitVec 32} {codeMem : PhysMem} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {pc inst : BitVec 32} {rd : Fin 32} {wbData nextPc : BitVec 32} {k : Nat}
    (hImg : PhysMemHasBytes codeMem baseAddr sumArrayPadded)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (hRange : AddrInRange baseAddr 248 pc)
    (hFetch : codeMem.readWord32 pc = inst)
    (hNot22 : (pc.toNat - baseAddr.toNat) / 4 ≠ 22)
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem')
    (hk : k = 17 ∨ k = 18 ∨ k = 21 ∨ k = 22)
    (hNpc : nextPc = baseAddr + BitVec.ofNat 32 (4 * k)) :
    (pc.toNat - baseAddr.toNat) / 4 = k - 1 := by
  obtain ⟨hi, hPc, hW⟩ := readWord32_sumArrayWord hImg hM2 hBase4 hAl hRange
  have hEx := hExec; rw [hPc, ← hFetch, hW] at hEx
  have hNp := exec_nextPc_range hi hNot22 hM2 hBase4 hEx
  have hBt := btfn_sumArray_closed hi hM2; let i := (pc.toNat - baseAddr.toNat) / 4
  by_cases h18 : i = 18
  · rcases hNp.2.1 h18 with h76 | h92
    · have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp (h76.symm.trans hNpc); omega
    · have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp (h92.symm.trans hNpc); omega
  · have hEq := (hNp.1 h18).symm.trans hNpc
    by_cases h61 : i = 61
    · rw [hBt.2.1 h61] at hEq; have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp hEq; omega
    · rw [hBt.1 (by omega)] at hEq
      have := (offset_eq_iff_sa hM2 (by omega) (by omega)).mp hEq; omega

private theorem stageRd_ne2_of_inst (e : StageGhostEntry)
    (h : e.inst = 0x00029a63#32 ∨ e.inst = 0x00c12503#32 ∨ e.inst = 0x00008067#32 ∨
         e.inst = 0x00812283#32 ∨ e.inst = sumArrayWord 16 ∨ e.inst = sumArrayWord 17 ∨
         e.inst = sumArrayWord 20) :
    e.rd ≠ ⟨2, by decide⟩ := by
  have hAux : ∀ inst : BitVec 32,
      (inst = 0x00029a63#32 ∨ inst = 0x00c12503#32 ∨ inst = 0x00008067#32 ∨
       inst = 0x00812283#32 ∨ inst = sumArrayWord 16 ∨ inst = sumArrayWord 17 ∨
       inst = sumArrayWord 20) →
      (if (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe = 1#1
        then ⟨(inst.extractLsb' 7 5).toNat, by have := (inst.extractLsb' 7 5).isLt; omega⟩
        else (⟨0, by decide⟩ : Fin 32)) ≠ ⟨2, by decide⟩ := by
    intro inst hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try rw [sumArrayWord_eq_list _ (by decide)]) <;>
      (rw [rv32DecodeRec_eq_fast _ (by decide)]; decide)
  exact hAux e.inst h

private theorem sp_at_body_sa
    {baseAddr sp0 ra : BitVec 32} {s : CoreBridge.CoreWithRams}
    {env : Bao1xBusEnvState} {g : PipeGhost}
    (hExt : SumArrayExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size)
    {off : Nat} (hoff : off = 64 ∨ off = 68 ∨ off = 72 ∨ off = 80)
    (hAbs : absPc s.1 = baseAddr + BitVec.ofNat 32 off) :
    g.archReg0 ⟨2, by decide⟩ = sp0 - 64#32 :=
  (hExt.2.2.2.2.2.2
    (hAbs ▸ offset_ne_zero_sa hM2 (a := off) (by omega) (by omega))
    (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 4) (by omega) (by decide) (by omega))
    (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 84) (by omega) (by decide) (by omega))
    (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 88) (by omega) (by decide) (by omega))).1

private theorem archReg1_sp_of_wb_body
    {baseAddr sp0 ra : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {g : PipeGhost} {w : StageGhostEntry} {k : Nat}
    (hFull : FullCoreInv sumArrayPadded baseAddr s env g)
    (hExt : SumArrayExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hWG : g.wbG = some w) (hNot22 : (w.pc.toNat - baseAddr.toNat) / 4 ≠ 22)
    (hk : k = 17 ∨ k = 18 ∨ k = 21) (hNext : w.nextPc = baseAddr + BitVec.ofNat 32 (4 * k)) :
    g.archReg1 ⟨2, by decide⟩ = sp0 - 64#32 := by
  have hWs := hFull.pipe.stageSpec.wbSpec w hWG
  have hik := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
    (hExt.1 w hWG) hWs.fetchedCode hNot22 hWs.execMatch
    (by rcases hk with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))
    hNext
  obtain ⟨_, hPcW, hWW⟩ :=
    readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
  have hWpc : w.pc = baseAddr + BitVec.ofNat 32 (4 * (k - 1)) := by rw [hPcW, hik]
  have hAbs : absPc s.1 = baseAddr + BitVec.ofNat 32 (4 * (k - 1)) := by
    rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hWpc]
  have hWRdNe : w.rd ≠ ⟨2, by decide⟩ := by
    apply stageRd_ne2_of_inst w
    have hEq : w.inst = sumArrayWord (k - 1) := by rw [← hWs.fetchedCode, hWW, hik]
    rcases hk with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq)))))
  simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
  rw [regFileWrite_ne _ _ _ _ hWRdNe]
  exact sp_at_body_sa hExt hM2 (by rcases hk with rfl | rfl | rfl <;> omega) hAbs

private theorem archReg1_sp_of_wb_88
    {baseAddr sp0 ra : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {g : PipeGhost} {w : StageGhostEntry}
    (hFull : FullCoreInv sumArrayPadded baseAddr s env g)
    (hExt : SumArrayExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hWG : g.wbG = some w) (hNot22 : (w.pc.toNat - baseAddr.toNat) / 4 ≠ 22)
    (hNext : w.nextPc = baseAddr + 88#32) :
    g.archReg1 ⟨2, by decide⟩ = sp0 := by
  have hWs := hFull.pipe.stageSpec.wbSpec w hWG
  have hi21 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
    (hExt.1 w hWG) hWs.fetchedCode hNot22 hWs.execMatch (Or.inr (Or.inr (Or.inr rfl))) hNext
  obtain ⟨_, hPcW, hWW⟩ :=
    readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
  have hW84 : w.pc = baseAddr + 84#32 := by simpa [hi21] using hPcW
  have hAbs : absPc s.1 = baseAddr + 84#32 := by
    rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW84]
  have hSp0 := (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
  have hEx := hWs.execMatch; rw [← hWs.fetchedCode, hWW, hi21, sumArrayWord_21] at hEx
  obtain ⟨hRd2, hWbV, _⟩ := exec_word21_effect hEx
  simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs,
    hRd2, hWbV, regFileWrite, hSp0]
  split
  · exact BitVec.sub_add_cancel sp0 64#32
  · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc

private theorem rd_ne2_of_72_88 {baseAddr : BitVec 32} {codeMem : PhysMem}
    {e : StageGhostEntry} (hImg : PhysMemHasBytes codeMem baseAddr sumArrayPadded)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : e.pc.extractLsb' 0 2 = 0#2) (hR : AddrInRange baseAddr 248 e.pc)
    (hF : codeMem.readWord32 e.pc = e.inst)
    (hCase : e.pc = baseAddr + 72#32 ∨ e.pc = baseAddr + 88#32) :
    e.rd ≠ ⟨2, by decide⟩ := by
  obtain ⟨hi, hPc, hW⟩ := readWord32_sumArrayWord hImg hM2 hBase4 hAl hR
  rcases hCase with h72 | h88
  · have hi18 : (e.pc.toNat - baseAddr.toNat) / 4 = 18 := by
      have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPc.symm.trans h72); omega
    exact stageRd_ne2_of_inst e (Or.inl (by rw [← hF, hW, hi18]; rfl))
  · have hi22 : (e.pc.toNat - baseAddr.toNat) / 4 = 22 := by
      have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPc.symm.trans h88); omega
    exact stageRd_ne2_of_inst e (Or.inr (Or.inr (Or.inl (by rw [← hF, hW, hi22]; rfl))))

theorem sumArray_archReg3_sp_of_mem_branchDo1
    {baseAddr sp0 ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv sumArrayPadded baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : SumArrayExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m)
    (hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) :
    (m.pc = baseAddr + 72#32 → g.archReg3 ⟨2, by decide⟩ = sp0 - 64#32) ∧
    (m.pc = baseAddr + 88#32 → g.archReg3 ⟨2, by decide⟩ = sp0) := by
  have hMInstSp : (m.pc = baseAddr + 72#32 ∨ m.pc = baseAddr + 88#32) →
      g.archReg3 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
    intro hCase; have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨hiM, hPcM, hWM⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned (hExt.2.1 m hMG)
    have hR2 : g.archReg2 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
      exact regFileWrite_ne _ _ _ _ (rd_ne2_of_72_88 hFull.pipe.codeMemHasImg hM2 hBase4
        hMs.pcAligned (hExt.2.1 m hMG) hMs.fetchedCode hCase)
    cases hEG : g.exG with
    | none => simp only [PipeGhost.archReg3, hEG, Option.elim]; exact hR2
    | some e =>
      have hEPc := (hSpec m hMG hBD1).1 e hEG; have hEs := hFull.pipe.stageSpec.exSpec e hEG
      obtain ⟨hiE, hPcE, hWE⟩ :=
        readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
      have hERdNe : e.rd ≠ ⟨2, by decide⟩ := by
        rcases hCase with h72 | h88
        · have hi18 : (m.pc.toNat - baseAddr.toNat) / 4 = 18 := by
            have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcM.symm.trans h72); omega
          have hE76 : e.pc = baseAddr + 76#32 := by
            rw [hEPc, hPcM, ← hMs.fetchedCode, hWM, hi18]
            exact (btfn_sumArray_closed (i := 18) (by decide) hM2).1 (by decide)
          have hi19 : (e.pc.toNat - baseAddr.toNat) / 4 = 19 := by
            have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE76); omega
          exact stageRd_ne2_of_inst e (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi19]; rfl)))
        · have hi22 : (m.pc.toNat - baseAddr.toNat) / 4 = 22 := by
            have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcM.symm.trans h88); omega
          have hE92 : e.pc = baseAddr + 92#32 := by
            rw [hEPc, hPcM, ← hMs.fetchedCode, hWM, hi22]
            exact (btfn_sumArray_closed (i := 22) (by decide) hM2).1 (by decide)
          have hi23 : (e.pc.toNat - baseAddr.toNat) / 4 = 23 := by
            have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE92); omega
          exact stageRd_ne2_of_inst e
            (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi23]; rfl)))))
      simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
      rw [regFileWrite_ne _ _ _ _ hERdNe, hR2]
  have hWbNot22 : ∀ w, g.wbG = some w → (w.pc.toNat - baseAddr.toNat) / 4 ≠ 22 := by
    intro w hWG h22
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, _⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
    have := (hExt.2.2.2.1 w hWG (by simpa [h22] using hPcW)).1; simp [hMG] at this
  constructor
  · intro h72; rw [hMInstSp (Or.inl h72)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 72#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h72]
      simp only [PipeGhost.archReg1, hWG, Option.elim]; exact sp_at_body_sa hExt hM2 (by omega) hAbs
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      exact archReg1_sp_of_wb_body hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG)
        (Or.inr (Or.inl rfl)) (hCh.symm.trans h72)
  · intro h88; rw [hMInstSp (Or.inr h88)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 88#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h88]
      simp only [PipeGhost.archReg1, hWG, Option.elim]; exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      exact archReg1_sp_of_wb_88 hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG) (hCh.symm.trans h88)

theorem sumArray_archReg3_sp_of_ex_18_or_22
    {baseAddr sp0 ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {e : StageGhostEntry}
    (hFull : FullCoreInv sumArrayPadded baseAddr s env g)
    (hExt : SumArrayExtraInv baseAddr sp0 ra s env g)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hEG : g.exG = some e)
    (hNonSpec : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1) :
    (e.pc = baseAddr + 72#32 → g.archReg3 ⟨2, by decide⟩ = sp0 - 64#32) ∧
    (e.pc = baseAddr + 88#32 → g.archReg3 ⟨2, by decide⟩ = sp0) := by
  have hEInstSp : (e.pc = baseAddr + 72#32 ∨ e.pc = baseAddr + 88#32) →
      g.archReg3 ⟨2, by decide⟩ = g.archReg2 ⟨2, by decide⟩ := fun hCase => by
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
    exact regFileWrite_ne _ _ _ _ (rd_ne2_of_72_88 hFull.pipe.codeMemHasImg hM2 hBase4
      hEs.pcAligned (hExt.2.2.1 e hEG) hEs.fetchedCode hCase)
  have hMemNot22 : ∀ m, g.memG = some m → (m.pc.toNat - baseAddr.toNat) / 4 ≠ 22 := by
    intro m hMG h22
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨_, _, hWM⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned (hExt.2.1 m hMG)
    have hMInst : m.inst = 0x00008067#32 := by
      rw [← hMs.fetchedCode, hWM, h22]; exact sumArrayWord_22
    have hBD0 := hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG]))
    have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hBD0] at hEq
    have hCtrlEq : m.ctrl =
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
    rw [hCtrlEq, hMInst] at hEq
    exact absurd (hEq.trans (branchDo_one_of_jalr m.pc m.rs1Val _)) (by decide)
  have hWbNot22 : ∀ w, g.wbG = some w → (w.pc.toNat - baseAddr.toNat) / 4 ≠ 22 := by
    intro w hWG h22
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, _⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
    have := (hExt.2.2.2.1 w hWG (by simpa [h22] using hPcW)).2.1; simp [hEG] at this
  constructor
  · intro h72; rw [hEInstSp (Or.inl h72)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 72#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h72]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact sp_at_body_sa hExt hM2 (by omega) hAbs
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        exact archReg1_sp_of_wb_body hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG)
          (Or.inr (Or.inl rfl)) (hCh.symm.trans h72)
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM; have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hi17 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned
        (hExt.2.1 m hMG) hMs.fetchedCode (hMemNot22 m hMG) hMs.execMatch
        (Or.inr (Or.inl rfl)) (hChM.symm.trans h72)
      obtain ⟨_, hPcM, hWM⟩ :=
        readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned (hExt.2.1 m hMG)
      have hM68 : m.pc = baseAddr + 68#32 := by simpa [hi17] using hPcM
      have hMRdNe := stageRd_ne2_of_inst m
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hMs.fetchedCode, hWM, hi17])))))))
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
      rw [regFileWrite_ne _ _ _ _ hMRdNe]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 68#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hM68]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact sp_at_body_sa hExt hM2 (by omega) hAbs
      | some w =>
        have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
        exact archReg1_sp_of_wb_body hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG)
          (Or.inl rfl) (hChW.symm.trans hM68)
  · intro h88; rw [hEInstSp (Or.inr h88)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 88#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h88]
        simp only [PipeGhost.archReg1, hWG, Option.elim]; exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        exact archReg1_sp_of_wb_88 hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG) (hCh.symm.trans h88)
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM; have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hi21 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned
        (hExt.2.1 m hMG) hMs.fetchedCode (hMemNot22 m hMG) hMs.execMatch
        (Or.inr (Or.inr (Or.inr rfl))) (hChM.symm.trans h88)
      obtain ⟨_, hPcM, hWM⟩ :=
        readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned (hExt.2.1 m hMG)
      have hM84 : m.pc = baseAddr + 84#32 := by simpa [hi21] using hPcM
      have hExM := hMs.execMatch; rw [← hMs.fetchedCode, hWM, hi21, sumArrayWord_21] at hExM
      obtain ⟨hRd2, hWbV, _⟩ := exec_word21_effect hExM
      have hR1Sp : g.archReg1 ⟨2, by decide⟩ = sp0 - 64#32 := by
        cases hWG : g.wbG with
        | none =>
          have hAbs : absPc s.1 = baseAddr + 84#32 := by
            rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hM84]
          simp only [PipeGhost.archReg1, hWG, Option.elim]; exact (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
        | some w =>
          have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
          exact archReg1_sp_of_wb_body hFull hExt hM2 hBase4 hWG (hWbNot22 w hWG)
            (Or.inr (Or.inr rfl)) (hChW.symm.trans hM84)
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs,
        hRd2, hWbV, regFileWrite, hR1Sp]
      split
      · exact BitVec.sub_add_cancel sp0 64#32
      · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc

theorem wb_none_of_mem_none_and_wb_noMem_sa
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
    rw [w.wbStuckEq, v.hLookup.2.2.2.2.2]; exact ((wbCommit_eval_props _).2.2.1 hWbEn0).2.2 hPtwW0
  have hMemV0 : (cpuStages s.1).2.1.1 = 0#1 := by
    rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1; · exact h0
    · have := hFull.pipe.memPresence.mpr h1; simp [hMG] at this
  have hWbV0' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).wb.valid = 0#1 := by
    change (cpuStages s'.1).2.2.1.1 = 0#1; rw [v.hStgIc.1, w.effRst0, hWS0]
    rcases hSt : cpuStages s.1 with ⟨ex, ⟨mV, mRest⟩, wbSt, ptw, ⟨⟩⟩
    rw [hSt] at hMemV0; change mV = 0#1 at hMemV0; subst hMemV0
    dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
      StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage,
      StageRegs.ExStageRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype,
      StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.StageArbCtrl,
      StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
      StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
      StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse, QFns.interp,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
    simp
  cases hWG' : g'.wbG with
  | none => rfl
  | some _ => have := hFull'.pipe.wbPresence.mp (by simp [hWG']); rw [hWbV0'] at this; cases this

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
