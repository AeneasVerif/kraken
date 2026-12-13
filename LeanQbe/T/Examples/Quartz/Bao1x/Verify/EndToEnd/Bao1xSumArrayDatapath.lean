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

/-! ## 1. Static Kernel-Checked Properties of `sumArray32Bytes` -/

@[expose] def sumArrayWord (i : Nat) : BitVec 32 :=
  readU32LE sumArray32Bytes (4 * i)

@[expose] def sumArrayPadded : ByteArray :=
  sumArray32Bytes ++ nopPad16

theorem sumArrayPadded_size : sumArrayPadded.size = 264 := rfl

set_option maxHeartbeats 1000000 in
theorem sumArray32_padded_bareMMode :
    imgAllBareMModeBool sumArrayPadded = true := by
  decide

set_option maxHeartbeats 1000000 in
theorem sumArray32_padded_fullWord :
    imgAllStoresFullWordBool sumArrayPadded = true := by
  decide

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

private def sumArrayInstOkBool (i : Nat) : Bool :=
  let w := sumArrayWord i
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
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

private def checkRange (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => p (lo + n) && checkRange p lo n

private theorem checkRange_spec {p : Nat → Bool} :
    ∀ lo n, checkRange p lo n = true → ∀ i, lo ≤ i → i < lo + n → p i = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, n + 1, h, i, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | rfl
    · exact checkRange_spec lo n h.2 i hlo hlt
    · exact h.1

private theorem checkAll62_of_chunks {p : Nat → Bool}
    (h0 : checkRange p 0 12 = true) (h1 : checkRange p 12 12 = true)
    (h2 : checkRange p 24 10 = true) (h3 : checkRange p 34 10 = true)
    (h4 : checkRange p 44 9 = true) (h5 : checkRange p 53 9 = true) :
    ∀ i < 62, p i = true := by
  intro i hi
  by_cases h12 : i < 12
  · exact checkRange_spec 0 12 h0 i (Nat.zero_le _) h12
  · by_cases h24 : i < 24
    · exact checkRange_spec 12 12 h1 i (by omega) h24
    · by_cases h34 : i < 34
      · exact checkRange_spec 24 10 h2 i (by omega) h34
      · by_cases h44 : i < 44
        · exact checkRange_spec 34 10 h3 i (by omega) h44
        · by_cases h53 : i < 53
          · exact checkRange_spec 44 9 h4 i (by omega) h53
          · exact checkRange_spec 53 9 h5 i (by omega) hi

private theorem sumArrayInstOk_c0 : checkRange sumArrayInstOkBool 0 12 = true := by decide
private theorem sumArrayInstOk_c1 : checkRange sumArrayInstOkBool 12 12 = true := by decide
private theorem sumArrayInstOk_c2 : checkRange sumArrayInstOkBool 24 10 = true := by decide
private theorem sumArrayInstOk_c3 : checkRange sumArrayInstOkBool 34 10 = true := by decide
private theorem sumArrayInstOk_c4 : checkRange sumArrayInstOkBool 44 9 = true := by decide
private theorem sumArrayInstOk_c5 : checkRange sumArrayInstOkBool 53 9 = true := by decide

private theorem sumArrayInstOk_all :
    ∀ i < 62, sumArrayInstOkBool i = true :=
  checkAll62_of_chunks sumArrayInstOk_c0 sumArrayInstOk_c1 sumArrayInstOk_c2
    sumArrayInstOk_c3 sumArrayInstOk_c4 sumArrayInstOk_c5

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

private def sumArrayUnbypWordOk (i : Nat) : Bool :=
  let w := sumArrayWord i
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)
  let c := d.ctrl
  let rd := w.extractLsb' 7 5
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let stageOk := (i == 20) ||
    !(c.rfWe == 1#1 && !(c.bypEx == 1#1 && c.bypMem == 1#1)) || isSumArrayUnbypRd rd
  let dec1Ok := !(d.rs1Use == 0#1) || !isSumArrayUnbypRd rs1
  let dec2Ok := !(d.rs2Use == 0#1) || !isSumArrayUnbypRd rs2
  stageOk && dec1Ok && dec2Ok

private theorem sumArrayUnbypWords_c0 : checkRange sumArrayUnbypWordOk 0 12 = true := by decide
private theorem sumArrayUnbypWords_c1 : checkRange sumArrayUnbypWordOk 12 12 = true := by decide
private theorem sumArrayUnbypWords_c2 : checkRange sumArrayUnbypWordOk 24 10 = true := by decide
private theorem sumArrayUnbypWords_c3 : checkRange sumArrayUnbypWordOk 34 10 = true := by decide
private theorem sumArrayUnbypWords_c4 : checkRange sumArrayUnbypWordOk 44 9 = true := by decide
private theorem sumArrayUnbypWords_c5 : checkRange sumArrayUnbypWordOk 53 9 = true := by decide

private theorem sumArrayUnbypWords_all :
    ∀ i < 62, sumArrayUnbypWordOk i = true :=
  checkAll62_of_chunks sumArrayUnbypWords_c0 sumArrayUnbypWords_c1 sumArrayUnbypWords_c2
    sumArrayUnbypWords_c3 sumArrayUnbypWords_c4 sumArrayUnbypWords_c5

private theorem sumArrayUnbyp_20_21 :
    noUnbypPairBool (sumArrayWord 20) (sumArrayWord 21) = true := by decide

private theorem sumArrayUnbyp_20_22 :
    noUnbypPairBool (sumArrayWord 20) (sumArrayWord 22) = true := by decide

theorem sumArrayUnbyp_all :
    ∀ i < 62, ∀ j < 62, (i ≠ 20 ∨ j = 21 ∨ j = 22) →
      noUnbypPairBool (sumArrayWord i) (sumArrayWord j) = true := by
  intro i hi j hj hCond
  by_cases hi20 : i = 20
  · subst hi20
    rcases hCond with hne | rfl | rfl
    · exact absurd rfl hne
    · exact sumArrayUnbyp_20_21
    · exact sumArrayUnbyp_20_22
  · have hiOk := sumArrayUnbypWords_all i hi
    have hjOk := sumArrayUnbypWords_all j hj
    unfold sumArrayUnbypWordOk at hiOk hjOk
    unfold noUnbypPairBool
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne] at hiOk hjOk ⊢
    let ci := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl
    have hStage :
        ci.rfWe ≠ 1#1 ∨ (ci.bypEx = 1#1 ∧ ci.bypMem = 1#1) ∨
        isSumArrayUnbypRd ((sumArrayWord i).extractLsb' 7 5) = true := by
      rcases hiOk.1.1 with (h20 | hNeg) | hRd
      · exact absurd h20 hi20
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
  have hnw := hM2.no_wrap
  have hLo := hRange.1; have hHi := hRange.2
  let i := (pc.toNat - baseAddr.toNat) / 4
  have hiLt : i < 62 := by omega
  have h4i : 4 * i = pc.toNat - baseAddr.toNat := by omega
  have hPcEq : pc = baseAddr + BitVec.ofNat 32 (4 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
    omega
  have hImg248 : PhysMemHasBytes codeMem baseAddr sumArray32Bytes :=
    physMemHasBytes_append_left hImg
  have hByte : ∀ k < 4, codeMem (pc + BitVec.ofNat 32 k) =
      (byteAt sumArray32Bytes (4 * i + k)).toBitVec := by
    intro k hk
    have hlt : 4 * i + k < sumArray32Bytes.size := by rw [sumArray32Bytes_size]; omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
      omega
    rw [hAddr, hImg248 (4 * i + k) hlt]
    simp [byteAt, hlt]
  refine ⟨hiLt, hPcEq, ?_⟩
  unfold PhysMem.readWord32 sumArrayWord readU32LE
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_append]
  grind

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

theorem wordAlign32_of_mod4 (x : BitVec 32) (hx : x.toNat % 4 = 0) :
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
  unfold btfnPredNextPc
  have hP1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x0040006f#32)).ctrl.predBranched = 1#1 := by decide
  have hBr : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x0040006f#32)).ctrl.branchCtrl = .jal := by decide
  have hImm : (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var ((0x0040006f#32).extractLsb' 7 25))).interp = 4#32 := by decide
  dsimp only; rw [hP1, hBr]; simp only [↓reduceIte]; rw [hImm]

private theorem btfn_word61 (pc : BitVec 32) :
    btfnPredNextPc pc 0xf41ff06f#32 = pc - 192#32 := by
  unfold btfnPredNextPc
  have hP1 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xf41ff06f#32)).ctrl.predBranched = 1#1 := by decide
  have hBr : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0xf41ff06f#32)).ctrl.branchCtrl = .jal := by decide
  have hImm : (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
      (.var ((0xf41ff06f#32).extractLsb' 7 25))).interp = (-192#32) := by decide
  dsimp only; rw [hP1, hBr]; simp only [↓reduceIte]; rw [hImm]
  exact (BitVec.sub_eq_add_neg pc 192#32).symm

theorem btfn_sumArray_closed {baseAddr : BitVec 32} {i : Nat} (hi : i < 62)
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) :
    let pc := baseAddr + BitVec.ofNat 32 (4 * i)
    let next := btfnPredNextPc pc (sumArrayWord i)
    (i < 61 → next = baseAddr + BitVec.ofNat 32 (4 * (i + 1))) ∧
    (i = 61 → next = baseAddr + 52#32) ∧
    AddrInRange baseAddr 248 next := by
  have hnw := hM2.no_wrap; have hSz : sumArrayPadded.size = 264 := sumArrayPadded_size
  have hAddEq : ∀ a b : Nat, a + b < 248 →
      baseAddr + BitVec.ofNat 32 a + BitVec.ofNat 32 b = baseAddr + BitVec.ofNat 32 (a + b) := by
    intro a b hab; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hInOf : ∀ off < 248, AddrInRange baseAddr 248 (baseAddr + BitVec.ofNat 32 off) := by
    intro off hoff; unfold AddrInRange
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
        simp only [sumArrayInstOkBool, Bool.and_eq_true] at hOk
        have hP0 : (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.predBranched = 0#1 := by
          have hBr := hOk.1.1.2
          have h12' : (i == 12 || i == 61) = false := by simp [h12, h61]
          rw [h12'] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
          by_cases h18 : i = 18
          · subst h18; decide
          · by_cases h22 : i = 22
            · subst h22; decide
            · simp only [h18, h22, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hBr
              exact hBr.2
        rw [btfn_of_pred0 _ _ hP0]
        simpa [Nat.mul_add] using hAddEq (4 * i) 4 (by omega)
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
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.branchCtrl = .jalr := by decide
  have h2 : (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl.predBranched = 0#1 := by decide
  dsimp only; rw [h1, h2]; change (1#1 ^^^ 0#1) = 1#1; decide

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
      have hOk := sumArrayInstOk_all i hiLt
      simp only [sumArrayInstOkBool, Bool.and_eq_true] at hOk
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
        by_cases hJ : i = 12 ∨ i = 61
        · have hJt : (i == 12 || i == 61) = true := by
            rcases hJ with h12 | h61
            · rw [h12]; decide
            · rw [h61]; decide
          rw [hJt] at hBr; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBr
          exact Or.inr ⟨eq_jal_of_isBrJal hBr.1.1, hBr.1.2⟩
        · have hJf : (i == 12 || i == 61) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
          rw [hJf] at hBr
          simp only [Bool.false_eq_true, ↓reduceIte, h18, h22, beq_iff_eq,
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
        (DecodeSpecs.rv32DecodeEval (sumArrayWord 18))).ctrl.memEn = 0#1 := by decide
    have hBr : (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval (sumArrayWord 18))).ctrl.branchCtrl = .b := by decide
    dsimp only at hExec
    simp only [hMem0, hBr, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    rcases hExec with ⟨_, _, _, hNpc, _⟩
    have hCases : nextPc = baseAddr + 76#32 ∨ nextPc = baseAddr + 92#32 := by
      rw [hNpc, sumArrayWord_18]
      split
      · right
        have hTgt : ∀ (pcHi : BitVec 31) (rs1 : BitVec 32)
            (srcOut : AluBranchShift.SrcOut.qtype.interp),
            ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
              (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pcHi, (0x00029a63#32).extractLsb' 7 25,
               srcOut, ()))).targetPcHi ++ 0#1).cast (by decide : 31 + 1 = 32) =
              ((pcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) + 20#32 := by
          intro pcHi rs1 srcOut
          have hOff : (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
              (.var ((0x00029a63#32).extractLsb' 7 25))).interp = 20#32 := by decide
          change ((BitVec.extractLsb' 1 31
            ((BitVec.cast (by decide : 31 + 1 = 32) (pcHi ++ 0#1)) +
              (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                (.var ((0x00029a63#32).extractLsb' 7 25))).interp)) ++ 0#1).cast _ = _
          rw [hOff]
          have hP20 : ∀ (x : BitVec 31),
              ((BitVec.extractLsb' 1 31 ((BitVec.cast (by decide : 31 + 1 = 32) (x ++ 0#1)) +
                20#32)) ++ 0#1).cast (by decide : 31 + 1 = 32) =
                ((x ++ 0#1).cast (by decide : 31 + 1 = 32)) + 20#32 := by
            intro x
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
              BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow]
            have := x.isLt; omega
          exact hP20 pcHi
        rw [hTgt]
        have hPcCast : (((baseAddr + BitVec.ofNat 32 (4 * 18)).extractLsb' 1 31 ++ 0#1).cast
            (by decide : 31 + 1 = 32)) = baseAddr + 72#32 := by
          have hEv : (baseAddr + BitVec.ofNat 32 (4 * 18)).toNat % 2 = 0 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hCast : ∀ x : BitVec 32, x.toNat % 2 = 0 →
              ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x := by
            intro x hx; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
              BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow]
            have := x.isLt; omega
          exact hCast _ hEv
        rw [hPcCast, BitVec.add_assoc]; rfl
      · left
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨fun h => absurd rfl h, fun _ => hCases, ?_⟩
    rcases hCases with rfl | rfl <;> (unfold AddrInRange; simp [BitVec.toNat_add]; omega)
  · have hOk := sumArrayInstOk_all i hi
    simp only [sumArrayInstOkBool, Bool.and_eq_true] at hOk
    have hBr := hOk.1.1.2
    have hBrCase :
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.branchCtrl = .inc ∧
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.predBranched = 0#1 ∨
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.branchCtrl = .jal ∧
        (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (sumArrayWord i))).ctrl.predBranched = 1#1 := by
      by_cases hJ : i = 12 ∨ i = 61
      · have hJt : (i == 12 || i == 61) = true := by rcases hJ with rfl | rfl <;> decide
        rw [hJt] at hBr; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBr
        exact Or.inr ⟨eq_jal_of_isBrJal hBr.1.1, hBr.1.2⟩
      · have hJf : (i == 12 || i == 61) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => hJ (Or.inl h), fun h => hJ (Or.inr h)⟩
        rw [hJf] at hBr
        simp only [Bool.false_eq_true, ↓reduceIte, h18, hNot22, beq_iff_eq,
          Bool.and_eq_true] at hBr
        exact Or.inl ⟨eq_inc_of_isBrInc hBr.1, hBr.2⟩
    let w := sumArrayWord i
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
  have hRs1Fin : (⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs1
  dsimp only
  refine ⟨fun _ => ?_, fun h0 => absurd (hMem1.symm.trans h0) (by decide)⟩
  rw [hRs1Fin, hS1, hS2, hS2Z, hSUS, srcPlugin_addOut_rs1_imi, hImm, hSz2]
  have hAl2 : (regs ⟨2, by decide⟩ + off).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
  exact ⟨by rw [hAl2]; decide, hAddrM2⟩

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
    (by rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hSpMod4 hAddrM2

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
  decAccessOk_spec_inc_noMem pc 0x00200313#32 regs (by decide)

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
  have hRdFin : (⟨(inst.extractLsb' 7 5).toNat, (inst.extractLsb' 7 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRd5
  have hRs1Fin : (⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs15
  dsimp only at hExec
  simp only [hM0, hWe, hMul, hS1, hS2, hS2Z, hSUS, hAlu, hSh, hDiv,
    show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
  rcases hExec with ⟨_, hRd, hWb, _, hMem⟩
  refine ⟨hRd.trans hRdFin, ?_, hMem⟩
  rw [hWb, memResultMux_alu_eq, intAlu_addSub_eq, hRs1Fin, srcPlugin_addOut_rs1_imi, hImm]

theorem exec_word0_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0xfc010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ - 64#32 ∧ mem' = mem := by
  obtain ⟨hRd, hWb, hMem⟩ := exec_addi_sp_effect 0xfc010113#32 (-64#32) (by decide) hExec
  exact ⟨hRd, hWb.trans (BitVec.sub_eq_add_neg _ _).symm, hMem⟩

theorem exec_word21_effect {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
    {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc 0x04010113#32 regs mem rd wbData nextPc mem') :
    rd = ⟨2, by decide⟩ ∧ wbData = regs ⟨2, by decide⟩ + 64#32 ∧ mem' = mem :=
  exec_addi_sp_effect 0x04010113#32 64#32 (by decide) hExec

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
  have hRs1Fin : (⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs15
  have hRs2Fin : (⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩ : Fin 32) =
      ⟨1, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs25
  dsimp only at hExec
  simp only [hM1, hWr, hS1, hS2, hS2Z, hSUS, ↓reduceIte] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hMem⟩
  rw [hRs1Fin, hRs2Fin, srcPlugin_addOut_rs1_ims, hImm, hSz2] at hMem
  have hAl2 : (regs ⟨2, by decide⟩ + off).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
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
  exec_sw_ra_sp_effect 0x02112a23#32 52#32 (by decide) hSpMod4 hExec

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
  have hRdFin : (⟨(inst.extractLsb' 7 5).toNat, (inst.extractLsb' 7 5).isLt⟩ : Fin 32) =
      ⟨1, by decide⟩ := by ext; exact congrArg BitVec.toNat hRd5
  have hRs1Fin : (⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩ : Fin 32) =
      ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs15
  dsimp only at hExec
  simp only [hM1, hWr, hWe, hS1, hS2, hS2Z, hSUS, ↓reduceIte,
    show (0#1 = 1#1) = False by decide] at hExec
  rcases hExec with ⟨_, _, _, _, hRd, hWb, hMem⟩
  rw [hRs1Fin, hF3, srcPlugin_addOut_rs1_imi, hImm] at hWb
  have hAl2 : (regs ⟨2, by decide⟩ + off).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (regs ⟨2, by decide⟩).isLt; omega
  have hWa : wordAlign32 (regs ⟨2, by decide⟩ + off) = regs ⟨2, by decide⟩ + off :=
    wordAlign32_of_mod4 _ (by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl2)
  refine ⟨hRd.trans hRdFin, ?_, hMem⟩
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
  exec_lw_ra_sp_effect 0x03412083#32 52#32 (by decide) hSpMod4 hExec

theorem exec_word22_nextPc {pc : BitVec 32} {regs : Fin 32 → BitVec 32} {mem mem' : PhysMem}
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
  have hRdNe2 : rd ≠ ⟨2, by decide⟩ := by
    unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn with hMe0 | hMe1
    · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
      rw [hExec.2.1]
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval w)).ctrl.rfWe with hW0 | hW1
      · simp [hW0]
      · simp only [hW1, ↓reduceIte]
        intro heq; apply hSpOk hW1; apply BitVec.eq_of_toNat_eq
        have := congrArg Fin.val heq; simpa using this
    · simp only [hMe1, ↓reduceIte] at hExec
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval w)).ctrl.memWr with hWr0 | hWr1
      · simp only [hWr0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
        rw [hExec.2.2.2.2.1]
        rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval w)).ctrl.rfWe with hW0 | hW1
        · simp [hW0]
        · simp only [hW1, ↓reduceIte]
          intro heq; apply hSpOk hW1; apply BitVec.eq_of_toNat_eq
          have := congrArg Fin.val heq; simpa using this
      · simp only [hWr1, ↓reduceIte] at hExec
        rw [hExec.2.2.2.2.1]; decide
  refine ⟨hRdNe2, ?_⟩
  unfold InstExecMatchesDatapath at hExec; dsimp only at hExec
  rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
      (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn with hMe0 | hMe1
  · simp only [hMe0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
    rw [hExec.2.2.2.2]
  · simp only [hMe1, ↓reduceIte] at hExec
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
        (DecodeSpecs.rv32DecodeEval w)).ctrl.memWr with hWr0 | hWr1
    · simp only [hWr0, show (0#1 = 1#1) = False by decide, ↓reduceIte] at hExec
      rw [hExec.2.2.2.2.2.2]
    · simp only [hWr1, ↓reduceIte] at hExec
      rcases hStOk hMe1 hWr1 with ⟨hS1, hS2, hS2Z, hSUS, hRs1, hLeMax, hMod4⟩
      let immNat := (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).toNat
      have hImmS : (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn)
          (.var (w.extractLsb' 7 25))).interp = BitVec.ofNat 32 immNat := by
        have hMsb : immNat < 2048 := by omega
        dsimp only [AluBranchShift.immS, QExpr.interp, QUnop.interp, QBinop.interp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_signExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          BitVec.toNat_cast]
        have hEq12 : (BitVec.extractLsb' 18 7 (w.extractLsb' 7 25) ++
            BitVec.extractLsb' 0 5 (w.extractLsb' 7 25)).toNat = immNat := by
          have hBv : BitVec.extractLsb' 18 7 (w.extractLsb' 7 25) ++
              BitVec.extractLsb' 0 5 (w.extractLsb' 7 25) =
              w.extractLsb' 25 7 ++ w.extractLsb' 7 5 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind
          exact congrArg BitVec.toNat hBv
        have hMsbF : (BitVec.cast (by decide : 7 + 5 = 12)
            (BitVec.extractLsb' 18 7 (w.extractLsb' 7 25) ++
              BitVec.extractLsb' 0 5 (w.extractLsb' 7 25))).msb = false := by
          rw [BitVec.msb_eq_decide]
          simp only [BitVec.toNat_cast, hEq12]
          exact decide_eq_false (by omega)
        rw [hEq12, hMsbF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hEff : (evalQFns AluBranchShift.srcPluginFn
          (0#1, regs ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩,
           regs ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩, pc,
           w.extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.srcUseSubLess,
           ())).2.2.1 = regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat := by
        have hR1 : (⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩ : Fin 32) =
            ⟨2, by decide⟩ := by ext; exact congrArg BitVec.toNat hRs1
        rw [hR1, hS1, hS2, hS2Z, hSUS, srcPlugin_addOut_rs1_ims, hImmS]
      rw [hExec.2.2.2.2.2]
      change (mem.writeMasked32 (wordAlign32 _) _ _).readWord32
        (regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat) = _
      rw [hEff]
      have hWa : wordAlign32 (regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat) =
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat :=
        wordAlign32_of_mod4 _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      rw [hWa]
      apply readWord32_congr
      intro k hk
      have hNe : ∀ j < 4, regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat + BitVec.ofNat 32 k ≠
          regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat + BitVec.ofNat 32 j := by
        intro j hj heq
        have hSub := congrArg (· - regs ⟨2, by decide⟩) heq
        have h1 : regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat + BitVec.ofNat 32 k -
            regs ⟨2, by decide⟩ = BitVec.ofNat 32 (raSlotNat + k) := by
          rw [BitVec.add_assoc, BitVec.add_comm (regs ⟨2, by decide⟩), BitVec.add_sub_cancel]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        have h2 : regs ⟨2, by decide⟩ + BitVec.ofNat 32 immNat + BitVec.ofNat 32 j -
            regs ⟨2, by decide⟩ = BitVec.ofNat 32 (immNat + j) := by
          rw [BitVec.add_assoc, BitVec.add_comm (regs ⟨2, by decide⟩), BitVec.add_sub_cancel]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [h1, h2] at hSub
        have hN := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hN; omega
      have hNe0 : regs ⟨2, by decide⟩ + BitVec.ofNat 32 raSlotNat + BitVec.ofNat 32 k ≠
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
  simp only [sumArrayInstOkBool, Bool.and_eq_true] at hOk
  have hSpOk := hOk.1.2
  have hStOk := hOk.2
  have h021 : (i == 0 || i == 21) = false := by simp [hNe0, hNe21]
  have h1 : (i == 1) = false := by simp [hNe1]
  rw [h021, Bool.false_or] at hSpOk
  rw [h1, Bool.or_false] at hStOk
  refine exec_body_preserves_sp_and_raSlot_gen (sumArrayWord i) 52 48 (by decide)
    (fun hW1 => ?_) (fun hMe1 hWr1 => ?_) hSpMod4 hExec
  · simp only [hW1, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne] at hSpOk
    exact hSpOk
  · simp only [hMe1, hWr1, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hStOk
    exact ⟨eq_rs1_of_isSrc1Rs1 hStOk.1.1.1.1.1, eq_ims_of_isSrc2Ims hStOk.1.1.1.1.2,
      beq_iff_eq.mp hStOk.1.1.1.2, beq_iff_eq.mp hStOk.1.1.2, beq_iff_eq.mp hStOk.1.2,
      of_decide_eq_true hStOk.2.1, beq_iff_eq.mp hStOk.2.2⟩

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
  constructor
  · intro heq
    have hN := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega
  · rintro rfl; rfl

theorem offset_ne_sa {baseAddr : BitVec 32} {a b : Nat}
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (ha : a < 248) (hb : b < 248) (hne : a ≠ b) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr + BitVec.ofNat 32 b := fun h =>
  hne ((offset_eq_iff_sa hM2 ha hb).mp h)

theorem offset_ne_zero_sa {baseAddr : BitVec 32} {a : Nat}
    (hM2 : InM2Aperture baseAddr sumArrayPadded.size) (ha : a < 248) (hne : a ≠ 0) :
    baseAddr + BitVec.ofNat 32 a ≠ baseAddr := by
  have h := offset_ne_sa hM2 ha (b := 0) (by decide) hne
  simpa using h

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
  have hBt := btfn_sumArray_closed hi hM2
  let i := (pc.toNat - baseAddr.toNat) / 4
  by_cases h18 : i = 18
  · rcases hNp.2.1 h18 with h76 | h92
    · have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp (h76.symm.trans hNpc); omega
    · have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp (h92.symm.trans hNpc); omega
  · have hEq := (hNp.1 h18).symm.trans hNpc
    by_cases h61 : i = 61
    · rw [hBt.2.1 h61] at hEq
      have := (offset_eq_iff_sa hM2 (by decide) (by omega)).mp hEq; omega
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
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hAux e.inst h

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
  have hRegWriteNe : ∀ (regs : Fin 32 → BitVec 32) (rd : Fin 32) (v : BitVec 32),
      rd ≠ ⟨2, by decide⟩ → regFileWrite regs rd v ⟨2, by decide⟩ = regs ⟨2, by decide⟩ := by
    intro regs rd v hne; unfold regFileWrite
    split
    · rename_i hc; exact absurd hc.1 hne.symm
    · rfl
  have hMInstSp : (m.pc = baseAddr + 72#32 ∨ m.pc = baseAddr + 88#32) →
      g.archReg3 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
    intro hCase
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨hiM, hPcM, hWM⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned (hExt.2.1 m hMG)
    have hMRdNe : m.rd ≠ ⟨2, by decide⟩ := by
      rcases hCase with h72 | h88
      · have hi18 : (m.pc.toNat - baseAddr.toNat) / 4 = 18 := by
          have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcM.symm.trans h72); omega
        exact stageRd_ne2_of_inst m (Or.inl (by rw [← hMs.fetchedCode, hWM, hi18]; rfl))
      · have hi22 : (m.pc.toNat - baseAddr.toNat) / 4 = 22 := by
          have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcM.symm.trans h88); omega
        exact stageRd_ne2_of_inst m
          (Or.inr (Or.inr (Or.inl (by rw [← hMs.fetchedCode, hWM, hi22]; rfl))))
    have hR2 : g.archReg2 ⟨2, by decide⟩ = g.archReg1 ⟨2, by decide⟩ := by
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs]
      exact regFileWrite_ne _ _ _ _ hMRdNe
    cases hEG : g.exG with
    | none => simp only [PipeGhost.archReg3, hEG, Option.elim]; exact hR2
    | some e =>
      have hEPc := (hSpec m hMG hBD1).1 e hEG
      have hEs := hFull.pipe.stageSpec.exSpec e hEG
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
          exact stageRd_ne2_of_inst e
            (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi19]; rfl)))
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
  · intro h72
    rw [hMInstSp (Or.inl h72)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 72#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h72]
      have hBody := hExt.2.2.2.2.2.2
        (hAbs ▸ offset_ne_zero_sa hM2 (a := 72) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 72) (b := 4) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 72) (b := 84) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 72) (b := 88) (by decide) (by decide) (by decide))
      simp only [PipeGhost.archReg1, hWG, Option.elim]; exact hBody.1
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hi17 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
        (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch (Or.inr (Or.inl rfl))
        (hCh.symm.trans h72)
      obtain ⟨_, hPcW, hWW⟩ :=
        readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
      have hW68 : w.pc = baseAddr + 68#32 := by simpa [hi17] using hPcW
      have hAbs : absPc s.1 = baseAddr + 68#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW68]
      have hBody := hExt.2.2.2.2.2.2
        (hAbs ▸ offset_ne_zero_sa hM2 (a := 68) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 68) (b := 4) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 68) (b := 84) (by decide) (by decide) (by decide))
        (hAbs ▸ offset_ne_sa hM2 (a := 68) (b := 88) (by decide) (by decide) (by decide))
      have hWRdNe := stageRd_ne2_of_inst w
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hWs.fetchedCode, hWW, hi17])))))))
      simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
      rw [regFileWrite_ne _ _ _ _ hWRdNe, hBody.1]
  · intro h88
    rw [hMInstSp (Or.inr h88)]
    cases hWG : g.wbG with
    | none =>
      have hAbs : absPc s.1 = baseAddr + 88#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, h88]
      simp only [PipeGhost.archReg1, hWG, Option.elim]
      exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
    | some w =>
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hCh
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hi21 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
        (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch
        (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans h88)
      obtain ⟨_, hPcW, hWW⟩ :=
        readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
      have hW84 : w.pc = baseAddr + 84#32 := by simpa [hi21] using hPcW
      have hAbs : absPc s.1 = baseAddr + 84#32 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW84]
      have hSp0 := (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
      have hEx := hWs.execMatch
      rw [← hWs.fetchedCode, hWW, hi21, sumArrayWord_21] at hEx
      obtain ⟨hRd2, hWbV, _⟩ := exec_word21_effect hEx
      simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
        regFileWrite, hSp0]
      split
      · exact BitVec.sub_add_cancel sp0 64#32
      · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc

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
      g.archReg3 ⟨2, by decide⟩ = g.archReg2 ⟨2, by decide⟩ := by
    intro hCase
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    obtain ⟨hiE, hPcE, hWE⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
    have hERdNe : e.rd ≠ ⟨2, by decide⟩ := by
      rcases hCase with h72 | h88
      · have hi18 : (e.pc.toNat - baseAddr.toNat) / 4 = 18 := by
          have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcE.symm.trans h72); omega
        exact stageRd_ne2_of_inst e (Or.inl (by rw [← hEs.fetchedCode, hWE, hi18]; rfl))
      · have hi22 : (e.pc.toNat - baseAddr.toNat) / 4 = 22 := by
          have := (offset_eq_iff_sa hM2 (by omega) (by decide)).mp (hPcE.symm.trans h88); omega
        exact stageRd_ne2_of_inst e
          (Or.inr (Or.inr (Or.inl (by rw [← hEs.fetchedCode, hWE, hi22]; rfl))))
    simp only [PipeGhost.archReg3, hEG, Option.elim, StageGhostEntry.applyRegs]
    exact regFileWrite_ne _ _ _ _ hERdNe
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
    have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl :=
      rfl
    rw [hCtrlEq, hMInst] at hEq
    exact absurd (hEq.trans (branchDo_one_of_jalr m.pc m.rs1Val _)) (by decide)
  have hWbNot22 : ∀ w, g.wbG = some w → (w.pc.toNat - baseAddr.toNat) / 4 ≠ 22 := by
    intro w hWG h22
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨_, hPcW, _⟩ :=
      readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
    have := (hExt.2.2.2.1 w hWG (by simpa [h22] using hPcW)).2.1; simp [hEG] at this
  have hSpAtBody : ∀ off : Nat, off = 64 ∨ off = 68 ∨ off = 72 ∨ off = 80 →
      absPc s.1 = baseAddr + BitVec.ofNat 32 off → g.archReg0 ⟨2, by decide⟩ = sp0 - 64#32 := by
    intro off hoff hAbs
    exact (hExt.2.2.2.2.2.2
      (hAbs ▸ offset_ne_zero_sa hM2 (a := off) (by omega) (by omega))
      (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 4) (by omega) (by decide) (by omega))
      (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 84) (by omega) (by decide) (by omega))
      (hAbs ▸ offset_ne_sa hM2 (a := off) (b := 88) (by omega) (by decide) (by omega))).1
  constructor
  · intro h72
    rw [hEInstSp (Or.inl h72)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 72#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h72]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact hSpAtBody 72 (by omega) hAbs
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi17 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch (Or.inr (Or.inl rfl))
          (hCh.symm.trans h72)
        obtain ⟨_, hPcW, hWW⟩ :=
          readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
        have hW68 : w.pc = baseAddr + 68#32 := by simpa [hi17] using hPcW
        have hAbs : absPc s.1 = baseAddr + 68#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW68]
        have hWRdNe := stageRd_ne2_of_inst w
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by rw [← hWs.fetchedCode, hWW, hi17])))))))
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
        rw [regFileWrite_ne _ _ _ _ hWRdNe, hSpAtBody 68 (by omega) hAbs]
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hi17 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned
        (hExt.2.1 m hMG) hMs.fetchedCode (hMemNot22 m hMG) hMs.execMatch (Or.inr (Or.inl rfl))
        (hChM.symm.trans h72)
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
        exact hSpAtBody 68 (by omega) hAbs
      | some w =>
        have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi16 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch (Or.inl rfl)
          (hChW.symm.trans hM68)
        obtain ⟨_, hPcW, hWW⟩ :=
          readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
        have hW64 : w.pc = baseAddr + 64#32 := by simpa [hi16] using hPcW
        have hAbs : absPc s.1 = baseAddr + 64#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW64]
        have hWRdNe := stageRd_ne2_of_inst w
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hWs.fetchedCode, hWW, hi16]))))))
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
        rw [regFileWrite_ne _ _ _ _ hWRdNe, hSpAtBody 64 (by omega) hAbs]
  · intro h88
    rw [hEInstSp (Or.inr h88)]
    cases hMG : g.memG with
    | none =>
      simp only [PipeGhost.archReg2, hMG, Option.elim]
      cases hWG : g.wbG with
      | none =>
        have hAbs : absPc s.1 = baseAddr + 88#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG, h88]
        simp only [PipeGhost.archReg1, hWG, Option.elim]
        exact (hExt.2.2.2.2.1 (Or.inr hAbs)).1
      | some w =>
        have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG, hEG] at hCh
        have hWs := hFull.pipe.stageSpec.wbSpec w hWG
        have hi21 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
          (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch
          (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans h88)
        obtain ⟨_, hPcW, hWW⟩ :=
          readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
        have hW84 : w.pc = baseAddr + 84#32 := by simpa [hi21] using hPcW
        have hAbs : absPc s.1 = baseAddr + 84#32 := by
          rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW84]
        have hSp0 := (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
        have hEx := hWs.execMatch; rw [← hWs.fetchedCode, hWW, hi21, sumArrayWord_21] at hEx
        obtain ⟨hRd2, hWbV, _⟩ := exec_word21_effect hEx
        simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
          regFileWrite, hSp0]
        split
        · exact BitVec.sub_add_cancel sp0 64#32
        · rename_i hc; exact absurd ⟨trivial, by decide⟩ hc
    | some m =>
      have hChM := hFull.pipe.stageSpec.pcChain.memToNext m hMG
        (hNonSpec (hFull.pipe.memPresence.mp (by simp [hMG])))
      simp only [hEG] at hChM
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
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
          simp only [PipeGhost.archReg1, hWG, Option.elim]
          exact (hExt.2.2.2.2.2.1 (Or.inr hAbs)).1
        | some w =>
          have hChW := hFull.pipe.stageSpec.pcChain.wbToNext w hWG; simp only [hMG] at hChW
          have hWs := hFull.pipe.stageSpec.wbSpec w hWG
          have hi20 := pred_idx_of_nextPc_sa hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
            (hExt.1 w hWG) hWs.fetchedCode (hWbNot22 w hWG) hWs.execMatch
            (Or.inr (Or.inr (Or.inl rfl))) (hChW.symm.trans hM84)
          obtain ⟨_, hPcW, hWW⟩ :=
            readWord32_sumArrayWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hExt.1 w hWG)
          have hW80 : w.pc = baseAddr + 80#32 := by simpa [hi20] using hPcW
          have hAbs : absPc s.1 = baseAddr + 80#32 := by
            rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hW80]
          have hWRdNe := stageRd_ne2_of_inst w
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (by rw [← hWs.fetchedCode, hWW, hi20])))))))
          simp only [PipeGhost.archReg1, hWG, Option.elim, StageGhostEntry.applyRegs]
          rw [regFileWrite_ne _ _ _ _ hWRdNe, hSpAtBody 80 (by omega) hAbs]
      simp only [PipeGhost.archReg2, hMG, Option.elim, StageGhostEntry.applyRegs, hRd2, hWbV,
        regFileWrite, hR1Sp]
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
