/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine

/-!
# RV32IMC + Zmmul Raw-Word Timing Classification & Decoder Agreement
(`KrakenKit.RtlCycleClassifyBase`)

Defines the pure zero-Kraken-TCB `PicoInsnClass` and `classifyRv32imcWords` classifier over raw
16-bit and 32-bit machine words and proves exact agreement (`classify_agrees_with_picoDecodeAll`)
with `qPicoRv32`'s verified `picoDecodeAll` / `decodeMulKind` decoders.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

/-- Hardware timing class of a retired RV32IMC + Zmmul instruction on Baochip-1x `qPicoRv32`. -/
inductive PicoInsnClass where
  | alu
  | load
  | store
  | mul
  | jal
  | jalr
  | branch
  deriving DecidableEq, Repr

/-- Decode `(instrSizeBytes, PicoInsnClass)` directly from raw RV32IMC halfword `lo16` and full
32-bit instruction word `full32`. -/
def classifyRv32imcWords (lo16 : BitVec 16) (full32 : BitVec 32) : Nat × PicoInsnClass :=
  if lo16 &&& 3#16 == 3#16 then
    let opc := full32 &&& 0x7f#32
    let f7 := full32.extractLsb' 25 7
    let cls : PicoInsnClass :=
      if opc == 0x03#32 then .load
      else if opc == 0x23#32 then .store
      else if opc == 0x6f#32 then .jal
      else if opc == 0x67#32 then .jalr
      else if opc == 0x63#32 then .branch
      else if opc == 0x33#32 && f7 == 1#7 then .mul
      else .alu
    (4, cls)
  else
    let q := lo16 &&& 3#16
    let f3 := lo16.extractLsb' 13 3
    let rs2c := lo16.extractLsb' 2 5
    let rdc := lo16.extractLsb' 7 5
    let cls : PicoInsnClass :=
      if q == 0#16 then
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else .alu
      else if q == 1#16 then
        if f3 == 1#3 || f3 == 5#3 then .jal
        else if f3 == 6#3 || f3 == 7#3 then .branch
        else .alu
      else
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else if f3 == 4#3 && rs2c == 0#5 && rdc != 0#5 then .jalr
        else .alu
    (2, cls)

private theorem bv16_and3_eq_extract (lo : BitVec 16) :
    ((lo &&& 3#16 == 3#16) = (lo.extractLsb' 0 2 == 3#2)) ∧
    ((lo &&& 3#16 == 0#16) = (lo.extractLsb' 0 2 == 0#2)) ∧
    ((lo &&& 3#16 == 1#16) = (lo.extractLsb' 0 2 == 1#2)) := by
  have h : ∀ (x : BitVec 16), x &&& 3#16 = (x.extractLsb' 0 2).zeroExtend 16 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h2 : i < 2
    · have h3 : (3#16).getLsbD i = true := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      simp [h2, h3]
    · have h3 : (3#16).getLsbD i = false := by
        have hp : 4 ≤ 2 ^ i :=
          Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 3 % 2 ^ 16 = 3 from rfl, Nat.div_eq_of_lt (by omega : 3 < 2 ^ i)]
        rfl
      simp [h2, h3]
  rw [h lo]
  generalize lo.extractLsb' 0 2 = q
  revert q
  decide

private theorem bv32_and7f_eq_extract (w : BitVec 32) :
    (w &&& 0x7f#32) = (w.extractLsb' 0 7).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h7 : i < 7
  · have hmask : (0x7f#32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [h7, hmask]
  · have hmask : (0x7f#32).getLsbD i = false := by
      have hp : 128 ≤ 2 ^ i :=
        Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 0x7f % 2 ^ 32 = 127 from rfl, Nat.div_eq_of_lt (by omega : 127 < 2 ^ i)]
      rfl
    simp [h7, hmask]

theorem classify_eq_picoLatchedWord (cid : CoreId) (shared : BioSharedState) (pc : BitVec 32) :
    classifyRv32imcWords (bioFetchHalf cid shared pc) (bioFetchWord32 cid shared pc) =
      classifyRv32imcWords ((picoLatchedWord cid shared pc).extractLsb' 0 16)
        (picoLatchedWord cid shared pc) := by
  have hlo : (picoLatchedWord cid shared pc).extractLsb' 0 16 = bioFetchHalf cid shared pc := by
    dsimp only [picoLatchedWord]
    cases h : (pc.getLsbD 1 && ((bioFetchHalf cid shared pc).extractLsb' 0 2 != 3#2))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [bioFetchWord32]
      exact extract_append_lo _ _
    · simp only [↓reduceIte]
      exact extract_append_lo _ _
  rw [hlo]
  dsimp only [classifyRv32imcWords]
  have ⟨ha3, _, _⟩ := bv16_and3_eq_extract (bioFetchHalf cid shared pc)
  cases hc : (bioFetchHalf cid shared pc &&& 3#16 == 3#16) with
  | false => simp
  | true =>
    have h32 : ((bioFetchHalf cid shared pc).extractLsb' 0 2 != 3#2) = false := by
      rw [ha3] at hc
      simp [bne, hc]
    have hfull : picoLatchedWord cid shared pc = bioFetchWord32 cid shared pc := by
      dsimp only [picoLatchedWord]
      simp [h32]
    simp [hfull]

private theorem picoExpandRvc_lo7 (m : BitVec 32) :
    (picoExpandRvc m).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  have h12 : ∀ (x : BitVec 20),
      (x ++ m.extractLsb' 0 12).extractLsb' 0 7 = m.extractLsb' 0 7 := fun x => by
    rw [extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hI : ∀ (a : BitVec 12) (b : BitVec 5) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hR : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hS : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3) (d : BitVec 5),
      (a ++ (b ++ (c ++ (d ++ m.extractLsb' 0 7)))).extractLsb' 0 7 = m.extractLsb' 0 7 :=
        fun a b c d => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hB : ∀ (a : BitVec 1) (b : BitVec 6) (c : BitVec 10) (d : BitVec 3) (e : BitVec 4)
      (f : BitVec 1),
      (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ m.extractLsb' 0 7)))))).extractLsb' 0 7 =
        m.extractLsb' 0 7 := fun a b c d e f => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  rcases QuartzSimp.bv2_cases (m.extractLsb' 0 2) with hq | hq | hq | hq
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · by_cases hr : m.extractLsb' 7 5 = 2#5
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hr, hI]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, beq_false_of_ne hr, h12]
    · rcases QuartzSimp.bv2_cases (m.extractLsb' 10 2) with hs | hs | hs | hs
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hI]
      · by_cases h10 : m.extractLsb' 10 3 = 3#3
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, h10, hR]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, beq_false_of_ne h10]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb | hb
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · by_cases hrd : m.extractLsb' 7 5 = 0#5
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hrd]
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, beq_false_of_ne hrd, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · simp [picoExpandRvc, expandRvcMemEval, hq]

theorem rvc_expand_not_mul (w : BitVec 32) (hq3 : w.extractLsb' 0 2 ≠ 3#2) :
    decodeMulKind (picoExpandRvc w) = none := by
  have hne : (picoExpandRvc w).extractLsb' 0 7 ≠ 0x33#7 := by
    rw [picoExpandRvc_lo7]
    intro he
    apply hq3
    have h2 : (w.extractLsb' 0 7).extractLsb' 0 2 = w.extractLsb' 0 2 :=
      extract_extract w (by decide)
    rw [← h2, he]
    rfl
  dsimp only [decodeMulKind, isPcpiMulOpcode]
  simp [beq_false_of_ne hne]

/-- Exact agreement between `classifyRv32imcWords` and `qPicoRv32`'s `picoDecodeAll` /
`decodeMulKind` across every 16-bit and 32-bit RV32IMC + Zmmul instruction word `w`. -/
theorem classify_agrees_with_picoDecodeAll (w : BitVec 32) :
    let lo16 := w.extractLsb' 0 16
    let dec := picoDecodeAll w
    let res := classifyRv32imcWords lo16 w
    res.1 = (if dec.compressed_instr != 0#1 then 2 else 4) ∧
    (dec.flow.instr_jal = 1#1 → res.2 = .jal) ∧
    (dec.flow.instr_jalr = 1#1 → res.2 = .jalr) ∧
    (dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 → res.2 = .branch) ∧
    (dec.cls.is_lb_lh_lw_lbu_lhu = 1#1 → res.2 = .load) ∧
    (dec.cls.is_sb_sh_sw = 1#1 → res.2 = .store) ∧
    (decodeMulKind (picoExpandRvc w) |>.isSome → res.2 = .mul) ∧
    (instrTrapEval dec = 0#1 → dec.flow.instr_jal = 0#1 → dec.flow.instr_jalr = 0#1 →
     dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 → dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
     dec.cls.is_sb_sh_sw = 0#1 → res.2 = .alu) := by
  have hlo2 : (w.extractLsb' 0 16).extractLsb' 0 2 = w.extractLsb' 0 2 :=
    extract_extract w (by decide)
  have hf3c : (w.extractLsb' 0 16).extractLsb' 13 3 = w.extractLsb' 13 3 :=
    extract_extract w (by decide)
  have hrs2c : (w.extractLsb' 0 16).extractLsb' 2 5 = w.extractLsb' 2 5 :=
    extract_extract w (by decide)
  have hrdc : (w.extractLsb' 0 16).extractLsb' 7 5 = w.extractLsb' 7 5 :=
    extract_extract w (by decide)
  have h32_dec : ∀ (op : BitVec 7) (f7 : BitVec 7),
      let cls : PicoInsnClass :=
        if op.zeroExtend 32 == 0x03#32 then .load
        else if op.zeroExtend 32 == 0x23#32 then .store
        else if op.zeroExtend 32 == 0x6f#32 then .jal
        else if op.zeroExtend 32 == 0x67#32 then .jalr
        else if op.zeroExtend 32 == 0x63#32 then .branch
        else if op.zeroExtend 32 == 0x33#32 && f7 == 1#7 then .mul
        else .alu
      (op == 0x6f#7 → cls = .jal) ∧ (op == 0x67#7 → cls = .jalr) ∧
      (op == 0x63#7 → cls = .branch) ∧ (op == 0x03#7 → cls = .load) ∧
      (op == 0x23#7 → cls = .store) ∧ (op == 0x33#7 && f7 == 1#7 → cls = .mul) ∧
      ((op == 0x37#7 || op == 0x17#7 || op == 0x13#7 ||
        (op == 0x33#7 && (f7 == 0#7 || f7 == 0x20#7)) || op == 0x0f#7) → cls = .alu) := by
    intro op f7
    have haux : ∀ (op : BitVec 7) (b1 b2 : Bool), (b1 = true → b2 = false) →
        let cls : PicoInsnClass :=
          if op.zeroExtend 32 == 0x03#32 then .load
          else if op.zeroExtend 32 == 0x23#32 then .store
          else if op.zeroExtend 32 == 0x6f#32 then .jal
          else if op.zeroExtend 32 == 0x67#32 then .jalr
          else if op.zeroExtend 32 == 0x63#32 then .branch
          else if op.zeroExtend 32 == 0x33#32 && b1 then .mul
          else .alu
        (op == 0x6f#7 → cls = .jal) ∧ (op == 0x67#7 → cls = .jalr) ∧
        (op == 0x63#7 → cls = .branch) ∧ (op == 0x03#7 → cls = .load) ∧
        (op == 0x23#7 → cls = .store) ∧ (op == 0x33#7 && b1 → cls = .mul) ∧
        ((op == 0x37#7 || op == 0x17#7 || op == 0x13#7 || (op == 0x33#7 && b2) || op == 0x0f#7) →
          cls = .alu) := by
          intro op b1 b2
          revert op b1 b2
          decide
    exact haux op (f7 == 1#7) (f7 == 0#7 || f7 == 0x20#7) (by
      revert f7
      decide)
  have h16_dec : ∀ (q : BitVec 2) (f3 : BitVec 3) (rs2Eq0 rdNe0 : Bool), q ≠ 3#2 →
      let cls : PicoInsnClass :=
        if q == 0#2 then if f3 == 2#3 then .load else if f3 == 6#3 then .store else .alu
        else if q == 1#2 then
          if f3 == 1#3 || f3 == 5#3 then .jal else if f3 == 6#3 || f3 == 7#3 then .branch else .alu
        else if f3 == 2#3 then .load else if f3 == 6#3 then .store
          else if f3 == 4#3 && rs2Eq0 && rdNe0 then .jalr else .alu
      ((q == 1#2 && (f3 == 1#3 || f3 == 5#3)) → cls = .jal) ∧
      ((q == 2#2 && f3 == 4#3 && rs2Eq0 && rdNe0) → cls = .jalr) ∧
      ((q == 1#2 && (f3 == 6#3 || f3 == 7#3)) → cls = .branch) ∧
      (((q == 0#2 && f3 == 2#3) || (q == 2#2 && f3 == 2#3)) → cls = .load) ∧
      (((q == 0#2 && f3 == 6#3) || (q == 2#2 && f3 == 6#3)) → cls = .store) ∧
      ((!(q == 1#2 && (f3 == 1#3 || f3 == 5#3)) && !(q == 2#2 && f3 == 4#3 && rs2Eq0 && rdNe0) &&
        !(q == 1#2 && (f3 == 6#3 || f3 == 7#3)) &&
        !((q == 0#2 && f3 == 2#3) || (q == 2#2 && f3 == 2#3)) &&
        !((q == 0#2 && f3 == 6#3) || (q == 2#2 && f3 == 6#3))) → cls = .alu) := by
    intro q f3 b1 b2
    revert q f3 b1 b2
    decide
  have ⟨ha3, ha0, ha1⟩ := bv16_and3_eq_extract (w.extractLsb' 0 16)
  dsimp only [classifyRv32imcWords]
  rw [ha3, ha0, ha1, hlo2, hf3c, hrs2c, hrdc, bv32_and7f_eq_extract]
  by_cases hq3 : w.extractLsb' 0 2 = 3#2
  · have hq3T : (w.extractLsb' 0 2 == 3#2) = true := by simp [hq3]
    have hq3Ne : (w.extractLsb' 0 2 != 3#2) = false := by simp [hq3]
    have hexp : picoExpandRvc w = w := by simp [picoExpandRvc, expandRvcMemEval, hq3]
    have hcomp0 : (picoDecodeAll w).compressed_instr = 0#1 := by
      rw [picoDecodeAll_eq_direct]
      simp [picoDecodeDirect, decodeStage1Eval, hq3]
    have ⟨hjal, hjalr, hbr, hld, hst, hmul, halu⟩ :=
      h32_dec (w.extractLsb' 0 7) (w.extractLsb' 25 7)
    simp only [hq3T, ↓reduceIte, hcomp0, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hjal
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage1Eval] at h
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at h
      cases hop : (w.extractLsb' 0 7 == 0x6f#7) <;> simp [hop] at h
      rfl
    · intro h
      apply hjalr
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage1Eval] at h
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at h
      cases hop : (w.extractLsb' 0 7 == 0x67#7) <;> simp [hop] at h
      rfl
    · intro h
      apply hbr
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at h
      cases hop : (w.extractLsb' 0 7 == 0x63#7) <;> simp [hop] at h
      rfl
    · intro h
      apply hld
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at h
      cases hop : (w.extractLsb' 0 7 == 0x03#7) <;> simp [hop] at h
      rfl
    · intro h
      apply hst
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at h
      cases hop : (w.extractLsb' 0 7 == 0x23#7) <;> simp [hop] at h
      rfl
    · intro h
      apply hmul
      rw [hexp] at h
      dsimp only [decodeMulKind, isPcpiMulOpcode] at h
      cases hm : (w.extractLsb' 0 7 == 0x33#7 && w.extractLsb' 25 7 == 1#7) <;> simp [hm] at h
      rfl
    · intro ht0 hj0 hjr0 hbr0 hld0 hst0
      apply halu
      rw [picoDecodeAll_eq_direct, hexp] at ht0 hj0 hjr0 hbr0 hld0 hst0
      dsimp only [instrTrapEval, picoDecodeDirect, decodeStage2Eval,
        decodeStage1Eval] at ht0 hj0 hjr0 hbr0 hld0 hst0
      simp only [hq3Ne, Bool.false_eq_true, ↓reduceIte] at ht0 hj0 hjr0 hbr0 hld0 hst0
      cases h1 : (w.extractLsb' 0 7 == 0x37#7)
      · cases h2 : (w.extractLsb' 0 7 == 0x17#7)
        · cases h3 : (w.extractLsb' 0 7 == 0x13#7)
          · cases h4 : (w.extractLsb' 0 7 == 0x0f#7)
            · cases h5 : (w.extractLsb' 0 7 == 0x33#7)
              · simp [h1, h2, h3, h4, h5, hj0, hjr0, hbr0, hld0, hst0] at ht0
              · cases hf0 : (w.extractLsb' 25 7 == 0#7)
                · cases hf20 : (w.extractLsb' 25 7 == 0x20#7)
                  · simp [h1, h2, h3, h4, h5, hf0, hf20, hj0, hjr0, hbr0, hld0, hst0] at ht0
                  · simp
                · simp
            · simp
          · simp
        · simp
      · simp
  · have hq3F : (w.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hq3
    have hq3Ne : (w.extractLsb' 0 2 != 3#2) = true := by simp [bne, hq3F]
    have hcomp1 : (picoDecodeAll w).compressed_instr = 1#1 := by
      rw [picoDecodeAll_eq_direct]
      simp [picoDecodeDirect, decodeStage1Eval, hq3Ne]
    have ⟨hjal, hjalr, hbr, hld, hst, halu⟩ :=
      h16_dec (w.extractLsb' 0 2) (w.extractLsb' 13 3)
        (w.extractLsb' 2 5 == 0#5) (w.extractLsb' 7 5 != 0#5) hq3
    simp only [hq3F, Bool.false_eq_true, ↓reduceIte, hcomp1, QuartzSimp.bv1_one_ne_zero, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun hm => by simp [rvc_expand_not_mul w hq3] at hm, ?_⟩
    · intro h
      apply hjal
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage1Eval] at h
      simp only [hq3Ne, ↓reduceIte] at h
      rcases QuartzSimp.bv2_cases (w.extractLsb' 0 2) with hq | hq | hq | hq <;>
        rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hq, hf] at h ⊢
    · intro h
      apply hjalr
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage1Eval] at h
      simp only [hq3Ne, ↓reduceIte] at h
      cases hq : (w.extractLsb' 0 2 == 2#2) <;> cases hf : (w.extractLsb' 13 3 == 4#3) <;>
        cases hr2 : (w.extractLsb' 2 5 == 0#5) <;> cases hrd : (w.extractLsb' 7 5 != 0#5) <;>
        simp [hq, hf, hr2, hrd] at h ⊢
    · intro h
      apply hbr
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, ↓reduceIte] at h
      rcases QuartzSimp.bv2_cases (w.extractLsb' 0 2) with hq | hq | hq | hq <;>
        rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hq, hf] at h ⊢
    · intro h
      apply hld
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, ↓reduceIte] at h
      rcases QuartzSimp.bv2_cases (w.extractLsb' 0 2) with hq | hq | hq | hq <;>
        rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hq, hf] at h ⊢
    · intro h
      apply hst
      rw [picoDecodeAll_eq_direct] at h
      dsimp only [picoDecodeDirect, decodeStage2Eval, decodeStage1Eval] at h
      simp only [hq3Ne, ↓reduceIte] at h
      rcases QuartzSimp.bv2_cases (w.extractLsb' 0 2) with hq | hq | hq | hq <;>
        rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hq, hf] at h ⊢
    · intro ht0 hj0 hjr0 hbr0 hld0 hst0
      apply halu
      rw [picoDecodeAll_eq_direct] at ht0 hj0 hjr0 hbr0 hld0 hst0
      dsimp only [instrTrapEval, picoDecodeDirect, decodeStage2Eval,
        decodeStage1Eval] at ht0 hj0 hjr0 hbr0 hld0 hst0
      simp only [hq3Ne, ↓reduceIte] at ht0 hj0 hjr0 hbr0 hld0 hst0
      rcases QuartzSimp.bv2_cases (w.extractLsb' 0 2) with hq | hq | hq | hq
      · rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
          simp [hq, hf] at hld0 hst0 ⊢
      · rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with
          hf | hf | hf | hf | hf | hf | hf | hf <;>
          simp [hq, hf] at hj0 hbr0 ⊢
      · rcases QuartzSimp.bv3_cases (w.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
        · simp [hq, hf]
        · simp [hq, hf]
        · cases hrd : (w.extractLsb' 7 5 != 0#5)
          · have hne15 : (picoExpandRvc w).extractLsb' 0 7 ≠ 15#7 := by
              rw [picoExpandRvc_lo7]
              intro he
              apply hq3
              have h2 : (w.extractLsb' 0 7).extractLsb' 0 2 = w.extractLsb' 0 2 :=
                extract_extract w (by decide)
              rw [← h2, he]
              rfl
            simp [hq, hf, hrd, beq_false_of_ne hne15] at ht0
          · simp [hq, hf, hrd] at hld0
        · simp [hq, hf]
        · cases hr2 : (w.extractLsb' 2 5 == 0#5) <;> cases hrd : (w.extractLsb' 7 5 != 0#5)
          · simp [hq, hf]
          · simp [hq, hf]
          · simp [hq, hf]
          · simp [hq, hf, hr2, hrd] at hjr0
        · simp [hq, hf]
        · simp [hq, hf] at hst0
        · simp [hq, hf]
      · exact absurd hq hq3

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
