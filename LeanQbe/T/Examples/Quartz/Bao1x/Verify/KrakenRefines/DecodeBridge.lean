/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Semantics
public import Kraken.RISCV.Regs
public import Kraken.RISCV.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

/-!
# Milestone 3: Baochip-1x Decode, Immediate, & RV32M Bridge Against `Kraken.RISCV`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeBridge`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) bridge proving that
the CEC-verified Baochip-1x `VexRiscvAxi4` Quartz decoder, immediate extractors, and RV32M
multiplier/divider agree bit-for-bit with `Kraken.RISCV`:

1. **Immediate Extraction Agreement (`imm_extract_eq_kraken`):**
   - `AluBranchShift.immI/S/B/U/J` on `w[31:7]` match `Kraken.RISCV.rvImmI/S/B/U/J w` projected
     to 32 bits identically.
2. **Complete Signed & Unsigned RV32M `DIV`/`REM` & `MUL` (`div_rv32m_signed_complete`,
   `mul_3stage_eq_kraken_rv32m`):**
   - Closes the M3-4 coverage gap in `DatapathIsaSpecs.div_rv32m_spec`: for ALL `a b : BitVec 32`,
     Bao1x's live `divSigns` -> 32-iteration `divStep` -> `divPost` (`DatapathIsaSpecs.divRun`)
     equals `Kraken.RISCV.rvDiv`, `rvRem`, `rvDivu`, `rvRemu` identically.
   - Equates `mul3StageEval` to `a * b`, `rvMulh`, `rvMulhsu`, `rvMulhu`.
3. **Instruction Decode Agreement (`bao1x_decode_legal_of_kraken`, `bao1x_rvcDecomp_of_kraken`,
   `Bao1xCtrlExpect`, `bao1x_decode_ctrl_of_kraken`):**
   - Every 32-bit word accepted by `Kraken.RISCV.decode32 .RV32` is accepted by Bao1x's live
     `DecodeSpecs.rv32LegalEval` (`= 1#1`).
   - Every 16-bit RV32C halfword accepted by `Kraken.RISCV.expandRvc .RV32` expands identically
     under live `DecodeSpecs.rvcDecompEval`.
   - Exact control-signal correspondence (`Bao1xCtrlExpect`) for every RV32IM + `FENCE`/`FENCE.I`
     + `ECALL`/`EBREAK` instruction class directly on `DecodeSpecs.rv32DecodeEval`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

/-! ## 0. Shared BitVec, Register, and Immediate Extraction Helpers -/

private theorem bv32_extract31_eq_ofBool_msb (x : BitVec 32) :
    x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
  rw [bv1_extract_eq_ofBool, BitVec.msb_eq_getLsbD_last]

public theorem bv_extract_extract {w s1 len1 s2 len2 : Nat} (x : BitVec w)
    (h : s2 + len2 ≤ len1) :
    (x.extractLsb' s1 len1).extractLsb' s2 len2 = x.extractLsb' (s1 + s2) len2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : s2 + i < len1 := by omega
  have h2 : s1 + (s2 + i) = s1 + s2 + i := by omega
  simp [hi, h1, h2]

private theorem bv_sext_64_setWidth_32 {w : Nat} (x : BitVec w) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega]

private theorem reg_beq_x0 (r : Reg) : (r == .x0) = decide (r = .x0) := by
  cases r <;> rfl

private theorem reg_ofBitVec5_eq_x0_iff (r : BitVec 5) :
    Reg.ofBitVec5 r = .x0 ↔ r = 0#5 := by
  constructor
  · intro h
    have hto := congrArg Reg.toBitVec5 h
    rw [Reg.toBitVec5_ofBitVec5] at hto
    exact hto
  · intro h; subst h; rfl

public theorem reg_ofBitVec5_bne_x0 (r : BitVec 5) :
    (Reg.ofBitVec5 r != .x0) = (r != 0#5) := by
  simp only [bne, reg_beq_x0]
  by_cases h : r = 0#5
  · subst h; rfl
  · have h' : Reg.ofBitVec5 r ≠ .x0 := fun heq => h ((reg_ofBitVec5_eq_x0_iff r).mp heq)
    simp only [decide_eq_false h', beq_false_of_ne h]

/-- Immediate extraction agreement: Bao1x `AluBranchShift.immI/S/B/U/J` on `w[31:7]` match
`Kraken.RISCV.rvImmI/S/B/U/J w` projected to 32 bits identically. -/
public theorem imm_extract_eq_kraken (w : BitVec 32) :
    let instHi := w.extractLsb' 7 25
    (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp =
      (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32 ∧
    (AluBranchShift.immS (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp =
      (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32 ∧
    (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp =
      (Kraken.RISCV.rvImmB w).toBitVec.setWidth 32 ∧
    (AluBranchShift.immU (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp =
      ((Kraken.RISCV.rvImmU w).toBitVec.setWidth 32) <<< 12 ∧
    (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp =
      (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32 := by
  dsimp only [AluBranchShift.immI, AluBranchShift.immS, AluBranchShift.immB,
    AluBranchShift.immU, AluBranchShift.immJ,
    Kraken.RISCV.rvImmI, Kraken.RISCV.rvImmS, Kraken.RISCV.rvImmB,
    Kraken.RISCV.rvImmU, Kraken.RISCV.rvImmJ,
    QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [Int64.toBitVec_ofBitVec, bv_sext_64_setWidth_32]
  have he1 : (w.extractLsb' 7 25).extractLsb' 13 12 = w.extractLsb' 20 12 :=
    bv_extract_extract w (by decide)
  have he2 : (w.extractLsb' 7 25).extractLsb' 18 7 = w.extractLsb' 25 7 :=
    bv_extract_extract w (by decide)
  have he3 : (w.extractLsb' 7 25).extractLsb' 0 5 = w.extractLsb' 7 5 :=
    bv_extract_extract w (by decide)
  have he4 : (w.extractLsb' 7 25).extractLsb' 5 20 = w.extractLsb' 12 20 :=
    bv_extract_extract w (by decide)
  have heB0 : (w.extractLsb' 7 25).extractLsb' 24 1 = w.extractLsb' 31 1 :=
    bv_extract_extract w (by decide)
  have heB1 : (w.extractLsb' 7 25).extractLsb' 0 1 = w.extractLsb' 7 1 :=
    bv_extract_extract w (by decide)
  have heB2 : (w.extractLsb' 7 25).extractLsb' 18 6 = w.extractLsb' 25 6 :=
    bv_extract_extract w (by decide)
  have heB3 : (w.extractLsb' 7 25).extractLsb' 1 4 = w.extractLsb' 8 4 :=
    bv_extract_extract w (by decide)
  have heJ1 : (w.extractLsb' 7 25).extractLsb' 5 8 = w.extractLsb' 12 8 :=
    bv_extract_extract w (by decide)
  have heJ2 : (w.extractLsb' 7 25).extractLsb' 13 1 = w.extractLsb' 20 1 :=
    bv_extract_extract w (by decide)
  have heJ3 : (w.extractLsb' 7 25).extractLsb' 14 10 = w.extractLsb' 21 10 :=
    bv_extract_extract w (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he1]
  · rw [he2, he3]; rfl
  · -- immB
    rw [heB0, heB1, heB2, heB3]; rfl
  · -- immU
    rw [he4]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hnat : (Int64.ofNat (w.extractLsb' 12 20).toNat).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (w.extractLsb' 12 20).toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hnat]
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_zero,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h12 : i < 12
    · simp [h12]
    · have hlt20 : i - 12 < 20 := by omega
      simp only [h12, ↓reduceIte, hlt20, decide_true, Bool.true_and, decide_false, Bool.not_false]
      change w.getLsbD (12 + (i - 12)) =
        (BitVec.ofNat 32 (w.extractLsb' 12 20).toNat).getLsbD (i - 12)
      rw [BitVec.getLsbD_ofNat]
      have hlt32 : i - 12 < 32 := by omega
      simp only [hlt32, decide_true, Bool.true_and]
      change w.getLsbD (12 + (i - 12)) = (w.extractLsb' 12 20).getLsbD (i - 12)
      simp [hlt20]
  · -- immJ
    rw [heB0, heJ1, heJ2, heJ3]; rfl

/-! ## 1. Complete Signed & Unsigned RV32M `DIV`/`REM` & `MUL` Agreement -/

/-- **Complete Signed & Unsigned RV32M Divider Theorem (`div_rv32m_signed_complete`):**
Closes the M3-4 coverage gap in `DatapathIsaSpecs.div_rv32m_spec`: for ALL `a b : BitVec 32`,
Bao1x's live `MulDiv.divSigns` → 32-iteration `MulDiv.divStep` → `MulDiv.divPost` (`divRun`)
agrees bit-for-bit with `Kraken.RISCV.rvDiv`, `rvRem`, `rvDivu`, and `rvRemu` — covering all
4 sign quadrants, divide-by-zero, and signed `INT_MIN / -1` overflow. -/
public theorem div_rv32m_signed_complete (a b : BitVec 32) :
    divRun 0#1 1#1 a b = rvDiv a b ∧
    divRun 1#1 1#1 a b = rvRem a b ∧
    divRun 0#1 0#1 a b = rvDivu a b ∧
    divRun 1#1 0#1 a b = rvRemu a b := by
  have hBase := div_rv32m_spec a b
  have hMin : BitVec.intMin 32 = 0x80000000#32 := by decide
  have hAll : BitVec.allOnes 32 = 0xFFFFFFFF#32 := by decide
  have hNegNz : ∀ x : BitVec 32, x ≠ 0#32 → -x ≠ 0#32 := by
    intro x hx hneg
    apply hx
    have := congrArg Neg.neg hneg
    simpa using this
  have hNotAdd : ∀ x : BitVec 32, ~~~x + 1#32 = -x := by
    intro x; exact (BitVec.neg_eq_not_add x).symm
  have hDivSigns : ∀ (isRem : BitVec 1),
      (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, isRem, 1#1, isRem, 1#1, 1#1, a, b,
          ()) : DivRegsIn.qtype.interp))).interp =
      (let rs1Neg := 1#1 &&& (a.extractLsb' 31 1 &&& 1#1)
       let rs2Neg := b.extractLsb' 31 1 &&& 1#1
       let rs1Abs := if rs1Neg != 0#1 then -a else a
       let rs2Abs := if rs2Neg != 0#1 then -b else b
       let divZeroOk :=
         BitVec.ofBool ((BitVec.ofBool (b == 0#32) &&& (1#1 &&&
           BitVec.ofBool (isRem == 0#1))) == 0#1)
       let needRev := (rs1Neg ^^^ (rs2Neg &&& BitVec.ofBool (isRem == 0#1))) &&& divZeroOk
       (rs1Abs, rs2Abs, needRev, ())) := fun _ => rfl
  have hDivPost : ∀ (rev isRem : BitVec 1) (rem quot : BitVec 32),
      (divPost (var := QType.interp) (fn := QType.interpFn)
        (.const rev) (.const isRem) (.const rem) (.const quot)).interp =
      (let r := if isRem != 0#1 then rem else quot
       if rev != 0#1 then ~~~r + 1#32 else r) := fun _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- DIV (signed quotient)
    unfold rvDiv
    rw [hMin, hAll]
    by_cases hb0 : b = 0#32
    · subst hb0
      simpa using hBase.2.2.1
    · have hb0F : (b == 0#32) = false := beq_false_of_ne hb0
      by_cases hovf : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
      · rcases hovf with ⟨rfl, rfl⟩
        simpa using hBase.2.2.2.2.1
      · have hovfF : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = false := by
          cases h1 : (a == 0x80000000#32) <;> cases h2 : (b == 0xFFFFFFFF#32) <;> simp
          exact hovf ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
        simp only [hb0F, hovfF, Bool.false_eq_true, ↓reduceIte]
        unfold divRun
        rw [hDivSigns 0#1, hDivPost]
        simp only [bv32_extract31_eq_ofBool_msb, bv1_one_and, bv1_and_one, hb0F,
          show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_ofBool_false,
          bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        dsimp only [BitVec.sdiv]
        cases ha : a.msb <;> cases hb : b.msb
        · have h32 := (div_32iter_spec a b).1 hb0
          simp [h32.2]
        · have h32 := (div_32iter_spec a (-b)).1 (hNegNz b hb0)
          simp [h32.2, hNotAdd]
        · have h32 := (div_32iter_spec (-a) b).1 hb0
          simp [h32.2, hNotAdd]
        · have h32 := (div_32iter_spec (-a) (-b)).1 (hNegNz b hb0)
          simp [h32.2]
  · -- REM (signed remainder)
    unfold rvRem
    rw [hMin, hAll]
    by_cases hb0 : b = 0#32
    · subst hb0
      simpa using hBase.2.2.2.1
    · have hb0F : (b == 0#32) = false := beq_false_of_ne hb0
      by_cases hovf : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
      · rcases hovf with ⟨rfl, rfl⟩
        simpa using hBase.2.2.2.2.2
      · have hovfF : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = false := by
          cases h1 : (a == 0x80000000#32) <;> cases h2 : (b == 0xFFFFFFFF#32) <;> simp
          exact hovf ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
        simp only [hb0F, hovfF, Bool.false_eq_true, ↓reduceIte]
        unfold divRun
        rw [hDivSigns 1#1, hDivPost]
        simp only [bv32_extract31_eq_ofBool_msb, bv1_one_and, bv1_and_one, hb0F,
          show (1#1 == 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
          bv1_ofBool_true, bv1_ofBool_false, bv1_and_zero, bv1_xor_zero,
          bv1_one_ne_zero, ↓reduceIte]
        dsimp only [BitVec.srem]
        cases ha : a.msb <;> cases hb : b.msb
        · have h32 := (div_32iter_spec a b).1 hb0
          simp [h32.1]
        · have h32 := (div_32iter_spec a (-b)).1 (hNegNz b hb0)
          simp [h32.1]
        · have h32 := (div_32iter_spec (-a) b).1 hb0
          simp [h32.1, hNotAdd]
        · have h32 := (div_32iter_spec (-a) (-b)).1 (hNegNz b hb0)
          simp [h32.1, hNotAdd]
  · -- DIVU (unsigned quotient)
    unfold rvDivu
    rw [hBase.1, hAll]
    by_cases hb0 : b = 0#32
    · subst hb0; simp
    · simp [hb0, beq_false_of_ne hb0]
  · -- REMU (unsigned remainder)
    unfold rvRemu
    rw [hBase.2.1]
    by_cases hb0 : b = 0#32
    · subst hb0; simp
    · simp [hb0, beq_false_of_ne hb0]

/-- **RV32M 3-Stage Multiplier Agreement (`mul_3stage_eq_kraken_rv32m`):**
Bao1x's live 3-stage 4-lane Karatsuba multiplier (`mul3StageEval`) matches `Kraken.RISCV`
`MUL`, `MULH`, `MULHSU`, and `MULHU` for ALL `a b : BitVec 32`. -/
public theorem mul_3stage_eq_kraken_rv32m (a b : BitVec 32) :
    mul3StageEval .mul a b = a * b ∧
    mul3StageEval .mulh a b = rvMulh a b ∧
    mul3StageEval .mulhsu a b = rvMulhsu a b ∧
    mul3StageEval .mulhu a b = rvMulhu a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_3stage_spec .mul a b]
    dsimp only [rv32mMulSpec]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  · rw [mul_3stage_spec .mulh a b]; rfl
  · rw [mul_3stage_spec .mulhsu a b]; rfl
  · rw [mul_3stage_spec .mulhu a b]; rfl

/-! ## 2. Instruction Decode Agreement
(`bao1x_decode_legal_of_kraken`, `bao1x_decode_ctrl_of_kraken`) -/

public theorem ite_eq_some_iff {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c <;> simp_all

/-- **Decode Legality Agreement (`bao1x_decode_legal_of_kraken`):**
Every 32-bit word accepted by `Kraken.RISCV.decode32 .RV32` is accepted by Bao1x's live
Quartz hardware decoder (`DecodeSpecs.rv32LegalEval w = 1#1`). -/
public theorem bao1x_decode_legal_of_kraken (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hdec : Kraken.RISCV.decode32 .RV32 w = some ins) :
    DecodeSpecs.rv32LegalEval w = 1#1 := by
  rw [DecodeSpecs.rv32Legal_eq_isa]
  by_cases hcf : w = 0x0000500f#32
  · right; subst hcf; decide
  left
  unfold Kraken.RISCV.decode32 at hdec
  dsimp only [Kraken.RISCV.rvOpcode, Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7,
    Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2, Kraken.RISCV.rvRd] at hdec
  unfold Rv32DecodeRef.Rv32IsaLegal Rv32DecodeRef.isFence Rv32DecodeRef.isFenceI
  dsimp only
  -- LUI
  rcases ite_eq_some_iff hdec with ⟨h, _⟩ | ⟨_, hdec⟩
  · have h' := beq_iff_eq.mp h; rw [h']; simp [Kraken.RISCV.opLui, Rv32DecodeRef.opLui]
  -- AUIPC
  rcases ite_eq_some_iff hdec with ⟨h, _⟩ | ⟨_, hdec⟩
  · have h' := beq_iff_eq.mp h; rw [h']; simp [Kraken.RISCV.opAuipc, Rv32DecodeRef.opAuipc]
  -- JAL
  rcases ite_eq_some_iff hdec with ⟨h, _⟩ | ⟨_, hdec⟩
  · have h' := beq_iff_eq.mp h; rw [h']; simp [Kraken.RISCV.opJal, Rv32DecodeRef.opJal]
  -- JALR
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · rcases ite_eq_some_iff h with ⟨hf3, _⟩ | ⟨_, hnone⟩
    · have hop' := beq_iff_eq.mp hop; have hf3' := beq_iff_eq.mp hf3
      rw [hop', hf3']; simp [Kraken.RISCV.opJalr, Rv32DecodeRef.opJalr]
    · cases hnone
  -- BRANCH
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeBranch at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    have hf3 : w.extractLsb' 12 3 ≠ 2#3 ∧ w.extractLsb' 12 3 ≠ 3#3 := by
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hf] at h ⊢
    rw [hop']; simp [Kraken.RISCV.opBranch, Rv32DecodeRef.opBranch, hf3.1, hf3.2]
  -- LOAD
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeLoad at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    have hf3 : (w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 1#3 ||
        w.extractLsb' 12 3 == 2#3 || w.extractLsb' 12 3 == 4#3 ||
        w.extractLsb' 12 3 == 5#3) = true := by
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hf] at h ⊢
    rw [hop']; simp [Kraken.RISCV.opLoad, Rv32DecodeRef.opLoad, hf3]
  -- STORE
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeStore at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    have hf3 : (w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 1#3 ||
        w.extractLsb' 12 3 == 2#3) = true := by
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp [hf] at h ⊢
    rw [hop']; simp [Kraken.RISCV.opStore, Rv32DecodeRef.opStore, hf3]
  -- OP-IMM
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeOpImm at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
    have hf : (w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 2#3 ||
        w.extractLsb' 12 3 == 3#3 || w.extractLsb' 12 3 == 4#3 ||
        w.extractLsb' 12 3 == 6#3 || w.extractLsb' 12 3 == 7#3 ||
        (w.extractLsb' 12 3 == 1#3 && w.extractLsb' 25 7 == 0#7) ||
        (w.extractLsb' 12 3 == 5#3 &&
          (w.extractLsb' 25 7 == 0#7 || w.extractLsb' 25 7 == 0b0100000#7))) = true := by
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf] at h ⊢
      · rfl
      · by_cases h7 : w.extractLsb' 25 7 = 0#7
        · simp [h7]
        · simp [h7] at h
      · rfl
      · rfl
      · rfl
      · by_cases h7a : w.extractLsb' 25 7 = 0#7
        · simp [h7a]
        · by_cases h7b : w.extractLsb' 25 7 = 0b0100000#7
          · simp [h7b]
          · simp [h7a, h7b] at h
      · rfl
      · rfl
    rw [hop']; simp [Kraken.RISCV.opImm, Rv32DecodeRef.opImm, hf]
  -- OP-IMM-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- OP-REG
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeOpReg at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
    rcases ite_eq_some_iff h with ⟨hf7, _⟩ | ⟨_, h⟩
    · have hf7' := beq_iff_eq.mp hf7
      rw [hop', hf7']; simp [Kraken.RISCV.opReg, Rv32DecodeRef.opReg]
    · rcases ite_eq_some_iff h with ⟨hf7, h3⟩ | ⟨_, h⟩
      · have hf7' := beq_iff_eq.mp hf7
        have hf3 : (w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 5#3) = true := by
          rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
            simp [hf] at h3 ⊢
        rw [hop', hf7']; simp [Kraken.RISCV.opReg, Rv32DecodeRef.opReg, hf3]
      · rcases ite_eq_some_iff h with ⟨hf7, _⟩ | ⟨_, hnone⟩
        · have hf7' := beq_iff_eq.mp hf7
          rw [hop', hf7']; simp [Kraken.RISCV.opReg, Rv32DecodeRef.opReg]
        · cases hnone
  -- OP-REG-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- MISC-MEM (FENCE / FENCE.I)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeMiscMem at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases ite_eq_some_iff h with ⟨hf3, _⟩ | ⟨_, h⟩
    · have hf3' := beq_iff_eq.mp hf3
      rw [hop', hf3']; simp [Kraken.RISCV.opMiscMem, Rv32DecodeRef.opMiscMem]
    · rcases ite_eq_some_iff h with ⟨hf3, _⟩ | ⟨_, h⟩
      · have hf3' := beq_iff_eq.mp hf3
        rw [hop', hf3']; simp [Kraken.RISCV.opMiscMem, Rv32DecodeRef.opMiscMem]
      · rcases ite_eq_some_iff h with ⟨hw, _⟩ | ⟨_, hnone⟩
        · exact absurd (beq_iff_eq.mp hw) hcf
        · cases hnone
  -- AMO (LR.W / SC.W / AMO*.W)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeAmo at h
    dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs2] at h
    rcases ite_eq_some_iff h with ⟨hf3, h⟩ | ⟨_, hnone⟩
    · have hf3' := beq_iff_eq.mp hf3
      rcases ite_eq_some_iff h with ⟨hf5, h⟩ | ⟨_, h⟩
      · rcases ite_eq_some_iff h with ⟨hrs2, _⟩ | ⟨_, hnone⟩
        · have hf5' := beq_iff_eq.mp hf5; have hrs2' := beq_iff_eq.mp hrs2
          rw [hop', hf3', hf5', hrs2']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
        · cases hnone
      · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
        · have hf5' := beq_iff_eq.mp hf5
          rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
        · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
          · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
          · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
            · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
            · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
              · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
              · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
                · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
                  · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                  · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
                    · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                    · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
                      · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                      · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, h⟩
                        · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                        · rcases ite_eq_some_iff h with ⟨hf5, _⟩ | ⟨_, hnone⟩
                          · have hf5' := beq_iff_eq.mp hf5; rw [hop', hf3', hf5']; simp [Kraken.RISCV.opAmo, Rv32DecodeRef.opAmo]
                          · cases hnone
    · cases hnone
  -- SYSTEM (ECALL / EBREAK / MRET / WFI / Zicsr)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hnone⟩
  · have hop' := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeSystem at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases ite_eq_some_iff h with ⟨_, h⟩ | ⟨hf3ne, h⟩
    · rcases ite_eq_some_iff h with ⟨hw, _⟩ | ⟨_, h⟩
      · have hweq : w = 0x00000073#32 := beq_iff_eq.mp hw
        subst hweq; decide
      · rcases ite_eq_some_iff h with ⟨hw, _⟩ | ⟨_, h⟩
        · have hweq : w = 0x00100073#32 := beq_iff_eq.mp hw
          subst hweq; decide
        · rcases ite_eq_some_iff h with ⟨hw, _⟩ | ⟨_, h⟩
          · have hweq : w = 0x30200073#32 := beq_iff_eq.mp hw
            subst hweq; decide
          · rcases ite_eq_some_iff h with ⟨hw, _⟩ | ⟨_, hnone⟩
            · have hweq : w = 0x10500073#32 := beq_iff_eq.mp hw
              subst hweq; decide
            · cases hnone
    · have hf3 : w.extractLsb' 12 3 ≠ 0#3 ∧ w.extractLsb' 12 3 ≠ 4#3 := by
        rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          simp [hf] at hf3ne h ⊢
      rw [hop']; simp [Kraken.RISCV.opSystem, Rv32DecodeRef.opSystem, hf3.1, hf3.2]
  · cases hnone

/-- **RV32C Decompressor Agreement (`bao1x_rvcDecomp_of_kraken`):**
Every 16-bit RV32C halfword accepted by `Kraken.RISCV.expandRvc .RV32` expands identically
under Bao1x's live `DecodeSpecs.rvcDecompEval` and produces a Bao1x-legal 32-bit word. -/
public theorem bao1x_rvcDecomp_of_kraken (c : BitVec 16) (w : BitVec 32)
    (hexp : Kraken.RISCV.expandRvc .RV32 c = some w) :
    DecodeSpecs.rvcDecompEval c = w ∧ DecodeSpecs.rv32LegalEval w = 1#1 := by
  have hExpEq : ∀ h : Kraken.RISCV.rvcLegal c = true,
      Kraken.RISCV.expandRvc .RV32 c = some (Rv32DecodeRef.rv32ExpandSpec c) := by
    intro h
    unfold Kraken.RISCV.expandRvc
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  cases hleg : Kraken.RISCV.rvcLegal c
  · unfold Kraken.RISCV.expandRvc at hexp
    simp [hleg] at hexp
  · rw [hExpEq hleg] at hexp
    injection hexp with hweq
    subst hweq
    cases hRef : Rv32DecodeRef.rvcLegal c
    · -- Only difference between Kraken.rvcLegal and Rv32DecodeRef.rvcLegal is C.LUI x0, nzimm ≠ 0.
      have hLuiX0 : c.extractLsb' 0 2 = 1#2 ∧ c.extractLsb' 13 3 = 3#3 ∧
          c.extractLsb' 7 5 = 0#5 := by
        unfold Kraken.RISCV.rvcLegal at hleg
        unfold Rv32DecodeRef.rvcLegal at hRef
        rcases bv2_cases (c.extractLsb' 0 2) with hq | hq | hq | hq <;>
          simp only [hq] at hleg hRef
        · rcases bv3_cases (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
            simp_all
        · rcases bv3_cases (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
            simp_all
        · rcases bv3_cases (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
            simp_all
        · simp_all
      have hEq : DecodeSpecs.rvcDecompEval c = Rv32DecodeRef.rv32ExpandSpec c := by
        unfold DecodeSpecs.rvcDecompEval rvcDecompBody Rv32DecodeRef.rv32ExpandSpec
        dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
          Rv32DecodeRef.encU]
        simp only [bv1_ofBool_ne_zero, hLuiX0.1, hLuiX0.2.1, hLuiX0.2.2]
        simp
      have hOp : (Rv32DecodeRef.rv32ExpandSpec c).extractLsb' 0 7 = Rv32DecodeRef.opLui := by
        unfold Rv32DecodeRef.rv32ExpandSpec Rv32DecodeRef.encU
        simp only [hLuiX0.1, hLuiX0.2.1, hLuiX0.2.2, beq_self_eq_true, ↓reduceIte,
          show (1#2 == 0#2) = false by decide, show (3#3 == 0#3) = false by decide,
          show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
          show (0#5 == 2#5) = false by decide, Bool.false_eq_true]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
          Bool.true_and, Nat.zero_add, show i < 5 + 7 by omega, ↓reduceIte]
      refine ⟨hEq, ?_⟩
      rw [DecodeSpecs.rv32Legal_eq_isa]
      left
      unfold Rv32DecodeRef.Rv32IsaLegal
      simp [hOp]
    · have hSpec := DecodeSpecs.rvcDecomp_eq_expandSpec c hRef
      exact ⟨hSpec.1, hSpec.1 ▸ hSpec.2⟩

/-- Expected Bao1x `Rv32DecodedRec` control signals for every RV32IM + `FENCE`/`FENCE.I` +
`ECALL`/`EBREAK` instruction class produced by `Kraken.RISCV.decode32 .RV32`. -/
@[expose] public def Bao1xCtrlExpect (w : BitVec 32) (op : Kraken.RISCV.Operation)
    (d : Rv32DecodedRec) : Prop :=
  let c := d.ctrl
  let common : Prop :=
    d.legal = 1#1 ∧
    c.isCsr = (match op with
      | .CSRRW .. | .CSRRS .. | .CSRRC .. | .CSRRWI .. | .CSRRSI .. | .CSRRCI .. => 1#1
      | _ => 0#1) ∧
    c.isAes = 0#1 ∧
    c.isSfenceVma = 0#1 ∧ c.isSfenceVma2 = 0#1 ∧
    c.memMgmt = (match op with | .CFLUSH_D_L1 => 1#1 | _ => 0#1) ∧
    c.doEbreak = 0#1
  common ∧
  match op with
  | .LUI rd _ =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .imu ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 1#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .AUIPC rd _ =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .imu ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .JAL rd _ =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .pcInc ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .jal ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .JALR rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .pcInc ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .jalr ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .BEQ _ _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 0#1 ∧ c.branchCtrl = .b ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .BNE _ _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 1#1 ∧ c.branchCtrl = .b ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .BLT _ _ _ | .BGE _ _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 0#1 ∧ c.branchCtrl = .b ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .BLTU _ _ _ | .BGEU _ _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 1#1 ∧ c.branchCtrl = .b ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .LB rd _ | .LH rd _ | .LW rd _ | .LBU rd _ | .LHU rd _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧
    c.memEn = 1#1 ∧ c.memWr = 0#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 0#1 ∧ c.envCtrl = .none
  | .SB _ _ | .SH _ _ | .SW _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .ims ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧
    c.memEn = 1#1 ∧ c.memWr = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 0#1 ∧ c.envCtrl = .none
  | .ADDI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLTI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 0#1 ∧ c.aluCtrl = .sltSltu ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLTIU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 1#1 ∧ c.aluCtrl = .sltSltu ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .XORI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .xorOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .ORI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .orOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .ANDI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .andOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLLI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .sll ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SRLI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .srl ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SRAI rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .sra ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .ADD rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SUB rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLL rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .sll ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLT rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 0#1 ∧ c.aluCtrl = .sltSltu ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SLTU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = 1#1 ∧ c.aluCtrl = .sltSltu ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .XOR rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .xorOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SRL rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .srl ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .SRA rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .sra ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .OR rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .orOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .AND rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.aluCtrl = .bitwise ∧ c.aluBwCtrl = .andOp ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none
  | .MUL rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 1#1 ∧ c.isDiv = 0#1 ∧ MulOp.ofQ (w.extractLsb' 12 2) = .mul ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .MULH rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 1#1 ∧ c.isDiv = 0#1 ∧ MulOp.ofQ (w.extractLsb' 12 2) = .mulh ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .MULHSU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 1#1 ∧ c.isDiv = 0#1 ∧ MulOp.ofQ (w.extractLsb' 12 2) = .mulhsu ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .MULHU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 1#1 ∧ c.isDiv = 0#1 ∧ MulOp.ofQ (w.extractLsb' 12 2) = .mulhu ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .DIV rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 1#1 ∧
    c.isRs1Signed = 1#1 ∧ c.isRs2Signed = 1#1 ∧ w.extractLsb' 13 1 = 0#1 ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .DIVU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 1#1 ∧
    c.isRs1Signed = 0#1 ∧ c.isRs2Signed = 0#1 ∧ w.extractLsb' 13 1 = 0#1 ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .REM rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 1#1 ∧
    c.isRs1Signed = 1#1 ∧ c.isRs2Signed = 1#1 ∧ w.extractLsb' 13 1 = 1#1 ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .REMU rd _ _ =>
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (rd != .x0) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 1#1 ∧
    c.isRs1Signed = 0#1 ∧ c.isRs2Signed = 0#1 ∧ w.extractLsb' 13 1 = 1#1 ∧
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .FENCE _ _ =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none ∧
    DecodeSpecs.isFenceI w = 0#1
  | .FENCE_I =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none ∧
    DecodeSpecs.isFenceI w = 1#1
  | .ECALL =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .ecall
  | .EBREAK =>
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .ebreak
  | .MRET =>
    c.memEn = 0#1 ∧ c.envCtrl = .xret
  | .WFI =>
    c.memEn = 0#1 ∧ c.envCtrl = .wfi
  | .CFLUSH_D_L1 =>
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .CSRRW .. | .CSRRS .. | .CSRRC .. | .CSRRWI .. | .CSRRSI .. | .CSRRCI .. =>
    c.memEn = 0#1 ∧ c.envCtrl = .none
  | .LR_W .. | .SC_W .. =>
    c.memEn = 1#1 ∧ c.memLrsc = 1#1 ∧ c.memAmo = 0#1 ∧ c.envCtrl = .none
  | .AMO_W .. =>
    c.memEn = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 1#1 ∧ c.envCtrl = .none
  | _ => False

private theorem bv32_beq_const_false_of_op_ne (w c : BitVec 32)
    (h : w.extractLsb' 0 7 ≠ c.extractLsb' 0 7) : (w == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq; subst heq; exact h rfl

private theorem bv32_bit_of_extract7 {w : BitVec 32} {f7 : BitVec 7}
    (h : w.extractLsb' 25 7 = f7) (k : Nat) (hk : k < 7) :
    w.extractLsb' (25 + k) 1 = f7.extractLsb' k 1 := by
  rw [← h]
  exact (bv_extract_extract w (s1 := 25) (len1 := 7) (s2 := k) (len2 := 1) (by omega)).symm

private theorem bv32_bit_of_extract3 {w : BitVec 32} {f3 : BitVec 3}
    (h : w.extractLsb' 12 3 = f3) (k : Nat) (hk : k < 3) :
    w.extractLsb' (12 + k) 1 = f3.extractLsb' k 1 := by
  rw [← h]
  exact (bv_extract_extract w (s1 := 12) (len1 := 3) (s2 := k) (len2 := 1) (by omega)).symm

private theorem bv32_extract28_of_f7 {w : BitVec 32} {f7 : BitVec 7}
    (h : w.extractLsb' 25 7 = f7) :
    w.extractLsb' 28 2 = f7.extractLsb' 3 2 := by
  rw [← h]
  exact (bv_extract_extract w (s1 := 25) (len1 := 7) (s2 := 3) (len2 := 2) (by decide)).symm

private theorem bv32_extract12_2_of_f3 {w : BitVec 32} {f3 : BitVec 3}
    (h : w.extractLsb' 12 3 = f3) :
    w.extractLsb' 12 2 = f3.extractLsb' 0 2 := by
  rw [← h]
  exact (bv_extract_extract w (s1 := 12) (len1 := 3) (s2 := 0) (len2 := 2) (by decide)).symm

private theorem bv32_not_sys_consts (w : BitVec 32) (hop : w.extractLsb' 0 7 ≠ Decode.opSystem) :
    (w == 0x00000073#32) = false ∧ (w == 0x00100073#32) = false ∧
    (w == 0x30200073#32) = false ∧ (w == 0x10200073#32) = false ∧
    (w == 0x10500073#32) = false :=
  ⟨bv32_beq_const_false_of_op_ne w 0x00000073#32 hop,
   bv32_beq_const_false_of_op_ne w 0x00100073#32 hop,
   bv32_beq_const_false_of_op_ne w 0x30200073#32 hop,
   bv32_beq_const_false_of_op_ne w 0x10200073#32 hop,
   bv32_beq_const_false_of_op_ne w 0x10500073#32 hop⟩

private def mkOneHotClass : Nat → Rv32Class.interp
  | 0  => (1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 1  => (0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 2  => (0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 3  => (0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 4  => (0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 6  => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 7  => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 8  => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 9  => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 11 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 12 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 13 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 14 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 15 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  | 20 => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, ())
  | _  => (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1,
      0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())

private theorem classify_of_op_f3_f7 (w : BitVec 32)
    (hop : w.extractLsb' 0 7 ≠ Decode.opSystem) :
    (w.extractLsb' 0 7 = Decode.opLui → rv32ClassifyEval w = mkOneHotClass 11) ∧
    (w.extractLsb' 0 7 = Decode.opAuipc → rv32ClassifyEval w = mkOneHotClass 12) ∧
    (w.extractLsb' 0 7 = Decode.opJal → rv32ClassifyEval w = mkOneHotClass 13) ∧
    (w.extractLsb' 0 7 = Decode.opJalr → w.extractLsb' 12 3 = 0#3 →
      rv32ClassifyEval w = mkOneHotClass 14) ∧
    (w.extractLsb' 0 7 = Decode.opBranch →
      (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 1#3 ∨ w.extractLsb' 12 3 = 4#3 ∨
       w.extractLsb' 12 3 = 5#3 ∨ w.extractLsb' 12 3 = 6#3 ∨ w.extractLsb' 12 3 = 7#3) →
      rv32ClassifyEval w = mkOneHotClass 15) ∧
    (w.extractLsb' 0 7 = Decode.opLoad →
      (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 1#3 ∨ w.extractLsb' 12 3 = 2#3 ∨
       w.extractLsb' 12 3 = 4#3 ∨ w.extractLsb' 12 3 = 5#3) →
      rv32ClassifyEval w = mkOneHotClass 0) ∧
    (w.extractLsb' 0 7 = Decode.opStore →
      (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 1#3 ∨ w.extractLsb' 12 3 = 2#3) →
      rv32ClassifyEval w = mkOneHotClass 1) ∧
    (w.extractLsb' 0 7 = Decode.opImm →
      (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 2#3 ∨ w.extractLsb' 12 3 = 3#3 ∨
       w.extractLsb' 12 3 = 4#3 ∨ w.extractLsb' 12 3 = 6#3 ∨ w.extractLsb' 12 3 = 7#3 ∨
       (w.extractLsb' 12 3 = 1#3 ∧ w.extractLsb' 25 7 = 0#7) ∨
       (w.extractLsb' 12 3 = 5#3 ∧ (w.extractLsb' 25 7 = 0#7 ∨ w.extractLsb' 25 7 = 0b0100000#7))) →
      rv32ClassifyEval w = mkOneHotClass 2) ∧
    (w.extractLsb' 0 7 = Decode.opReg →
      (w.extractLsb' 25 7 = 0#7 ∨
       (w.extractLsb' 25 7 = 0b0100000#7 ∧
        (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 5#3))) →
      rv32ClassifyEval w = mkOneHotClass 3) ∧
    (w.extractLsb' 0 7 = Decode.opReg → w.extractLsb' 25 7 = 1#7 →
      rv32ClassifyEval w = mkOneHotClass 4) ∧
    (w.extractLsb' 0 7 = Decode.opMiscMem →
      (w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 1#3) →
      rv32ClassifyEval w = mkOneHotClass 20) := by
  have ⟨hEc, hEb, hMr, hSr, hWf⟩ := bv32_not_sys_consts w hop
  unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
    QExpr.btrue, QExpr.bfalse, mkOneHotClass]
  simp only [hEc, hEb, hMr, hSr, hWf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h]
    simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
      Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h; rw [h]
    simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
      Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h; rw [h]
    simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
      Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h1 h2; rw [h1, h2]
    simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
      Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h1 h2
    rcases h2 with h | h | h | h | h | h <;>
      (rw [h1, h];
       simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
         Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
         Decode.opBranch, Decode.opMiscMem]; rfl)
  · intro h1 h2
    rcases h2 with h | h | h | h | h <;>
      (rw [h1, h];
       simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
         Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
         Decode.opBranch, Decode.opMiscMem]; rfl)
  · intro h1 h2
    rcases h2 with h | h | h <;>
      (rw [h1, h];
       simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
         Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
         Decode.opBranch, Decode.opMiscMem]; rfl)
  · intro h1 h2
    rcases h2 with h | h | h | h | h | h | ⟨h, h7⟩ | ⟨h, h7 | h7⟩ <;>
      first
      | (rw [h1, h];
         simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
           Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
           Decode.opBranch, Decode.opMiscMem]; rfl)
      | (rw [h1, h, h7];
         simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
           Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
           Decode.opBranch, Decode.opMiscMem]; rfl)
  · intro h1 h2
    rcases h2 with h7 | ⟨h7, h3 | h3⟩
    · have h28 := bv32_extract28_of_f7 h7
      rw [h1, h7, h28]
      simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
        Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
        Decode.opBranch, Decode.opMiscMem]; rfl
    · have h25 := bv32_bit_of_extract7 h7 0 (by decide)
      rw [h1, h7, h3, h25]
      simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
        Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
        Decode.opBranch, Decode.opMiscMem]; rfl
    · have h25 := bv32_bit_of_extract7 h7 0 (by decide)
      rw [h1, h7, h3, h25]
      simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
        Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
        Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h1 h7
    have h28 := bv32_extract28_of_f7 h7
    rw [h1, h7, h28]
    simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
      Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem]; rfl
  · intro h1 h2
    rcases h2 with h | h <;>
      (rw [h1, h];
       simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
         Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
         Decode.opBranch, Decode.opMiscMem]; rfl)

/-- Fast one-shot reduction of common `ctrlOfEval` fields for any one-hot class `idx`. -/
private theorem ctrlOf_oneHot_common (w : BitVec 32) (idx : Nat)
    (hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
            idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 ∨ idx = 20) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass idx))
    let c := d.ctrl
    d.legal = 1#1 ∧ c.isCsr = 0#1 ∧ c.isAes = 0#1 ∧
    c.isSfenceVma = 0#1 ∧ c.isSfenceVma2 = 0#1 ∧ c.memMgmt = 0#1 ∧ c.doEbreak = 0#1 ∧
    c.envCtrl = .none := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ctrlOf_lui (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 11))
    let c := d.ctrl
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .imu ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 1#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_auipc (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 12))
    let c := d.ctrl
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .imu ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_jal (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 13))
    let c := d.ctrl
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .pcInc ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .jal ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_jalr (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 14))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .pcInc ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .jalr ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_branch (w : BitVec 32) (f3 : BitVec 3) (hf : w.extractLsb' 12 3 = f3) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 15))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 1#1 ∧
    c.srcLessUns = ((BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) &&& f3.extractLsb' 0 1) |||
      f3.extractLsb' 1 1) ∧
    c.branchCtrl = .b ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
  subst f3
  dsimp only [Src1Ctrl.toQ, Src2Ctrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_load (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 0))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧
    c.memEn = 1#1 ∧ c.memWr = 0#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_store (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 1))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = 0#1 ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .ims ∧ c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.aluCtrl = .addSub ∧ c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧
    c.memEn = 1#1 ∧ c.memWr = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    Src1Ctrl.toQ, Src2Ctrl.toQ, AluCtrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_opi (w : BitVec 32) (f3 : BitVec 3) (b30 : BitVec 1)
    (hf : w.extractLsb' 12 3 = f3) (hb : w.extractLsb' 30 1 = b30) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 2))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .imi ∧ c.src2ForceZero = 0#1 ∧
    c.srcUseSubLess = f3.extractLsb' 1 1 ∧
    c.srcLessUns = (BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) &&& f3.extractLsb' 0 1) ∧
    c.aluCtrl = AluCtrl.ofQ
      (if f3.extractLsb' 2 1 != 0#1 then AluCtrl.bitwise.toQ
       else if f3.extractLsb' 1 1 != 0#1 then AluCtrl.sltSltu.toQ
       else AluCtrl.addSub.toQ) ∧
    c.aluBwCtrl = AluBitwiseCtrl.ofQ
      (if f3.extractLsb' 0 1 != 0#1 then AluBitwiseCtrl.andOp.toQ
       else if f3.extractLsb' 1 1 != 0#1 then AluBitwiseCtrl.orOp.toQ
       else AluBitwiseCtrl.xorOp.toQ) ∧
    c.branchCtrl = .inc ∧
    c.shiftCtrl = ShiftCtrl.ofQ
      (if f3 == 1#3 then ShiftCtrl.sll.toQ
       else if f3 == 5#3 then (if b30 != 0#1 then ShiftCtrl.sra.toQ else ShiftCtrl.srl.toQ)
       else ShiftCtrl.disable.toQ) ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
  subst f3; subst b30
  dsimp only [Src1Ctrl.toQ, Src2Ctrl.toQ, BranchCtrl.toQ]
  simp only [quartz_simp, bne, beq_self_eq_true, Bool.not_true, Bool.not_not,
    Bool.false_eq_true, ↓reduceIte]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_opr (w : BitVec 32) (f3 : BitVec 3) (b30 : BitVec 1)
    (hf : w.extractLsb' 12 3 = f3) (hb : w.extractLsb' 30 1 = b30) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 3))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.srcUseSubLess = (b30 ||| f3.extractLsb' 1 1) ∧
    c.srcLessUns = (BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) &&& f3.extractLsb' 0 1) ∧
    c.aluCtrl = AluCtrl.ofQ
      (if f3.extractLsb' 2 1 != 0#1 then AluCtrl.bitwise.toQ
       else if f3.extractLsb' 1 1 != 0#1 then AluCtrl.sltSltu.toQ
       else AluCtrl.addSub.toQ) ∧
    c.aluBwCtrl = AluBitwiseCtrl.ofQ
      (if f3.extractLsb' 0 1 != 0#1 then AluBitwiseCtrl.andOp.toQ
       else if f3.extractLsb' 1 1 != 0#1 then AluBitwiseCtrl.orOp.toQ
       else AluBitwiseCtrl.xorOp.toQ) ∧
    c.branchCtrl = .inc ∧
    c.shiftCtrl = ShiftCtrl.ofQ
      (if f3 == 1#3 then ShiftCtrl.sll.toQ
       else if f3 == 5#3 then (if b30 != 0#1 then ShiftCtrl.sra.toQ else ShiftCtrl.srl.toQ)
       else ShiftCtrl.disable.toQ) ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
  subst f3; subst b30
  dsimp only [Src1Ctrl.toQ, Src2Ctrl.toQ, BranchCtrl.toQ]
  simp only [quartz_simp, bne, beq_self_eq_true, Bool.not_true, Bool.not_not,
    Bool.false_eq_true, ↓reduceIte]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_m (w : BitVec 32) (f3 : BitVec 3) (hf : w.extractLsb' 12 3 = f3) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 4))
    let c := d.ctrl
    d.rs1Use = 1#1 ∧ d.rs2Use = 1#1 ∧ c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧
    c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .rs2 ∧ c.src2ForceZero = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = BitVec.ofBool (f3.extractLsb' 2 1 == 0#1) ∧
    c.isDiv = f3.extractLsb' 2 1 ∧
    c.isRs1Signed = BitVec.ofBool (f3.extractLsb' 0 1 == 0#1) ∧
    c.isRs2Signed = BitVec.ofBool (f3.extractLsb' 0 1 == 0#1) ∧
    c.memEn = 0#1 := by
  have hb12 := bv32_bit_of_extract3 hf 0 (by decide)
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
  rw [hf, hb12]
  dsimp only [Src1Ctrl.toQ, Src2Ctrl.toQ, BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp, bne]
  repeat (first | constructor | rfl | trivial)

private theorem ctrlOf_fence (w : BitVec 32) :
    let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 20))
    let c := d.ctrl
    d.rs1Use = 0#1 ∧ d.rs2Use = 0#1 ∧ c.rfWe = 0#1 ∧
    c.branchCtrl = .inc ∧ c.shiftCtrl = .disable ∧
    c.isMul = 0#1 ∧ c.isDiv = 0#1 ∧ c.memEn = 0#1 := by
  dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
    DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse,
    BranchCtrl.toQ, ShiftCtrl.toQ]
  simp only [quartz_simp]
  repeat (first | constructor | rfl | trivial)

private theorem bao1x_decode_ctrl_opImm (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hop' : w.extractLsb' 0 7 = Decode.opImm)
    (h : Kraken.RISCV.decodeOpImm .RV32 w = some ins) :
    Bao1xCtrlExpect w ins.op
      (Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w (rv32ClassifyEval w))) := by
  unfold Kraken.RISCV.decodeOpImm at h
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
  rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#3 == 0#3) = false by decide, show (1#3 == 2#3) = false by decide,
      show (1#3 == 3#3) = false by decide, show (1#3 == 4#3) = false by decide,
      show (1#3 == 6#3) = false by decide, show (1#3 == 7#3) = false by decide,
      show (2#3 == 0#3) = false by decide, show (3#3 == 0#3) = false by decide,
      show (3#3 == 2#3) = false by decide, show (4#3 == 0#3) = false by decide,
      show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
      show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
      show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
      show (5#3 == 4#3) = false by decide, show (5#3 == 6#3) = false by decide,
      show (5#3 == 7#3) = false by decide, show (6#3 == 0#3) = false by decide,
      show (6#3 == 2#3) = false by decide, show (6#3 == 3#3) = false by decide,
      show (6#3 == 4#3) = false by decide, show (7#3 == 0#3) = false by decide,
      show (7#3 == 2#3) = false by decide, show (7#3 == 3#3) = false by decide,
      show (7#3 == 4#3) = false by decide, show (7#3 == 6#3) = false by decide] at h
  · -- ADDI
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · -- SLLI
    rcases ite_eq_some_iff h with ⟨hf7, hins⟩ | ⟨_, hnone⟩
    · have hf7' : w.extractLsb' 25 7 = 0#7 := beq_iff_eq.mp hf7
      cases hins
      have hcls :=
        (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf, hf7'])
      rw [hcls]
      have hcom := ctrlOf_oneHot_common w 2 (by simp)
      have hspec := ctrlOf_opi w _ _ hf rfl
      dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · cases hnone
  · -- SLTI
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · -- SLTIU
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · -- XORI
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · -- SRLI / SRAI
    rcases ite_eq_some_iff h with ⟨hf7, hins⟩ | ⟨_, h⟩
    · have hf7' : w.extractLsb' 25 7 = 0#7 := beq_iff_eq.mp hf7
      have hb30 := bv32_bit_of_extract7 hf7' 5 (by decide)
      cases hins
      have hcls :=
        (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf, hf7'])
      rw [hcls]
      have hcom := ctrlOf_oneHot_common w 2 (by simp)
      have hspec := ctrlOf_opi w _ _ hf hb30
      dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · rcases ite_eq_some_iff h with ⟨hf7, hins⟩ | ⟨_, hnone⟩
      · have hf7' : w.extractLsb' 25 7 = 0b0100000#7 := beq_iff_eq.mp hf7
        have hb30 := bv32_bit_of_extract7 hf7' 5 (by decide)
        cases hins
        have hcls :=
          (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop'
            (by simp [hf, hf7'])
        rw [hcls]
        have hcom := ctrlOf_oneHot_common w 2 (by simp)
        have hspec := ctrlOf_opi w _ _ hf hb30
        dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
        exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
          hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
          hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
      · cases hnone
  · -- ORI
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · -- ANDI
    cases h
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.1 hop' (by simp [hf])
    rw [hcls]
    have hcom := ctrlOf_oneHot_common w 2 (by simp)
    have hspec := ctrlOf_opi w _ _ hf rfl
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩

private theorem bao1x_decode_ctrl_opReg (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hop' : w.extractLsb' 0 7 = Decode.opReg)
    (h : Kraken.RISCV.decodeOpReg w = some ins) :
    Bao1xCtrlExpect w ins.op
      (Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w (rv32ClassifyEval w))) := by
  unfold Kraken.RISCV.decodeOpReg at h
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7] at h
  rcases ite_eq_some_iff h with ⟨hf7, h3⟩ | ⟨_, h⟩
  · -- f7 = 0#7: ADD, SLL, SLT, SLTU, XOR, SRL, OR, AND
    have hf7' : w.extractLsb' 25 7 = 0#7 := beq_iff_eq.mp hf7
    have hb30 := bv32_bit_of_extract7 hf7' 5 (by decide)
    have hcls :=
      (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.1 hop' (Or.inl hf7')
    rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      (simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
        show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
        show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
        show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
        show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
        show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
        show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
        show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
        show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
        show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
        show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
        show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
        show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
        show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at h3;
       cases h3; rw [hcls];
       have hcom := ctrlOf_oneHot_common w 3 (by simp);
       have hspec := ctrlOf_opr w _ _ hf hb30;
       dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0])
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  · rcases ite_eq_some_iff h with ⟨hf7, h3⟩ | ⟨_, h⟩
    · -- f7 = 0b0100000#7: SUB, SRA
      have hf7' : w.extractLsb' 25 7 = 0b0100000#7 := beq_iff_eq.mp hf7
      have hb30 := bv32_bit_of_extract7 hf7' 5 (by decide)
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (1#3 == 0#3) = false by decide, show (1#3 == 5#3) = false by decide,
          show (2#3 == 0#3) = false by decide, show (2#3 == 5#3) = false by decide,
          show (3#3 == 0#3) = false by decide, show (3#3 == 5#3) = false by decide,
          show (4#3 == 0#3) = false by decide, show (4#3 == 5#3) = false by decide,
          show (5#3 == 0#3) = false by decide, show (6#3 == 0#3) = false by decide,
          show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
          show (7#3 == 5#3) = false by decide] at h3
      all_goals cases h3
      · -- SUB
        have hcls :=
          (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.1 hop'
            (Or.inr ⟨hf7', Or.inl hf⟩)
        rw [hcls]
        have hcom := ctrlOf_oneHot_common w 3 (by simp)
        have hspec := ctrlOf_opr w _ _ hf hb30
        dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
        exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
          hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
          hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
      · -- SRA
        have hcls :=
          (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.1 hop'
            (Or.inr ⟨hf7', Or.inr hf⟩)
        rw [hcls]
        have hcom := ctrlOf_oneHot_common w 3 (by simp)
        have hspec := ctrlOf_opr w _ _ hf hb30
        dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
        exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
          hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
          hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · rcases ite_eq_some_iff h with ⟨hf7, h3⟩ | ⟨_, hnone⟩
      · -- f7 = 1#7: MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU
        have hf7' : w.extractLsb' 25 7 = 1#7 := beq_iff_eq.mp hf7
        have hcls :=
          (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.2.1 hop' hf7'
        rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          (simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
            show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
            show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
            show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
            show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
            show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
            show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
            show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
            show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
            show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
            show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
            show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
            show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
            show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at h3;
           cases h3;
           have hb13 := bv32_bit_of_extract3 hf 1 (by decide);
           have hmul2 := bv32_extract12_2_of_f3 hf;
           rw [hcls];
           have hcom := ctrlOf_oneHot_common w 4 (by simp);
           have hspec := ctrlOf_m w _ hf;
           dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0])
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, by rw [hmul2]; rfl,
            hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, by rw [hmul2]; rfl,
            hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, by rw [hmul2]; rfl,
            hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, by rw [hmul2]; rfl,
            hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.2.2.2.1, hb13, hspec.2.2.2.2.2.2.2.2.2.2.2.2,
            hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.2.2.2.1, hb13, hspec.2.2.2.2.2.2.2.2.2.2.2.2,
            hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.2.2.2.1, hb13, hspec.2.2.2.2.2.2.2.2.2.2.2.2,
            hcom.2.2.2.2.2.2.2⟩
        · exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
            hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
            hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.2.2.2.1, hb13, hspec.2.2.2.2.2.2.2.2.2.2.2.2,
            hcom.2.2.2.2.2.2.2⟩
      · cases hnone

private theorem bao1x_decode_ctrl_amo (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hop' : w.extractLsb' 0 7 = Decode.opAmo)
    (h : Kraken.RISCV.decodeAmo w = some ins) :
    Bao1xCtrlExpect w ins.op
      (Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w (rv32ClassifyEval w))) := by
  have ⟨hEc, hEb, hMr, hSr, hWf⟩ := bv32_not_sys_consts w (by rw [hop']; decide)
  unfold Kraken.RISCV.decodeAmo at h
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs2] at h
  rcases ite_eq_some_iff h with ⟨hf3, h⟩ | ⟨_, hnone⟩
  · have hf3' : w.extractLsb' 12 3 = 2#3 := beq_iff_eq.mp hf3
    have hctrlLrsc : ∀ idx, idx = 6 ∨ idx = 7 →
        let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass idx))
        let c := d.ctrl
        (d.legal = 1#1 ∧ c.isCsr = 0#1 ∧ c.isAes = 0#1 ∧ c.isSfenceVma = 0#1 ∧
          c.isSfenceVma2 = 0#1 ∧ c.memMgmt = 0#1 ∧ c.doEbreak = 0#1) ∧
        c.memEn = 1#1 ∧ c.memLrsc = 1#1 ∧ c.memAmo = 0#1 ∧ c.envCtrl = .none := by
      intro idx hidx
      rcases hidx with rfl | rfl <;>
      · dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
          QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
          QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
          Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
          DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
        simp only [quartz_simp]
        repeat first | constructor | exact trivial | exact rfl
    have hctrlAmo :
        let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 8))
        let c := d.ctrl
        (d.legal = 1#1 ∧ c.isCsr = 0#1 ∧ c.isAes = 0#1 ∧ c.isSfenceVma = 0#1 ∧
          c.isSfenceVma2 = 0#1 ∧ c.memMgmt = 0#1 ∧ c.doEbreak = 0#1) ∧
        c.memEn = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 1#1 ∧ c.envCtrl = .none := by
      dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
        Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
        DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
      simp only [quartz_simp]
      repeat first | constructor | exact trivial | exact rfl
    rcases ite_eq_some_iff h with ⟨hf5, h⟩ | ⟨_, h⟩
    · rcases ite_eq_some_iff h with ⟨hrs2, hins⟩ | ⟨_, hnone⟩
      · have hf5' := beq_iff_eq.mp hf5; have hrs2' := beq_iff_eq.mp hrs2
        cases hins
        have hcls : rv32ClassifyEval w = mkOneHotClass 6 := by
          unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
          dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
            QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
            LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
            QExpr.btrue, QExpr.bfalse, mkOneHotClass]
          simp only [hEc, hEb, hMr, hSr, hWf]
          rw [hop', hf3', hf5', hrs2']
          simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
            Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
            Decode.opBranch, Decode.opMiscMem]; rfl
        rw [hcls]; exact hctrlLrsc 6 (Or.inl rfl)
      · cases hnone
    · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
      · have hf5' := beq_iff_eq.mp hf5; cases hins
        have hcls : rv32ClassifyEval w = mkOneHotClass 7 := by
          unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
          dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
            QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
            LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
            QExpr.btrue, QExpr.bfalse, mkOneHotClass]
          simp only [hEc, hEb, hMr, hSr, hWf]
          rw [hop', hf3', hf5']
          simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg, Decode.opAmo,
            Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
            Decode.opBranch, Decode.opMiscMem]; rfl
        rw [hcls]; exact hctrlLrsc 7 (Or.inr rfl)
      · have hclsAmo : ∀ f5,
            (f5 = 0#5 ∨ f5 = 1#5 ∨ f5 = 4#5 ∨ f5 = 8#5 ∨ f5 = 12#5 ∨
             f5 = 16#5 ∨ f5 = 20#5 ∨ f5 = 24#5 ∨ f5 = 28#5) →
            w.extractLsb' 27 5 = f5 → rv32ClassifyEval w = mkOneHotClass 8 := by
          intro f5 hf5s hf5eq
          unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
          dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
            QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
            LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
            QExpr.btrue, QExpr.bfalse, mkOneHotClass]
          simp only [hEc, hEb, hMr, hSr, hWf]
          rcases hf5s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rw [hop', hf3', hf5eq]; simp [Decode.opLoad, Decode.opStore, Decode.opImm,
              Decode.opReg, Decode.opAmo, Decode.opSystem, Decode.opLui, Decode.opAuipc,
              Decode.opJal, Decode.opJalr, Decode.opBranch, Decode.opMiscMem]; rfl)
        rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
        · cases hins; rw [hclsAmo _ (Or.inr (Or.inl rfl)) (beq_iff_eq.mp hf5)]; exact hctrlAmo
        · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
          · cases hins; rw [hclsAmo _ (Or.inl rfl) (beq_iff_eq.mp hf5)]; exact hctrlAmo
          · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
            · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inl rfl))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
            · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
              · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
              · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
                · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
                · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
                  · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
                  · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
                    · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
                    · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, h⟩
                      · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
                      · rcases ite_eq_some_iff h with ⟨hf5, hins⟩ | ⟨_, hnone⟩
                        · cases hins; rw [hclsAmo _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) (beq_iff_eq.mp hf5)]; exact hctrlAmo
                        · cases hnone
  · cases hnone

private theorem bao1x_decode_ctrl_system (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hop' : w.extractLsb' 0 7 = Decode.opSystem)
    (h : Kraken.RISCV.decodeSystem w = some ins) :
    Bao1xCtrlExpect w ins.op
      (Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w (rv32ClassifyEval w))) := by
  unfold Kraken.RISCV.decodeSystem at h
  dsimp only [Kraken.RISCV.rvFunct3] at h
  rcases ite_eq_some_iff h with ⟨_, h⟩ | ⟨hf3ne, h⟩
  · rcases ite_eq_some_iff h with ⟨hw, hins⟩ | ⟨_, h⟩
    · have hweq : w = 0x00000073#32 := beq_iff_eq.mp hw
      cases hins; subst hweq
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases ite_eq_some_iff h with ⟨hw, hins⟩ | ⟨_, h⟩
      · have hweq : w = 0x00100073#32 := beq_iff_eq.mp hw
        cases hins; subst hweq
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases ite_eq_some_iff h with ⟨hw, hins⟩ | ⟨_, h⟩
        · have hweq : w = 0x30200073#32 := beq_iff_eq.mp hw
          cases hins; subst hweq
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · rcases ite_eq_some_iff h with ⟨hw, hins⟩ | ⟨_, hnone⟩
          · have hweq : w = 0x10500073#32 := beq_iff_eq.mp hw
            cases hins; subst hweq
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · cases hnone
  · have hctrlCsr :
        let d := Rv32DecodedRec.ofQ (ctrlOfEval w (mkOneHotClass 9))
        let c := d.ctrl
        (d.legal = 1#1 ∧ c.isCsr = 1#1 ∧ c.isAes = 0#1 ∧ c.isSfenceVma = 0#1 ∧
          c.isSfenceVma2 = 0#1 ∧ c.memMgmt = 0#1 ∧ c.doEbreak = 0#1) ∧
        c.memEn = 0#1 ∧ c.envCtrl = .none := by
      dsimp only [ctrlOfEval, ctrlOf, mkOneHotClass, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
        Decode.Rv32Class, Rv32ClassRec.qtype, Rv32Decoded, Rv32DecodedRec.qtype,
        DecodedCtrl, DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse]
      simp only [quartz_simp]
      repeat first | constructor | exact trivial | exact rfl
    have hclsOfF3 : ∀ f3 : BitVec 3,
        (f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) →
        w.extractLsb' 12 3 = f3 → rv32ClassifyEval w = mkOneHotClass 9 := by
      intro f3 hf3s hf3eq
      have hne0 : w.extractLsb' 12 3 ≠ 0#3 := by
        rw [hf3eq]; rcases hf3s with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneConst : (w == 0x00000073#32) = false ∧ (w == 0x00100073#32) = false ∧
          (w == 0x30200073#32) = false ∧ (w == 0x10200073#32) = false ∧
          (w == 0x10500073#32) = false := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          (rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact hne0 rfl)
      unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
      dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
        LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
        QExpr.btrue, QExpr.bfalse, mkOneHotClass]
      simp only [hneConst.1, hneConst.2.1, hneConst.2.2.1, hneConst.2.2.2.1, hneConst.2.2.2.2]
      rcases hf3s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hop', hf3eq]; simp [Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg,
          Decode.opAmo, Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal,
          Decode.opJalr, Decode.opBranch, Decode.opMiscMem]; rfl)
    rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
    · cases hins; rw [hclsOfF3 1#3 (Or.inl rfl) (beq_iff_eq.mp hf3)]; exact hctrlCsr
    · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
      · cases hins; rw [hclsOfF3 2#3 (Or.inr (Or.inl rfl)) (beq_iff_eq.mp hf3)]; exact hctrlCsr
      · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
        · cases hins; rw [hclsOfF3 3#3 (Or.inr (Or.inr (Or.inl rfl))) (beq_iff_eq.mp hf3)]; exact hctrlCsr
        · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
          · cases hins; rw [hclsOfF3 5#3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (beq_iff_eq.mp hf3)]; exact hctrlCsr
          · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
            · cases hins; rw [hclsOfF3 6#3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (beq_iff_eq.mp hf3)]; exact hctrlCsr
            · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, hnone⟩
              · cases hins; rw [hclsOfF3 7#3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (beq_iff_eq.mp hf3)]; exact hctrlCsr
              · cases hnone

/-- **Instruction Control Decode Agreement (`bao1x_decode_ctrl_of_kraken`):**
For every 32-bit word `w` decoded by `Kraken.RISCV.decode32 .RV32 w = some ins`, Bao1x's live
hardware decoder `DecodeSpecs.rv32DecodeEval w` emits the exact expected control signals
(`Bao1xCtrlExpect`) for every RV32IM + `FENCE`/`FENCE.I` + `ECALL`/`EBREAK` instruction class. -/
public theorem bao1x_decode_ctrl_of_kraken (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hdec : Kraken.RISCV.decode32 .RV32 w = some ins) :
    Bao1xCtrlExpect w ins.op (Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)) := by
  have hleg : DecodeSpecs.rv32LegalEval w = 1#1 := bao1x_decode_legal_of_kraken w ins hdec
  rw [DecodeSpecs.rv32Decode_legal_eq_ctrlOf_full w hleg]
  unfold Kraken.RISCV.decode32 at hdec
  dsimp only [Kraken.RISCV.rvOpcode, Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7,
    Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2, Kraken.RISCV.rvRd] at hdec
  -- 1. LUI
  rcases ite_eq_some_iff hdec with ⟨hop, hins⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opLui := beq_iff_eq.mp hop
    have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).1 hop'
    injection hins with hins; subst hins; rw [hcls]
    have hcom := ctrlOf_oneHot_common w 11 (by simp)
    have hspec := ctrlOf_lui w
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  -- 2. AUIPC
  rcases ite_eq_some_iff hdec with ⟨hop, hins⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opAuipc := beq_iff_eq.mp hop
    have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.1 hop'
    injection hins with hins; subst hins; rw [hcls]
    have hcom := ctrlOf_oneHot_common w 12 (by simp)
    have hspec := ctrlOf_auipc w
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  -- 3. JAL
  rcases ite_eq_some_iff hdec with ⟨hop, hins⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opJal := beq_iff_eq.mp hop
    have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.1 hop'
    injection hins with hins; subst hins; rw [hcls]
    have hcom := ctrlOf_oneHot_common w 13 (by simp)
    have hspec := ctrlOf_jal w
    dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
    exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
      hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  -- 4. JALR
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opJalr := beq_iff_eq.mp hop
    rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, hnone⟩
    · have hf3' : w.extractLsb' 12 3 = 0#3 := beq_iff_eq.mp hf3
      have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.1 hop' hf3'
      injection hins with hins; subst hins; rw [hcls]
      have hcom := ctrlOf_oneHot_common w 14 (by simp)
      have hspec := ctrlOf_jalr w
      dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
    · cases hnone
  -- 5. BRANCH
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opBranch := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeBranch at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
        show (2#3 == 1#3) = false by decide, show (2#3 == 4#3) = false by decide,
        show (2#3 == 5#3) = false by decide, show (2#3 == 6#3) = false by decide,
        show (2#3 == 7#3) = false by decide, show (3#3 == 0#3) = false by decide,
        show (3#3 == 1#3) = false by decide, show (3#3 == 4#3) = false by decide,
        show (3#3 == 5#3) = false by decide, show (3#3 == 6#3) = false by decide,
        show (3#3 == 7#3) = false by decide, show (4#3 == 0#3) = false by decide,
        show (4#3 == 1#3) = false by decide, show (5#3 == 0#3) = false by decide,
        show (5#3 == 1#3) = false by decide, show (5#3 == 4#3) = false by decide,
        show (6#3 == 0#3) = false by decide, show (6#3 == 1#3) = false by decide,
        show (6#3 == 4#3) = false by decide, show (6#3 == 5#3) = false by decide,
        show (7#3 == 0#3) = false by decide, show (7#3 == 1#3) = false by decide,
        show (7#3 == 4#3) = false by decide, show (7#3 == 5#3) = false by decide,
        show (7#3 == 6#3) = false by decide] at h
    all_goals cases h
    all_goals
      have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.1 hop' (by simp [hf])
      rw [hcls]
      have hcom := ctrlOf_oneHot_common w 15 (by simp)
      have hspec := ctrlOf_branch w _ hf
      dsimp only [Bao1xCtrlExpect]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2⟩
  -- 6. LOAD
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opLoad := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeLoad at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
        show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
        show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
        show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
        show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
        show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
        show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
        show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
        show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
        show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
        show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
        show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
        show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
        show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at h
    all_goals cases h
    all_goals
      have hcls := (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.1 hop' (by simp [hf])
      rw [hcls]
      have hcom := ctrlOf_oneHot_common w 0 (by simp)
      have hspec := ctrlOf_load w
      dsimp only [Bao1xCtrlExpect]; simp only [reg_ofBitVec5_bne_x0]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hcom.2.2.2.2.2.2.2⟩
  -- 7. STORE
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opStore := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeStore at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
        show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
        show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
        show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
        show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
        show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
        show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
        show (6#3 == 0#3) = false by decide, show (6#3 == 1#3) = false by decide,
        show (6#3 == 2#3) = false by decide, show (6#3 == 3#3) = false by decide,
        show (7#3 == 0#3) = false by decide, show (7#3 == 1#3) = false by decide,
        show (7#3 == 2#3) = false by decide, show (7#3 == 3#3) = false by decide] at h
    all_goals cases h
    all_goals
      have hcls :=
        (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.1 hop' (by simp [hf])
      rw [hcls]
      have hcom := ctrlOf_oneHot_common w 1 (by simp)
      have hspec := ctrlOf_store w
      dsimp only [Bao1xCtrlExpect]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hcom.2.2.2.2.2.2.2⟩
  -- 8. OP-IMM
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opImm := beq_iff_eq.mp hop
    exact bao1x_decode_ctrl_opImm w ins (beq_iff_eq.mp hop) h
  -- 9. OP-IMM-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- 10. OP-REG & RV32M
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opReg := beq_iff_eq.mp hop
    exact bao1x_decode_ctrl_opReg w ins (beq_iff_eq.mp hop) h
  -- 11. OP-REG-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- 12. MISC-MEM (FENCE / FENCE.I)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · have hop' : w.extractLsb' 0 7 = Decode.opMiscMem := beq_iff_eq.mp hop
    unfold Kraken.RISCV.decodeMiscMem at h
    dsimp only [Kraken.RISCV.rvFunct3] at h
    rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
    · have hf3' : w.extractLsb' 12 3 = 0#3 := beq_iff_eq.mp hf3
      have hcls :=
        (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.2.2 hop' (Or.inl hf3')
      have hb12 := bv32_bit_of_extract3 hf3' 0 (by decide)
      cases hins; rw [hcls]
      have hcom := ctrlOf_oneHot_common w 20 (by simp)
      have hspec := ctrlOf_fence w
      have hfi : DecodeSpecs.isFenceI w = 0#1 := by
        unfold DecodeSpecs.isFenceI Decode.isFenceI
        dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
        rw [hb12]; simp
      dsimp only [Bao1xCtrlExpect]
      exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2, hfi⟩
    · rcases ite_eq_some_iff h with ⟨hf3, hins⟩ | ⟨_, h⟩
      · have hf3' : w.extractLsb' 12 3 = 1#3 := beq_iff_eq.mp hf3
        have hcls :=
          (classify_of_op_f3_f7 w (by rw [hop']; decide)).2.2.2.2.2.2.2.2.2.2 hop' (Or.inr hf3')
        cases hins; rw [hcls]
        have hcom := ctrlOf_oneHot_common w 20 (by simp)
        have hspec := ctrlOf_fence w
        have hfi : DecodeSpecs.isFenceI w = 1#1 :=
          (DecodeSpecs.isFenceI_spec w hleg).mpr (by
            unfold Rv32DecodeRef.isFenceI; rw [hop', hf3']; rfl)
        dsimp only [Bao1xCtrlExpect]
        exact ⟨⟨hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
          hcom.2.2.2.2.2.2.1⟩, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
          hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2, hcom.2.2.2.2.2.2.2, hfi⟩
      · rcases ite_eq_some_iff h with ⟨hw, hins⟩ | ⟨_, hnone⟩
        · have hweq : w = 0x0000500f#32 := beq_iff_eq.mp hw
          cases hins; subst hweq
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · cases hnone
  -- 13. AMO (LR.W / SC.W / AMO*.W)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hdec⟩
  · exact bao1x_decode_ctrl_amo w ins (beq_iff_eq.mp hop) h
  -- 14. SYSTEM (ECALL / EBREAK / MRET / WFI / Zicsr)
  rcases ite_eq_some_iff hdec with ⟨hop, h⟩ | ⟨_, hnone⟩
  · exact bao1x_decode_ctrl_system w ins (beq_iff_eq.mp hop) h
  · cases hnone

/-! ## 3. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1x_decode_legal_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_decode_legal_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1x_rvcDecomp_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rvcDecomp_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1x_decode_ctrl_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_decode_ctrl_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.div_rv32m_signed_complete'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms div_rv32m_signed_complete

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.mul_3stage_eq_kraken_rv32m'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mul_3stage_eq_kraken_rv32m

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
