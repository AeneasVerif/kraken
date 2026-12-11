/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

@[expose] public section

/-!
# RV32I + RV32M + RV32A ISA Equivalence Proofs on Live CEC-Verified Quartz RTL
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs`)

Zero-sorry, zero-`native_decide`, zero-`bv_decide` (`<= std3`) proofs directly targeting the
live silicon-CEC-verified Quartz datapath modules:

1. **`AluBranchShift` (RV32I):**
   - `srcPlugin_less_spec`: under `useSub = 1#1 ∧ forceZero = 0#1`, `SrcOut.less` equals exact
     signed (`BitVec.slt`) or unsigned (`BitVec.ult`) `<` for all `src1 src2 : BitVec 32`.
   - `intAlu_eq_rv32i`: `ADD`, `SUB`, `SLT`, `SLTU`, `XOR`, `OR`, `AND` over all `BitVec 32`.
   - `branchUnit_eq_rv32i`: `BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`, `JAL`/`JALR`, `INC`,
     plus `branchDo = taken ^^^ pred` and exact `targetPcHi`.
2. **`MulDiv` (RV32M):**
   - `mul_3stage_eq_rv32m`: composing live `MulDiv`'s 4 explicit `16×16` lanes
     (`mulStage1Next`) → `mulStage2Next` (`low52`) → `qMulWbResult` (`mulWbResultCore`) equals
     exact RV32M `MUL`, `MULH`, `MULHSU`, `MULHU` for all `op : MulOp` and `a b : BitVec 32`.
   - `div_step_invariant`, `div_32iter_spec`, `div_rv32m_spec`: restoring-division loop
     invariant (`1 ≤ k ≤ 32`, `acc < rs2 ∨ rs2 = 0`), 32-iteration Euclidean quotient/remainder
     theorem, and exact `divSigns`/`divPost` RV32M semantics (incl. `x / 0` and `INT_MIN / -1`).
3. **`Lsu` (RV32A):**
   - `amoAlu_eq_rv32a`: exact match for all 9 RV32A AMO ops (`AMOSWAP`, `AMOADD`, `AMOXOR`,
     `AMOAND`, `AMOOR`, `AMOMIN`, `AMOMAX`, `AMOMINU`, `AMOMAXU`) on `Lsu.amoAluMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

/-! ## 1. `AluBranchShift` — RV32I `srcPlugin`, `intAlu`, `branchUnit` Equivalence -/

private theorem bv32_msb_extract (x : BitVec 32) :
    BitVec.extractLsb' 31 1 x = BitVec.ofBool (2 ^ 31 ≤ x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofBool]
  have hx := x.isLt
  by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega

private theorem bv32_slt_iff_nat (a b : BitVec 32) :
    a.slt b = true ↔
      (if 2 ^ 31 ≤ a.toNat then (a.toNat : Int) - 2 ^ 32 else (a.toNat : Int)) <
      (if 2 ^ 31 ≤ b.toNat then (b.toNat : Int) - 2 ^ 32 else (b.toNat : Int)) := by
  rw [BitVec.slt_iff_toInt_lt]
  have ha : a.toInt = if 2 ^ 31 ≤ a.toNat then (a.toNat : Int) - 2 ^ 32 else (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hb : b.toInt = if 2 ^ 31 ≤ b.toNat then (b.toNat : Int) - 2 ^ 32 else (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [ha, hb]

private theorem bv32_sub_msb_same_sign (s1 s2 : BitVec 32)
    (hSame : (2 ^ 31 ≤ s1.toNat) ↔ (2 ^ 31 ≤ s2.toNat)) :
    decide (2 ^ 31 ≤ (s1 - s2).toNat) = decide (s1.toNat < s2.toNat) := by
  have h1 := s1.isLt; have h2 := s2.isLt
  have hSub : (s1 - s2).toNat = (s1.toNat + (2 ^ 32 - s2.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  by_cases hLt : s1.toNat < s2.toNat
  · have hT : 2 ^ 31 ≤ (s1 - s2).toNat := by
      rw [hSub]; by_cases ha : 2 ^ 31 ≤ s1.toNat
      · have hb : 2 ^ 31 ≤ s2.toNat := hSame.mp ha; omega
      · have hb : ¬(2 ^ 31 ≤ s2.toNat) := fun h => ha (hSame.mpr h); omega
    rw [decide_eq_true hT, decide_eq_true hLt]
  · have hF : ¬(2 ^ 31 ≤ (s1 - s2).toNat) := by
      rw [hSub]; by_cases ha : 2 ^ 31 ≤ s1.toNat
      · have hb : 2 ^ 31 ≤ s2.toNat := hSame.mp ha; omega
      · have hb : ¬(2 ^ 31 ≤ s2.toNat) := fun h => ha (hSame.mpr h); omega
    rw [decide_eq_false hF, decide_eq_false hLt]

private theorem bv32_less_formula (s1 s2 : BitVec 32) (lessUns : BitVec 1) :
    (if BitVec.ofBool (BitVec.extractLsb' 31 1 s1 == BitVec.extractLsb' 31 1 s2) != 0#1
     then BitVec.extractLsb' 31 1 (s1 - s2)
     else if lessUns != 0#1 then BitVec.extractLsb' 31 1 s2
     else BitVec.extractLsb' 31 1 s1) =
    BitVec.ofBool (if lessUns == 1#1 then s1.ult s2 else s1.slt s2) := by
  rw [bv32_msb_extract s1, bv32_msb_extract s2, bv32_msb_extract (s1 - s2)]
  have h1 := s1.isLt; have h2 := s2.isLt
  rcases QType.bool_cases lessUns with rfl | rfl
  · have hSlt := bv32_slt_iff_nat s1 s2
    by_cases ha : 2 ^ 31 ≤ s1.toNat <;> by_cases hb : 2 ^ 31 ≤ s2.toNat
    · have hEq := bv32_sub_msb_same_sign s1 s2 ⟨fun _ => hb, fun _ => ha⟩
      simp only [ha, hb, decide_true, beq_self_eq_true, BitVec.ofBool_true, hEq]
      change BitVec.ofBool (decide (s1.toNat < s2.toNat)) = BitVec.ofBool (s1.slt s2)
      congr 1
      by_cases hLt : s1.toNat < s2.toNat
      · rw [decide_eq_true hLt, hSlt.mpr (by simp [ha, hb]; omega)]
      · rw [decide_eq_false hLt]
        cases hs : s1.slt s2
        · rfl
        · have := hSlt.mp hs; simp [ha, hb] at this; omega
    · have hYes : s1.slt s2 = true := hSlt.mpr (by simp [ha, hb]; omega)
      simp [ha, hb, hYes]
    · have hNo : s1.slt s2 = false := by
        cases hs : s1.slt s2
        · rfl
        · have := hSlt.mp hs; simp [ha, hb] at this; omega
      simp [ha, hb, hNo]
    · have hEq := bv32_sub_msb_same_sign s1 s2 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
      simp only [ha, hb, decide_false, beq_self_eq_true, BitVec.ofBool_true, hEq]
      change BitVec.ofBool (decide (s1.toNat < s2.toNat)) = BitVec.ofBool (s1.slt s2)
      congr 1
      by_cases hLt : s1.toNat < s2.toNat
      · rw [decide_eq_true hLt, hSlt.mpr (by simp [ha, hb]; omega)]
      · rw [decide_eq_false hLt]
        cases hs : s1.slt s2
        · rfl
        · have := hSlt.mp hs; simp [ha, hb] at this; omega
  · have hUlt : s1.ult s2 = decide (s1.toNat < s2.toNat) := rfl
    by_cases ha : 2 ^ 31 ≤ s1.toNat <;> by_cases hb : 2 ^ 31 ≤ s2.toNat
    · have hEq := bv32_sub_msb_same_sign s1 s2 ⟨fun _ => hb, fun _ => ha⟩
      simp only [ha, hb, decide_true, beq_self_eq_true, BitVec.ofBool_true, hEq, hUlt]
      rfl
    · have hNo : s1.ult s2 = false := by rw [hUlt, decide_eq_false (by omega)]
      simp [ha, hb, hNo]
    · have hYes : s1.ult s2 = true := by rw [hUlt, decide_eq_true (by omega)]
      simp [ha, hb, hYes]
    · have hEq := bv32_sub_msb_same_sign s1 s2 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
      simp only [ha, hb, decide_false, beq_self_eq_true, BitVec.ofBool_true, hEq, hUlt]
      rfl

/-- **Theorem 1 (`srcPlugin_less_spec`):** under `useSub = 1#1 ∧ forceZero = 0#1`,
`qSrcPlugin`'s `SrcOut.less` equals exact signed (`BitVec.slt`) or unsigned (`BitVec.ult`) `<`
for all 32-bit operands `src1`, `src2`. -/
theorem srcPlugin_less_spec
    (inp : SrcPluginIn.qtype.interp)
    (hSub : inp.2.2.2.2.2.2.2.2.2.1 = 1#1)
    (hNz  : inp.2.2.2.2.2.2.2.1 = 0#1) :
    let out := evalQFns srcPluginFn inp
    out.2.2.1 = out.1 - out.2.1 ∧
    out.2.2.2.1 = BitVec.ofBool (if inp.2.2.2.2.2.2.2.2.1 ==
      1#1 then out.1.ult out.2.1 else out.1.slt out.2.1) := by
  rcases inp with ⟨isRvc, rs1, rs2, pc, instHi, s1c, s2c, fz, lUns, uSub, ⟨⟩⟩
  change uSub = 1#1 at hSub
  change fz = 0#1 at hNz
  subst hSub hNz
  refine ⟨rfl, ?_⟩
  exact bv32_less_formula _ _ lUns

/-- **Theorem 2 (`intAlu_eq_rv32i`):** `qIntAlu` composed with `qSrcPlugin` (with `forceZero = 0#1`)
matches exact RV32I `ADD`, `SUB`, `SLT`, `SLTU`, `XOR`, `OR`, `AND` over all `BitVec 32`. -/
theorem intAlu_eq_rv32i
    (s1 s2 : BitVec 32) :
    let mkSrc (uSub lUns : BitVec 1) : SrcOut.qtype.interp :=
      evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns,
        uSub, ())
    evalQFns intAluFn (AluCtrl.addSub.toQ,  AluBitwiseCtrl.xorOp.toQ, mkSrc 0#1 0#1, ()) = s1 + s2 ∧
    evalQFns intAluFn (AluCtrl.addSub.toQ,  AluBitwiseCtrl.xorOp.toQ, mkSrc 1#1 0#1, ()) = s1 - s2 ∧
    evalQFns intAluFn (AluCtrl.sltSltu.toQ, AluBitwiseCtrl.xorOp.toQ, mkSrc 1#1 0#1,
      ()) = (if s1.slt s2 then 1#32 else 0#32) ∧
    evalQFns intAluFn (AluCtrl.sltSltu.toQ, AluBitwiseCtrl.xorOp.toQ, mkSrc 1#1 1#1,
      ()) = (if s1.ult s2 then 1#32 else 0#32) ∧
    evalQFns intAluFn (AluCtrl.bitwise.toQ, AluBitwiseCtrl.xorOp.toQ, mkSrc 0#1 0#1,
      ()) = (s1 ^^^ s2) ∧
    evalQFns intAluFn (AluCtrl.bitwise.toQ, AluBitwiseCtrl.orOp.toQ,  mkSrc 0#1 0#1,
      ()) = (s1 ||| s2) ∧
    evalQFns intAluFn (AluCtrl.bitwise.toQ, AluBitwiseCtrl.andOp.toQ, mkSrc 0#1 0#1,
      ()) = (s1 &&& s2) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · have hL : (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ,
    0#1, 0#1, 1#1, ())).2.2.2.1 =
        BitVec.ofBool (s1.slt s2) :=
      (srcPlugin_less_spec (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1,
        1#1, ()) rfl rfl).2
    change BitVec.zeroExtend 32 (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ,
      Src2Ctrl.rs2.toQ, 0#1, 0#1, 1#1, ())).2.2.2.1 = _
    rw [hL]; cases s1.slt s2 <;> decide
  · have hL : (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ,
    0#1, 1#1, 1#1, ())).2.2.2.1 =
        BitVec.ofBool (s1.ult s2) :=
      (srcPlugin_less_spec (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 1#1,
        1#1, ()) rfl rfl).2
    change BitVec.zeroExtend 32 (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ,
      Src2Ctrl.rs2.toQ, 0#1, 1#1, 1#1, ())).2.2.2.1 = _
    rw [hL]; cases s1.ult s2 <;> decide

/-- Exact RV32I branch condition for valid `funct3 ∈ {0,1,4,5,6,7}`. -/
def rv32iBranchTaken (f3 : BitVec 3) (s1 s2 : BitVec 32) : Bool :=
  match f3.toNat with
  | 0 => s1 == s2
  | 1 => s1 != s2
  | 4 => s1.slt s2
  | 5 => !s1.slt s2
  | 6 => s1.ult s2
  | 7 => !s1.ult s2
  | _ => false

/-- **Theorem 3 (`branchUnit_eq_rv32i`):** `qBranchUnit` matches exact RV32I `BEQ`/`BNE`/`BLT`/
`BGE`/`BLTU`/`BGEU`, `JAL`/`JALR`, and `INC`, with `branchDo = taken ^^^ pred` and exact target PC.
-/
theorem branchUnit_eq_rv32i
    (s1 s2 rs1 : BitVec 32) (pcHi : BitVec 31) (instHi : BitVec 25) (pred isRvc : BitVec 1) :
    let mkSrc (lUns : BitVec 1) : SrcOut.qtype.interp :=
      evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns,
        1#1, ())
    let f3 : BitVec 3 := BitVec.extractLsb' 5 3 instHi
    (evalQFns branchUnitFn (BranchCtrl.inc.toQ, pred, isRvc, rs1, pcHi, instHi, mkSrc 0#1,
      ())).1 = (0#1 ^^^ pred) ∧
    (evalQFns branchUnitFn (BranchCtrl.jal.toQ, pred, isRvc, rs1, pcHi, instHi, mkSrc 0#1,
      ())).1 = (1#1 ^^^ pred) ∧
    (evalQFns branchUnitFn (BranchCtrl.jalr.toQ, pred, isRvc, rs1, pcHi, instHi, mkSrc 0#1,
      ())).1 = (1#1 ^^^ pred) ∧
    (evalQFns branchUnitFn (BranchCtrl.jalr.toQ, pred, isRvc, rs1, pcHi, instHi, mkSrc 0#1,
      ())).2.1 =
      BitVec.extractLsb' 1 31 (rs1 + BitVec.signExtend 32 (BitVec.extractLsb' 13 12 instHi)) ∧
    (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3 →
      let lUns : BitVec 1 := BitVec.extractLsb' 1 1 f3
      (evalQFns branchUnitFn (BranchCtrl.b.toQ, pred, isRvc, rs1, pcHi, instHi, mkSrc lUns, ())).1 =
        (BitVec.ofBool (rv32iBranchTaken f3 s1 s2) ^^^ pred)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hf3
  have hSlt : (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ,
    0#1, 0#1, 1#1, ())).2.2.2.1 =
      BitVec.ofBool (s1.slt s2) :=
    (srcPlugin_less_spec (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1,
      1#1, ()) rfl rfl).2
  have hUlt : (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ,
    0#1, 1#1, 1#1, ())).2.2.2.1 =
      BitVec.ofBool (s1.ult s2) :=
    (srcPlugin_less_spec (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 1#1,
      1#1, ()) rfl rfl).2
  change
    ((if BitVec.ofBool (BitVec.extractLsb' 1 2 (BitVec.extractLsb' 5 3 instHi) == 0#2) != 0#1 then
        BitVec.ofBool (s1 == s2) ^^^ BitVec.extractLsb' 0 1 (BitVec.extractLsb' 5 3 instHi)
      else if BitVec.extractLsb' 2 1 (BitVec.extractLsb' 5 3 instHi) != 0#1 then
        (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
          BitVec.extractLsb' 1 1 (BitVec.extractLsb' 5 3 instHi), 1#1, ())).2.2.2.1 ^^^
        BitVec.extractLsb' 0 1 (BitVec.extractLsb' 5 3 instHi)
      else
        (evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
          BitVec.extractLsb' 1 1 (BitVec.extractLsb' 5 3 instHi), 1#1, ())).2.2.2.1) ^^^ pred) =
    (BitVec.ofBool (rv32iBranchTaken (BitVec.extractLsb' 5 3 instHi) s1 s2) ^^^ pred)
  rcases hf3 with h | h | h | h | h | h <;> rw [h]
  · simp only [rv32iBranchTaken]; cases (s1 == s2) <;> simp
  · simp only [rv32iBranchTaken, bne]; cases (s1 == s2) <;> simp
  · change ((evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
    0#1, 1#1, ())).2.2.2.1 ^^^ 0#1) ^^^ pred = _
    rw [hSlt]; simp only [rv32iBranchTaken]; cases s1.slt s2 <;> simp
  · change ((evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
    0#1, 1#1, ())).2.2.2.1 ^^^ 1#1) ^^^ pred = _
    rw [hSlt]; simp only [rv32iBranchTaken]; cases s1.slt s2 <;> simp
  · change ((evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
    1#1, 1#1, ())).2.2.2.1 ^^^ 0#1) ^^^ pred = _
    rw [hUlt]; simp only [rv32iBranchTaken]; cases s1.ult s2 <;> simp
  · change ((evalQFns srcPluginFn (0#1, s1, s2, 0#32, 0#25, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1,
    1#1, 1#1, ())).2.2.2.1 ^^^ 1#1) ^^^ pred = _
    rw [hUlt]; simp only [rv32iBranchTaken]; cases s1.ult s2 <;> simp

/-! ## 2. `MulDiv` — RV32M 3-Stage 4-Lane Multiply & Restoring Divide Equivalence -/

/-- **Theorem 4 (`mul_3stage_eq_rv32m`):** Composing live `MulDiv`'s 4 explicit `16×16` lanes
(`mulStage1Next`) → `mulStage2Next` (`low52`) → `qMulWbResult` (`mulWbResultCore`) with unstalled
pipeline (`memStuck = 0`, `wbStuck = 0`) equals exact RV32M `MUL`, `MULH`, `MULHSU`, `MULHU` for
ALL `op : MulOp` and ALL `a b : BitVec 32`. -/
theorem mul_3stage_eq_rv32m
    (op : MulOp) (a b : BitVec 32)
    (s1Init : MulStage1State.qtype.interp) (wbInit : MulWbState.qtype.interp) :
    let s1 := (mulStage1Next (var := QType.interp) (fn := QType.interpFn)
                (.const 0#1) (.const op.toQ) (.const a) (.const b) (.const s1Init)).interp
    let s2 := (mulStage2Next (var := QType.interp) (fn := QType.interpFn)
                (.const 0#1) (.const s1) (.const wbInit)).interp
    evalQFns mulWbResultFn (op.toQ, s2.1, s2.2.1, ()) = rv32mMulSpec op a b := by
  have hEq :
      (let s1 := (mulStage1Next (var := QType.interp) (fn := QType.interpFn)
                   (.const 0#1) (.const op.toQ) (.const a) (.const b) (.const s1Init)).interp
       let s2 := (mulStage2Next (var := QType.interp) (fn := QType.interpFn)
                   (.const 0#1) (.const s1) (.const wbInit)).interp
       evalQFns mulWbResultFn (op.toQ, s2.1, s2.2.1, ())) =
      mul3StageEval op a b := by
    cases op <;> rfl
  exact hEq.trans (mul_3stage_spec op a b)

/-- **Theorem 5a (`div_step_invariant`):** Under `1 ≤ counter ∧ counter ≤ 32` and
`acc.toNat < rs2.toNat ∨ rs2 = 0#32`, live `MulDiv.divStep` preserves the restoring-division
loop invariant and satisfies the exact Euclidean 1-bit shift-subtract equation:
- when `rs2 ≠ 0`: `2 * acc + msb = qBit * rs2 + acc'` and `acc' < rs2`,
- when `rs2 = 0 ∧ acc < 2^31` (holds on all 32 iterations from `acc = 0`):
  `qBit = 1#1` and `acc' = 2 * acc + msb`. -/
theorem div_step_invariant
    (counter : Nat) (hCnt : 1 ≤ counter ∧ counter ≤ 32)
    (rs2 acc : BitVec 32) (rs1Msb : BitVec 1)
    (hBound : acc.toNat < rs2.toNat ∨ rs2 = 0#32) :
    let (acc', qBit) := (divStep (var := QType.interp) (fn := QType.interpFn)
                          (.const rs2) (.const acc) (.const rs1Msb)).interp
    (acc'.toNat < rs2.toNat ∨ rs2 = 0#32) ∧
    (rs2 ≠ 0#32 → 2 * acc.toNat + rs1Msb.toNat = qBit.toNat * rs2.toNat + acc'.toNat) ∧
    (rs2 = 0#32 → acc.toNat < 2 ^ 31 → qBit = 1#1 ∧ acc'.toNat = 2 * acc.toNat + rs1Msb.toNat) := by
  have hAccEq : (divStep (var := QType.interp) (fn := QType.interpFn)
      (.const rs2) (.const acc) (.const rs1Msb)).interp.1 =
      divStepAccEval rs2 acc rs1Msb := rfl
  have hRem : ((acc ++ rs1Msb).cast (by decide : 32 + 1 = 33)) =
      BitVec.ofNat 33 (2 * acc.toNat + if rs1Msb != 0#1 then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have hLt : 2 * acc.toNat + (if rs1Msb != 0#1 then 1 else 0) < 2 ^ 33 := by
      have := acc.isLt; rcases QType.bool_cases rs1Msb with rfl | rfl <;> simp <;> omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    rcases QType.bool_cases rs1Msb with rfl | rfl
    · rw [BitVec.toNat_cast, BitVec.toNat_append, Nat.shiftLeft_eq]
      change (acc.toNat * 2 ^ 1 ||| 0) = 2 * acc.toNat + 0
      rw [Nat.or_zero, Nat.pow_one, Nat.mul_comm, Nat.add_zero]
    · rw [BitVec.toNat_cast, BitVec.toNat_append, Nat.shiftLeft_eq]
      change (acc.toNat * 2 ^ 1 ||| 1) = 2 * acc.toNat + 1
      have hOr := Nat.two_pow_add_eq_or_of_lt (a := acc.toNat) (i := 1) (b := 1) (by decide)
      rw [Nat.mul_comm acc.toNat (2 ^ 1), ← hOr, Nat.pow_one]
  have hQbEq : (divStep (var := QType.interp) (fn := QType.interpFn)
      (.const rs2) (.const acc) (.const rs1Msb)).interp.2 =
      BitVec.ofBool (divStepFn rs2 acc (rs1Msb != 0#1)).2 := by
    change BitVec.ofBool ((((acc ++
      rs1Msb).cast (by decide : 32 + 1 = 33) - rs2.setWidth 33).extractLsb' 32 1) == 0#1) = _
    rw [hRem]
    dsimp only [divStepFn]
    have hEx : ∀ v : BitVec 33,
      BitVec.ofBool (v.extractLsb' 32 1 == 0#1) = BitVec.ofBool (!v.getLsbD 32) := by
      intro v
      have h1 : v.extractLsb' 32 1 = BitVec.ofBool (v.getLsbD 32) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have : i = 0 := by omega
        subst this; simp
      rw [h1]; cases v.getLsbD 32 <;> decide
    exact hEx _
  have hBase := divStep_ref_invariant counter hCnt rs2 acc rs1Msb hBound
  dsimp only
  rw [hAccEq, hQbEq]
  refine ⟨hBase.2, ?_, ?_⟩
  · intro hNz
    have hEq := hBase.1 hNz
    cases hq : (divStepFn rs2 acc (rs1Msb != 0#1)).2 <;> simp [hq] at hEq ⊢ <;> omega
  · intro hZ hAcc31
    subst hZ
    rw [qDivStep_eval_eq]
    dsimp only [divStepFn]
    have hMsbEq : (if rs1Msb != 0#1 then 1 else 0) = rs1Msb.toNat := by
      rcases QType.bool_cases rs1Msb with rfl | rfl <;> decide
    have hLt32 : 2 * acc.toNat + (if rs1Msb != 0#1 then 1 else 0) < 2 ^ 32 := by
      rcases QType.bool_cases rs1Msb with rfl | rfl <;> simp <;> omega
    have hSub0 : BitVec.ofNat 33 (2 * acc.toNat + if rs1Msb !=
      0#1 then 1 else 0) - (0#32).setWidth 33 =
        BitVec.ofNat 33 (2 * acc.toNat + if rs1Msb != 0#1 then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hSub0]
    have hB0 : (BitVec.ofNat 33 (2 * acc.toNat + if rs1Msb !=
      0#1 then 1 else 0)).getLsbD 32 = false := by
      change (BitVec.ofNat 33 _).toNat.testBit 32 = false
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow hLt32
    rw [hB0]
    constructor
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hMsbEq]
      rw [hMsbEq] at hLt32
      omega

/-- Iterated 1-bit restoring division (`n` iterations of live `MulDiv.divStep`). -/
def divIter (rs2 : BitVec 32) : Nat → BitVec 32 → BitVec 32 → BitVec 32 × BitVec 32
  | 0, acc, rs1 => (acc, rs1)
  | k + 1, acc, rs1 =>
    let (acc', qBit) := (divStep (var := QType.interp) (fn := QType.interpFn)
                          (.const rs2) (.const acc) (.const (BitVec.extractLsb' 31 1 rs1))).interp
    divIter rs2 k acc' (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit)

private theorem bv32_shift_in_bit (rs1 : BitVec 32) (qBit : BitVec 1) :
    (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit).toNat =
      (rs1.toNat % 2 ^ 31) * 2 + qBit.toNat := by
  change (BitVec.extractLsb' 0 31 rs1 ++ qBit).toNat = _
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftLeft_eq,
    Nat.pow_one]
  rcases QType.bool_cases qBit with rfl | rfl
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.add_zero]
  · have h1 : (1#1).toNat = 1 := rfl
    rw [h1]
    have hOr := Nat.two_pow_add_eq_or_of_lt (a := rs1.toNat % 2 ^ 31) (i := 1) (b := 1) (by decide)
    rw [Nat.pow_one] at hOr
    rw [Nat.mul_comm (rs1.toNat % 2 ^ 31) 2, ← hOr]

private theorem divIter_quot_preserved (rs2 : BitVec 32) :
    ∀ (n : Nat) (_hn : n ≤ 32) (a r : BitVec 32),
      ((divIter rs2 n a r).2.toNat / 2 ^ n) % 2 ^ (32 - n) = r.toNat % 2 ^ (32 - n) := by
  intro n
  induction n with
  | zero => intro _ a r; simp [divIter, Nat.mod_eq_of_lt r.isLt]
  | succ m ihm =>
    intro hm a r
    let sr := (divStep (var := QType.interp) (fn := QType.interpFn)
      (.const rs2) (.const a) (.const (BitVec.extractLsb' 31 1 r))).interp
    let r' := BitVec.append (BitVec.extractLsb' 0 31 r) sr.2
    have hIhm := ihm (by omega) sr.1 r'
    have hr' := bv32_shift_in_bit r sr.2
    have hqb : sr.2.toNat = 0 ∨ sr.2.toNat = 1 := by
      rcases QType.bool_cases sr.2 with h | h <;> simp [h]
    change ((divIter rs2 m sr.1 r').2.toNat / 2 ^ (m + 1)) % 2 ^ (32 - (m + 1)) =
      r.toNat % 2 ^ (32 - (m + 1))
    have hDivSplit : (divIter rs2 m sr.1 r').2.toNat / 2 ^ (m + 1) =
        ((divIter rs2 m sr.1 r').2.toNat / 2 ^ m) / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [hDivSplit]
    have hPow : 2 ^ (32 - m) = 2 ^ (32 - (m + 1)) * 2 := by
      have : 32 - m = (32 - (m + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]
    have hModDiv : ∀ x : Nat, (x / 2) % 2 ^ (32 - (m + 1)) = (x % 2 ^ (32 - m)) / 2 := by
      intro x; rw [hPow, Nat.mod_mul_left_div_self]
    rw [hModDiv, hIhm, hr']
    have hPow31 : 2 ^ (32 - (m + 1)) ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 (by omega)
    have hMod31 : (r.toNat % 2 ^ 31) % 2 ^ (32 - (m + 1)) = r.toNat % 2 ^ (32 - (m + 1)) :=
      Nat.mod_mod_of_dvd _ hPow31
    rw [hPow, Nat.mod_mul_left_div_self]
    have h2 : ((r.toNat % 2 ^ 31) * 2 + sr.2.toNat) / 2 = r.toNat % 2 ^ 31 := by omega
    rw [h2, hMod31]

/-- Loop invariant for `k` iterations of live `MulDiv.divStep` (`k ≤ 32`). -/
private theorem divIter_inv (rs2 : BitVec 32) :
    ∀ (k : Nat) (_hk : k ≤ 32) (acc rs1 : BitVec 32),
      (acc.toNat < rs2.toNat ∨ (rs2 = 0#32 ∧ acc.toNat < 2 ^ (32 - k))) →
      let (rem, quot) := divIter rs2 k acc rs1
      (rem.toNat < rs2.toNat ∨ rs2 = 0#32) ∧
      (rs2 ≠ 0#32 →
        acc.toNat * 2 ^ k + rs1.toNat / 2 ^ (32 - k) =
          (quot.toNat % 2 ^ k) * rs2.toNat + rem.toNat) ∧
      (rs2 = 0#32 →
        rem.toNat = acc.toNat * 2 ^ k + rs1.toNat / 2 ^ (32 - k) ∧
        quot.toNat % 2 ^ k = 2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro _ acc rs1 hB
    have hDiv32 : rs1.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt rs1.isLt
    have hB' : acc.toNat < rs2.toNat ∨ rs2 = 0#32 := hB.elim Or.inl (fun h => Or.inr h.1)
    refine ⟨hB', fun _ => by simp [hDiv32, Nat.mod_one], fun _ => by simp [hDiv32, Nat.mod_one]⟩
  | succ k ih =>
    intro hk acc rs1 hB
    have hB' : acc.toNat < rs2.toNat ∨ rs2 = 0#32 := hB.elim Or.inl (fun h => Or.inr h.1)
    have hStep := div_step_invariant (k + 1) ⟨Nat.succ_pos k,
      hk⟩ rs2 acc (BitVec.extractLsb' 31 1 rs1) hB'
    have hUnfold : divIter rs2 (k + 1) acc rs1 =
        let p := (divStep (var := QType.interp) (fn := QType.interpFn)
                   (.const rs2) (.const acc) (.const (BitVec.extractLsb' 31 1 rs1))).interp
        divIter rs2 k p.1 (BitVec.append (BitVec.extractLsb' 0 31 rs1) p.2) := rfl
    rw [hUnfold]
    generalize (divStep (var := QType.interp) (fn := QType.interpFn)
      (.const rs2) (.const acc) (.const (BitVec.extractLsb' 31 1 rs1))).interp = stepRes at hStep ⊢
    rcases stepRes with ⟨acc', qBit⟩
    dsimp only at hStep ⊢
    have hMsb : (BitVec.extractLsb' 31 1 rs1).toNat = rs1.toNat / 2 ^ 31 := by
      simp [BitVec.extractLsb'_toNat]; omega
    have hAcc'Bound : acc'.toNat < rs2.toNat ∨ (rs2 = 0#32 ∧ acc'.toNat < 2 ^ (32 - k)) := by
      rcases hB with hLt | ⟨hZ, hAccLt⟩
      · exact Or.inl (hStep.1.resolve_right (by intro h; subst h; simp at hLt))
      · have hPow31 : 2 ^ (32 - (k + 1)) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
        have hStep0 := hStep.2.2 hZ (Nat.lt_of_lt_of_le hAccLt hPow31)
        have hPowSucc : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
          have : 32 - k = (32 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have hMsbLt : (BitVec.extractLsb' 31 1 rs1).toNat < 2 := (BitVec.extractLsb' 31 1 rs1).isLt
        exact Or.inr ⟨hZ, by rw [hStep0.2, hPowSucc]; omega⟩
    have hRs1' := bv32_shift_in_bit rs1 qBit
    have hqb : qBit.toNat = 0 ∨ qBit.toNat = 1 := by
      rcases QType.bool_cases qBit with h | h <;> simp [h]
    have hS :=
      divIter_quot_preserved rs2 k (by omega) acc' (BitVec.append (BitVec.extractLsb' 0 31 rs1)
        qBit)
    have hIh := ih (by omega) acc' (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit) hAcc'Bound
    generalize divIter rs2 k acc' (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit) =
      finalRes at hS hIh ⊢
    rcases finalRes with ⟨rem, quot⟩
    dsimp only at hS hIh ⊢
    have hQBitPos : (quot.toNat / 2 ^ k) % 2 = qBit.toNat := by
      have hPow2 : 2 ∣ 2 ^ (32 - k) := by rw [← Nat.pow_one 2]; exact Nat.pow_dvd_pow 2 (by omega)
      have h1 : ((quot.toNat / 2 ^ k) % 2 ^ (32 - k)) % 2 = (quot.toNat / 2 ^ k) % 2 :=
        Nat.mod_mod_of_dvd _ hPow2
      have h2 : ((BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit).toNat % 2 ^ (32 - k)) % 2 =
          (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit).toNat % 2 := Nat.mod_mod_of_dvd _ hPow2
      rw [← h1, hS, h2, hRs1']; omega
    have hQuotDecomp : quot.toNat % 2 ^ (k + 1) =
        qBit.toNat * 2 ^ k + quot.toNat % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul, hQBitPos, Nat.mul_comm (2 ^ k), Nat.add_comm]
    have hRs1Split : rs1.toNat / 2 ^ (32 - (k + 1)) =
        (rs1.toNat / 2 ^ 31) * 2 ^ k +
          (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit).toNat / 2 ^ (32 - k) := by
      have hPow : 2 ^ 31 = 2 ^ (32 - (k + 1)) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have h32k : 32 - k = (32 - (k + 1)) + 1 := by omega
      have hShift : (BitVec.append (BitVec.extractLsb' 0 31 rs1) qBit).toNat / 2 ^ (32 - k) =
          (rs1.toNat / 2 ^ (32 - (k + 1))) % 2 ^ k := by
        have hP : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by rw [h32k, Nat.pow_succ, Nat.mul_comm]
        rw [hRs1', hP, ← Nat.div_div_eq_div_mul]
        have hDiv2 : ((rs1.toNat % 2 ^ 31) * 2 + qBit.toNat) / 2 = rs1.toNat % 2 ^ 31 := by omega
        rw [hDiv2, hPow, Nat.mod_mul_right_div_self]
      have hDiv31 : rs1.toNat / 2 ^ 31 = (rs1.toNat / 2 ^ (32 - (k + 1))) / 2 ^ k := by
        rw [hPow, Nat.div_div_eq_div_mul]
      rw [hShift, hDiv31, Nat.mul_comm]
      exact (Nat.div_add_mod (rs1.toNat / 2 ^ (32 - (k + 1))) (2 ^ k)).symm
    refine ⟨hIh.1, ?_, ?_⟩
    · intro hNz
      have hEq1 := hStep.2.1 hNz
      have hEq2 := hIh.2.1 hNz
      rw [hMsb] at hEq1
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hQuotDecomp, hRs1Split, hPow, Nat.add_mul, ← Nat.mul_assoc acc.toNat 2 (2 ^ k)]
      have hMul : (2 * acc.toNat + rs1.toNat / 2 ^ 31) * 2 ^ k =
          (qBit.toNat * rs2.toNat + acc'.toNat) * 2 ^ k := by rw [hEq1]
      rw [Nat.add_mul, Nat.add_mul] at hMul
      have h1 : acc.toNat * 2 * 2 ^ k = 2 * acc.toNat * 2 ^ k := by rw [Nat.mul_comm acc.toNat 2]
      have h2 : qBit.toNat * 2 ^ k * rs2.toNat = qBit.toNat * rs2.toNat * 2 ^ k := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) rs2.toNat, ← Nat.mul_assoc]
      rw [h1, h2, ← Nat.add_assoc, hMul, Nat.add_assoc, hEq2, ← Nat.add_assoc]
    · intro hZ
      have hAccLt : acc.toNat < 2 ^ (32 - (k + 1)) := by
        rcases hB with hLt | ⟨_, hA⟩
        · subst hZ; simp at hLt
        · exact hA
      have hPow31 : 2 ^ (32 - (k + 1)) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      have ⟨hq1, hAcc'⟩ := hStep.2.2 hZ (Nat.lt_of_lt_of_le hAccLt hPow31)
      have ⟨hRem0, hQ0⟩ := hIh.2.2 hZ
      constructor
      · rw [hRem0, hAcc', hMsb, hRs1Split]
        have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hPow, Nat.add_mul]
        have h1 : 2 * acc.toNat * 2 ^ k = acc.toNat * (2 * 2 ^ k) := by
          rw [Nat.mul_comm 2 acc.toNat, Nat.mul_assoc]
        rw [h1, Nat.add_assoc]
      · rw [hQuotDecomp, hq1, hQ0]
        have hPos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h1 : (1#1).toNat = 1 := rfl
        rw [h1, Nat.one_mul, hPow]; omega

/-- **Theorem 5b (`div_32iter_spec`):** Starting from `acc = 0#32, rs1 = num`, 32 iterations of
live `MulDiv.divStep` produce exact unsigned `(rem, quot)`:
- `rs2 ≠ 0` → `rem = num % rs2 ∧ quot = num / rs2`,
- `rs2 = 0` → `rem = num ∧ quot = 0xFFFFFFFF#32`. -/
theorem div_32iter_spec (num rs2 : BitVec 32) :
    (rs2 ≠ 0#32 →
      (divIter rs2 32 0#32 num).1 = num % rs2 ∧ (divIter rs2 32 0#32 num).2 = num / rs2) ∧
    (rs2 = 0#32 →
      (divIter rs2 32 0#32 num).1 = num ∧ (divIter rs2 32 0#32 num).2 = 0xFFFFFFFF#32) := by
  have h32 := divIter_inv rs2 32 (Nat.le_refl 32) 0#32 num
    (by by_cases h : rs2 = 0#32
        · exact Or.inr ⟨h, by decide⟩
        · have hNz : rs2.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
          exact Or.inl (by simp; omega))
  generalize divIter rs2 32 0#32 num = res at h32 ⊢
  rcases res with ⟨rem, quot⟩
  rcases h32 with ⟨hB, hNz, hZ⟩
  dsimp only at hB hNz hZ ⊢
  constructor
  · intro hNe
    have hRs2Nz : rs2.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h)
    have hEq := hNz hNe
    have hRemLt : rem.toNat < rs2.toNat := hB.resolve_right hNe
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.sub_self,
      Nat.pow_zero,
      Nat.div_one, Nat.mod_eq_of_lt quot.isLt] at hEq
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, hEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, hEq, Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hRs2Nz),
          Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  · intro hEq0
    subst hEq0
    have ⟨hRem, hQ⟩ := hZ rfl
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.sub_self,
      Nat.pow_zero,
      Nat.div_one, Nat.mod_eq_of_lt quot.isLt] at hRem hQ
    exact ⟨BitVec.eq_of_toNat_eq hRem, BitVec.eq_of_toNat_eq hQ⟩

private theorem divPost_eval (rev isRem : BitVec 1) (rem quot : BitVec 32) :
    (divPost (var := QType.interp) (fn :=
      QType.interpFn) (.const rev) (.const isRem) (.const rem) (.const quot)).interp =
      (let r := if isRem != 0#1 then rem else quot
       if rev != 0#1 then ~~~r + 1#32 else r) := rfl

private theorem divSigns_eval (isRem isSigned : BitVec 1) (a b : BitVec 32) :
    (divSigns (var := QType.interp) (fn := QType.interpFn)
      (.const ((0#1, 0#1, 0#1, 0#1, isRem, 1#1, isRem, isSigned, isSigned, a, b,
        ()) : DivRegsIn.qtype.interp))).interp =
    (let rs1Neg := 1#1 &&& (BitVec.extractLsb' 31 1 a &&& isSigned)
     let rs2Neg := BitVec.extractLsb' 31 1 b &&& isSigned
     let rs1Abs := if rs1Neg != 0#1 then -a else a
     let rs2Abs := if rs2Neg != 0#1 then -b else b
     let divZeroOk :=
       BitVec.ofBool ((BitVec.ofBool (b == 0#32) &&& (isSigned &&&
         BitVec.ofBool (isRem == 0#1))) == 0#1)
     let needRev := (rs1Neg ^^^ (rs2Neg &&& BitVec.ofBool (isRem == 0#1))) &&& divZeroOk
     (rs1Abs, rs2Abs, needRev, ())) := rfl

/-- End-to-end live `MulDiv` divider pipeline (`divSigns` → 32× `divStep` → `divPost`). -/
def divRun (isRem isSigned : BitVec 1) (a b : BitVec 32) : BitVec 32 :=
  let sg := (divSigns (var := QType.interp) (fn := QType.interpFn)
    (.const ((0#1, 0#1, 0#1, 0#1, isRem, 1#1, isRem, isSigned, isSigned, a, b,
      ()) : DivRegsIn.qtype.interp))).interp
  let res := divIter sg.2.1 32 0#32 sg.1
  (divPost (var := QType.interp) (fn :=
    QType.interpFn) (.const sg.2.2.1) (.const isRem) (.const res.1) (.const res.2)).interp

/-- **Theorem 5c (`div_rv32m_spec`):** Live `MulDiv.divSigns` + 32-iteration `divStep` +
`divPost` (`divRun`) satisfies exact RV32M `DIVU`/`REMU` and both RISC-V Table 7.1 signed
corner cases (`x / 0` → `DIV = -1, REM = x`; `INT_MIN / -1` → `DIV = INT_MIN, REM = 0`). -/
theorem div_rv32m_spec (a b : BitVec 32) :
    divRun 0#1 0#1 a b = (if b = 0#32 then 0xFFFFFFFF#32 else a / b) ∧
    divRun 1#1 0#1 a b = (if b = 0#32 then a else a % b) ∧
    divRun 0#1 1#1 a 0#32 = 0xFFFFFFFF#32 ∧
    divRun 1#1 1#1 a 0#32 = a ∧
    divRun 0#1 1#1 0x80000000#32 0xFFFFFFFF#32 = 0x80000000#32 ∧
    divRun 1#1 1#1 0x80000000#32 0xFFFFFFFF#32 = 0#32 := by
  have hUns : ∀ (isRem : BitVec 1),
      (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, isRem, 1#1, isRem, 0#1, 0#1, a, b,
          ()) : DivRegsIn.qtype.interp))).interp =
        (a, b, 0#1, ()) := by
    intro isRem
    rw [divSigns_eval]
    rcases QType.bool_cases isRem with rfl | rfl <;>
      rcases QType.bool_cases (BitVec.extractLsb' 31 1 a) with ha | ha <;>
      rcases QType.bool_cases (BitVec.extractLsb' 31 1 b) with hb | hb <;>
      simp [ha, hb] <;> rfl
  have h32 := div_32iter_spec a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold divRun
    rw [hUns 0#1, divPost_eval]
    generalize divIter b 32 0#32 a = res at h32 ⊢
    change res.2 = if b = 0#32 then 0xFFFFFFFF#32 else a / b
    by_cases h : b = 0#32
    · simp only [h, ↓reduceIte]; exact (h32.2 h).2
    · simp only [h, ↓reduceIte]; exact (h32.1 h).2
  · unfold divRun
    rw [hUns 1#1, divPost_eval]
    generalize divIter b 32 0#32 a = res at h32 ⊢
    change res.1 = if b = 0#32 then a else a % b
    by_cases h : b = 0#32
    · simp only [h, ↓reduceIte]; exact (h32.2 h).1
    · simp only [h, ↓reduceIte]; exact (h32.1 h).1
  · unfold divRun
    have hSg : (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 1#1, 1#1, a, 0#32,
          ()) : DivRegsIn.qtype.interp))).interp =
        (if (BitVec.extractLsb' 31 1 a) != 0#1 then -a else a, 0#32, 0#1, ()) := by
      rw [divSigns_eval]
      rcases QType.bool_cases (BitVec.extractLsb' 31 1 a) with ha | ha <;> simp [ha] <;> rfl
    rw [hSg, divPost_eval]
    have hD0 := (div_32iter_spec (if BitVec.extractLsb' 31 1 a != 0#1 then -a else a) 0#32).2 rfl
    generalize divIter 0#32 32 0#32 (if BitVec.extractLsb' 31 1 a !=
      0#1 then -a else a) = res at hD0 ⊢
    change res.2 = 0xFFFFFFFF#32
    exact hD0.2
  · unfold divRun
    have hSg : (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, 1#1, 1#1, 1#1, 1#1, 1#1, a, 0#32,
          ()) : DivRegsIn.qtype.interp))).interp =
        (if (BitVec.extractLsb' 31 1 a) != 0#1 then -a else a, 0#32, BitVec.extractLsb' 31 1 a,
          ()) := by
      rw [divSigns_eval]
      rcases QType.bool_cases (BitVec.extractLsb' 31 1 a) with ha | ha <;> simp [ha] <;> rfl
    rw [hSg, divPost_eval]
    have hR0 := (div_32iter_spec (if BitVec.extractLsb' 31 1 a != 0#1 then -a else a) 0#32).2 rfl
    generalize divIter 0#32 32 0#32 (if BitVec.extractLsb' 31 1 a !=
      0#1 then -a else a) = res at hR0 ⊢
    change (if BitVec.extractLsb' 31 1 a != 0#1 then ~~~res.1 + 1#32 else res.1) = a
    rw [hR0.1]
    have hNegEq : ∀ x : BitVec 32, ~~~(-x) + 1#32 = x := by
      intro x; rw [← BitVec.neg_eq_not_add, BitVec.neg_neg]
    rcases QType.bool_cases (BitVec.extractLsb' 31 1 a) with ha | ha <;> simp [ha, hNegEq]
  · unfold divRun
    have hSg : (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 1#1, 1#1, 0x80000000#32, 0xFFFFFFFF#32,
          ()) : DivRegsIn.qtype.interp))).interp =
        (0x80000000#32, 1#32, 0#1, ()) := by
      rw [divSigns_eval]; rfl
    rw [hSg, divPost_eval]
    have hD1 := (div_32iter_spec 0x80000000#32 1#32).1 (by decide)
    generalize divIter 1#32 32 0#32 0x80000000#32 = res at hD1 ⊢
    change res.2 = 0x80000000#32
    rw [hD1.2]; decide
  · unfold divRun
    have hSg : (divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const ((0#1, 0#1, 0#1, 0#1, 1#1, 1#1, 1#1, 1#1, 1#1, 0x80000000#32, 0xFFFFFFFF#32,
          ()) : DivRegsIn.qtype.interp))).interp =
        (0x80000000#32, 1#32, 1#1, ()) := by
      rw [divSigns_eval]; rfl
    rw [hSg, divPost_eval]
    have hR1 := (div_32iter_spec 0x80000000#32 1#32).1 (by decide)
    generalize divIter 1#32 32 0#32 0x80000000#32 = res at hR1 ⊢
    change ~~~res.1 + 1#32 = 0#32
    rw [hR1.1]; decide

/-! ## 3. `Lsu` — RV32A 9-Op AMO ALU Equivalence (`amoAlu_eq_rv32a`) -/

/-- **Theorem 6 (`amoAlu_eq_rv32a`):** Live `Lsu.amoAluMod` matches exact RV32A semantics for
all 9 atomic memory operations (`AMOADD`, `AMOSWAP`, `AMOXOR`, `AMOOR`, `AMOAND`, `AMOMIN`,
`AMOMAX`, `AMOMINU`, `AMOMAXU`) over all `storeData memData : BitVec 32`. -/
theorem amoAlu_eq_rv32a (st mem : BitVec 32) :
    -- AMOADD (0x00)
    amoAluMod.eval (st, mem, 0#1, 0#3, ()) = st + mem ∧
    -- AMOSWAP (0x01)
    amoAluMod.eval (st, mem, 1#1, 0#3, ()) = st ∧
    -- AMOXOR (0x04)
    amoAluMod.eval (st, mem, 0#1, 1#3, ()) = (st ^^^ mem) ∧
    -- AMOOR (0x08)
    amoAluMod.eval (st, mem, 0#1, 2#3, ()) = (st ||| mem) ∧
    -- AMOAND (0x0C)
    amoAluMod.eval (st, mem, 0#1, 3#3, ()) = (st &&& mem) ∧
    -- AMOMIN (0x10)
    amoAluMod.eval (st, mem, 0#1, 4#3, ()) = (if st.slt mem then st else mem) ∧
    -- AMOMAX (0x14)
    amoAluMod.eval (st, mem, 0#1, 5#3, ()) = (if !st.slt mem then st else mem) ∧
    -- AMOMINU (0x18)
    amoAluMod.eval (st, mem, 0#1, 6#3, ()) = (if st.ult mem then st else mem) ∧
    -- AMOMAXU (0x1C)
    amoAluMod.eval (st, mem, 0#1, 7#3, ()) = (if !st.ult mem then st else mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [amoAlu_spec] <;> simp [rv32aAmoSpec]
  · cases st.slt mem <;> rfl
  · cases st.ult mem <;> rfl


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs

end
