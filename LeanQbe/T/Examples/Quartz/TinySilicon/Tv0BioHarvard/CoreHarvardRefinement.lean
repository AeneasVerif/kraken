/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact ISA Refinement & Digital Leakage Contract for `qTv0CoreHarvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem):
1. **`qTv0CoreHarvard_refines_spec` (T1 CoreHarvard):**
   Exact cycle-by-cycle ISA refinement of synthesizable Quartz `qTv0CoreHarvard.interp`
   against `SpecHarvard.tv0HarvardStepWithMulDiv` across ALL 10 RV32E opcode families, ALL 18
   ratified `Zbb 1.0` bitmanip ops, ALL 8 `RV32M` ops (`MUL*`, `DIV*`, `REM*`), `FENCE`/`FENCE.I`,
   all 6 `BIO-Light` registers (`x20..x25`), and all fail-closed `HALT` conditions — plus exact
   `nextPcFull = s'.pc`.
2. **`qTv0CoreHarvard_refines_spec_muldiv`:**
   Direct refinement to closed `SpecHarvard.tv0HarvardStep` when `inp.mulDivResult = rvMulDivEval`.
3. **`qTv0CoreHarvard_invalid_halts` & `qTv0CoreHarvard_halted_empty`:**
   Invalid instructions enter sticky `HALT` with empty effects; halted states emit empty effects.
4. **`qTv0CoreHarvard_ct_noninterference` (T6 CoreHarvard):**
   Hardware-level constant-time noninterference across ALL RV32E ALU + all 18 `Zbb` + all 8
   `RV32M` + `LUI`/`AUIPC`/`FENCE`/`FENCE.I` instructions writing to GPRs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror

@[expose] public section

-- Re-export mirror definitions & theorems for convenience.
export LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror
  (coreHarvardOutToEffects coreHarvardExecMirror coreHarvardExecMirror_refines_spec)

/-! ## 1. Quartz-to-Mirror Reduction Helpers (`<= std3`) -/

private theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_xor (a b : Bool) :
    (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_eq_zero (a : Bool) : (BitVec.ofBool a == 0#1) = !a := by
  cases a <;> rfl

private theorem bv1_ofBool_isZero (a : Bool) :
    BitVec.ofBool (BitVec.ofBool a == 0#1) = BitVec.ofBool (!a) := by
  cases a <;> rfl

private theorem bv1_ofBool_bne_zero (a : Bool) : (BitVec.ofBool a != 0#1) = a := by
  cases a <;> rfl

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_ofBool_false_eq : BitVec.ofBool false = 0#1 := rfl
private theorem bv1_one_and (x : BitVec 1) : (1#1 &&& x) = x := by revert x; decide
private theorem bv1_one_eq_zero : (1#1 == 0#1) = false := by decide
private theorem bv1_zero_eq_zero : (0#1 == 0#1) = true := by decide
private theorem bv1_true_and (x : BitVec 1) : (BitVec.ofBool true &&& x) = x := by revert x; decide
private theorem bv1_false_or_zero : ((BitVec.ofBool false ||| 0#1 : BitVec 1) != 0#1) = false := by
  decide

private theorem bv32_bit0_isZero (x : BitVec 32) :
    (x.extractLsb' 0 1 == 0#1) = !(x.getLsbD 0) := by
  have h : x.extractLsb' 0 1 = BitVec.ofBool (x.getLsbD 0) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  rw [h]; cases x.getLsbD 0 <;> rfl

private theorem bv5_bit4_isZero (r : BitVec 5) :
    (r.extractLsb' 4 1 == 0#1) = decide (r.toNat < 16) := by
  revert r; decide

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv_append_assoc {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    ((x ++ (y ++ z)).cast (by omega) : BitVec (a + b + c)) = (x ++ y) ++ z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h1 : i < c
  · simp [h1, show i < b + c by omega]
  · by_cases h2 : i < b + c
    · simp [h1, h2, show i - c < b by omega]
    · simp only [h1, h2, show ¬(i - c < b) by omega, ↓reduceIte]; congr 1; omega

private theorem bv_append_assoc_toNat {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    (x ++ (y ++ z)).toNat = ((x ++ y) ++ z).toNat := by
  simpa [BitVec.toNat_cast] using congrArg BitVec.toNat (bv_append_assoc x y z)

private theorem immB_eq_quartz (instr : BitVec 32) :
    BitVec.signExtend 32
      (instr.extractLsb' 31 1 ++
        (instr.extractLsb' 7 1 ++
          (instr.extractLsb' 25 6 ++
            (instr.extractLsb' 8 4 ++ 0#1)))) = immB instr := by
  dsimp only [immB]
  apply congrArg (BitVec.signExtend (w := 13) 32)
  apply BitVec.eq_of_toNat_eq
  rw [bv_append_assoc_toNat, bv_append_assoc_toNat, bv_append_assoc_toNat]

private theorem immJ_eq_quartz (instr : BitVec 32) :
    BitVec.signExtend 32
      (instr.extractLsb' 31 1 ++
        (instr.extractLsb' 12 8 ++
          (instr.extractLsb' 20 1 ++
            (instr.extractLsb' 21 10 ++ 0#1)))) = immJ instr := by
  dsimp only [immJ]
  apply congrArg (BitVec.signExtend (w := 21) 32)
  apply BitVec.eq_of_toNat_eq
  rw [bv_append_assoc_toNat, bv_append_assoc_toNat, bv_append_assoc_toNat]

private theorem memAlOk_eq_spec (memAddr : BitVec 32) (f3 : BitVec 3) :
    (if (f3 == 0#3 || f3 == 4#3) = true then 1#1
     else if (f3 == 1#3 || f3 == 5#3) = true then
       BitVec.ofBool ((memAddr.extractLsb' 0 2).extractLsb' 0 1 == 0#1)
     else if (f3 == 2#3) = true then
       BitVec.ofBool (memAddr.extractLsb' 0 2 == 0#2)
     else 0#1) =
    BitVec.ofBool (Spec.memAligned memAddr f3) := by
  dsimp only [Spec.memAligned]
  generalize memAddr.extractLsb' 0 2 = mo
  revert f3 mo; decide

private theorem bv32_slt_eq_sign_ult (v1 v2 : BitVec 32) :
    (if (BitVec.ofBool (v1.extractLsb' 31 1 == v2.extractLsb' 31 1) != 0#1) = true
     then BitVec.ofBool (v1.ult v2) else v1.extractLsb' 31 1) =
    BitVec.ofBool (v1.slt v2) := by
  have hExt31 : ∀ x : BitVec 32, x.extractLsb' 31 1 = BitVec.ofBool (decide (2 ^ 31 ≤ x.toNat)) :=
    by
    intro x
    have hx := x.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ofBool,
      Nat.shiftRight_eq_div_pow]
    by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega
  have h1 := v1.isLt; have h2 := v2.isLt
  rw [hExt31 v1, hExt31 v2]
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt_eq_toNat_cond]
  by_cases hs1 : 2 ^ 31 ≤ v1.toNat <;> by_cases hs2 : 2 ^ 31 ≤ v2.toNat
  · have hlt1 : ¬(2 * v1.toNat < 2 ^ 32) := by omega
    have hlt2 : ¬(2 * v2.toNat < 2 ^ 32) := by omega
    simp only [hs1, hs2, hlt1, hlt2, decide_true, beq_self_eq_true, ↓reduceIte,
      show (BitVec.ofBool true != 0#1) = true from rfl]
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · have hlt1 : ¬(2 * v1.toNat < 2 ^ 32) := by omega
    have hlt2 : 2 * v2.toNat < 2 ^ 32 := by omega
    simp only [hs1, hs2, hlt1, hlt2, decide_true, decide_false, ↓reduceIte,
      show (BitVec.ofBool true == BitVec.ofBool false) = false from rfl,
      show (BitVec.ofBool false != 0#1) = false from rfl, Bool.false_eq_true]
    congr 1; symm; rw [decide_eq_true_eq]; omega
  · have hlt1 : 2 * v1.toNat < 2 ^ 32 := by omega
    have hlt2 : ¬(2 * v2.toNat < 2 ^ 32) := by omega
    simp only [hs1, hs2, hlt1, hlt2, decide_true, decide_false, ↓reduceIte,
      show (BitVec.ofBool false == BitVec.ofBool true) = false from rfl,
      show (BitVec.ofBool false != 0#1) = false from rfl, Bool.false_eq_true]
    congr 1; symm; rw [decide_eq_false_iff_not]; omega
  · have hlt1 : 2 * v1.toNat < 2 ^ 32 := by omega
    have hlt2 : 2 * v2.toNat < 2 ^ 32 := by omega
    simp only [hs1, hs2, hlt1, hlt2, decide_false, beq_self_eq_true, ↓reduceIte,
      show (BitVec.ofBool true != 0#1) = true from rfl]
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem fastBrCmp_branch_eq (f3 : BitVec 3) (v1 v2 : BitVec 32)
    (hv : isValidBranchF3 f3 = true) :
    let brEq  := BitVec.ofBool (v1 == v2)
    let brLtU := BitVec.ofBool (v1.ult v2)
    let brLtS :=
      if (v1.extractLsb' 31 1 == v2.extractLsb' 31 1) = true
      then brLtU else v1.extractLsb' 31 1
    let brRaw :=
      if (f3.extractLsb' 2 1 != 0#1) = true then
        if (f3.extractLsb' 1 1 != 0#1) = true then brLtU else brLtS
      else brEq
    (brRaw ^^^ f3.extractLsb' 0 1) = BitVec.ofBool ((BranchOp.ofBv f3).eval v1 v2) := by
  dsimp only
  have hSlt : (if (v1.extractLsb' 31 1 == v2.extractLsb' 31 1) = true
      then BitVec.ofBool (v1.ult v2) else v1.extractLsb' 31 1) = BitVec.ofBool (v1.slt v2) := by
    simpa [bv1_ofBool_bne_zero] using bv32_slt_eq_sign_ult v1 v2
  rw [hSlt]
  have hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3 := by
    revert hv; revert f3; decide
  have hSle : v2.sle v1 = !(v1.slt v2) := by
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : v1.toInt < v2.toInt
    · simp [h, show ¬(v2.toInt ≤ v1.toInt) by omega]
    · simp [h, show v2.toInt ≤ v1.toInt by omega]
  have hUle : v2.ule v1 = !(v1.ult v2) := by
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : v1.toNat < v2.toNat
    · simp [h, show ¬(v2.toNat ≤ v1.toNat) by omega]
    · simp [h, show v2.toNat ≤ v1.toNat by omega]
  dsimp only [BranchOp.ofBv, BranchOp.eval]
  simp only [bne, hSle, hUle]
  generalize v1.ult v2 = u
  generalize v1.slt v2 = s
  generalize (v1 == v2) = e
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases u <;> cases s <;> cases e <;> rfl

private theorem bv1_ofBool_and_bne_zero (a b : Bool) :
    ((BitVec.ofBool a &&& BitVec.ofBool b) != 0#1) = (a && b) := by
  cases a <;> cases b <;> rfl

private theorem immB_getLsbD_zero (instr : BitVec 32) : (immB instr).getLsbD 0 = false := by
  simp only [immB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append]
  rfl

private theorem immJ_getLsbD_zero (instr : BitVec 32) : (immJ instr).getLsbD 0 = false := by
  simp only [immJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append]
  rfl

private theorem pc_add_even_getLsbD_zero (pcHi : BitVec 20) (imm : BitVec 32)
    (hImm : imm.getLsbD 0 = false) :
    ((((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + imm).getLsbD 0) = false := by
  have hi0 : imm.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero] at hImm
    rcases Nat.mod_two_eq_zero_or_one imm.toNat with h | h
    · exact h
    · rw [h] at hImm; cases hImm
  simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_or, Nat.or_zero]
  have : ((pcHi.toNat * 2 + imm.toNat) % 2 ^ 32) % 2 = 0 := by omega
  rw [this]; rfl

private theorem qHarvardAluBody_fst_eq
    (eOp : QExpr QType.interp QType.interpFn (.bits 6))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qHarvardAluBody eOp eA eB).interp.1 = evalAluHarvard eOp.interp eA.interp eB.interp :=
  (qHarvardAluBody_eq_spec eOp eA eB).1

private theorem qHarvardAluBody_snd_sub_eq
    (eOp : QExpr QType.interp QType.interpFn (.bits 6))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32))
    (hOp : eOp.interp = 8#6) :
    (qHarvardAluBody eOp eA eB).interp.2 =
      (BitVec.ofBool (eA.interp.ult eB.interp) ++ BitVec.ofBool (eA.interp.slt eB.interp)) ++
      BitVec.ofBool (eA.interp == eB.interp) :=
  (qHarvardAluBody_eq_spec eOp eA eB).2 hOp

private theorem qIsLegalRegFast_expr_eq_spec
    (er : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qIsLegalRegFast er).interp = BitVec.ofBool (Spec.isLegalReg er.interp) :=
  (qIsLegalRegFast_eq_spec er).trans (qIsLegalReg_eq_spec er.interp)

private theorem qReadRegBioOneHot24_expr_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eBioOut : QExpr QType.interp QType.interpFn (.bits 11))
    (eBioDir eBioMask : QExpr QType.interp QType.interpFn (.bits 8))
    (eBioIn : QExpr QType.interp QType.interpFn (.bits 24))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5))
    (pcHi : BitVec 20) (halted : BitVec 1) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4) :
    (qReadRegBioOneHot24 eRegs eBioOut eBioDir eBioMask eBioIn eCyc eR).interp =
      readRegBio24
        (eRegs.interp, pcHi, halted, eBioOut.interp, eBioDir.interp, eBioMask.interp,
         qwaitReq, qwaitMsk, ())
        eBioIn.interp eCyc.interp eR.interp :=
  qReadRegBioOneHot24_eq_spec eRegs eBioOut eBioDir eBioMask eBioIn eCyc eR

private theorem pcNextSeq_narrow_eq (pcHi : BitVec 20) (ic : Bool)
    (hNoWrap : pcHi.toNat + (if ic = true then 1 else 2) < 2 ^ 20) :
    ((0#11 ++ (pcHi + if ic = true then 1#20 else 2#20)) ++ 0#1 : BitVec 32) =
      ((0#11 ++ pcHi) ++ 0#1) + (if ic = true then 2#32 else 4#32) := by
  have hpc := pcHi.isLt
  cases ic <;>
    (apply BitVec.eq_of_toNat_eq;
     simp only [↓reduceIte, Bool.false_eq_true, BitVec.toNat_append, BitVec.toNat_add,
       BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.zero_mod, Nat.zero_mul,
       Nat.zero_or, Nat.or_zero] at hNoWrap ⊢;
     omega)

private theorem f7_rs2_eq_imm12 (instr : BitVec 32) (f7c : BitVec 7) (rs2c : BitVec 5)
    (c12 : BitVec 12) (h : (f7c ++ rs2c : BitVec 12) = c12) :
    (instr.extractLsb' 25 7 == f7c && instr.extractLsb' 20 5 == rs2c) =
      (instr.extractLsb' 20 12 == c12) := by
  subst h
  cases h1 : (instr.extractLsb' 25 7 == f7c) <;> cases h2 : (instr.extractLsb' 20 5 == rs2c)
  · simp only [Bool.false_and]
    cases h12 : (instr.extractLsb' 20 12 == (f7c ++ rs2c))
    · rfl
    · exfalso; have he := beq_iff_eq.mp h12
      have h7 : instr.extractLsb' 25 7 = f7c := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hbit := congrArg (fun v : BitVec 12 => v.getLsbD (i + 5)) he
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          show i + 5 < 12 by omega, show ¬(i + 5 < 5) by omega, decide_true, Bool.true_and,
          ↓reduceIte, show 20 + (i + 5) = 25 + i by omega, Nat.add_sub_cancel] at hbit
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hbit]
      rw [h7] at h1; simp at h1
  · simp only [Bool.false_and]
    cases h12 : (instr.extractLsb' 20 12 == (f7c ++ rs2c))
    · rfl
    · exfalso; have he := beq_iff_eq.mp h12
      have h7 : instr.extractLsb' 25 7 = f7c := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hbit := congrArg (fun v : BitVec 12 => v.getLsbD (i + 5)) he
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          show i + 5 < 12 by omega, show ¬(i + 5 < 5) by omega, decide_true, Bool.true_and,
          ↓reduceIte, show 20 + (i + 5) = 25 + i by omega, Nat.add_sub_cancel] at hbit
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hbit]
      rw [h7] at h1; simp at h1
  · simp only [Bool.and_false]
    cases h12 : (instr.extractLsb' 20 12 == (f7c ++ rs2c))
    · rfl
    · exfalso; have he := beq_iff_eq.mp h12
      have h5 : instr.extractLsb' 20 5 = rs2c := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hbit := congrArg (fun v : BitVec 12 => v.getLsbD i) he
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
          show i < 12 by omega, decide_true, Bool.true_and, ↓reduceIte] at hbit
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hbit]
      rw [h5] at h2; simp at h2
  · simp only [Bool.true_and]
    have h7 := beq_iff_eq.mp h1; have h5 := beq_iff_eq.mp h2
    have h12 : instr.extractLsb' 20 12 = (f7c ++ rs2c) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
      by_cases hlt : i < 5
      · have hbit := congrArg (fun v : BitVec 5 => v.getLsbD i) h5
        simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and] at hbit
        simp only [hlt, ↓reduceIte, hbit]
      · have hbit := congrArg (fun v : BitVec 7 => v.getLsbD (i - 5)) h7
        simp only [BitVec.getLsbD_extractLsb', show i - 5 < 7 by omega,
          show 25 + (i - 5) = 20 + i by omega, decide_true, Bool.true_and] at hbit
        simp only [hlt, ↓reduceIte, hbit]
    rw [h12]; simp

private theorem zbbImmOp6_flat_eq (f3 : BitVec 3) (f7 : BitVec 7) (imm12 : BitVec 12)
    (hF7 : f7 = imm12.extractLsb' 5 7) :
    let isClz   := f3 == 1#3 && imm12 == 0x600#12
    let isCtz   := f3 == 1#3 && imm12 == 0x601#12
    let isCpop  := f3 == 1#3 && imm12 == 0x602#12
    let isSextB := f3 == 1#3 && imm12 == 0x604#12
    let isSextH := f3 == 1#3 && imm12 == 0x605#12
    let isZip   := f3 == 1#3 && imm12 == 0x08F#12
    let isBseti := f3 == 1#3 && f7 == 0x14#7
    let isBclri := f3 == 1#3 && f7 == 0x24#7
    let isBinvi := f3 == 1#3 && f7 == 0x34#7
    let isRori  := f3 == 5#3 && f7 == 0x30#7
    let isBexti := f3 == 5#3 && f7 == 0x24#7
    let isOrcB  := f3 == 5#3 && imm12 == 0x287#12
    let isRev8  := f3 == 5#3 && imm12 == 0x698#12
    let isBrev  := f3 == 5#3 && imm12 == 0x687#12
    let isUnzp  := f3 == 5#3 && imm12 == 0x08F#12
    let isAny   := isClz || isCtz || isCpop || isSextB || isSextH || isZip || isBseti ||
                   isBclri || isBinvi || isRori || isBexti || isOrcB || isRev8 || isBrev || isUnzp
    let flat : BitVec 6 :=
      (if isClz then 21#6 else 0#6) ||| (if isCtz then 22#6 else 0#6) |||
      (if isCpop then 26#6 else 0#6) ||| (if isSextB then 23#6 else 0#6) |||
      (if isSextH then 24#6 else 0#6) ||| (if isZip then 40#6 else 0#6) |||
      (if isBseti then 35#6 else 0#6) ||| (if isBclri then 36#6 else 0#6) |||
      (if isBinvi then 37#6 else 0#6) ||| (if isOrcB then 31#6 else 0#6) |||
      (if isRev8 then 25#6 else 0#6) ||| (if isBrev then 39#6 else 0#6) |||
      (if isUnzp then 41#6 else 0#6) ||| (if isBexti then 38#6 else 0#6) |||
      (if isRori then 20#6 else 0#6)
    let prio : BitVec 6 :=
      if isClz then 21#6 else if isCtz then 22#6 else if isCpop then 26#6
      else if isSextB then 23#6 else if isSextH then 24#6 else if isZip then 40#6
      else if isBseti then 35#6 else if isBclri then 36#6 else if isBinvi then 37#6
      else if isOrcB then 31#6 else if isRev8 then 25#6 else if isBrev then 39#6
      else if isUnzp then 41#6 else if isBexti then 38#6 else 20#6
    isAny = true → flat = prio := by
  subst hF7
  dsimp only
  intro hAny
  have hf3 : f3 = 1#3 ∨ f3 = 5#3 ∨ (f3 ≠ 1#3 ∧ f3 ≠ 5#3) :=
    (show ∀ x : BitVec 3, x = 1#3 ∨ x = 5#3 ∨ (x ≠ 1#3 ∧ x ≠ 5#3) by decide) f3
  rcases hf3 with rfl | rfl | ⟨h1, h5⟩
  · by_cases hc : imm12 = 0x600#12; · subst hc; rfl
    by_cases hc2 : imm12 = 0x601#12; · subst hc2; rfl
    by_cases hc3 : imm12 = 0x602#12; · subst hc3; rfl
    by_cases hc4 : imm12 = 0x604#12; · subst hc4; rfl
    by_cases hc5 : imm12 = 0x605#12; · subst hc5; rfl
    by_cases hc6 : imm12 = 0x08F#12; · subst hc6; rfl
    have hne : ∀ c : BitVec 12, imm12 ≠ c → (imm12 == c) = false := fun c h => beq_false_of_ne h
    simp only [hne _ hc, hne _ hc2, hne _ hc3, hne _ hc4, hne _ hc5, hne _ hc6,
      show (1#3 == 1#3) = true from rfl, show (1#3 == 5#3) = false from rfl,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at hAny ⊢
    generalize imm12.extractLsb' 5 7 = x at hAny ⊢
    revert x hAny; decide
  · by_cases hc : imm12 = 0x287#12; · subst hc; rfl
    by_cases hc2 : imm12 = 0x698#12; · subst hc2; rfl
    by_cases hc3 : imm12 = 0x687#12; · subst hc3; rfl
    by_cases hc4 : imm12 = 0x08F#12; · subst hc4; rfl
    have hne : ∀ c : BitVec 12, imm12 ≠ c → (imm12 == c) = false := fun c h => beq_false_of_ne h
    simp only [hne _ hc, hne _ hc2, hne _ hc3, hne _ hc4,
      show (5#3 == 1#3) = false from rfl, show (5#3 == 5#3) = true from rfl,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at hAny ⊢
    generalize imm12.extractLsb' 5 7 = x at hAny ⊢
    revert x hAny; decide
  · simp only [beq_false_of_ne h1, beq_false_of_ne h5, Bool.false_and, Bool.false_or] at hAny
    cases hAny

private theorem zbbRegOp6_flat_eq (f3 : BitVec 3) (f7 : BitVec 7) :
    let isAndn := f7 == 0x20#7 && f3 == 7#3; let isOrn := f7 == 0x20#7 && f3 == 6#3
    let isXnor := f7 == 0x20#7 && f3 == 4#3; let isMin := f7 == 0x05#7 && f3 == 4#3
    let isMinu := f7 == 0x05#7 && f3 == 5#3; let isMax := f7 == 0x05#7 && f3 == 6#3
    let isMaxu := f7 == 0x05#7 && f3 == 7#3; let isRol := f7 == 0x30#7 && f3 == 1#3
    let isRor  := f7 == 0x30#7 && f3 == 5#3; let isPack := f7 == 0x04#7 && f3 == 4#3
    let isPkh  := f7 == 0x04#7 && f3 == 7#3; let isSh1 := f7 == 0x10#7 && f3 == 2#3
    let isSh2  := f7 == 0x10#7 && f3 == 4#3; let isSh3 := f7 == 0x10#7 && f3 == 6#3
    let isBset := f7 == 0x14#7 && f3 == 1#3; let isBclr := f7 == 0x24#7 && f3 == 1#3
    let isBext := f7 == 0x24#7 && f3 == 5#3; let isBinv := f7 == 0x34#7 && f3 == 1#3
    let isEqz  := f7 == 0x07#7 && f3 == 5#3; let isNez := f7 == 0x07#7 && f3 == 7#3
    let isAny := isAndn || isOrn || isXnor || isMin || isMinu || isMax || isMaxu || isRol ||
                 isRor || isPack || isPkh || isSh1 || isSh2 || isSh3 || isBset || isBclr ||
                 isBext || isBinv || isEqz || isNez
    let flat : BitVec 6 :=
      (if isAndn then 16#6 else 0#6) ||| (if isOrn then 17#6 else 0#6) |||
      (if isXnor then 18#6 else 0#6) ||| (if isMin then 27#6 else 0#6) |||
      (if isMinu then 28#6 else 0#6) ||| (if isMax then 29#6 else 0#6) |||
      (if isMaxu then 30#6 else 0#6) ||| (if isRol then 19#6 else 0#6) |||
      (if isRor then 20#6 else 0#6) ||| (if isSh1 then 32#6 else 0#6) |||
      (if isSh2 then 33#6 else 0#6) ||| (if isSh3 then 34#6 else 0#6) |||
      (if isBset then 35#6 else 0#6) ||| (if isBclr then 36#6 else 0#6) |||
      (if isBext then 38#6 else 0#6) ||| (if isBinv then 37#6 else 0#6) |||
      (if isEqz then 44#6 else 0#6) ||| (if isNez then 45#6 else 0#6) |||
      (if isPkh then 43#6 else 0#6) ||| (if isPack then 42#6 else 0#6)
    let prio : BitVec 6 :=
      if isAndn then 16#6 else if isOrn then 17#6 else if isXnor then 18#6
      else if isMin then 27#6 else if isMinu then 28#6 else if isMax then 29#6
      else if isMaxu then 30#6 else if isRol then 19#6 else if isRor then 20#6
      else if isSh1 then 32#6 else if isSh2 then 33#6 else if isSh3 then 34#6
      else if isBset then 35#6 else if isBclr then 36#6 else if isBext then 38#6
      else if isBinv then 37#6 else if isEqz then 44#6 else if isNez then 45#6
      else if isPkh then 43#6 else 42#6
    isAny = true → flat = prio := by
  revert f3 f7; decide

private theorem wbVal_onehot_eq (opc : BitVec 7) (g1 g2 g3 g4 g5 g6 : Bool)
    (v1 v2 v3 v4 v5 v6 : BitVec 32) :
    let b1 := (opc == 55#7) && g1
    let b2 := (opc == 23#7) && g2
    let b3 := (opc == 111#7) && g3
    let b4 := (opc == 103#7) && g4
    let b5 := (opc == 3#7) && g5
    let b6 := (opc == 51#7) && g6
    (if (b1 || (b2 || (b3 || (b4 || (b5 || b6))))) = true then
      ((if b1 = true then v1 else 0#32) |||
       (if b2 = true then v2 else 0#32) |||
       (if (b3 || b4) = true then v3 else 0#32) |||
       (if b5 = true then v4 else 0#32) |||
       (if b6 = true then v5 else 0#32))
     else v6) =
    (if b1 = true then v1 else if b2 = true then v2 else if (b3 || b4) = true then v3
     else if b5 = true then v4 else if b6 = true then v5 else v6) := by
  by_cases h1 : opc = 55#7
  · subst h1; cases g1 <;> simp [BitVec.or_zero]
  · by_cases h2 : opc = 23#7
    · subst h2; cases g2 <;> simp [BitVec.or_zero, BitVec.zero_or]
    · by_cases h3 : opc = 111#7
      · subst h3; cases g3 <;> simp [BitVec.or_zero, BitVec.zero_or]
      · by_cases h4 : opc = 103#7
        · subst h4; cases g4 <;> simp [BitVec.or_zero, BitVec.zero_or]
        · by_cases h5 : opc = 3#7
          · subst h5; cases g5 <;> simp [BitVec.or_zero, BitVec.zero_or]
          · by_cases h6 : opc = 51#7
            · subst h6; cases g6 <;> simp [BitVec.zero_or]
            · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
                beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6]

private theorem qExtractLoadData_expr_eq_spec
    (eRdata : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qExtractLoadData eRdata eOff eF3).interp =
      Spec.extractLoadData eRdata.interp eOff.interp eF3.interp :=
  qExtractLoadData_eq_spec eRdata.interp eOff.interp eF3.interp

private theorem qAlignStoreData_expr_eq_spec
    (eWval : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qAlignStoreData eWval eOff eF3).interp =
      Spec.alignStoreData eWval.interp eOff.interp eF3.interp :=
  qAlignStoreData_eq_spec eWval.interp eOff.interp eF3.interp

/-! ## 2. Exact Quartz-to-Spec Refinement, Safety, & T6 Noninterference (`<= std3`) -/

/-- Exact equality between synthesizable Quartz `qTv0CoreHarvard.interp` and
`coreHarvardExecMirror` on every active, unhalted, valid-instruction, non-IRQ, non-SYSTEM
(`opcode ≠ 0x73`) cycle — unconditionally even when `dbgEn = 1` or `csrKnown = 1` (`<= std3`). -/
theorem qTv0CoreHarvard_interp_eq_mirror (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7)
    (hNoWrap : st.2.1.toNat + (if inp.isComp == 1#1 then 1 else 2) < 2 ^ 20) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    (res.1, Tv0CoreHarvardOut.ofQ res.2) =
      coreHarvardExecMirror st inp.instr inp.isComp inp.rdata inp.mulDivResult
        inp.bioIn inp.cycleCnt := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only [instrOpcode] at hRst hEn hHalt hVal hNoIrq hNoSys hNoWrap ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq
  have hSysF : (instr.extractLsb' 0 7 == 0x73#7) = false := beq_false_of_ne hNoSys
  dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default,
    QType.defaultStruct, QExpr.btrue, QExpr.bfalse, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [hSysF, bv1_one_eq_zero, bv1_zero_eq_zero, bv1_true_and,
    bv1_ofBool_false_eq, bv1_zero_and, show (0#1 != 0#1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, bv_cast_eq,
    qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
    qIsLegalRegFast_expr_eq_spec, qHcAdder32_eq_spec, qParCmp32_eq_spec, qParAdd20_eq_spec,
    qExtractLoadDataFast_eq_spec, qAlignStoreDataFast_eq_spec,
    qHarvardAluBody_fst_eq,
    QExpr.interp, QPath.get, QType.structGetAt,
    memAlOk_eq_spec,
    bv1_one_and, bv1_ofBool_and, bv1_ofBool_or,
    bv1_ofBool_isZero, bv1_ofBool_bne_zero,
    bv32_bit0_isZero, bv5_bit4_isZero]
  have hic : (ic != 0#1) = (ic == 1#1) := by clear hNoWrap; revert ic; decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  simp only [hic, h0or, hor0,
    bv1_ofBool_or, bv1_ofBool_and, bv1_ofBool_eq_zero, bv1_ofBool_bne_zero,
    Bool.true_and]
  rw [pcNextSeq_narrow_eq pcHi (ic == 1#1) hNoWrap, immB_eq_quartz, immJ_eq_quartz]
  simp only [Bool.and_assoc,
    f7_rs2_eq_imm12 instr 0x30#7 0#5 0x600#12 rfl,
    f7_rs2_eq_imm12 instr 0x30#7 1#5 0x601#12 rfl,
    f7_rs2_eq_imm12 instr 0x30#7 2#5 0x602#12 rfl,
    f7_rs2_eq_imm12 instr 0x30#7 4#5 0x604#12 rfl,
    f7_rs2_eq_imm12 instr 0x30#7 5#5 0x605#12 rfl,
    f7_rs2_eq_imm12 instr 0x04#7 15#5 0x08F#12 rfl,
    f7_rs2_eq_imm12 instr 0x14#7 7#5 0x287#12 rfl,
    f7_rs2_eq_imm12 instr 0x34#7 24#5 0x698#12 rfl,
    f7_rs2_eq_imm12 instr 0x34#7 7#5 0x687#12 rfl]
  have hF7Imm : instr.extractLsb' 25 7 = (instr.extractLsb' 20 12).extractLsb' 5 7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 5 + i < 12 by omega, show 20 + (5 + i) = 25 + i by omega]
  have hZImm := zbbImmOp6_flat_eq (instr.extractLsb' 12 3) (instr.extractLsb' 25 7)
    (instr.extractLsb' 20 12) hF7Imm
  have hZReg := zbbRegOp6_flat_eq (instr.extractLsb' 12 3) (instr.extractLsb' 25 7)
  have hAluOp :
      ∀ (isBr isOI isOp isZI isZR : Bool) (zIF zIP zRF zRP base : BitVec 6),
        (isZI = true → zIF = zIP) → (isZR = true → zRF = zRP) →
        (if isBr = true then 8#6 else if (isOI && isZI) = true then zIF
         else if (isOp && isZR) = true then zRF else base) =
        (if isBr = true then 8#6 else if (isOI && isZI) = true then zIP
         else if (isOp && isZR) = true then zRP else base) := by
    intro isBr isOI isOp isZI isZR zIF zIP zRF zRP base hI hR
    cases isBr <;> cases isOI <;> cases isOp <;> cases isZI <;> cases isZR <;>
      simp [hI, hR]
  simp only [BitVec.or_zero, BitVec.or_assoc, Bool.or_assoc] at hZImm hZReg ⊢
  have hWb := wbVal_onehot_eq (instr.extractLsb' 0 7)
  simp only [BitVec.or_assoc] at hWb
  rw [hAluOp _ _ _ _ _ _ _ _ _ _ hZImm hZReg, hWb]
  dsimp only [coreHarvardExecMirror, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2,
    instrFunct7, immI, immS, immU, opcLui, opcAuipc, opcJal, opcJalr, opcBranch,
    Spec.opcLoad, Spec.opcStore, opcOpImm, opcOp, Spec.opcMiscM,
    isValidBranchF3, isValidLoadF3, isValidStoreF3]
  by_cases hBr : (instr.extractLsb' 0 7 == 99#7) = true
  · have hOp : instr.extractLsb' 0 7 = 99#7 := beq_iff_eq.mp hBr
    have hBrEv : ((((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immB instr).getLsbD 0) = false :=
      pc_add_even_getLsbD_zero pcHi (immB instr) (immB_getLsbD_zero instr)
    simp (config := { ground := true }) only [hOp, hBrEv, Bool.not_false,
      Bool.or_true, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc, Bool.and_assoc]
    cases hVf : (instr.extractLsb' 12 3 == 0#3 || (instr.extractLsb' 12 3 == 1#3 ||
        (instr.extractLsb' 12 3 == 4#3 || (instr.extractLsb' 12 3 == 5#3 ||
        (instr.extractLsb' 12 3 == 6#3 || instr.extractLsb' 12 3 == 7#3)))))
    · simp only [Bool.false_and, Bool.and_false, bv1_ofBool_false_eq, bv1_zero_and,
        show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      dsimp only [tv0CoreHarvardStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl
    · have hVf' : isValidBranchF3 (instr.extractLsb' 12 3) = true := by
        unfold isValidBranchF3; simpa [Bool.or_assoc] using hVf
      have hBrEq := fastBrCmp_branch_eq (instr.extractLsb' 12 3)
        (readRegBio24
          (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
          bioIn cyc (instr.extractLsb' 15 5))
        (readRegBio24
          (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
          bioIn cyc (instr.extractLsb' 20 5)) hVf'
      dsimp only at hBrEq
      simp only [hBrEq, bv1_ofBool_and_bne_zero, Bool.true_and, Bool.and_assoc, ↓reduceIte]
      dsimp only [tv0CoreHarvardStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl
  · have hBrF : (instr.extractLsb' 0 7 == 99#7) = false := Bool.eq_false_iff.mpr hBr
    by_cases hJal : (instr.extractLsb' 0 7 == 111#7) = true
    · have hOp : instr.extractLsb' 0 7 = 111#7 := beq_iff_eq.mp hJal
      have hJalEv : ((((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immJ instr).getLsbD 0) = false :=
        pc_add_even_getLsbD_zero pcHi (immJ instr) (immJ_getLsbD_zero instr)
      simp (config := { ground := true }) only [hOp, hJalEv, Bool.not_false, Bool.and_true,
        Bool.true_and, Bool.or_true, Bool.false_or, Bool.or_false,
        Bool.false_and, Bool.and_false, bv1_ofBool_false_eq, bv1_zero_and,
        show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.or_assoc, Bool.and_assoc]
      dsimp only [tv0CoreHarvardStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl
    · have hJalF : (instr.extractLsb' 0 7 == 111#7) = false := Bool.eq_false_iff.mpr hJal
      simp only [hBrF, hJalF, Bool.false_and, Bool.and_false, bv1_ofBool_false_eq, bv1_zero_and,
        show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.or_assoc, Bool.and_assoc]
      dsimp only [tv0CoreHarvardStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl

/-- **Master Theorem T1 (`qTv0CoreHarvard_refines_spec`, `<= std3`):**
Direct cycle-by-cycle ISA refinement of synthesizable Quartz `qTv0CoreHarvard.interp` against
`SpecHarvard.tv0HarvardStepWithMulDiv` across ALL RV32EC + ALL 18 `Zbb` + `Zba` + `Zbs` + `Zbkb` +
`Zbkc` + `Zicond` + ALL 8 `RV32M` + `FENCE`/`FENCE.I` + `BIO-Light` + `HALT`! -/
theorem qTv0CoreHarvard_refines_spec (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7)
    (hBio : coreBioCompat st inp.bioIn inp.instr)
    (hNoWrap : st.2.1.toNat + (if inp.isComp == 1#1 then 1 else 2) < 2 ^ 20)
    (hCtrlXip :
      (instrOpcode inp.instr = opcJal →
        ((coreHarvardStateToArch st).pc + immJ inp.instr).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode inp.instr = opcJalr →
        ((Spec.readRegBio (coreHarvardStateToArch st) (inp.bioIn.extractLsb' 0 8) inp.cycleCnt
          (instrRs1 inp.instr) + immI inp.instr) &&& 0xFFFFFFFE#32).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode inp.instr = opcBranch →
        ((coreHarvardStateToArch st).pc + immB inp.instr).extractLsb' 21 11 = 0#11)) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let (s', eff') :=
      tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata (inp.bioIn.extractLsb' 0 8) inp.cycleCnt inp.mulDivResult
    coreHarvardStateToArch res.1 = s' ∧
    coreHarvardOutToEffects out = eff' ∧
    out.nextPcFull = s'.pc := by
  have hEq := qTv0CoreHarvard_interp_eq_mirror st inp hRst hEn hHalt hVal hNoIrq hNoSys hNoWrap
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  dsimp only at hHalt hBio hNoWrap hCtrlXip hEq ⊢
  subst hHalt
  generalize hRes : qTv0CoreHarvard.interp
      ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()), inp.toQ) = res at hEq ⊢
  have hRef := coreHarvardExecMirror_refines_spec regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
    inp.instr inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt hBio hNoWrap hCtrlXip
  dsimp only at hEq hRef ⊢
  have h1 : res.1 =
      (coreHarvardExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt).1 :=
    congrArg Prod.fst hEq
  have h2 : Tv0CoreHarvardOut.ofQ res.2 =
      (coreHarvardExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt).2 :=
    congrArg Prod.snd hEq
  rw [h1, h2]
  exact hRef

/-- Closed-spec corollary: when `inp.mulDivResult = rvMulDivClmulEval ...`, `qTv0CoreHarvard.interp`
directly refines `SpecHarvard.tv0HarvardStep` (`<= std3`). -/
theorem qTv0CoreHarvard_refines_spec_muldiv (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7)
    (hBio : coreBioCompat st inp.bioIn inp.instr)
    (hNoWrap : st.2.1.toNat + (if inp.isComp == 1#1 then 1 else 2) < 2 ^ 20)
    (hCtrlXip :
      (instrOpcode inp.instr = opcJal →
        ((coreHarvardStateToArch st).pc + immJ inp.instr).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode inp.instr = opcJalr →
        ((Spec.readRegBio (coreHarvardStateToArch st) (inp.bioIn.extractLsb' 0 8) inp.cycleCnt
          (instrRs1 inp.instr) + immI inp.instr) &&& 0xFFFFFFFE#32).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode inp.instr = opcBranch →
        ((coreHarvardStateToArch st).pc + immB inp.instr).extractLsb' 21 11 = 0#11))
    (hMd : inp.mulDivResult = rvMulDivClmulEval
      (isHarvardClmul (instrFunct3 inp.instr) (instrFunct7 inp.instr))
      (instrFunct3 inp.instr)
      (Spec.readRegBio (coreHarvardStateToArch st) (inp.bioIn.extractLsb' 0 8)
        inp.cycleCnt (instrRs1 inp.instr))
      (Spec.readRegBio (coreHarvardStateToArch st) (inp.bioIn.extractLsb' 0 8)
        inp.cycleCnt (instrRs2 inp.instr))) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let (s', eff') :=
      tv0HarvardStep (coreHarvardStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata (inp.bioIn.extractLsb' 0 8) inp.cycleCnt
    coreHarvardStateToArch res.1 = s' ∧
    coreHarvardOutToEffects out = eff' ∧
    out.nextPcFull = s'.pc := by
  have h :=
    qTv0CoreHarvard_refines_spec st inp hRst hEn hHalt hVal hNoIrq hNoSys hBio hNoWrap hCtrlXip
  dsimp only [tv0HarvardStep] at h ⊢
  rw [← hMd]
  exact h

/-- Invalid instructions (`rstN = 1`, `en = 1`, `halted = 0`, `irqTake = 0`, `instrValid = 0`)
enter sticky `HALT` with empty effects (`<= std3`). -/
theorem qTv0CoreHarvard_invalid_halts (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hNoIrq : inp.irqTake = 0#1) (hInv : inp.instrValid = 0#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
              0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    coreHarvardOutToEffects out = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hNoIrq hInv ⊢
  subst hRst; subst hEn; subst hHalt; subst hNoIrq; subst hInv
  have h01 : ∀ x : BitVec 1, ((1#1 &&& (1#1 &&& (1#1 &&& 0#1))) &&& x) = 0#1 := by decide
  refine ⟨?_, ?_⟩
  · dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv1_zero_and]
    rfl
  · have hOut : ∀ (a b c d e : BitVec 1) (addr wd oa ob : BitVec 32)
        (ws : BitVec 4) (f3 : BitVec 3),
        let oL := (1#1 &&& (1#1 &&& (1#1 &&& 0#1))) &&& a
        let oS := (1#1 &&& (1#1 &&& (1#1 &&& 0#1))) &&& b
        let oM := (1#1 &&& (1#1 &&& (1#1 &&& 0#1))) &&& c
        let oF := (1#1 &&& (1#1 &&& (1#1 &&& 0#1))) &&& d
        ({ memOp :=
            { isLoad := oL == 1#1, isStore := oS == 1#1
            , addr := if ((oL ||| oS) != 0#1) = true then addr else 0#32
            , wdata := if (oS != 0#1) = true then wd else 0#32
            , wstrb := if (oS != 0#1) = true then ws else 0#4
            , funct3 := if ((oL ||| oS) != 0#1) = true then f3 else 0#3 }
         , fenceI := oF == 1#1
         , mulDiv :=
            { req := oM == 1#1
            , isClmul := (oM &&& e) == 1#1
            , f3 := if (oM != 0#1) = true then f3 else 0#3
            , opA := if (oM != 0#1) = true then oa else 0#32
            , opB := if (oM != 0#1) = true then ob else 0#32 }
         , isMulDiv := oM == 1#1
         , isDiv := (oM == 1#1) && !((oM &&& e) == 1#1) &&
             (if (oM != 0#1) = true then f3 else 0#3).getLsbD 2 } :
         HarvardStepEffects) = {} := by
      intro a b c d e addr wd oa ob ws f3
      simp only [h01, bv1_zero_and]; rfl
    exact hOut _ _ _ _ _ _ _ _ _ _ _

/-- Halted states (`rstN = 1`, `halted = 1`) emit empty effects `{}` (`<= std3`). -/
theorem qTv0CoreHarvard_halted_empty (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    coreHarvardOutToEffects
      (Tv0CoreHarvardOut.ofQ (qTv0CoreHarvard.interp (st, inp.toQ)).2) = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  have hOut : ∀ (it' iv' a b c d e : BitVec 1) (addr wd oa ob : BitVec 32)
      (ws : BitVec 4) (f3 : BitVec 3),
      let oL := (1#1 &&& (0#1 &&& (it' &&& iv'))) &&& a
      let oS := (1#1 &&& (0#1 &&& (it' &&& iv'))) &&& b
      let oM := (1#1 &&& (0#1 &&& (it' &&& iv'))) &&& c
      let oF := (1#1 &&& (0#1 &&& (it' &&& iv'))) &&& d
      ({ memOp :=
          { isLoad := oL == 1#1, isStore := oS == 1#1
          , addr := if ((oL ||| oS) != 0#1) = true then addr else 0#32
          , wdata := if (oS != 0#1) = true then wd else 0#32
          , wstrb := if (oS != 0#1) = true then ws else 0#4
          , funct3 := if ((oL ||| oS) != 0#1) = true then f3 else 0#3 }
       , fenceI := oF == 1#1
       , mulDiv :=
          { req := oM == 1#1
          , isClmul := (oM &&& e) == 1#1
          , f3 := if (oM != 0#1) = true then f3 else 0#3
          , opA := if (oM != 0#1) = true then oa else 0#32
          , opB := if (oM != 0#1) = true then ob else 0#32 }
       , isMulDiv := oM == 1#1
       , isDiv := (oM == 1#1) && !((oM &&& e) == 1#1) &&
           (if (oM != 0#1) = true then f3 else 0#3).getLsbD 2 } :
       HarvardStepEffects) = {} := by
    intro it' iv' a b c d e addr wd oa ob ws f3
    simp only [bv1_zero_and, bv1_one_and]; rfl
  exact hOut _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Vectored Hardware IRQ / `Sdtrig` Redirect (`qTv0CoreHarvard_irq_take_redirects`, `<= std3`):**
When `irqTake = 1#1` on an active unhalted cycle, `qTv0CoreHarvard` atomically redirects `pcHi` to
`trapTarget[31:1]`, preserves ALL 15 GPRs and BIO registers untouched, clears `qwaitReq`, and
suppresses all memory, mul/div, `fenceI`, `isMret`, and `isEbreakTrap` side effects! -/
theorem qTv0CoreHarvard_irq_take_redirects (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hIrq : inp.irqTake = 1#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, (inp.trapTarget &&& 0xFFFFFFFE#32).extractLsb' 1 20, 0#1,
              st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧ out.mulDivReq = 0#1 ∧
    out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧ out.isEbreakTrap = 0#1 ∧
    out.nextPcFull = (inp.trapTarget &&& 0xFFFFFFFE#32) := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hIrq ⊢
  subst hRst; subst hEn; subst hHalt; subst hIrq
  have hor1 : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have h10 : (1#1 &&& 0#1) = 0#1 := rfl
  dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [bv1_one_eq_zero, bv1_zero_eq_zero, bv1_ofBool_false_eq,
    show BitVec.ofBool true = 1#1 from rfl, bv1_zero_and, bv1_one_and, hor1, h10,
    show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- **`MRET` Return Theorem (`qTv0CoreHarvard_mret_returns`, `<= std3`):**
When executing `MRET` (`0x30200073`) with aligned `mepc` (`mepc[0] = 0`) and `irqTake = 0`,
`qTv0CoreHarvard` returns to `mepc`, preserves all GPRs and BIO registers, emits `isMret = 1#1`,
and suppresses all memory/mulDiv/`fenceI`/`isEbreakTrap` effects. -/
theorem qTv0CoreHarvard_mret_returns (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x30200073#32)
    (hAlign : inp.mepc.extractLsb' 0 1 = 0#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, inp.mepc.extractLsb' 1 20, 0#1,
              st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧ out.mulDivReq = 0#1 ∧
    out.fenceI = 0#1 ∧ out.isMret = 1#1 ∧ out.isEbreakTrap = 0#1 ∧
    out.nextPcFull = inp.mepc := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr hAlign ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp (config := { ground := true }) only [hAlign, h0and, h1and, hor0, h0or, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **`EBREAK` Debug vs. HALT Theorem (`qTv0CoreHarvard_ebreak_dbg_vs_halt`, `<= std3`):**
On `EBREAK` (`0x00100073`):
1. When `dbgEn = 0#1` (reset default and forced whenever `wdtLock = 1`, preserving `T3`), `EBREAK`
   enters sticky `HALT` with `isEbreakTrap = 0#1` and zero side effects.
2. When `dbgEn = 1#1` and `trapTarget[0] = 0`, `EBREAK` traps to `trapTarget` without halting,
   emits `isEbreakTrap = 1#1`, and preserves all GPRs and BIO registers. -/
theorem qTv0CoreHarvard_ebreak_dbg_vs_halt (st : tv0CoreHarvardStateTy.interp)
    (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x00100073#32) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    (inp.dbgEn = 0#1 →
      res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
                0#1, st.2.2.2.2.2.2.2.1, ()) ∧
      out.isEbreakTrap = 0#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1) ∧
    (inp.dbgEn = 1#1 → inp.trapTarget.extractLsb' 0 1 = 0#1 →
      res.1 = (st.1, inp.trapTarget.extractLsb' 1 20, 0#1,
                st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
      out.isEbreakTrap = 1#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
      out.nextPcFull = inp.trapTarget) := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  constructor
  · intro hDe; subst hDe
    dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
      Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp (config := { ground := true }) only [h0and, h1and, hor0, ↓reduceIte]
    repeat' constructor
    all_goals first | rfl | trivial
  · intro hDe hAl; subst hDe
    dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
      Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp (config := { ground := true }) only [hAl, h0and, h1and, hor0, h0or, ↓reduceIte]
    repeat' constructor
    all_goals first | rfl | trivial

/-- **`WFI` → `WFE` Alias Theorem (`qTv0CoreHarvard_wfi_signals`, `<= std3`):**
On `WFI` (`0x10500073#32`), `qTv0CoreHarvard` advances `pc` by `2` or `4` without halting,
preserves all 15 GPRs and BIO registers untouched, clears `qwaitReq`, emits `out.isWfi = 1#1`,
and suppresses all memory, mul/div, `fenceI`, `isMret`, `isEbreakTrap`, and `csrWe` effects. -/
theorem qTv0CoreHarvard_wfi_signals (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x10500073#32)
    (hNoWrap : st.2.1.toNat + (if (inp.isComp != 0#1) = true then 1 else 2) < 2 ^ 20) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let pcNext := ((0#11 ++ st.2.1) ++ 0#1) + (if (inp.isComp != 0#1) = true then 2#32 else 4#32)
    res.1 = (st.1, pcNext.extractLsb' 1 20, 0#1,
              st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    out.isWfi = 1#1 ∧ out.csrWe = 0#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧ out.isEbreakTrap = 0#1 ∧
    out.nextPcFull = pcNext := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr hNoWrap ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp (config := { ground := true }) only [qParAdd20_eq_spec, QExpr.interp, QPath.get,
    QType.structGetAt, h0and, h1and, hor0, h0or, ↓reduceIte, bv_cast_eq]
  dsimp only [tv0CoreHarvardStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
  have hPc := pcNextSeq_narrow_eq pcHi (ic != 0#1) hNoWrap
  refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hPc⟩
  exact congrArg (fun v : BitVec 32 =>
    (regs, v.extractLsb' 1 20, 0#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ())) hPc

/-- **Hardware-Level T6 Constant-Time Noninterference (`qTv0CoreHarvard_ct_noninterference`):**
Across ALL active RV32E ALU + all 18 `Zbb` + `Zba` + `Zbs` + `Zbkb` + `Zbkc` + `Zicond` + all 8
`RV32M` + `LUI`/`AUIPC`/`FENCE`/`FENCE.I` instructions writing to GPRs (`x0..x15`), secret
registers `x1..x15` and `mulDivResult` have zero effect on `nextPc`, `halted`, BIO/qwait state,
memory bus pins, `fenceI`, `mulDivReq`, `mulDivIsClmul`, `mulDivF3`, or `nextPcFull`. -/
theorem qTv0CoreHarvard_ct_noninterference
    (st1 st2 : tv0CoreHarvardStateTy.interp) (inp1 inp2 : Tv0CoreHarvardIn)
    (hRst1 : inp1.rstN = 1#1) (hEn1 : inp1.en = 1#1)
    (hHalt1 : st1.2.2.1 = 0#1) (hVal1 : inp1.instrValid = 1#1)
    (hNoIrq1 : inp1.irqTake = 0#1)
    (hRst2 : inp2.rstN = 1#1) (hEn2 : inp2.en = 1#1)
    (hHalt2 : st2.2.2.1 = 0#1) (hVal2 : inp2.instrValid = 1#1)
    (hNoIrq2 : inp2.irqTake = 0#1)
    (hInstr : inp1.instr = inp2.instr) (hComp : inp1.isComp = inp2.isComp)
    (hRdata : inp1.rdata = inp2.rdata) (hBioIn : inp1.bioIn = inp2.bioIn)
    (hCyc : inp1.cycleCnt = inp2.cycleCnt)
    (hPc : (coreHarvardStateToArch st1).pc = (coreHarvardStateToArch st2).pc)
    (hBioOut : (coreHarvardStateToArch st1).bioOut = (coreHarvardStateToArch st2).bioOut)
    (hBioDir : (coreHarvardStateToArch st1).bioDir = (coreHarvardStateToArch st2).bioDir)
    (hBioMask : (coreHarvardStateToArch st1).bioMask = (coreHarvardStateToArch st2).bioMask)
    (hQwReq : (coreHarvardStateToArch st1).qwaitReq = (coreHarvardStateToArch st2).qwaitReq)
    (hQwMsk : (coreHarvardStateToArch st1).qwaitMsk = (coreHarvardStateToArch st2).qwaitMsk)
    (hBio1 : coreBioCompat st1 inp1.bioIn inp1.instr)
    (hBio2 : coreBioCompat st2 inp2.bioIn inp2.instr)
    (hOpc : instrOpcode inp1.instr = opcLui ∨ instrOpcode inp1.instr = opcAuipc ∨
            instrOpcode inp1.instr = opcOpImm ∨ instrOpcode inp1.instr = opcOp ∨
            instrOpcode inp1.instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd inp1.instr) = true)
    (hNoWrap1 : st1.2.1.toNat + (if inp1.isComp == 1#1 then 1 else 2) < 2 ^ 20) :
    let r1 := qTv0CoreHarvard.interp (st1, inp1.toQ)
    let r2 := qTv0CoreHarvard.interp (st2, inp2.toQ)
    let o1 := Tv0CoreHarvardOut.ofQ r1.2
    let o2 := Tv0CoreHarvardOut.ofQ r2.2
    let e1 := coreHarvardOutToEffects o1
    let e2 := coreHarvardOutToEffects o2
    (coreHarvardStateToArch r1.1).pc = (coreHarvardStateToArch r2.1).pc ∧
    (coreHarvardStateToArch r1.1).halted = (coreHarvardStateToArch r2.1).halted ∧
    (coreHarvardStateToArch r1.1).bioOut = (coreHarvardStateToArch r2.1).bioOut ∧
    (coreHarvardStateToArch r1.1).bioDir = (coreHarvardStateToArch r2.1).bioDir ∧
    (coreHarvardStateToArch r1.1).bioMask = (coreHarvardStateToArch r2.1).bioMask ∧
    (coreHarvardStateToArch r1.1).qwaitReq = (coreHarvardStateToArch r2.1).qwaitReq ∧
    (coreHarvardStateToArch r1.1).qwaitMsk = (coreHarvardStateToArch r2.1).qwaitMsk ∧
    e1.memOp = e2.memOp ∧ e1.fenceI = e2.fenceI ∧
    e1.mulDiv.req = e2.mulDiv.req ∧ e1.mulDiv.isClmul = e2.mulDiv.isClmul ∧
    e1.mulDiv.f3 = e2.mulDiv.f3 ∧
    e1.isMulDiv = e2.isMulDiv ∧ e1.isDiv = e2.isDiv ∧
    o1.nextPcFull = o2.nextPcFull := by
  have hNoSys1 : instrOpcode inp1.instr ≠ 0x73#7 := by
    intro hS; rcases hOpc with h | h | h | h | h <;> (rw [h] at hS; cases hS)
  have hNoSys2 : instrOpcode inp2.instr ≠ 0x73#7 := by rw [← hInstr]; exact hNoSys1
  have hPcHiEq : st1.2.1 = st2.2.1 := by
    have h12 : (((0#11 ++ st1.2.1) ++ 0#1 : BitVec 32)).extractLsb' 1 20 =
        (((0#11 ++ st2.2.1) ++ 0#1 : BitVec 32)).extractLsb' 1 20 := congrArg (fun v =>
          v.extractLsb' 1 20) hPc
    have hExt : ∀ x : BitVec 20, (((0#11 ++ x) ++ 0#1 : BitVec 32)).extractLsb' 1 20 = x := by
      intro x; have hx := x.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.zero_mod, Nat.zero_mul,
        Nat.zero_or, Nat.or_zero]
      omega
    simpa [hExt] using h12
  have hNoWrap2 : st2.2.1.toNat + (if inp2.isComp == 1#1 then 1 else 2) < 2 ^ 20 := by
    rw [← hPcHiEq, ← hComp]; exact hNoWrap1
  have hNotCtrl : ∀ (i : BitVec 32), instrOpcode i = instrOpcode inp1.instr →
      instrOpcode i ≠ opcJal ∧ instrOpcode i ≠ opcJalr ∧ instrOpcode i ≠ opcBranch := by
    intro i hi; rw [hi]
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro hc; rcases hOpc with h | h | h | h | h <;> (rw [h] at hc; cases hc))
  have hNc1 := hNotCtrl inp1.instr rfl
  have hNc2 := hNotCtrl inp2.instr (congrArg instrOpcode hInstr.symm)
  have h1 := qTv0CoreHarvard_refines_spec st1 inp1 hRst1 hEn1 hHalt1 hVal1 hNoIrq1 hNoSys1 hBio1
    hNoWrap1 ⟨fun h => absurd h hNc1.1, fun h => absurd h hNc1.2.1, fun h => absurd h hNc1.2.2⟩
  have h2 := qTv0CoreHarvard_refines_spec st2 inp2 hRst2 hEn2 hHalt2 hVal2 hNoIrq2 hNoSys2 hBio2
    hNoWrap2 ⟨fun h => absurd h hNc2.1, fun h => absurd h hNc2.2.1, fun h => absurd h hNc2.2.2⟩
  have hHaltEq : (coreHarvardStateToArch st1).halted = (coreHarvardStateToArch st2).halted := by
    rcases st1 with ⟨_, _, hlt1, _, _, _, _, _, ⟨⟩⟩
    rcases st2 with ⟨_, _, hlt2, _, _, _, _, _, ⟨⟩⟩
    dsimp only at hHalt1 hHalt2; subst hHalt1; subst hHalt2; rfl
  have hCt := tv0HarvardStepWithMulDiv_ct_noninterference
    (coreHarvardStateToArch st1) (coreHarvardStateToArch st2)
    inp1.instr true (inp1.isComp == 1#1) inp1.rdata (inp1.bioIn.extractLsb' 0 8) inp1.cycleCnt
    inp1.mulDivResult inp2.mulDivResult
    hPc hHaltEq hBioOut hBioDir hBioMask hQwReq hQwMsk hOpc hRdGpr
  dsimp only at h1 h2 hCt ⊢
  rw [← hInstr, ← hComp, ← hRdata, ← hBioIn, ← hCyc] at h2
  rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
  exact ⟨hCt.1, hCt.2.1, hCt.2.2.1, hCt.2.2.2.1, hCt.2.2.2.2.1, hCt.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.2.2.2, hCt.1⟩

/-- Encode `ADDI rd, rs1, imm12` (`opcode = 19#7`, `funct3 = 0#3`). -/
def mkAddi (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  (((imm12 ++ rs1) ++ 0#3) ++ rd) ++ 19#7

private theorem mkAddi_fields (rd rs1 : BitVec 5) (imm12 : BitVec 12) :
    let w := mkAddi rd rs1 imm12
    instrOpcode w = 19#7 ∧ instrRd w = rd ∧ instrFunct3 w = 0#3 ∧
    instrRs1 w = rs1 ∧ w.extractLsb' 20 12 = imm12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkAddi, instrOpcode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkAddi, instrRd, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show ¬(7 + i < 7) by omega,
      show 7 + i - 7 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkAddi, instrFunct3, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show ¬(12 + i < 7) by omega,
      show ¬(12 + i - 7 < 5) by omega, show 12 + i - 7 - 5 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkAddi, instrRs1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show ¬(15 + i < 7) by omega,
      show ¬(15 + i - 7 < 5) by omega, show ¬(15 + i - 7 - 5 < 3) by omega,
      show 15 + i - 7 - 5 - 3 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkAddi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show ¬(20 + i < 7) by omega,
      show ¬(20 + i - 7 < 5) by omega, show ¬(20 + i - 7 - 5 < 3) by omega,
      show ¬(20 + i - 7 - 5 - 3 < 5) by omega, show 20 + i - 7 - 5 - 3 - 5 = i by omega, ↓reduceIte]

private theorem bv11_cat_hi3 (b : BitVec 3) (lo : BitVec 8) :
    ((b ++ lo : BitVec 11)).extractLsb' 8 3 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

private theorem bv32_ext8_3_0_1 (x : BitVec 32) :
    (x.extractLsb' 8 3).extractLsb' 0 1 = x.extractLsb' 8 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by decide, show (0 : Nat) < 3 by decide,
    decide_true, Bool.true_and, Nat.add_zero]

private theorem bv11_ext8_3_0_1 (x : BitVec 11) :
    (x.extractLsb' 8 3).extractLsb' 0 1 = x.extractLsb' 8 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by decide, show (0 : Nat) < 3 by decide,
    decide_true, Bool.true_and, Nat.add_zero]

private theorem bv3_or_ext0_1 (a b : BitVec 3) :
    (a ||| b).extractLsb' 0 1 = (a.extractLsb' 0 1 ||| b.extractLsb' 0 1) := by
  revert a b; decide

private theorem bv3_and_ext0_1 (a b : BitVec 3) :
    (a &&& b).extractLsb' 0 1 = (a.extractLsb' 0 1 &&& b.extractLsb' 0 1) := by
  revert a b; decide

private theorem evalAluHarvard_add0 (a b : BitVec 32) :
    evalAluHarvard ((0#2 ++ 0#1) ++ 0#3) a b = a + b := by
  have h0 : ((0#2 ++ 0#1) ++ 0#3 : BitVec 6) = 0#6 := by decide
  rw [h0]; rfl

private theorem mirror_addi_state (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20) (hlt : BitVec 1)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwr : BitVec 1) (qwm : BitVec 4)
    (isComp : BitVec 1) (rdata mdRes : BitVec 32) (bioIn : BitVec 24) (cyc : BitVec 32)
    (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hOpc : instrOpcode w = 19#7) (hRd : instrRd w = rd) (hF3 : instrFunct3 w = 0#3)
    (hRs1 : instrRs1 w = rs1) (hI12 : w.extractLsb' 20 12 = imm12)
    (hRdOk : Spec.isLegalReg rd = true) (hRs1Ok : Spec.isLegalReg rs1 = true)
    (hNot20 : rd ≠ 20#5) (hNot24 : rd ≠ 24#5) (hNot25 : rd ≠ 25#5) :
    let st : tv0CoreHarvardStateTy.interp :=
      (regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ())
    let wbVal := readRegBio24 st bioIn cyc rs1 + BitVec.signExtend 32 imm12
    let wb8 := wbVal.extractLsb' 0 8
    let bioOutLo8 := bioOut.extractLsb' 0 8
    let bioOutHi3 := bioOut.extractLsb' 8 3
    let bioOutUpd : BitVec 11 :=
      if rd == 21#5 then
        wbVal.extractLsb' 8 3 ++ ((bioOutLo8 &&& ~~~bioMask) ||| (wb8 &&& bioMask))
      else if rd == 22#5 then
        (bioOutHi3 ||| wbVal.extractLsb' 8 3) ++ (bioOutLo8 ||| (wb8 &&& bioMask))
      else if rd == 23#5 then
        (bioOutHi3 &&& wbVal.extractLsb' 8 3) ++ (bioOutLo8 &&& (wb8 ||| ~~~bioMask))
      else bioOut
    let wrGpr := rd.toNat < 16 && rd != 0#5
    let regsUpd :=
      if wrGpr then regs.modify (rd.extractLsb' 0 4 - 1#4).toNat (fun _ => wbVal) else regs
    let pcNext := ((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + (if isComp == 1#1 then 2#32 else 4#32)
    (coreHarvardExecMirror st w isComp rdata mdRes bioIn cyc).1 =
      (regsUpd, pcNext.extractLsb' 1 20, 0#1, bioOutUpd, bioDir, bioMask, 0#1, qwm, ()) := by
  dsimp only [coreHarvardExecMirror, immI]
  rw [hOpc, hRd, hF3, hRs1, hI12, hRdOk, hRs1Ok]
  simp only [show (19#7 == opcLui) = false from rfl,
    show (19#7 == opcAuipc) = false from rfl, show (19#7 == opcJal) = false from rfl,
    show (19#7 == opcJalr) = false from rfl, show (19#7 == opcBranch) = false from rfl,
    show (19#7 == Spec.opcLoad) = false from rfl, show (19#7 == Spec.opcStore) = false from rfl,
    show (19#7 == opcOpImm) = true from rfl, show (19#7 == opcOp) = false from rfl,
    show (19#7 == Spec.opcMiscM) = false from rfl,
    show (0#3 == 1#3) = false from rfl, show (0#3 == 5#3) = false from rfl,
    beq_false_of_ne hNot20, beq_false_of_ne hNot24, beq_false_of_ne hNot25,
    Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
    Bool.not_true, Bool.not_false, ↓reduceIte, evalAluHarvard_add0]
  rfl

/-- **Pass 5D `BIO-9..11` Unmasked Strobe & Atomic `x21[23:0]` Read Contract (`<= std3`):**
1. Writing `x21`, setting `x22`, or clearing (AND-mask) `x23` updates all 3 high bits `bioOut[10:8]`
   (`BIO-9`/`BIO-10`/`BIO-11`) unconditionally in 1 cycle regardless of `bioMask` (leaving
   `bioMask` unchanged): `x21 → wbVal[10:8]`, `x22 → bioOut[10:8] ||| wbVal[10:8]`,
   `x23 → bioOut[10:8] &&& wbVal[10:8]`.
2. `ADDI x1, x21, 0` atomically reads all 24 bits of `inp.bioIn` (`extiPend ++ uiSync2 ++
   pinBioIn`) zero-extended to 32 bits (`0#8 ++ inp.bioIn`) in 1 cycle! -/
theorem qTv0CoreHarvard_bio9_11_ops (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) (hNoIrq : inp.irqTake = 0#1)
    (hNoWrap : st.2.1.toNat + (if inp.isComp == 1#1 then 1 else 2) < 2 ^ 20) :
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 21#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 3 = (BitVec.signExtend 32 imm12).extractLsb' 8 3 ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 22#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 3 =
        (st.2.2.2.1.extractLsb' 8 3 ||| (BitVec.signExtend 32 imm12).extractLsb' 8 3) ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 23#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 3 =
        (st.2.2.2.1.extractLsb' 8 3 &&& (BitVec.signExtend 32 imm12).extractLsb' 8 3) ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (let w := mkAddi 1#5 21#5 0#12
     let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
     res.1.1.getD 0#32 0 = inp.bioIn.setWidth 32) := by
  refine ⟨fun imm12 => ?_, fun imm12 => ?_, fun imm12 => ?_, ?_⟩
  · obtain ⟨hOpc, hRd, hF3, hRs1, hI12⟩ := mkAddi_fields 21#5 0#5 imm12
    have hEq := qTv0CoreHarvard_interp_eq_mirror st { inp with instr := mkAddi 21#5 0#5 imm12 }
      hRst hEn hHalt hVal hNoIrq (by rw [hOpc]; decide) hNoWrap
    dsimp only; rw [congrArg Prod.fst hEq]
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hM := mirror_addi_state regs pcHi hlt bioOut bioDir bioMask qwr qwm
      inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt
      (mkAddi 21#5 0#5 imm12) 21#5 0#5 imm12 hOpc hRd hF3 hRs1 hI12 rfl rfl
      (by decide) (by decide) (by decide)
    dsimp only at hM ⊢; rw [hM]
    simp (config := { ground := true }) only [readRegBio24, ↓reduceIte, BitVec.zero_add,
      bv11_cat_hi3, and_self]
  · obtain ⟨hOpc, hRd, hF3, hRs1, hI12⟩ := mkAddi_fields 22#5 0#5 imm12
    have hEq := qTv0CoreHarvard_interp_eq_mirror st { inp with instr := mkAddi 22#5 0#5 imm12 }
      hRst hEn hHalt hVal hNoIrq (by rw [hOpc]; decide) hNoWrap
    dsimp only; rw [congrArg Prod.fst hEq]
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hM := mirror_addi_state regs pcHi hlt bioOut bioDir bioMask qwr qwm
      inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt
      (mkAddi 22#5 0#5 imm12) 22#5 0#5 imm12 hOpc hRd hF3 hRs1 hI12 rfl rfl
      (by decide) (by decide) (by decide)
    dsimp only at hM ⊢; rw [hM]
    simp (config := { ground := true }) only [readRegBio24, ↓reduceIte, BitVec.zero_add,
      bv11_cat_hi3, and_self]
  · obtain ⟨hOpc, hRd, hF3, hRs1, hI12⟩ := mkAddi_fields 23#5 0#5 imm12
    have hEq := qTv0CoreHarvard_interp_eq_mirror st { inp with instr := mkAddi 23#5 0#5 imm12 }
      hRst hEn hHalt hVal hNoIrq (by rw [hOpc]; decide) hNoWrap
    dsimp only; rw [congrArg Prod.fst hEq]
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hM := mirror_addi_state regs pcHi hlt bioOut bioDir bioMask qwr qwm
      inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt
      (mkAddi 23#5 0#5 imm12) 23#5 0#5 imm12 hOpc hRd hF3 hRs1 hI12 rfl rfl
      (by decide) (by decide) (by decide)
    dsimp only at hM ⊢; rw [hM]
    simp (config := { ground := true }) only [readRegBio24, ↓reduceIte, BitVec.zero_add,
      bv11_cat_hi3, and_self]
  · obtain ⟨hOpc, hRd, hF3, hRs1, hI12⟩ := mkAddi_fields 1#5 21#5 0#12
    have hEq := qTv0CoreHarvard_interp_eq_mirror st { inp with instr := mkAddi 1#5 21#5 0#12 }
      hRst hEn hHalt hVal hNoIrq (by rw [hOpc]; decide) hNoWrap
    dsimp only; rw [congrArg Prod.fst hEq]
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hM := mirror_addi_state regs pcHi hlt bioOut bioDir bioMask qwr qwm
      inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt
      (mkAddi 1#5 21#5 0#12) 1#5 21#5 0#12 hOpc hRd hF3 hRs1 hI12 rfl rfl
      (by decide) (by decide) (by decide)
    dsimp only at hM ⊢; rw [hM]
    simp (config := { ground := true }) only [readRegBio24, ↓reduceIte, BitVec.add_zero]
    exact QVec.getD_modify_eq 0#32 regs (fun _ => inp.bioIn.setWidth 32) (by decide)

/-- **Pass 5C `BIO-9` Dedicated Strobe & Atomic `x21[23:0]` Read Contract (`<= std3`):**
Bit-8 projection of `qTv0CoreHarvard_bio9_11_ops` preserving exact Pass-5C headline API. -/
theorem qTv0CoreHarvard_bio9_ops (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) (hNoIrq : inp.irqTake = 0#1)
    (hNoWrap : st.2.1.toNat + (if inp.isComp == 1#1 then 1 else 2) < 2 ^ 20) :
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 21#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 1 = (BitVec.signExtend 32 imm12).extractLsb' 8 1 ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 22#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 1 =
        (st.2.2.2.1.extractLsb' 8 1 ||| (BitVec.signExtend 32 imm12).extractLsb' 8 1) ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (∀ (imm12 : BitVec 12),
      let w := mkAddi 23#5 0#5 imm12
      let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
      res.1.2.2.2.1.extractLsb' 8 1 =
        (st.2.2.2.1.extractLsb' 8 1 &&& (BitVec.signExtend 32 imm12).extractLsb' 8 1) ∧
      res.1.2.2.2.2.2.1 = st.2.2.2.2.2.1) ∧
    (let w := mkAddi 1#5 21#5 0#12
     let res := qTv0CoreHarvard.interp (st, { inp with instr := w }.toQ)
     res.1.1.getD 0#32 0 = inp.bioIn.setWidth 32) := by
  obtain ⟨h21, h22, h23, hRd⟩ :=
    qTv0CoreHarvard_bio9_11_ops st inp hRst hEn hHalt hVal hNoIrq hNoWrap
  refine ⟨fun imm12 => ?_, fun imm12 => ?_, fun imm12 => ?_, hRd⟩
  · have ⟨hB, hM⟩ := h21 imm12
    refine ⟨?_, hM⟩
    rw [← bv11_ext8_3_0_1, hB, bv32_ext8_3_0_1]
  · have ⟨hB, hM⟩ := h22 imm12
    refine ⟨?_, hM⟩
    rw [← bv11_ext8_3_0_1, hB, bv3_or_ext0_1, bv11_ext8_3_0_1, bv32_ext8_3_0_1]
  · have ⟨hB, hM⟩ := h23 imm12
    refine ⟨?_, hM⟩
    rw [← bv11_ext8_3_0_1, hB, bv3_and_ext0_1, bv11_ext8_3_0_1, bv32_ext8_3_0_1]

/-- **R31 `HIGH-3` `ECALL` Clean Halt Theorem (`qTv0CoreHarvard_ecall_halts`, `<= std3`):**
On `ECALL` (`0x00000073#32`) with `irqTake = 0`, `qTv0CoreHarvard` enters sticky `HALT` cleanly
(`instrOk = 0`), preserves GPRs, PC, and BIO state, and suppresses all memory/CSR/mul/trap
outputs. -/
theorem qTv0CoreHarvard_ecall_halts (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x00000073#32) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
              0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    out.csrWe = 0#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧
    out.isEbreakTrap = 0#1 ∧ out.isWfi = 0#1 := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
    Tv0CoreHarvardIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp (config := { ground := true }) only [h0and, h1and, hor0, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- Encode `CSR*` (`opcode = 0x73#7`, `funct3 ∈ {1,2,3,5,6,7}`). -/
def mkCsr (csr12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) : BitVec 32 :=
  (((csr12 ++ rs1) ++ f3) ++ rd) ++ 0x73#7

private theorem mkCsr_fields (csr12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (hF3Ne0 : f3 ≠ 0#3) :
    let w := mkCsr csr12 rs1 f3 rd
    w.extractLsb' 0 7 = 0x73#7 ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = csr12 ∧
    (w == 0x30200073#32) = false ∧ (w == 0x00100073#32) = false ∧
    (w == 0x10500073#32) = false := by
  have hOpc : (mkCsr csr12 rs1 f3 rd).extractLsb' 0 7 = 0x73#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkCsr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hRd : (mkCsr csr12 rs1 f3 rd).extractLsb' 7 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkCsr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, show ¬(7 + i < 7) by omega, show 7 + i - 7 = i by omega, ↓reduceIte]
  have hF3 : (mkCsr csr12 rs1 f3 rd).extractLsb' 12 3 = f3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkCsr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, show ¬(12 + i < 7) by omega, show ¬(12 + i - 7 < 5) by omega,
      show 12 + i - 7 - 5 = i by omega, ↓reduceIte]
  have hRs1 : (mkCsr csr12 rs1 f3 rd).extractLsb' 15 5 = rs1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkCsr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, show ¬(15 + i < 7) by omega, show ¬(15 + i - 7 < 5) by omega,
      show ¬(15 + i - 7 - 5 < 3) by omega, show 15 + i - 7 - 5 - 3 = i by omega, ↓reduceIte]
  have hC12 : (mkCsr csr12 rs1 f3 rd).extractLsb' 20 12 = csr12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkCsr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, show ¬(20 + i < 7) by omega, show ¬(20 + i - 7 < 5) by omega,
      show ¬(20 + i - 7 - 5 < 3) by omega, show ¬(20 + i - 7 - 5 - 3 < 5) by omega,
      show 20 + i - 7 - 5 - 3 - 5 = i by omega, ↓reduceIte]
  have hNe (c : BitVec 32) (hc0 : c.extractLsb' 12 3 = 0#3) :
      (mkCsr csr12 rs1 f3 rd == c) = false := by
    apply beq_false_of_ne; intro heq
    have := congrArg (fun x : BitVec 32 => x.extractLsb' 12 3) heq
    rw [hF3, hc0] at this; exact hF3Ne0 this
  exact ⟨hOpc, hRd, hF3, hRs1, hC12, hNe _ rfl, hNe _ rfl, hNe _ rfl⟩

private theorem gpr_not_bio (rd : BitVec 5) (hGpr : rd.extractLsb' 4 1 = 0#1) :
    Spec.isLegalReg rd = true ∧
    (rd == 20#5) = false ∧ (rd == 21#5) = false ∧ (rd == 22#5) = false ∧
    (rd == 23#5) = false ∧ (rd == 24#5) = false ∧ (rd == 25#5) = false := by
  revert rd hGpr; decide

private theorem bv32_zero_or (x : BitVec 32) : (0#32 ||| x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv5_zext32_eq (rs1 : BitVec 5) :
    (0#27 ++ rs1 : BitVec 32) = BitVec.setWidth 32 rs1 := by
  revert rs1; decide

private theorem csr_state_eq (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitMsk : BitVec 4)
    (rd : BitVec 5) (cr : BitVec 32) (ic : BitVec 1)
    (hNoWrap : pcHi.toNat + (if (ic != 0#1) = true then 1 else 2) < 2 ^ 20) :
    (if (BitVec.ofBool (rd != 0#5) != 0#1) = true then
      regs.modify (rd.extractLsb' 0 4 - 1#4).toNat (fun _ => 0#32 ||| cr) else regs,
     ((0#11 ++ (pcHi + if (ic != 0#1) = true then 1#20 else 2#20)) ++ 0#1).extractLsb' 1 20,
     0#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ()) =
    (if (rd != 0#5) = true then
      regs.modify (rd.extractLsb' 0 4 - 1#4).toNat (fun _ => cr) else regs,
     (((0#11 ++ pcHi) ++ 0#1) + (if (ic != 0#1) = true then 2#32 else 4#32)).extractLsb' 1 20,
     0#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ()) := by
  rw [pcNextSeq_narrow_eq pcHi (ic != 0#1) hNoWrap]
  have h0 : (fun _ : BitVec 32 => (0#32 ||| cr)) = (fun _ : BitVec 32 => cr) := by
    funext _; exact bv32_zero_or cr
  rw [h0]; cases (rd != 0#5) <;> rfl

set_option maxHeartbeats 400000 in
/-- **R31 `HIGH-3` Full `CSR*` Instruction Refinement (`qTv0CoreHarvard_csr_ops`, `<= std3`):**
Covers ALL `6` RISC-V Zicsr instructions (`CSRRW`/`CSRRS`/`CSRRC`/`CSRRWI`/`CSRRSI`/`CSRRCI`):
1. Unknown CSR (`inp.csrKnown = 0#1`): enters sticky `HALT` cleanly, suppresses `csrWe` and all
   memory/side effects, and preserves GPRs, PC, and BIO state.
2. Known CSR (`inp.csrKnown = 1#1`) with legal GPR `rd < 16` (`rd[4] = 0`) and (`f3[2] = 1` or
   legal `rs1`):
   - Advances PC by `2`/`4` without halting, preserves BIO registers, and writes `inp.csrRdata`
     to `rd` iff `rd ≠ 0#5` (`x0` immutable).
   - Emits `out.csrAddr = csr12`, suppresses `csrWe` when `rs1 = 0#5` on `CSRRS`/`CSRRC`/`CSRRSI`/
     `CSRRCI` (read-only CSR access!) while unconditionally writing on `CSRRW`/`CSRRWI`, and
     computes exact `out.csrWdata` (`src`, `csrRdata ||| src`, or `csrRdata &&& ~~~src`). -/
theorem qTv0CoreHarvard_csr_ops (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (csr12 : BitVec 12) (rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) (hNoIrq : inp.irqTake = 0#1)
    (hInstr : inp.instr = mkCsr csr12 rs1 f3 rd)
    (hF3 : f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3)
    (hNoWrap : st.2.1.toNat + (if (inp.isComp != 0#1) = true then 1 else 2) < 2 ^ 20) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let pcNext := ((0#11 ++ st.2.1) ++ 0#1) + (if (inp.isComp != 0#1) = true then 2#32 else 4#32)
    let csrSrc := if f3.getLsbD 2 then rs1.zeroExtend 32
                  else readRegBio24 st inp.bioIn inp.cycleCnt rs1
    let expWe := if (f3.extractLsb' 0 2 == 1#2) || (rs1 != 0#5) then 1#1 else 0#1
    let csrRdataLo21 : BitVec 32 := (0#11 ++
      inp.csrRdata.extractLsb' 0 21).cast (Nat.add_comm 11 21)
    let expWval :=
      if f3.extractLsb' 0 2 == 1#2 then csrSrc
      else if f3.extractLsb' 0 2 == 2#2 then csrRdataLo21 ||| csrSrc
      else csrRdataLo21 &&& ~~~csrSrc
    (inp.csrKnown = 0#1 →
      res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
                0#1, st.2.2.2.2.2.2.2.1, ()) ∧
      out.csrWe = 0#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
      out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧
      out.isEbreakTrap = 0#1 ∧ out.isWfi = 0#1) ∧
    (inp.csrKnown = 1#1 → rd.extractLsb' 4 1 = 0#1 →
      (f3.getLsbD 2 = true ∨ Spec.isLegalReg rs1 = true) →
      let regsUpd :=
        if rd != 0#5 then st.1.modify (rd.extractLsb' 0 4 - 1#4).toNat (fun _ => inp.csrRdata)
        else st.1
      res.1 = (regsUpd, pcNext.extractLsb' 1 20, 0#1,
                st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
      out.csrAddr = csr12 ∧ out.csrWe = expWe ∧
      out.csrWdata = (if expWe == 1#1 then expWval else 0#32) ∧
      out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧ out.mulDivReq = 0#1 ∧
      out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧ out.isEbreakTrap = 0#1 ∧ out.isWfi = 0#1 ∧
      out.nextPcFull = pcNext) := by
  have hF3Ne0 : f3 ≠ 0#3 := by
    rcases hF3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hOpc, hRd, hF3e, hRs1, hC12, hNeMret, hNeEbk, hNeWfi⟩ :=
    mkCsr_fields csr12 rs1 f3 rd hF3Ne0
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  change QVec (BitVec 32) 15 at regs
  change BitVec 20 at pcHi
  change BitVec 1 at halted qwaitReq
  change BitVec 11 at bioOut
  change BitVec 8 at bioDir bioMask
  change BitVec 4 at qwaitMsk
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr hNoWrap ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  have hand1 : ∀ x : BitVec 1, (x &&& 1#1) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hPc := pcNextSeq_narrow_eq pcHi (ic != 0#1) hNoWrap
  constructor
  · intro hCk0; subst hCk0
    rcases hF3 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
        Tv0CoreHarvardIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default,
        QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
      simp (config := { ground := true }) only [hOpc, hRd, hF3e, hRs1, hC12, hNeMret, hNeEbk,
        hNeWfi, h0and, h1and, hand0, hand1, hor0, h0or, h1or, ↓reduceIte]
      repeat' constructor
      all_goals first | rfl | trivial
  · intro hCk1 hRdGpr hSrcOk; subst hCk1
    obtain ⟨hRdLeg, hN20, hN21, hN22, hN23, hN24, hN25⟩ := gpr_not_bio rd hRdGpr
    have hBne0 : ∀ r : BitVec 5,
        BitVec.ofBool (BitVec.ofBool (r == 0#5) == 0#1) = BitVec.ofBool (r != 0#5) := by decide
    have hIfNe0 : ∀ (b : Bool) (a c : BitVec 32),
        (if ((if b = true then 1#1 else 0#1) != 0#1) = true then a else c) =
        (if b = true then a else c) := by
      intro b a c; cases b <;> rfl
    have hIfEq1 : ∀ (b : Bool) (a c : BitVec 32),
        (if ((if b = true then 1#1 else 0#1) == 1#1) = true then a else c) =
        (if b = true then a else c) := by
      intro b a c; cases b <;> rfl
    have hRs1We1 : BitVec.ofBool (rs1 != 0#5) =
        (if (rs1 != 0#5) = true then 1#1 else 0#1) := by
      cases (rs1 != 0#5) <;> rfl
    have hStEq := csr_state_eq regs pcHi bioOut bioDir bioMask qwaitMsk rd cr ic hNoWrap
    rcases hF3 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
        Tv0CoreHarvardIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype,
        tv0CoreHarvardStateTy, QType.interp, QType.default, QType.defaultStruct, QEExpr.interp,
        QExpr.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
        QUnop.interp, QBinop.interp]
      simp only [qParAdd20_eq_spec, QExpr.interp, QPath.get, QType.structGetAt]
    · -- f3 = 1 (CSRRW)
      have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
        QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hL, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv_cast_eq, Bool.true_or, hBne0, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩
    · -- f3 = 2 (CSRRS)
      have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
        QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hL, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, bv_cast_eq, Bool.false_or, hBne0,
        hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩
    · -- f3 = 3 (CSRRC)
      have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
        QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hL, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, bv_cast_eq, Bool.false_or, hBne0,
        hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩
    · -- f3 = 5 (CSRRWI)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
        Bool.true_or, hBne0, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩
    · -- f3 = 6 (CSRRSI)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
        Bool.false_or, hBne0, hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩
    · -- f3 = 7 (CSRRCI)
      simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
        QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
        hNeMret, hNeEbk, hNeWfi, hRdGpr, hRdLeg, hN20, hN21, hN22, hN23, hN24, hN25,
        h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
        Bool.false_or, hBne0, hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
      exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, hPc⟩

/-- Expected BIO-Light (`x20..x25`) state update when `CSR*` writes `csrRdata` to a BIO register
destination `rd ∈ {20..25}` (GPRs `x1..x15` remain untouched). -/
noncomputable def csrBioNextState (regs : QVec (BitVec 32) 15) (bioOut : BitVec 11)
    (bioDir bioMask : BitVec 8) (qwaitMsk : BitVec 4)
    (rd : BitVec 5) (cr pcNext : BitVec 32) : tv0CoreHarvardStateTy.interp :=
  let wb8 := cr.extractLsb' 0 8
  let wbHi := cr.extractLsb' 8 3
  let lo8 := bioOut.extractLsb' 0 8
  let hi3 := bioOut.extractLsb' 8 3
  let bioOutUpd :=
    if rd == 21#5 then wbHi ++ ((lo8 &&& ~~~bioMask) ||| (wb8 &&& bioMask))
    else if rd == 22#5 then (hi3 ||| wbHi) ++ (lo8 ||| (wb8 &&& bioMask))
    else if rd == 23#5 then (hi3 &&& wbHi) ++ (lo8 &&& (wb8 ||| ~~~bioMask))
    else bioOut
  let bioDirUpd  := if rd == 24#5 then wb8 else bioDir
  let bioMaskUpd := if rd == 25#5 then wb8 else bioMask
  let qwReqUpd   := if rd == 20#5 then 1#1 else 0#1
  let qwMskUpd   := if rd == 20#5 then cr.extractLsb' 0 4 else qwaitMsk
  (regs, pcNext.extractLsb' 1 20, 0#1, bioOutUpd, bioDirUpd, bioMaskUpd, qwReqUpd, qwMskUpd, ())

private theorem csr_bio_state_eq (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitMsk : BitVec 4)
    (rd : BitVec 5) (cr : BitVec 32) (ic : BitVec 1)
    (hBio : rd = 20#5 ∨ rd = 21#5 ∨ rd = 22#5 ∨ rd = 23#5 ∨ rd = 24#5 ∨ rd = 25#5)
    (hNoWrap : pcHi.toNat + (if (ic != 0#1) = true then 1 else 2) < 2 ^ 20) :
    let wb := (0#32 ||| cr)
    let wb8 := wb.extractLsb' 0 8
    let wbHi := wb.extractLsb' 8 3
    let lo8 := bioOut.extractLsb' 0 8
    let hi3 := bioOut.extractLsb' 8 3
    let bioOutUpd :=
      if (BitVec.ofBool (rd == 21#5) != 0#1) = true then
        wbHi ++ ((lo8 &&& ~~~bioMask) ||| (wb8 &&& bioMask))
      else if (BitVec.ofBool (rd == 22#5) != 0#1) = true then
        (hi3 ||| wbHi) ++ (lo8 ||| (wb8 &&& bioMask))
      else if (BitVec.ofBool (rd == 23#5) != 0#1) = true then
        (hi3 &&& wbHi) ++ (lo8 &&& (wb8 ||| ~~~bioMask))
      else bioOut
    let bioDirUpd  := if (BitVec.ofBool (rd == 24#5) != 0#1) = true then wb8 else bioDir
    let bioMaskUpd := if (BitVec.ofBool (rd == 25#5) != 0#1) = true then wb8 else bioMask
    let qwReqUpd   := BitVec.ofBool (rd == 20#5)
    let qwMskUpd   :=
      if (BitVec.ofBool (rd == 20#5) != 0#1) = true then wb.extractLsb' 0 4 else qwaitMsk
    (regs, ((0#11 ++ (pcHi + if (ic != 0#1) = true then 1#20 else 2#20)) ++ 0#1).extractLsb' 1 20,
      0#1, bioOutUpd, bioDirUpd, bioMaskUpd, qwReqUpd, qwMskUpd, ()) =
    csrBioNextState regs bioOut bioDir bioMask qwaitMsk rd cr
      (((0#11 ++ pcHi) ++ 0#1) + (if (ic != 0#1) = true then 2#32 else 4#32)) := by
  dsimp only [csrBioNextState]
  rw [pcNextSeq_narrow_eq pcHi (ic != 0#1) hNoWrap, bv32_zero_or cr]
  rcases hBio with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 400000 in
/-- **R33 `L1` `CSR*` BIO-Destination (`x20..x25`) Refinement (`qTv0CoreHarvard_csr_bio_rd_ok`,
`<= std3`):** Complements `qTv0CoreHarvard_csr_ops` for all 6 BIO-Light register destinations
`rd ∈ {20..25}` across all 6 RV32 Zicsr opcodes: preserves GPRs `x1..x15`, routes `inp.csrRdata`
into the exact `BIO_OUT`/`BIO_SET`/`BIO_CLR`/`BIO_DIR`/`BIO_MASK`/`QWAIT` register update, and
emits exact `csrAddr`/`csrWe`/`csrWdata`/`nextPcFull` with all other side effects suppressed. -/
theorem qTv0CoreHarvard_csr_bio_rd_ok (st : tv0CoreHarvardStateTy.interp) (inp : Tv0CoreHarvardIn)
    (csr12 : BitVec 12) (rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) (hNoIrq : inp.irqTake = 0#1)
    (hInstr : inp.instr = mkCsr csr12 rs1 f3 rd)
    (hF3 : f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3)
    (hCk1 : inp.csrKnown = 1#1)
    (hBio : rd = 20#5 ∨ rd = 21#5 ∨ rd = 22#5 ∨ rd = 23#5 ∨ rd = 24#5 ∨ rd = 25#5)
    (hSrcOk : f3.getLsbD 2 = true ∨ Spec.isLegalReg rs1 = true)
    (hNoWrap : st.2.1.toNat + (if (inp.isComp != 0#1) = true then 1 else 2) < 2 ^ 20) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let pcNext := ((0#11 ++ st.2.1) ++ 0#1) + (if (inp.isComp != 0#1) = true then 2#32 else 4#32)
    let csrSrc := if f3.getLsbD 2 then rs1.zeroExtend 32
                  else readRegBio24 st inp.bioIn inp.cycleCnt rs1
    let expWe := if (f3.extractLsb' 0 2 == 1#2) || (rs1 != 0#5) then 1#1 else 0#1
    let csrRdataLo21 : BitVec 32 := (0#11 ++
      inp.csrRdata.extractLsb' 0 21).cast (Nat.add_comm 11 21)
    let expWval :=
      if f3.extractLsb' 0 2 == 1#2 then csrSrc
      else if f3.extractLsb' 0 2 == 2#2 then csrRdataLo21 ||| csrSrc
      else csrRdataLo21 &&& ~~~csrSrc
    res.1 = csrBioNextState st.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1
      rd inp.csrRdata pcNext ∧
    out.csrAddr = csr12 ∧ out.csrWe = expWe ∧
    out.csrWdata = (if expWe == 1#1 then expWval else 0#32) ∧
    out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧ out.mulDivReq = 0#1 ∧
    out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧ out.isEbreakTrap = 0#1 ∧ out.isWfi = 0#1 ∧
    out.nextPcFull = pcNext := by
  have hF3Ne0 : f3 ≠ 0#3 := by
    rcases hF3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hRdHi : rd.extractLsb' 4 1 = 1#1 := by
    rcases hBio with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hRdLeg : Spec.isLegalReg rd = true := by
    rcases hBio with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hOpc, hRd, hF3e, hRs1, hC12, hNeMret, hNeEbk, hNeWfi⟩ :=
    mkCsr_fields csr12 rs1 f3 rd hF3Ne0
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  change QVec (BitVec 32) 15 at regs
  change BitVec 20 at pcHi
  change BitVec 1 at halted qwaitReq
  change BitVec 11 at bioOut
  change BitVec 8 at bioDir bioMask
  change BitVec 4 at qwaitMsk
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr hCk1 hNoWrap ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr; subst hCk1
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hand0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by decide
  have hand1 : ∀ x : BitVec 1, (x &&& 1#1) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hBne0 : ∀ r : BitVec 5,
      BitVec.ofBool (BitVec.ofBool (r == 0#5) == 0#1) = BitVec.ofBool (r != 0#5) := by decide
  have hIfNe0 : ∀ (b : Bool) (a c : BitVec 32),
      (if ((if b = true then 1#1 else 0#1) != 0#1) = true then a else c) =
      (if b = true then a else c) := by
    intro b a c; cases b <;> rfl
  have hIfEq1 : ∀ (b : Bool) (a c : BitVec 32),
      (if ((if b = true then 1#1 else 0#1) == 1#1) = true then a else c) =
      (if b = true then a else c) := by
    intro b a c; cases b <;> rfl
  have hRs1We1 : BitVec.ofBool (rs1 != 0#5) =
      (if (rs1 != 0#5) = true then 1#1 else 0#1) := by
    cases (rs1 != 0#5) <;> rfl
  have hPc := pcNextSeq_narrow_eq pcHi (ic != 0#1) hNoWrap
  have hStEq := csr_bio_state_eq regs pcHi bioOut bioDir bioMask qwaitMsk rd cr ic hBio hNoWrap
  rcases hF3 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [qTv0CoreHarvard, QFns.interp, qHarvardAluFnBody, qTv0CoreHarvardBody,
      Tv0CoreHarvardIn.toQ, Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype,
      tv0CoreHarvardStateTy, QType.interp, QType.default, QType.defaultStruct, QEExpr.interp,
      QExpr.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [qParAdd20_eq_spec, QExpr.interp, QPath.get, QType.structGetAt]
  · -- f3 = 1 (CSRRW)
    have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
      QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg, hL,
      h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv_cast_eq, Bool.true_or, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩
  · -- f3 = 2 (CSRRS)
    have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
      QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg, hL,
      h0and, h1and, hand0, hand1, hor0, h0or, bv_cast_eq, Bool.false_or, hBne0,
      hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩
  · -- f3 = 3 (CSRRC)
    have hL : Spec.isLegalReg rs1 = true := hSrcOk.resolve_left (by decide)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      qReadRegBioOneHot24_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
      QExpr.interp, QPath.get, QType.structGetAt, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg, hL,
      h0and, h1and, hand0, hand1, hor0, h0or, bv_cast_eq, Bool.false_or, hBne0,
      hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩
  · -- f3 = 5 (CSRRWI)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg,
      h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
      Bool.true_or, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩
  · -- f3 = 6 (CSRRSI)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg,
      h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
      Bool.false_or, hBne0, hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩
  · -- f3 = 7 (CSRRCI)
    simp (config := { ground := true }) only [qIsLegalRegFast_expr_eq_spec,
      QExpr.interp, hOpc, hRd, hF3e, hRs1, hC12,
      hNeMret, hNeEbk, hNeWfi, hRdHi, hRdLeg,
      h0and, h1and, hand0, hand1, hor0, h0or, h1or, bv5_zext32_eq, bv_cast_eq,
      Bool.false_or, hBne0, hRs1We1, hIfNe0, hIfEq1, ↓reduceIte]
    exact ⟨hStEq, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, hPc⟩

#assert_std3 qTv0CoreHarvard_interp_eq_mirror
#assert_std3 qTv0CoreHarvard_refines_spec
#assert_std3 qTv0CoreHarvard_refines_spec_muldiv
#assert_std3 qTv0CoreHarvard_invalid_halts
#assert_std3 qTv0CoreHarvard_halted_empty
#assert_std3 qTv0CoreHarvard_irq_take_redirects
#assert_std3 qTv0CoreHarvard_mret_returns
#assert_std3 qTv0CoreHarvard_ebreak_dbg_vs_halt
#assert_std3 qTv0CoreHarvard_wfi_signals
#assert_std3 qTv0CoreHarvard_ecall_halts
#assert_std3 qTv0CoreHarvard_csr_ops
#assert_std3 qTv0CoreHarvard_csr_bio_rd_ok
#assert_std3 qTv0CoreHarvard_ct_noninterference
#assert_std3 qTv0CoreHarvard_bio9_11_ops
#assert_std3 qTv0CoreHarvard_bio9_ops

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement
