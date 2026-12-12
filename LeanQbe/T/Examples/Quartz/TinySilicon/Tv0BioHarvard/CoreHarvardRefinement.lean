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

private theorem flags3_branch_eq (f3 : BitVec 3) (v1 v2 : BitVec 32)
    (hv : isValidBranchF3 f3 = true) :
    let flags3 : BitVec 3 :=
      (BitVec.ofBool (v1.ult v2) ++ BitVec.ofBool (v1.slt v2)) ++ BitVec.ofBool (v1 == v2)
    let brRaw :=
      if (f3.extractLsb' 2 1 != 0#1) then
        if (f3.extractLsb' 1 1 != 0#1) then flags3.extractLsb' 2 1 else flags3.extractLsb' 1 1
      else flags3.extractLsb' 0 1
    (brRaw ^^^ f3.extractLsb' 0 1) = BitVec.ofBool ((BranchOp.ofBv f3).eval v1 v2) := by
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

private theorem qIsLegalReg_expr_eq_spec
    (er : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qIsLegalReg er).interp = BitVec.ofBool (Spec.isLegalReg er.interp) :=
  qIsLegalReg_eq_spec er.interp

private theorem qReadRegBio_expr_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eBioOut eBioDir eBioMask eBioIn : QExpr QType.interp QType.interpFn (.bits 8))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5))
    (pcHi : BitVec 31) (halted : BitVec 1) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4) :
    (qReadRegBio eRegs eBioOut eBioDir eBioMask eBioIn eCyc eR).interp =
      Spec.readRegBio
        (coreStateToArch
          (eRegs.interp, pcHi, halted, eBioOut.interp, eBioDir.interp, eBioMask.interp,
           qwaitReq, qwaitMsk, ()))
        eBioIn.interp eCyc.interp eR.interp :=
  qReadRegBio_eq_spec
    (eRegs.interp, pcHi, halted, eBioOut.interp, eBioDir.interp, eBioMask.interp,
     qwaitReq, qwaitMsk, ())
    eBioIn.interp eCyc.interp eR.interp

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
theorem qTv0CoreHarvard_interp_eq_mirror (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    (res.1, Tv0CoreHarvardOut.ofQ res.2) =
      coreHarvardExecMirror st inp.instr inp.isComp inp.rdata inp.mulDivResult
        inp.bioIn inp.cycleCnt := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only [instrOpcode] at hRst hEn hHalt hVal hNoIrq hNoSys ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq
  have hSysF : (instr.extractLsb' 0 7 == 0x73#7) = false := beq_false_of_ne hNoSys
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default,
    QType.defaultStruct, QExpr.btrue, QExpr.bfalse, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [hSysF, bv1_one_eq_zero, bv1_zero_eq_zero, bv1_true_and,
    bv1_ofBool_false_eq, bv1_zero_and, show (0#1 != 0#1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, bv_cast_eq,
    qReadRegBio_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
    qIsLegalReg_expr_eq_spec, qExtractLoadDataFast_eq_spec, qAlignStoreDataFast_eq_spec,
    qHarvardAluBody_fst_eq,
    QExpr.interp, QPath.get, QType.structGetAt,
    memAlOk_eq_spec,
    bv1_one_and, bv1_ofBool_and, bv1_ofBool_or,
    bv1_ofBool_isZero, bv1_ofBool_bne_zero,
    bv32_bit0_isZero, bv5_bit4_isZero]
  have hic : (ic != 0#1) = (ic == 1#1) := by revert ic; decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  simp only [hic, h0or, hor0,
    bv1_ofBool_or, bv1_ofBool_and, bv1_ofBool_eq_zero, bv1_ofBool_bne_zero,
    Bool.true_and]
  rw [immB_eq_quartz, immJ_eq_quartz]
  dsimp only [coreHarvardExecMirror, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2,
    instrFunct7, immI, immS, immU, opcLui, opcAuipc, opcJal, opcJalr, opcBranch,
    Spec.opcLoad, Spec.opcStore, opcOpImm, opcOp, Spec.opcMiscM,
    isValidBranchF3, isValidLoadF3, isValidStoreF3]
  by_cases hBr : (instr.extractLsb' 0 7 == 99#7) = true
  · have hNotImm : (instr.extractLsb' 0 7 == 19#7) = false := by
      rw [beq_iff_eq.mp hBr]; rfl
    have hNotLd : (instr.extractLsb' 0 7 == 3#7) = false := by
      rw [beq_iff_eq.mp hBr]; rfl
    have hNotSt : (instr.extractLsb' 0 7 == 35#7) = false := by
      rw [beq_iff_eq.mp hBr]; rfl
    have hNotJalr : (instr.extractLsb' 0 7 == 103#7) = false := by
      rw [beq_iff_eq.mp hBr]; rfl
    simp only [hBr, hNotImm, hNotLd, hNotSt, hNotJalr, Bool.false_eq_true,
      ↓reduceIte, Bool.or_assoc, Bool.and_assoc]
    rw [qHarvardAluBody_snd_sub_eq _ _ _ rfl]
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
    cases hVf : (instr.extractLsb' 12 3 == 0#3 || (instr.extractLsb' 12 3 == 1#3 ||
        (instr.extractLsb' 12 3 == 4#3 || (instr.extractLsb' 12 3 == 5#3 ||
        (instr.extractLsb' 12 3 == 6#3 || instr.extractLsb' 12 3 == 7#3)))))
    · simp only [Bool.false_and, Bool.and_false, bv1_ofBool_false_eq, bv1_zero_and,
        show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      dsimp only [tv0CoreStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl
    · have hVf' : isValidBranchF3 (instr.extractLsb' 12 3) = true := by
        unfold isValidBranchF3; simpa [Bool.or_assoc] using hVf
      have hBrEq := flags3_branch_eq (instr.extractLsb' 12 3)
        (Spec.readRegBio (coreStateToArch
          (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
          bioIn cyc (instr.extractLsb' 15 5))
        (Spec.readRegBio (coreStateToArch
          (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
          bioIn cyc (instr.extractLsb' 20 5)) hVf'
      dsimp only at hBrEq
      simp only [hBrEq, bv1_ofBool_and, bv1_ofBool_eq_zero, bv1_ofBool_bne_zero,
        Bool.true_and, ↓reduceIte, Bool.and_assoc]
      dsimp only [tv0CoreStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
      apply Prod.ext <;> dsimp only <;> rfl
  · have hBrF : (instr.extractLsb' 0 7 == 99#7) = false := Bool.eq_false_iff.mpr hBr
    simp only [hBrF, Bool.false_and, Bool.and_false, bv1_ofBool_false_eq, bv1_zero_and,
      show (0#1 != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.or_assoc, Bool.and_assoc]
    dsimp only [tv0CoreStateTy, QType.structUpdAt, QType.default, QType.defaultStruct]
    apply Prod.ext <;> dsimp only <;> rfl

/-- **Master Theorem T1 (`qTv0CoreHarvard_refines_spec`, `<= std3`):**
Direct cycle-by-cycle ISA refinement of synthesizable Quartz `qTv0CoreHarvard.interp` against
`SpecHarvard.tv0HarvardStepWithMulDiv` across ALL RV32EC + ALL 18 `Zbb` + `Zba` + `Zbs` + `Zbkb` +
`Zbkc` + `Zicond` + ALL 8 `RV32M` + `FENCE`/`FENCE.I` + `BIO-Light` + `HALT`! -/
theorem qTv0CoreHarvard_refines_spec (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let (s', eff') :=
      tv0HarvardStepWithMulDiv (coreStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata inp.bioIn inp.cycleCnt inp.mulDivResult
    coreStateToArch res.1 = s' ∧
    coreHarvardOutToEffects out = eff' ∧
    out.nextPcFull = s'.pc := by
  have hEq := qTv0CoreHarvard_interp_eq_mirror st inp hRst hEn hHalt hVal hNoIrq hNoSys
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  dsimp only at hHalt hEq ⊢
  subst hHalt
  generalize hRes : qTv0CoreHarvard.interp
      ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()), inp.toQ) = res at hEq ⊢
  have hRef := coreHarvardExecMirror_refines_spec regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
    inp.instr inp.isComp inp.rdata inp.mulDivResult inp.bioIn inp.cycleCnt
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
theorem qTv0CoreHarvard_refines_spec_muldiv (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hNoSys : instrOpcode inp.instr ≠ 0x73#7)
    (hMd : inp.mulDivResult = rvMulDivClmulEval
      (isHarvardClmul (instrFunct3 inp.instr) (instrFunct7 inp.instr))
      (instrFunct3 inp.instr)
      (Spec.readRegBio (coreStateToArch st) inp.bioIn inp.cycleCnt (instrRs1 inp.instr))
      (Spec.readRegBio (coreStateToArch st) inp.bioIn inp.cycleCnt (instrRs2 inp.instr))) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let (s', eff') :=
      tv0HarvardStep (coreStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata inp.bioIn inp.cycleCnt
    coreStateToArch res.1 = s' ∧
    coreHarvardOutToEffects out = eff' ∧
    out.nextPcFull = s'.pc := by
  have h := qTv0CoreHarvard_refines_spec st inp hRst hEn hHalt hVal hNoIrq hNoSys
  dsimp only [tv0HarvardStep] at h ⊢
  rw [← hMd]
  exact h

/-- Invalid instructions (`rstN = 1`, `en = 1`, `halted = 0`, `irqTake = 0`, `instrValid = 0`)
enter sticky `HALT` with empty effects (`<= std3`). -/
theorem qTv0CoreHarvard_invalid_halts (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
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
theorem qTv0CoreHarvard_halted_empty (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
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
theorem qTv0CoreHarvard_irq_take_redirects (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hIrq : inp.irqTake = 1#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, (inp.trapTarget &&& 0xFFFFFFFE#32).extractLsb' 1 31, 0#1,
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
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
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
theorem qTv0CoreHarvard_mret_returns (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x30200073#32)
    (hAlign : inp.mepc.extractLsb' 0 1 = 0#1) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    res.1 = (st.1, inp.mepc.extractLsb' 1 31, 0#1,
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
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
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
theorem qTv0CoreHarvard_ebreak_dbg_vs_halt (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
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
      res.1 = (st.1, inp.trapTarget.extractLsb' 1 31, 0#1,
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
    dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
      Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp (config := { ground := true }) only [h0and, h1and, hor0, ↓reduceIte]
    repeat' constructor
    all_goals first | rfl | trivial
  · intro hDe hAl; subst hDe
    dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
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
theorem qTv0CoreHarvard_wfi_signals (st : tv0CoreStateTy.interp) (inp : Tv0CoreHarvardIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hNoIrq : inp.irqTake = 0#1) (hInstr : inp.instr = 0x10500073#32) :
    let res := qTv0CoreHarvard.interp (st, inp.toQ)
    let out := Tv0CoreHarvardOut.ofQ res.2
    let pcNext := (st.2.1 ++ 0#1) + (if (inp.isComp != 0#1) = true then 2#32 else 4#32)
    res.1 = (st.1, pcNext.extractLsb' 1 31, 0#1,
              st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, 0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    out.isWfi = 1#1 ∧ out.csrWe = 0#1 ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulDivReq = 0#1 ∧ out.fenceI = 0#1 ∧ out.isMret = 0#1 ∧ out.isEbreakTrap = 0#1 ∧
    out.nextPcFull = pcNext := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mdRes, bioIn, cyc, it, tt, de, me, ck, cr⟩
  dsimp only at hRst hEn hHalt hVal hNoIrq hInstr ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal; subst hNoIrq; subst hInstr
  have h0and : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have h1and : ∀ x : BitVec 1, (1#1 &&& x) = x := by decide
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := by decide
  dsimp only [qTv0CoreHarvard, QFns.interp, qTv0CoreHarvardBody, Tv0CoreHarvardIn.toQ,
    Tv0CoreHarvardOut.ofQ, Tv0CoreHarvardOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp (config := { ground := true }) only [h0and, h1and, hor0, h0or, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **Hardware-Level T6 Constant-Time Noninterference (`qTv0CoreHarvard_ct_noninterference`):**
Across ALL active RV32E ALU + all 18 `Zbb` + `Zba` + `Zbs` + `Zbkb` + `Zbkc` + `Zicond` + all 8
`RV32M` + `LUI`/`AUIPC`/`FENCE`/`FENCE.I` instructions writing to GPRs (`x0..x15`), secret
registers `x1..x15` and `mulDivResult` have zero effect on `nextPc`, `halted`, BIO/qwait state,
memory bus pins, `fenceI`, `mulDivReq`, `mulDivIsClmul`, `mulDivF3`, or `nextPcFull`. -/
theorem qTv0CoreHarvard_ct_noninterference
    (st1 st2 : tv0CoreStateTy.interp) (inp1 inp2 : Tv0CoreHarvardIn)
    (hRst1 : inp1.rstN = 1#1) (hEn1 : inp1.en = 1#1)
    (hHalt1 : st1.2.2.1 = 0#1) (hVal1 : inp1.instrValid = 1#1)
    (hNoIrq1 : inp1.irqTake = 0#1)
    (hRst2 : inp2.rstN = 1#1) (hEn2 : inp2.en = 1#1)
    (hHalt2 : st2.2.2.1 = 0#1) (hVal2 : inp2.instrValid = 1#1)
    (hNoIrq2 : inp2.irqTake = 0#1)
    (hInstr : inp1.instr = inp2.instr) (hComp : inp1.isComp = inp2.isComp)
    (hRdata : inp1.rdata = inp2.rdata) (hBioIn : inp1.bioIn = inp2.bioIn)
    (hCyc : inp1.cycleCnt = inp2.cycleCnt)
    (hPc : (coreStateToArch st1).pc = (coreStateToArch st2).pc)
    (hBioOut : (coreStateToArch st1).bioOut = (coreStateToArch st2).bioOut)
    (hBioDir : (coreStateToArch st1).bioDir = (coreStateToArch st2).bioDir)
    (hBioMask : (coreStateToArch st1).bioMask = (coreStateToArch st2).bioMask)
    (hQwReq : (coreStateToArch st1).qwaitReq = (coreStateToArch st2).qwaitReq)
    (hQwMsk : (coreStateToArch st1).qwaitMsk = (coreStateToArch st2).qwaitMsk)
    (hOpc : instrOpcode inp1.instr = opcLui ∨ instrOpcode inp1.instr = opcAuipc ∨
            instrOpcode inp1.instr = opcOpImm ∨ instrOpcode inp1.instr = opcOp ∨
            instrOpcode inp1.instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd inp1.instr) = true) :
    let r1 := qTv0CoreHarvard.interp (st1, inp1.toQ)
    let r2 := qTv0CoreHarvard.interp (st2, inp2.toQ)
    let o1 := Tv0CoreHarvardOut.ofQ r1.2
    let o2 := Tv0CoreHarvardOut.ofQ r2.2
    let e1 := coreHarvardOutToEffects o1
    let e2 := coreHarvardOutToEffects o2
    (coreStateToArch r1.1).pc = (coreStateToArch r2.1).pc ∧
    (coreStateToArch r1.1).halted = (coreStateToArch r2.1).halted ∧
    (coreStateToArch r1.1).bioOut = (coreStateToArch r2.1).bioOut ∧
    (coreStateToArch r1.1).bioDir = (coreStateToArch r2.1).bioDir ∧
    (coreStateToArch r1.1).bioMask = (coreStateToArch r2.1).bioMask ∧
    (coreStateToArch r1.1).qwaitReq = (coreStateToArch r2.1).qwaitReq ∧
    (coreStateToArch r1.1).qwaitMsk = (coreStateToArch r2.1).qwaitMsk ∧
    e1.memOp = e2.memOp ∧ e1.fenceI = e2.fenceI ∧
    e1.mulDiv.req = e2.mulDiv.req ∧ e1.mulDiv.isClmul = e2.mulDiv.isClmul ∧
    e1.mulDiv.f3 = e2.mulDiv.f3 ∧
    e1.isMulDiv = e2.isMulDiv ∧ e1.isDiv = e2.isDiv ∧
    o1.nextPcFull = o2.nextPcFull := by
  have hNoSys1 : instrOpcode inp1.instr ≠ 0x73#7 := by
    intro hS; rcases hOpc with h | h | h | h | h <;> (rw [h] at hS; cases hS)
  have hNoSys2 : instrOpcode inp2.instr ≠ 0x73#7 := by rw [← hInstr]; exact hNoSys1
  have h1 := qTv0CoreHarvard_refines_spec st1 inp1 hRst1 hEn1 hHalt1 hVal1 hNoIrq1 hNoSys1
  have h2 := qTv0CoreHarvard_refines_spec st2 inp2 hRst2 hEn2 hHalt2 hVal2 hNoIrq2 hNoSys2
  have hHaltEq : (coreStateToArch st1).halted = (coreStateToArch st2).halted := by
    rcases st1 with ⟨_, _, hlt1, _, _, _, _, _, ⟨⟩⟩
    rcases st2 with ⟨_, _, hlt2, _, _, _, _, _, ⟨⟩⟩
    dsimp only at hHalt1 hHalt2; subst hHalt1; subst hHalt2; rfl
  have hCt := tv0HarvardStepWithMulDiv_ct_noninterference
    (coreStateToArch st1) (coreStateToArch st2)
    inp1.instr true (inp1.isComp == 1#1) inp1.rdata inp1.bioIn inp1.cycleCnt
    inp1.mulDivResult inp2.mulDivResult
    hPc hHaltEq hBioOut hBioDir hBioMask hQwReq hQwMsk hOpc hRdGpr
  dsimp only at h1 h2 hCt ⊢
  rw [← hInstr, ← hComp, ← hRdata, ← hBioIn, ← hCyc] at h2
  rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
  exact ⟨hCt.1, hCt.2.1, hCt.2.2.1, hCt.2.2.2.1, hCt.2.2.2.2.1, hCt.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.2.2.2.2.2, hCt.1⟩

#assert_std3 qTv0CoreHarvard_interp_eq_mirror
#assert_std3 qTv0CoreHarvard_refines_spec
#assert_std3 qTv0CoreHarvard_refines_spec_muldiv
#assert_std3 qTv0CoreHarvard_invalid_halts
#assert_std3 qTv0CoreHarvard_halted_empty
#assert_std3 qTv0CoreHarvard_irq_take_redirects
#assert_std3 qTv0CoreHarvard_mret_returns
#assert_std3 qTv0CoreHarvard_ebreak_dbg_vs_halt
#assert_std3 qTv0CoreHarvard_wfi_signals
#assert_std3 qTv0CoreHarvard_ct_noninterference

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement
