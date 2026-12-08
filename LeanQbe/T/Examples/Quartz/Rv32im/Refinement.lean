/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Quartz.Rv32im.Isa
public import LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
public import LeanQbe.T.Examples.Quartz.Rv32im.Cpu

/-!
# End-to-End RV32IM Hardware-to-ISA Refinement & Silicon-Ready Netlist Proofs (`Rv32im.Refinement`)

Proves purely `<= std3` (`0` unsafe axioms, `0` behavioral Verilog/SV semantics):
1. **Architectural RV32IM Hardware-to-ISA Refinement**:
   - `rv32imCore_step_equiv_spec`: exact cycle-by-cycle refinement of `rv32imCore.stepFn` to
     `Rv32im.Isa.rv32imStepWithRst` across all RV32I + all 8 RV32M instructions.
   - `rv32imCore_runTrace_equiv_spec`: arbitrary-length multi-cycle trace refinement.
   - `rv32imCore_x0_invariant`: unbounded `x0 == 0` architectural & safety invariant.
   - `rv32imCore_rv32i_backward_compat`: direct hardware-to-hardware compatibility proving
     `rv32imCore.stepFn` matches merged PR-QZ-5 `rv32iCore.stepFn` on every non-RV32M instruction.
   - `rv32imFwdCore_nop_equiv_core` & `rv32imFwdCore_bypass_equiv`: EX/WB forwarding bypass
     refinement across all RV32IM instructions (including forwarding into RV32M operands).
2. **Silicon-Ready `WordModule` Netlist Refinement**:
   - `rv32imMulDivWordNetlist_refines_isa`, `rv32imDecodeWordNetlist_refines_isa`,
     `rv32imCoreWordNetlist_refines_isa_step`, `rv32imCoreWordNetlist_refines_isa_trace`, and
     unbounded netlist safety `rv32imCoreWordNetlist_x0_safe`.
3. **Gate-Level `QuartzCec`, `Arisca`, & `CecFrontDoor19` Bridges**:
   - `rv32imMDec_eq_netlist`: kernel-verified `quartzComb_eq_netlist` (`26` standard cells) +
     refinement to `(isMulDivInstr, MulDivOp.ofBv (instrFunct3 instr))`.
   - `rv32imMulU64_eq_of_arisca`: direct `Arisca` (`spec = 0`) algebraic multiplier bridge for the
     32×32→64 unsigned multiplier (`MUL` + `MULHU`).
   - `rv32imMulDiv_eq_of_ariscaMiter`: symbolic `Arisca` `SPEC_MITER` (`spec = 2`) gate-level
     AIGER bridge refining all 8 RV32M ISA operations.
   - `rv32imCore_traceEquiv_netlist`: sequential `QuartzCec` gate-level `ElabNetlist` refinement
     bridge lifting any FRAIG-verified structural standard-cell + DFF netlist of `rv32imCore`
     directly to `Rv32im.Isa.rv32imStepWithRst` and multi-cycle `TraceEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Rv32im.Refinement

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (u32Bound)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open FraigDSL
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu

public section

/-! ## 1. Internal Helpers & Shared Execution-Step Interpretation -/

private theorem qvec_getD_ofFn {α : Type} (d : α) :
    ∀ {n : Nat} (f : Fin n → α) (i : Nat),
      (QVec.ofFn f).getD d i = if h : i < n then f ⟨i, h⟩ else d
  | 0, _, _ => by rfl
  | n + 1, f, 0 => by simp [QVec.ofFn]
  | n + 1, f, i + 1 => by
      simp only [QVec.ofFn, QVec.getD]
      rw [qvec_getD_ofFn d (fun j => f j.succ) i]
      by_cases hi : i < n
      · have his : i + 1 < n + 1 := Nat.succ_lt_succ hi
        simp [hi, his]
      · have his : ¬ (i + 1 < n + 1) := by omega
        simp [hi, his]

private theorem qvec_getD_replicate {α : Type} (x : α) :
    ∀ (n i : Nat), (QVec.replicate n x).getD x i = x
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => qvec_getD_replicate x n i

private theorem coreStateToSpec_specToCore (s : Rv32iState) :
    coreStateToSpec (specToCoreState s) = s := by
  cases s with | mk pc regs =>
  simp only [coreStateToSpec, specToCoreState]
  congr 1
  funext i
  rw [qvec_getD_ofFn 0#32 regs i.val]
  simp [i.isLt]

private theorem qvec_getD_set_eq_ite {n : Nat} (v : QVec (BitVec 32) n) (rd : BitVec 5)
    (w : BitVec 32) (j : Fin n) (hj : j.val < n) :
    (v.set rd.toNat w).getD 0#32 j.val =
      if j.val = rd.toNat then w else v.getD 0#32 j.val := by
  by_cases h : j.val = rd.toNat
  · have hrd : rd.toNat < n := h ▸ hj
    rw [h, QVec.getD_set_eq 0#32 v w hrd]
    simp
  · rw [QVec.getD_set_ne 0#32 v w (Ne.symm h)]
    simp [h]

private theorem qvec_write_eq_fun (regs : QVec (BitVec 32) 32) (rd : BitVec 5) (w : BitVec 32)
    (hwe : rd ≠ 0#5) :
    (fun i : Fin 32 => (regs.set rd.toNat w).getD 0#32 i.val) =
      writeReg (fun i : Fin 32 => regs.getD 0#32 i.val) rd w := by
  have hpos : rd.toNat ≠ 0 := fun hz =>
    hwe (BitVec.eq_of_toNat_eq (by simpa using hz))
  have hnz : (rd != 0#5) = true := bne_iff_ne.mpr hwe
  funext j
  by_cases h0 : j.val = 0
  · have hj0 : j = 0 := Fin.ext h0
    subst hj0
    simp only [Fin.val_zero]
    rw [QVec.getD_set_ne (i := rd.toNat) (j := 0) 0#32 regs w hpos]
    have h0ne : (0 : Nat) ≠ rd.toNat := hpos.symm
    simp [writeReg, h0ne]
  · simp only [writeReg, hnz, Bool.true_and, beq_iff_eq]
    exact qvec_getD_set_eq_ite regs rd w j j.isLt

private theorem decodeInstr_rd_ne_zero (instr : BitVec 32)
    (h : (decodeInstr instr).regWe = true) : (decodeInstr instr).rd ≠ 0#5 := by
  intro hz
  dsimp [decodeInstr] at hz h
  rw [hz] at h
  have hne : (0#5 != 0#5) = false := rfl
  rw [hne, Bool.and_false] at h
  cases h

private theorem aluBody_var_eq_local
    (op : QExpr QType.interp QType.interpFn (.bits 4))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iAluBody op a b).interp =
      (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iAluBody, mkSll5, mkShr5, sllStageExpr, shrStageExpr,
    qEqConst, qSlice, qBit, qAnd, qOr, qCat, qBoolToWord,
    QEExpr.interp, QExpr.interp]
  rfl

private theorem brBody_var_eq_local
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iBranchBody op a b).interp =
      (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iBranchBody, qBit, qSlice, qEqConst, qNot, QEExpr.interp, QExpr.interp]
  rfl

private theorem qMkCoreOut32_interp_local
    (aluOut wbData nextPc pc : QExpr QType.interp QType.interpFn (.bits 32))
    (brTaken : QExpr QType.interp QType.interpFn .bool)
    (wbRd : QExpr QType.interp QType.interpFn (.bits 5))
    (wbWe : QExpr QType.interp QType.interpFn .bool) :
    (qMkCoreOut32 aluOut wbData nextPc pc brTaken wbRd wbWe).interp =
      (aluOut.interp, wbData.interp, nextPc.interp, pc.interp,
       brTaken.interp, wbRd.interp, wbWe.interp, ()) := by
  dsimp only [qMkCoreOut32, qBindSetField, QEExpr.interp, QExpr.interp,
    QPath.upd, QType.structUpdAt, rv32iCoreOutTy, QType.default, QType.defaultStruct]
  rfl

private theorem rv32iDecodeFn_eval (instr : BitVec 32) :
    rv32iDecToSpec ((rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var instr)).interp) = decodeInstr instr := by
  simpa [rv32iDecodeFns, QFns.interp] using rv32iDecodeFns_equiv_spec instr

private theorem rv32iAluFn_eval (ai : BitVec 4 × BitVec 32 × BitVec 32) :
    (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp =
      AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2 := by
  rw [aluBody_var_eq_local]
  have h := rv32iAluFns_equiv_ofBv ai.1 ai.2.1 ai.2.2
  dsimp only [rv32iAluFns, QFns.interp, mkAluIn, qStructField] at h
  rw [aluBody_var_eq_local] at h
  exact h

private theorem rv32iBranchFn_eval (bi : BitVec 3 × BitVec 32 × BitVec 32) :
    (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp =
      BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2) := by
  rw [brBody_var_eq_local]
  dsimp only [QExpr.interp, qfst, qsnd, QPath.get]
  have h := rv32iBranchFns_equiv_ofBv bi.1 bi.2.1 bi.2.2
  dsimp only [rv32iBranchFns, QFns.interp, mkBranchIn, qStructField] at h
  rw [brBody_var_eq_local] at h
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt] at h
  rcases QType.bool_cases (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
    (.var bi.1) (.var bi.2.1) (.var bi.2.2)).interp with h0 | h1
  · rw [h0] at h ⊢; rw [← h]; rfl
  · rw [h1] at h ⊢; rw [← h]; rfl

private theorem rv32imMulDivFn_eval (mdi : BitVec 3 × BitVec 32 × BitVec 32) :
    (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp =
      (MulDivOp.ofBv mdi.1).eval mdi.2.1 mdi.2.2 := by
  rw [rv32imMulDivBody_var_eq]
  exact rv32imMulDivBody_equiv_ofBv mdi.1 mdi.2.1 mdi.2.2

private theorem rv32imExecStepBody_interp (st : rv32iCoreStateTy.interp)
    (rst : Bool) (instr : BitVec 32)
    (fwdWe : Bool) (fwdRd : BitVec 5) (fwdData : BitVec 32)
    (decFn : BitVec 32 → rv32iDecOutTy.interp)
    (mdecFn : BitVec 32 → rv32imMDecOutTy.interp)
    (aluFn : BitVec 4 × BitVec 32 × BitVec 32 → BitVec 32)
    (brFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 1)
    (mulDivFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 32)
    (hdecFn : ∀ x, rv32iDecToSpec (decFn x) = decodeInstr x)
    (hmdecFn : ∀ x, rv32imMDecToSpec (mdecFn x) = (isMulDivInstr x, MulDivOp.ofBv (instrFunct3 x)))
    (haluFn : ∀ ai, aluFn ai = AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2)
    (hbrFn : ∀ bi, brFn bi = BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2))
    (hmdFn : ∀ mdi, mulDivFn mdi = (MulDivOp.ofBv mdi.1).eval mdi.2.1 mdi.2.2) :
    let regs := st.1
    let pc := st.2.1
    let d := decodeRv32im instr
    let readWithFwd (r : BitVec 5) :=
      if r == 0#5 then 0#32
      else if fwdWe && (fwdRd != 0#5) && (r == fwdRd) then fwdData
      else regs.getD 0#32 r.toNat
    let rv1 := readWithFwd d.base.rs1
    let rv2 := readWithFwd d.base.rs2
    let opB := if d.base.useImm then d.base.imm else rv2
    let aluOut := AluOp.eval d.base.aluOp rv1 opB
    let mdOut := MulDivOp.eval d.mulDivOp rv1 rv2
    let execRes := if d.isMulDiv then mdOut else aluOut
    let brCond := BranchOp.eval d.base.branchOp rv1 rv2
    let brTaken := d.base.isBranch && brCond
    let pc4 := pc + 4#32
    let pcImm := pc + d.base.imm
    let jalrTgt := (rv1 + d.base.imm) &&& 0xFFFFFFFE#32
    let nextPcStep :=
      if d.base.isJal then pcImm
      else if d.base.isJalr then jalrTgt
      else if brTaken then pcImm
      else pc4
    let wbDataStep :=
      if d.base.isLui then d.base.imm
      else if d.base.isAuipc then pcImm
      else if d.base.isJal || d.base.isJalr then pc4
      else execRes
    (rv32imExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool rst) instr
      (.const (BitVec.ofBool fwdWe)) (.const fwdRd) (.const fwdData)
      decFn mdecFn aluFn brFn mulDivFn).interp =
      if rst then
        ((QVec.replicate 32 0#32, 0#32, ()),
         (0#32, 0#32, 0#32, pc, 0#1, 0#5, 0#1, ()))
      else
        let st' :=
          if d.base.regWe then (regs.set d.base.rd.toNat wbDataStep, nextPcStep, ())
          else (regs, nextPcStep, ())
        (st', (execRes, wbDataStep, nextPcStep, pc, BitVec.ofBool brTaken, d.base.rd,
               BitVec.ofBool d.base.regWe, ())) := by
  rcases st with ⟨regs, pc, u⟩
  cases u
  have hAndOfBool (b1 b2 : Bool) :
      BitVec.ofBool b1 &&& BitVec.ofBool b2 = BitVec.ofBool (b1 && b2) := by
    cases b1 <;> cases b2 <;> rfl
  have hOrOfBool (b1 b2 : Bool) :
      BitVec.ofBool b1 ||| BitVec.ofBool b2 = BitVec.ofBool (b1 || b2) := by
    cases b1 <;> cases b2 <;> rfl
  have hNotOfBool (b : Bool) : ~~~BitVec.ofBool b = BitVec.ofBool (!b) := by
    cases b <;> rfl
  have hOfBoolBne (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
    rcases QType.bool_cases x with rfl | rfl <;> rfl
  have hNegBeq (x y : BitVec 5) : (!(x == y)) = (x != y) := rfl
  rcases hdec : decFn instr with
    ⟨aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr, regWe, rd, rs1, rs2, imm, u2⟩
  cases u2
  rcases hmdec : mdecFn instr with ⟨isM, mdOpBv, u3⟩
  cases u3
  have hd : rv32iDecToSpec (aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr,
      regWe, rd, rs1, rs2, imm, ()) = decodeInstr instr := by
    rw [← hdec]; exact hdecFn instr
  have hmd : rv32imMDecToSpec (isM, mdOpBv, ()) =
      (isMulDivInstr instr, MulDivOp.ofBv (instrFunct3 instr)) := by
    rw [← hmdec]; exact hmdecFn instr
  have halu : AluOp.ofBv aluOp = (decodeInstr instr).aluOp := congrArg DecodedInstr.aluOp hd
  have hbr : BranchOp.ofBv brOp = (decodeInstr instr).branchOp :=
    congrArg DecodedInstr.branchOp hd
  have huseImm : useImm = BitVec.ofBool (decodeInstr instr).useImm := by
    rw [← hOfBoolBne useImm]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.useImm) hd
  have hisBr : isBr = BitVec.ofBool (decodeInstr instr).isBranch := by
    rw [← hOfBoolBne isBr]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isBranch) hd
  have hisLui : isLui = BitVec.ofBool (decodeInstr instr).isLui := by
    rw [← hOfBoolBne isLui]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isLui) hd
  have hisAuipc : isAuipc = BitVec.ofBool (decodeInstr instr).isAuipc := by
    rw [← hOfBoolBne isAuipc]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isAuipc) hd
  have hisJal : isJal = BitVec.ofBool (decodeInstr instr).isJal := by
    rw [← hOfBoolBne isJal]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isJal) hd
  have hisJalr : isJalr = BitVec.ofBool (decodeInstr instr).isJalr := by
    rw [← hOfBoolBne isJalr]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isJalr) hd
  have hregWe : regWe = BitVec.ofBool (decodeInstr instr).regWe := by
    rw [← hOfBoolBne regWe]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.regWe) hd
  have hrd : rd = (decodeInstr instr).rd := congrArg DecodedInstr.rd hd
  have hrs1 : rs1 = (decodeInstr instr).rs1 := congrArg DecodedInstr.rs1 hd
  have hrs2 : rs2 = (decodeInstr instr).rs2 := congrArg DecodedInstr.rs2 hd
  have himm : imm = (decodeInstr instr).imm := congrArg DecodedInstr.imm hd
  have hisM : isM = BitVec.ofBool (isMulDivInstr instr) := by
    rw [← hOfBoolBne isM]; exact congrArg (BitVec.ofBool ∘ Prod.fst) hmd
  have hmdOp : MulDivOp.ofBv mdOpBv = MulDivOp.ofBv (instrFunct3 instr) :=
    congrArg Prod.snd hmd
  dsimp only [rv32imExecStepBody, decodeRv32im, QEExpr.interp, QExpr.interp]
  rw [qMkCoreOut32_interp_local]
  simp only [QExpr.interp, qReadRegFwd32, qAnd, qEqConst,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QBinop.interp, QUnop.interp, pStPc, pStRegs, pStRegElem,
    pDecAluOp, pDecBranchOp, pDecUseImm, pDecIsBranch, pDecIsLui, pDecIsAuipc,
    pDecIsJal, pDecIsJalr, pDecRegWe, pDecRd, pDecRs1, pDecRs2, pDecImm,
    pMDecIsMulDiv, pMDecOp,
    rv32iCoreStateTy, QType.default, QType.defaultStruct,
    hdec, hmdec, haluFn, hbrFn, hmdFn, halu, hbr, huseImm, hisBr, hisLui, hisAuipc, hisJal,
    hisJalr, hregWe, hrd, hrs1, hrs2, himm, hisM, hmdOp, hAndOfBool, hOrOfBool,
    hNotOfBool, hNegBeq, ofBool_bne_zero, Bool.and_assoc]
  cases rst <;> rfl

/-! ## 2. Architectural RV32IM Hardware-to-ISA Refinement Theorems (`<= std3`) -/

/-- Cycle-by-cycle architectural refinement: `rv32imCore.stepFn` implements `rv32imStepWithRst`
exactly for every state, reset signal, and 32-bit RV32IM instruction (RV32I + all 8 RV32M ops). -/
theorem rv32imCore_step_equiv_spec (st : rv32iCoreStateTy.interp) (rst : Bool)
    (instr : BitVec 32) :
    let r := rv32imCore.stepFn st (mkCoreIn instr rst)
    coreStateToSpec r.1 = (rv32imStepWithRst (coreStateToSpec st) rst instr).1 ∧
    coreOutToSpec r.2 = (rv32imStepWithRst (coreStateToSpec st) rst instr).2 := by
  rcases st with ⟨regs, pc, u⟩; cases u
  have hexec := rv32imExecStepBody_interp (regs, pc, ()) rst instr false 0#5 0#32
    (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var i)).interp)
    (fun mi => (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var mi)).interp)
    (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
    (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
    (fun mdi => (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp)
    rv32iDecodeFn_eval rv32imMDecBody_equiv_spec rv32iAluFn_eval rv32iBranchFn_eval
    rv32imMulDivFn_eval
  have hstepEq : rv32imCore.stepFn (regs, pc, ()) (mkCoreIn instr rst) =
      (rv32imExecStepBody (var := QType.interp) (fn := QType.interpFn)
        (regs, pc, ()) (BitVec.ofBool rst) instr (.const (BitVec.ofBool false))
        (.const 0#5) (.const 0#32)
        (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
          (QExpr.var i)).interp)
        (fun mi => (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn)
          (QExpr.var mi)).interp)
        (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
          (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
          (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
          (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
        (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
          (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
          (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
          (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
        (fun mdi => (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
          (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
          (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
          (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp)
      ).interp := by
    simp only [QSeqModule.stepFn, rv32imCore, rv32imCoreStep, QFns.interp, mkCoreIn,
      QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
      pCoreInRst, pCoreInInstr]
    rfl
  dsimp only at hexec ⊢
  rw [hstepEq, hexec]
  cases rst
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    simp only [rv32imStepWithRst, Bool.false_eq_true, ↓reduceIte, rv32imStep, decodeRv32im]
    have hnot : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
    rw [hnot]
    simp only [readReg, coreStateToSpec, coreOutToSpec, ofBool_bne_zero]
    by_cases hwe : (decodeInstr instr).regWe = true
    · have hrdNz := decodeInstr_rd_ne_zero instr hwe
      simp only [hwe, ↓reduceIte]
      refine ⟨?_, rfl⟩
      congr 1
      exact qvec_write_eq_fun regs (decodeInstr instr).rd _ hrdNz
    · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte, coreStateToSpec, coreOutToSpec, rv32imStepWithRst, Rv32iState.init]
    refine ⟨?_, rfl⟩
    congr 1
    funext i
    exact qvec_getD_replicate 0#32 32 i.val

/-- Arbitrary-length multi-cycle trace refinement: `rv32imCore.runTrace` matches `rv32imRunTrace`
for all initial states and instruction/reset traces. -/
theorem rv32imCore_runTrace_equiv_spec (s0 : rv32iCoreStateTy.interp) :
    ∀ (tr : List (Bool × BitVec 32)),
      let inputs := tr.map fun (rst, instr) => mkCoreIn instr rst
      let qr := rv32imCore.runTrace s0 inputs
      let sr := rv32imRunTrace (coreStateToSpec s0) tr
      coreStateToSpec qr.1 = sr.1 ∧ qr.2.map coreOutToSpec = sr.2
  | [] => ⟨rfl, rfl⟩
  | (rst, instr) :: rest => by
      have hs := rv32imCore_step_equiv_spec s0 rst instr
      have hrest := rv32imCore_runTrace_equiv_spec
        (rv32imCore.stepFn s0 (mkCoreIn instr rst)).1 rest
      dsimp only at hs hrest
      simp only [List.map_cons, QSeqModule.runTrace, rv32imRunTrace]
      rw [hs.1] at hrest
      exact ⟨hrest.1, by simp only [hs.2, hrest.2]⟩

/-- Unbounded `x0 == 0` architectural invariant and `badAt = false` safety proof for
`rv32imCore` across all cycles `k : Nat`. -/
theorem rv32imCore_x0_invariant (s0 : rv32iCoreStateTy.interp)
    (hm : rv32imCore.initState.matchesState s0)
    (inputs : Nat → rv32iCoreInTy.interp) (k : Nat) :
    (rv32imCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 ∧
    rv32imCore.badAt s0 inputs k = false := by
  have hwf : ∀ t, (coreStateToSpec (rv32imCore.stateAt s0 inputs t)).wf := by
    intro t
    induction t with
    | zero => exact rv32iCoreReset_x0_zero s0 hm
    | succ t ih =>
        rcases h : inputs t with ⟨instr, rst, clk, u⟩
        cases u
        have hstep := rv32imCore_step_equiv_spec (rv32imCore.stateAt s0 inputs t)
          (rst != 0#1) instr
        have hrst : BitVec.ofBool (rst != 0#1) = rst := by
          rcases QType.bool_cases rst with rfl | rfl <;> rfl
        have hstep' : rv32imCore.stateAt s0 inputs (t + 1) =
            (rv32imCore.stepFn (rv32imCore.stateAt s0 inputs t)
              (mkCoreIn instr (rst != 0#1))).1 := by
          dsimp only [QSeqModule.stateAt]
          rw [h]
          simp only [QSeqModule.stepFn, rv32imCore, rv32imCoreStep, QFns.interp, mkCoreIn,
            QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
            pCoreInRst, pCoreInInstr, hrst]
        rw [hstep', hstep.1]
        exact rv32imStepWithRst_preserves_wf ih (rst != 0#1) instr
  have hk := hwf k
  have h0 : (rv32imCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 := by
    dsimp only [Rv32iState.wf, Rv32iState.x0Zero, coreStateToSpec] at hk
    exact hk
  refine ⟨h0, ?_⟩
  dsimp only [QSeqModule.badAt]
  rcases hst : rv32imCore.stateAt s0 inputs k with ⟨regs, pc, u⟩
  cases u
  have h0' : regs.getD 0#32 0 = 0#32 := by simpa [hst] using h0
  simp only [rv32imCore, rv32iCoreBadX0, List.any_cons, List.any_nil,
    Bool.or_false, QFns.interp, QEExpr.interp, QExpr.interp, qfst, qNot, qEqConst,
    QPath.get, pStRegElem, QPath.plug, QType.default, QUnop.interp, QBinop.interp,
    QType.structGetAt]
  have htz : (0#5 : BitVec 5).toNat = 0 := rfl
  rw [htz, h0']
  rfl

/-- Direct hardware-to-hardware backward compatibility with merged PR-QZ-5 `rv32iCore`:
for every non-RV32M instruction (`isMulDivInstr instr = false`), `rv32imCore.stepFn` produces the
exact same architectural next-state and outputs as `rv32iCore.stepFn`. -/
theorem rv32imCore_rv32i_backward_compat (st : rv32iCoreStateTy.interp) (rst : Bool)
    (instr : BitVec 32) (h : isMulDivInstr instr = false) :
    let rIm := rv32imCore.stepFn st (mkCoreIn instr rst)
    let rI := rv32iCore.stepFn st (mkCoreIn instr rst)
    coreStateToSpec rIm.1 = coreStateToSpec rI.1 ∧
    coreOutToSpec rIm.2 = coreOutToSpec rI.2 := by
  have hIm := rv32imCore_step_equiv_spec st rst instr
  have hI := rv32iCore_step_equiv_spec st rst instr
  have hEq := rv32imStepWithRst_nonMulDiv_eq_rv32i (coreStateToSpec st) rst instr h
  dsimp only at hIm hI ⊢
  rw [hIm.1, hIm.2, hI.1, hI.2, hEq]
  exact ⟨rfl, rfl⟩

/-- With forwarding disabled (`fwdWe = false`), `rv32imFwdCore` matches `rv32imCore` identically. -/
theorem rv32imFwdCore_nop_equiv_core (st : rv32iCoreStateTy.interp)
    (instr : BitVec 32) (rst : Bool) :
    rv32imFwdCore.stepFn st (mkFwdIn 0#32 0#5 false instr rst) =
      rv32imCore.stepFn st (mkCoreIn instr rst) := by
  rcases st with ⟨regs, pc, u⟩; cases u
  simp only [QSeqModule.stepFn, rv32imFwdCore, rv32imFwdCoreStep, rv32imCore, rv32imCoreStep,
    QFns.interp, mkFwdIn, mkCoreIn, QEExpr.interp, QExpr.interp, qfst, qsnd,
    QPath.get, QType.structGetAt, pFwdInRst, pFwdInInstr, pFwdInWe, pFwdInRd, pFwdInData,
    pCoreInRst, pCoreInInstr]
  rfl

/-- EX/WB forwarding bypass refinement for all RV32IM instructions (including forwarding into
RV32M multiply/divide operands and suppressing `x0` bypasses). -/
theorem rv32imFwdCore_bypass_equiv (s : Rv32iState) (_hwf : s.wf)
    (fwdWe : Bool) (fwdRd : BitVec 5) (fwdData : BitVec 32)
    (instr : BitVec 32) (rst : Bool) :
    let st := specToCoreState s
    let sEff : Rv32iState :=
      if fwdWe then { s with regs := writeReg s.regs fwdRd fwdData } else s
    let r := rv32imFwdCore.stepFn st (mkFwdIn fwdData fwdRd fwdWe instr rst)
    coreOutToSpec r.2 = (rv32imStepWithRst sEff rst instr).2 ∧
    r.1.2.1 = (rv32imStepWithRst sEff rst instr).1.pc ∧
    (rst = false →
      (coreStateToSpec r.1).regs =
        if (decodeInstr instr).regWe then
          writeReg s.regs (decodeInstr instr).rd (rv32imStep sEff instr).2.wbData
        else s.regs) := by
  intro st sEff r
  have hexec := rv32imExecStepBody_interp st rst instr fwdWe fwdRd fwdData
    (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var i)).interp)
    (fun mi => (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var mi)).interp)
    (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
    (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
    (fun mdi => (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp)
    rv32iDecodeFn_eval rv32imMDecBody_equiv_spec rv32iAluFn_eval rv32iBranchFn_eval
    rv32imMulDivFn_eval
  dsimp only at hexec
  have hfEq : r = (rv32imExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool rst) instr (.const (BitVec.ofBool fwdWe)) (.const fwdRd)
      (.const fwdData)
      (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
        (QExpr.var i)).interp)
      (fun mi => (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn)
        (QExpr.var mi)).interp)
      (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
        (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
        (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
        (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
      (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
        (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
        (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
        (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
      (fun mdi => (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
        (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
        (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
        (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp)
      ).interp := by
    simp only [r, QSeqModule.stepFn, rv32imFwdCore, rv32imFwdCoreStep, QFns.interp, mkFwdIn,
      QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
      pFwdInRst, pFwdInInstr, pFwdInWe, pFwdInRd, pFwdInData]
    rfl
  rw [hfEq, hexec]
  have hread (idx : BitVec 5) :
      (if idx == 0#5 then 0#32
       else if fwdWe && ((fwdRd != 0#5) && (idx == fwdRd)) then fwdData
       else st.1.getD 0#32 idx.toNat) = readReg sEff.regs idx := by
    by_cases h0 : idx = 0#5
    · subst h0; simp [readReg]
    · have hbeq0 : (idx == 0#5) = false := beq_false_of_ne h0
      by_cases hfwd : fwdWe = true
      · simp only [sEff, hfwd, ↓reduceIte, Bool.true_and, readReg, hbeq0]
        by_cases hfnz : fwdRd = 0#5
        · subst hfnz
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, writeReg]
          simp [st, specToCoreState, qvec_getD_ofFn, idx.isLt]
        · have hbnz : (fwdRd != 0#5) = true := bne_iff_ne.mpr hfnz
          by_cases heq : idx = fwdRd
          · subst heq
            simp [hbnz, writeReg]
          · have hneq : (idx == fwdRd) = false := beq_false_of_ne heq
            have hv : idx.toNat ≠ fwdRd.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
            simp [hbnz, hneq, writeReg, hv, st, specToCoreState, qvec_getD_ofFn, idx.isLt]
      · simp only [sEff, hfwd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, readReg, hbeq0]
        simp [st, specToCoreState, qvec_getD_ofFn, idx.isLt]
  have hstPc : st.2.1 = s.pc := rfl
  have hseffPc : sEff.pc = s.pc := by cases fwdWe <;> rfl
  cases rst
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_assoc, hread, hstPc, hseffPc,
      rv32imStepWithRst, rv32imStep, decodeRv32im]
    have hnot : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
    rw [hnot]
    simp only [coreOutToSpec, ofBool_bne_zero]
    refine ⟨rfl, ?_, fun _ => ?_⟩
    · by_cases hwe : (decodeInstr instr).regWe <;> simp [hwe]
    · by_cases hwe : (decodeInstr instr).regWe = true
      · have hrdNz := decodeInstr_rd_ne_zero instr hwe
        simp only [hwe, ↓reduceIte]
        dsimp only [st, coreStateToSpec]
        rw [qvec_write_eq_fun _ (decodeInstr instr).rd _ hrdNz]
        have hget : (fun i : Fin 32 => (specToCoreState s).1.getD 0#32 i.val) = s.regs :=
          congrArg Rv32iState.regs (coreStateToSpec_specToCore s)
        rw [hget]
        rfl
      · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
        have hs := congrArg Rv32iState.regs (coreStateToSpec_specToCore s)
        dsimp only [st, coreStateToSpec] at hs ⊢
        exact hs
  · simp only [↓reduceIte, coreOutToSpec, rv32imStepWithRst, Rv32iState.init, hstPc, hseffPc]
    exact ⟨rfl, trivial, fun h => by cases h⟩

/-! ## 3. Silicon-Ready Flattened `WordModule` Netlist → ISA Refinement (`<= std3`) -/

/-- Silicon-ready flattened `WordModule` netlist for the 8-op RV32M unit refines
`Isa.MulDivOp.eval` bit-for-bit across all 8 operations and all 32-bit operands. -/
theorem rv32imMulDivWordNetlist_refines_isa (op : MulDivOp) (a b : BitVec 32) :
    rv32imMulDivWordNetlist.evalComb (rv32imMulDivInTy.pack (mkMulDivIn op.toBv a b), ()) =
      (op.eval a b, ()) := by
  have hs := flattenQFns_sound (fun _ _ => rv32imMulDivFns) rv32imMulDivFns_wf
    (mkMulDivIn op.toBv a b)
  rw [rv32imMulDivFns_equiv_spec] at hs
  exact hs

/-- Silicon-ready flattened `WordModule` netlist for the full RV32IM decoder refines
`Isa.decodeRv32im` bit-for-bit for all 32-bit instruction words. -/
theorem rv32imDecodeWordNetlist_refines_isa (instr : BitVec 32) :
    rv32imDecToSpec (rv32imDecOutTy.unpack
      (rv32imDecodeWordNetlist.evalComb (instr, ())).1) = decodeRv32im instr := by
  have hs := flattenQFns_sound (fun _ _ => rv32imDecodeFns) rv32imDecodeFns_wf instr
  change rv32imDecToSpec (rv32imDecOutTy.unpack
    ((flattenQFns (fun _ _ => rv32imDecodeFns)).evalComb ((QType.bits 32).pack instr, ())).1) =
    decodeRv32im instr
  rw [hs, QType.unpack_pack]
  exact rv32imDecodeFns_equiv_spec instr

/-- Silicon-ready flattened sequential `WordModule` netlist for `rv32imCore` refines
`Isa.rv32imStepWithRst` bit-for-bit on every single cycle. -/
theorem rv32imCoreWordNetlist_refines_isa_step (st : rv32iCoreStateTy.interp)
    (rst : Bool) (instr : BitVec 32) :
    let res := rv32imCoreWordNetlist.step
      (rv32iCoreInTy.pack (mkCoreIn instr rst), ()) (rv32iCoreStateTy.pack st, ())
    coreStateToSpec (rv32iCoreStateTy.unpack res.1.1) =
      (rv32imStepWithRst (coreStateToSpec st) rst instr).1 ∧
    coreOutToSpec (rv32iCoreOutTy.unpack res.2.1) =
      (rv32imStepWithRst (coreStateToSpec st) rst instr).2 := by
  have hs := flattenQSeq_sound rv32imCore rv32imCore_wf st (mkCoreIn instr rst)
  dsimp only [rv32imCoreWordNetlist]
  rw [hs, QType.unpack_pack, QType.unpack_pack]
  exact rv32imCore_step_equiv_spec st rst instr

/-- Multi-cycle (`∀ k : Nat`) bit-packed trace refinement of the silicon-ready
`rv32imCoreWordNetlist` against `rv32imCore.{stateAt, outAt}` and `rv32imStepWithRst`. -/
theorem rv32imCoreWordNetlist_refines_isa_trace (s0 : rv32iCoreStateTy.interp)
    (inputs : Nat → rv32iCoreInTy.interp) (k : Nat) :
    let stK := (rv32imCoreWordNetlist.stateAt (rv32iCoreStateTy.pack s0, ())
      (fun t => (rv32iCoreInTy.pack (inputs t), ())) k).1
    let outK := (rv32imCoreWordNetlist.runTrace (rv32iCoreStateTy.pack s0, ())
      (fun t => (rv32iCoreInTy.pack (inputs t), ())) k).2.1
    rv32iCoreStateTy.unpack stK = rv32imCore.stateAt s0 inputs k ∧
    rv32iCoreOutTy.unpack outK = rv32imCore.outAt s0 inputs k := by
  have hSt := flattenQSeq_stateAt rv32imCore rv32imCore_wf s0 inputs k
  have hOut := flattenQSeq_outAt rv32imCore rv32imCore_wf s0 inputs k
  dsimp only [rv32imCoreWordNetlist]
  rw [hSt, hOut, QType.unpack_pack, QType.unpack_pack]
  exact ⟨rfl, rfl⟩

private theorem flattenQSeq_safe0_of_badAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (hnpS : State.hasNoPadding = true) (hnpI : In.hasNoPadding = true)
    (hbads : 0 < m.bads.length)
    (hinv : ∀ (s0 : State.interp), m.initState.matchesState s0 →
      ∀ (inputs : Nat → In.interp) (k : Nat),
        (((m.bads[0]'hbads) QType.interp QType.interpFn).interp
          (m.stateAt s0 inputs k, inputs k) != 0#1) = false) :
    (flattenQSeq m).Safe 0 := by
  intro k raw_s0 raw_inputs hinit
  rcases raw_s0 with ⟨rawS, u⟩; cases u
  have hm := flattenQSeq_matchesState_of_initOk m rawS hinit
  let s0 := State.unpack rawS
  let inputs : Nat → In.interp := fun t => In.unpack (raw_inputs t).1
  have hpackS : (State.pack s0, ()) = (rawS, ()) :=
    Prod.ext (QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding hnpS rawS)) rfl
  have hpackIn : (fun t => (In.pack (inputs t), ())) = raw_inputs := by
    funext t
    rcases hrt : raw_inputs t with ⟨rawI, uI⟩; cases uI
    simp only [inputs, hrt]
    exact Prod.ext (QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding hnpI rawI)) rfl
  have hbad := flattenQSeq_badAt m hwf s0 inputs hbads k
  rw [hpackS, hpackIn] at hbad
  rw [hbad]
  exact hinv s0 hm inputs k

/-- Unbounded `x0 == 0` safety (`WordModule.Safe 0`) of the silicon-ready flattened
`rv32imCoreWordNetlist` across all reset-valid initial bit-states and all cycles `k : Nat`. -/
theorem rv32imCoreWordNetlist_x0_safe : rv32imCoreWordNetlist.Safe 0 := by
  have hnpS : rv32iCoreStateTy.hasNoPadding = true := by
    simp [rv32iCoreStateTy, QType.hasNoPadding, QType.hasNoPaddingStruct]
  have hnpI : rv32iCoreInTy.hasNoPadding = true := by
    simp [rv32iCoreInTy, QType.hasNoPadding, QType.hasNoPaddingStruct]
  exact flattenQSeq_safe0_of_badAt rv32imCore rv32imCore_wf hnpS hnpI (by decide)
    fun s0 hm inputs k => by
      have h := (rv32imCore_x0_invariant s0 hm inputs k).2
      simp only [QSeqModule.badAt, rv32imCore, List.any_cons, List.any_nil, Bool.or_false] at h
      exact h

/-! ## 4. Gate-Level `QuartzCec` & `Arisca` Silicon Netlist Bridges (`<= std3`) -/

private def mdecSteps : List FraigStep :=
  [fsS 26 (z 13 ++ r 33 45), fsO []]

private theorem mdec_elab_wf : fastCheckElabWf rv32imMDecElab = true := by decide +kernel

private theorem mdec_cec_ok :
    runCombCec (fastCompileQFnsToAigSeq (fun _ _ => rv32imMDecFns))
      (fastLowerElabToAig rv32imMDecElab) 64 mdecSteps = true := by decide +kernel

theorem mdec_in_sz : rv32imMDecElab.piIds.size = (QType.bits 32).size := rfl
theorem mdec_out_sz : rv32imMDecElab.poSigs.size = rv32imMDecOutTy.size := rfl

/-- End-to-end `<= std3` gate-level `QuartzCec` equivalence for the RV32M control decoder
(`26` standard cells: `INV`, `AND2`, `BUF`) against `rv32imMDecFns` AND `Isa.isMulDivInstr` /
`Isa.MulDivOp.ofBv`. -/
theorem rv32imMDec_eq_netlist (instr : BitVec 32) (st : Bits rv32imMDecElab.flops.size) :
    let outV := qtypeOfBits rv32imMDecOutTy (Bits.cast mdec_out_sz
      (evalNetlistOut rv32imMDecElab
        (Bits.cast mdec_in_sz.symm (qtypeToBits (.bits 32) instr)) st))
    outV = (@rv32imMDecFns QType.interp QType.interpFn).interp instr ∧
    rv32imMDecToSpec outV = (isMulDivInstr instr, MulDivOp.ofBv (instrFunct3 instr)) := by
  obtain ⟨_, _, _, _, hgold, hlow, hchk, hver⟩ := runCombCec_sound mdec_cec_ok
  have heq := quartzComb_eq_netlist (fun _ _ => rv32imMDecFns) rv32imMDecFns_wf
    (fastCompileQFnsToAigSeq_eq _ hgold) (fastCheckElabWf_sound mdec_elab_wf)
    (fastLowerElabToAig_eq (by decide) hlow) mdec_in_sz rfl mdec_out_sz hchk
    64 mdecSteps hver instr st
  exact ⟨heq, by rw [heq]; exact rv32imMDecFns_equiv_spec instr⟩

/-- Direct `Arisca` (`spec = 0#32`) algebraic multiplier verification bridge for the RV32M
32×32→64 unsigned multiplier: any `Arisca`-certified combinational AIGER `g` computes both
`MUL` (low 32 bits) and `MULHU` (high 32 bits) bit-for-bit. -/
theorem rv32imMulU64_eq_of_arisca {g : AigerSeq}
    (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = 32 + 32) (hO : g.O = 64)
    (har : ariscaCircuitProp 0#32 g.toArisca) (a b : BitVec 32) :
    let prod : BitVec 64 := qtypeOfBits (.bits 64) (Bits.cast hO (evalCombBits g
      (Bits.cast hI.symm (qtypeToBits (.pair (.bits 32) (.bits 32)) (a, b)))))
    prod.extractLsb' 0 32 = MulDivOp.eval .mul a b ∧
    prod.extractLsb' 32 32 = MulDivOp.eval .mulhu a b := by
  have hm := quartzMul_eq_of_arisca (fun _ _ => rv32imMulU64Fns)
    rv32imMulU64Fns_equiv_spec hwf hL hI hO har (a, b)
  dsimp only
  rw [hm, rv32imMulU64Fns_equiv_spec]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, MulDivOp.eval, BitVec.toNat_mul,
      Nat.shiftRight_zero]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  · rw [mulhu_eq_nat_div]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have ha : a.toNat < 2 ^ 32 := a.isLt
    have hb : b.toNat < 2 ^ 32 := b.isLt
    have hprod : a.toNat * b.toNat < 2 ^ 64 := by
      have hle : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hprod]

/-- Symbolic `Arisca` `SPEC_MITER` (`spec = 2#32`) gate-level AIGER equivalence bridge for the
complete 8-operation RV32M unit `rv32imMulDivFns`: any gate-level AIGER `g1` discharged against
the compiled gold AIGER `g0` refines `Isa.MulDivOp.eval` across all 8 RV32M instructions. -/
theorem rv32imMulDiv_eq_of_ariscaMiter {g0 g1 gM : AigerSeq}
    (hc : compileWordToAigSeq rv32imMulDivWordNetlist = some g0)
    (hg1 : g1.Wf) (hm : buildAriscaMiterAiger g0 g1 = some gM)
    (har : ariscaCircuitProp (2#32) gM.toArisca) :
    ∃ (hI : g1.I = rv32imMulDivInTy.size) (hO : g1.O = 32),
      ∀ (op : MulDivOp) (a b : BitVec 32),
        qtypeOfBits (.bits 32) (Bits.cast hO
          (evalCombBits g1
            (Bits.cast hI.symm (qtypeToBits rv32imMulDivInTy (mkMulDivIn op.toBv a b))))) =
          op.eval a b := by
  have hs := compileWordToAigSeq_sound _ rv32imMulDivWordNetlist_wf hc
  have hO0 : g0.O = 32 := hs.2.2.2.1.trans (sum_singleton 32)
  have hms := buildAriscaMiterAiger_spec hs.1 hg1 hm
  have hOlt : gM.O < 2 ^ 32 := by rw [hms.2.2.2.2.2.2.2.1, hO0]; decide
  obtain ⟨hI, hO, heq⟩ := quartzComb_eq_of_ariscaMiter (fun _ _ => rv32imMulDivFns)
    rv32imMulDivFns_wf (by decide) hc hg1 hm
    ⟨gM.toArisca, arisca_parseAig_encodeAigerSeq hms.1 hms.2.1 hOlt, har⟩
  refine ⟨hI, hO, fun op a b => ?_⟩
  rw [heq (mkMulDivIn op.toBv a b)]
  exact rv32imMulDivFns_equiv_spec op a b

/-- End-to-end `<= std3` sequential `QuartzCec` gate-level netlist refinement bridge for
`rv32imCore`: any FRAIG-verified structural standard-cell + DFF `ElabNetlist` refines
`Rv32im.Isa.rv32imStepWithRst` cycle-by-cycle, satisfies `TraceEquiv` with
`rv32imCoreWordNetlist`, and matches `rv32imCore.{stateAt, outAt}` at every cycle `k : Nat`. -/
theorem rv32imCore_traceEquiv_netlist {g : AigerSeq}
    (hc : compileWordToAigSeq rv32imCoreWordNetlist = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = rv32iCoreInTy.size)
    (hReg : nl.flops.size = rv32iCoreStateTy.size)
    (hOut : nl.poSigs.size = rv32iCoreOutTy.size)
    (hOutSz : outLits.size = nl.poSigs.size) (hNextSz : nextLits.size = nl.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        aig (outLits.toList ++ nextLits.toList)) steps = true) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    (∀ (st : rv32iCoreStateTy.interp) (rst : Bool) (instr : BitVec 32),
      let inp := mkCoreIn instr rst
      coreStateToSpec (qtypeOfBits rv32iCoreStateTy (Bits.cast hReg (evalNetlistNext true nl
        (Bits.cast hIn.symm (qtypeToBits rv32iCoreInTy inp))
        (Bits.cast hReg.symm (qtypeToBits rv32iCoreStateTy st))))) =
          (rv32imStepWithRst (coreStateToSpec st) rst instr).1 ∧
      coreOutToSpec (qtypeOfBits rv32iCoreOutTy (Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (qtypeToBits rv32iCoreInTy inp))
        (Bits.cast hReg.symm (qtypeToBits rv32iCoreStateTy st))))) =
          (rv32imStepWithRst (coreStateToSpec st) rst instr).2) ∧
    TraceEquiv (rv32imCoreWordNetlist.toSeqCircuit []) circ
      (hIn.trans (sum_singleton rv32iCoreInTy.size).symm)
      (hOut.trans (sum_singleton rv32iCoreOutTy.size).symm)
      (fun sG sI => Bits.cast (hReg.trans (sum_singleton rv32iCoreStateTy.size).symm) sI = sG) ∧
    (∀ (s0 : rv32iCoreStateTy.interp) (inputs : Nat → rv32iCoreInTy.interp) (k : Nat),
      qtypeOfBits rv32iCoreStateTy (Bits.cast hReg (Cec.Seq.stateAt circ
        (Bits.cast hReg.symm (qtypeToBits rv32iCoreStateTy s0))
        (fun t => Bits.cast hIn.symm (qtypeToBits rv32iCoreInTy (inputs t))) k)) =
          rv32imCore.stateAt s0 inputs k ∧
      qtypeOfBits rv32iCoreOutTy (Bits.cast hOut (Cec.Seq.runTrace circ
        (Bits.cast hReg.symm (qtypeToBits rv32iCoreStateTy s0))
        (fun t => Bits.cast hIn.symm (qtypeToBits rv32iCoreInTy (inputs t))) k).2) =
          rv32imCore.outAt s0 inputs k) := by
  obtain ⟨hStep, hTE, hTrace⟩ := quartzSeq_traceEquiv_netlist rv32imCore rv32imCore_wf hc hnlWf
    hlow hIn hReg hOut hOutSz hNextSz hchk fuel steps hver
  refine ⟨fun st rst instr => ?_, hTE, hTrace⟩
  obtain ⟨hN, hO⟩ := hStep st (mkCoreIn instr rst)
  have hIsa := rv32imCore_step_equiv_spec st rst instr
  dsimp only at hIsa ⊢
  rw [hN, hO]
  exact hIsa

/-! ## 5. Strict Full RV32IM Memory-Bus & Trap CPU Refinement (`<= std3`) -/

private theorem decodeRv32imStrict_rd_ne_zero (instr : BitVec 32)
    (h : (decodeRv32imStrict instr).base.regWe = true) :
    (decodeRv32imStrict instr).base.rd ≠ 0#5 := by
  intro hz
  dsimp only [decodeRv32imStrict, decodeRv32iStrict] at hz h
  by_cases hm : isMulDivInstr instr = true
  · simp only [hm, ↓reduceIte] at hz h
    rw [hz] at h
    cases h
  · have hmf : isMulDivInstr instr = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hz h
    rw [hz] at h
    have hne : (0#5 != 0#5) = false := rfl
    rw [hne, Bool.and_false] at h
    cases h

private theorem rv32imFullReset_x0_zero (s0 : rv32imFullStateTy.interp)
    (hm : rv32imFullCore.initState.matchesState s0) :
    (fullStateToSpec s0 Mem32.empty).wf := by
  rcases s0 with ⟨regs, pc, mtvec, mepc, mcause, mtval, trapped, u⟩
  cases u
  rcases hm with ⟨hregs, _⟩
  cases regs with
  | cons r0 rest =>
    dsimp only [fullStateToSpec, Rv32FullState.wf, QVec.getD]
    exact hregs.1

private theorem qMkMemTrapOut_interp_local
    (memReq memWe : QExpr QType.interp QType.interpFn .bool)
    (memAddr memWData : QExpr QType.interp QType.interpFn (.bits 32))
    (memWidth : QExpr QType.interp QType.interpFn (.bits 2))
    (trap : QExpr QType.interp QType.interpFn .bool)
    (trapCause : QExpr QType.interp QType.interpFn (.bits 4))
    (trapVal : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qMkMemTrapOut memReq memWe memAddr memWData memWidth trap trapCause trapVal).interp =
      (memReq.interp, memWe.interp, memAddr.interp, memWData.interp,
       memWidth.interp, trap.interp, trapCause.interp, trapVal.interp, ()) := by
  dsimp only [qMkMemTrapOut, QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    pMTMemReq, pMTMemWe, pMTMemAddr, pMTMemWData, pMTMemWidth, pMTTrap, pMTTrapCause, pMTTrapVal,
    rv32imMemTrapOutTy, QType.default, QType.defaultStruct]
  rfl

private theorem qMkTrapIn_interp_local
    (pc instr memAddr rawNextPc : QExpr QType.interp QType.interpFn (.bits 32))
    (memWidth : QExpr QType.interp QType.interpFn (.bits 2))
    (isIll isEcall isEbreak isLoad isStore isJumpOrBr : QExpr QType.interp QType.interpFn .bool) :
    (qMkTrapIn pc instr memAddr rawNextPc memWidth isIll isEcall isEbreak isLoad isStore
      isJumpOrBr).interp =
      (pc.interp, instr.interp, memAddr.interp, rawNextPc.interp, memWidth.interp,
       isIll.interp, isEcall.interp, isEbreak.interp, isLoad.interp, isStore.interp,
       isJumpOrBr.interp, ()) := by
  dsimp only [qMkTrapIn, QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    pTInPc, pTInInstr, pTInMemAddr, pTInRawNextPc, pTInMemWidth, pTInIsIll, pTInIsEcall,
    pTInIsEbreak, pTInIsLoad, pTInIsStore, pTInIsJumpOrBr, rv32imTrapInTy,
    QType.default, QType.defaultStruct]
  rfl

private theorem qMemLoadExtract_interp
    (f3 : QExpr QType.interp QType.interpFn (.bits 3))
    (w : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qMemLoadExtract f3 w).interp = memLoadExtract f3.interp w.interp := by
  dsimp only [qMemLoadExtract, memLoadExtract, qEqConst, qSlice, QExpr.interp, QUnop.interp,
    QBinop.interp]
  simp only [ofBool_bne_zero]

private def evalTrapSpec (ti : rv32imTrapInTy.interp) : rv32imTrapOutTy.interp :=
  let (pc, instr, memAddr, rawNextPc, memWidth, isIllBv, isEcallBv, isEbreakBv,
       isLoadBv, isStoreBv, isJumpOrBrBv, _) := ti
  let isIll := isIllBv != 0#1
  let isEcall := isEcallBv != 0#1
  let isEbreak := isEbreakBv != 0#1
  let isLoad := isLoadBv != 0#1
  let isStore := isStoreBv != 0#1
  let isJumpOrBr := isJumpOrBrBv != 0#1
  let pcMis := pc.extractLsb' 0 2 != 0#2
  let loadMis := isLoad && memAddrMisaligned memWidth memAddr
  let storeMis := isStore && memAddrMisaligned memWidth memAddr
  let tgtMis := isJumpOrBr && (rawNextPc.extractLsb' 0 2 != 0#2)
  let trap := pcMis || isIll || isEcall || isEbreak || loadMis || storeMis || tgtMis
  let trapCause : BitVec 4 :=
    if pcMis then mcauseInstrAddrMisaligned
    else if isIll then mcauseIllegalInstr
    else if isEcall then mcauseEcallM
    else if isEbreak then mcauseBreakpoint
    else if loadMis then mcauseLoadAddrMisaligned
    else if storeMis then mcauseStoreAddrMisaligned
    else if tgtMis then mcauseInstrAddrMisaligned
    else 0#4
  let trapVal : BitVec 32 :=
    if pcMis then pc
    else if isIll then instr
    else if isEcall then 0#32
    else if isEbreak then pc
    else if loadMis || storeMis then memAddr
    else if tgtMis then rawNextPc
    else 0#32
  (BitVec.ofBool trap, trapCause, trapVal, ())

private theorem rv32imTrapBody_interp (ti : rv32imTrapInTy.interp) :
    (rv32imTrapBody (var := QType.interp) (fn := QType.interpFn) ti).interp =
      evalTrapSpec ti := by
  rcases ti with ⟨pc, instr, memAddr, rawNextPc, memWidth, isIllBv, isEcallBv, isEbreakBv,
    isLoadBv, isStoreBv, isJumpOrBrBv, u⟩
  cases u
  have hAnd (x y : Bool) : BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  have hOr (x y : Bool) : BitVec.ofBool x ||| BitVec.ofBool y = BitVec.ofBool (x || y) := by
    cases x <;> cases y <;> rfl
  have hNot (x : Bool) : ~~~BitVec.ofBool x = BitVec.ofBool (!x) := by cases x <;> rfl
  have hNeg1 (x y : BitVec 1) : (!(x == y)) = (x != y) := rfl
  have hNeg2 (x y : BitVec 2) : (!(x == y)) = (x != y) := rfl
  have hOfB (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
    rcases QType.bool_cases x with rfl | rfl <;> rfl
  dsimp only [rv32imTrapBody, evalTrapSpec, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt,
    pTInPc, pTInInstr, pTInMemAddr, pTInRawNextPc, pTInMemWidth, pTInIsIll, pTInIsEcall,
    pTInIsEbreak, pTInIsLoad, pTInIsStore, pTInIsJumpOrBr,
    pTOutTrap, pTOutCause, pTOutVal, rv32imTrapOutTy, QType.default, QType.defaultStruct]
  rw [← hOfB isIllBv, ← hOfB isEcallBv, ← hOfB isEbreakBv,
      ← hOfB isLoadBv, ← hOfB isStoreBv, ← hOfB isJumpOrBrBv]
  simp only [qMemAddrMisaligned, qOr, qAnd, qNot, qEqConst, qSlice,
    QExpr.interp, QUnop.interp, QBinop.interp, hAnd, hOr, hNot, ofBool_bne_zero, hNeg1, hNeg2,
    memAddrMisaligned, Bool.or_assoc]
  rfl

/-- Silicon-ready flattened `WordModule` netlist for the strict RV32IM decoder refines
`Isa.decodeRv32imStrict` bit-for-bit for all 32-bit instruction words. -/
theorem rv32imStrictDecodeWordNetlist_refines_isa (instr : BitVec 32) :
    rv32imStrictDecToSpec (rv32imStrictDecOutTy.unpack
      (rv32imStrictDecodeWordNetlist.evalComb (instr, ())).1) = decodeRv32imStrict instr := by
  have hs := flattenQFns_sound (fun _ _ => rv32imStrictDecodeFns) rv32imStrictDecodeFns_wf instr
  change rv32imStrictDecToSpec (rv32imStrictDecOutTy.unpack
    ((flattenQFns (fun _ _ => rv32imStrictDecodeFns)).evalComb
      ((QType.bits 32).pack instr, ())).1) = decodeRv32imStrict instr
  rw [hs, QType.unpack_pack]
  exact rv32imStrictDecodeFns_equiv_spec instr

/-- Cycle-by-cycle architectural refinement of `rv32imFullCore` (strict decode + memory bus +
precise traps) against `Isa.rv32imFullStepFetchWithRst` (`<= std3`). -/
theorem rv32imFullCore_step_equiv_spec (st : rv32imFullStateTy.interp) (mem : Mem32) (rst : Bool) :
    let s := fullStateToSpec st mem
    let instr := fetchInstr mem s.pc
    let d := decodeRv32imStrict instr
    let memRData := readWord mem (readReg s.regs d.base.rs1 + d.base.imm)
    let r := rv32imFullCore.stepFn st (mkFullIn instr memRData rst)
    let outSpec := fullOutToSpec r.2
    let mem' := applyMemBusWrite mem outSpec
    fullStateToSpec r.1 mem' = (rv32imFullStepFetchWithRst s rst).1 ∧
    outSpec = (rv32imFullStepFetchWithRst s rst).2 := by
  rcases st with ⟨regs, pc, mtvec, mepc, mcause, mtval, trapped, u⟩
  cases u
  intro s instr d memRData r outSpec mem'
  have hAnd (x y : Bool) : BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  have hOr (x y : Bool) : BitVec.ofBool x ||| BitVec.ofBool y = BitVec.ofBool (x || y) := by
    cases x <;> cases y <;> rfl
  have hNot (x : Bool) : ~~~BitVec.ofBool x = BitVec.ofBool (!x) := by cases x <;> rfl
  have hOfBoolBne (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
    rcases QType.bool_cases x with rfl | rfl <;> rfl
  have hDecFull := rv32imStrictDecodeFns_equiv_spec instr
  dsimp only [rv32imStrictDecodeFns, QFns.interp, QEExpr.interp, QExpr.interp,
    QPath.upd, QType.structUpdAt, pSDecCtrl, pSDecOps, rv32imStrictDecOutTy,
    QType.default, QType.defaultStruct] at hDecFull
  rcases hctrl : (rv32imStrictCtrlBody (var := QType.interp) (fn := QType.interpFn)
      (.var instr)).interp with
    ⟨aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr, isLoad, isStore, isFence,
     isEcall, isEbreak, isIll, regWe, isM, mdOp, uc⟩
  cases uc
  rcases hops : (rv32imStrictOpsBody (var := QType.interp) (fn := QType.interpFn)
      (.var instr)).interp with ⟨memF3, rd, rs1, rs2, imm, uo⟩
  cases uo
  rw [hctrl, hops] at hDecFull
  have halu : AluOp.ofBv aluOp = d.base.aluOp :=
    congrArg (fun x => x.base.aluOp) hDecFull
  have hbr : BranchOp.ofBv brOp = d.base.branchOp :=
    congrArg (fun x => x.base.branchOp) hDecFull
  have huseImm : useImm = BitVec.ofBool d.base.useImm := by
    rw [← hOfBoolBne useImm]; exact congrArg (fun x => BitVec.ofBool x.base.useImm) hDecFull
  have hisBr : isBr = BitVec.ofBool d.base.isBranch := by
    rw [← hOfBoolBne isBr]; exact congrArg (fun x => BitVec.ofBool x.base.isBranch) hDecFull
  have hisLui : isLui = BitVec.ofBool d.base.isLui := by
    rw [← hOfBoolBne isLui]; exact congrArg (fun x => BitVec.ofBool x.base.isLui) hDecFull
  have hisAuipc : isAuipc = BitVec.ofBool d.base.isAuipc := by
    rw [← hOfBoolBne isAuipc]; exact congrArg (fun x => BitVec.ofBool x.base.isAuipc) hDecFull
  have hisJal : isJal = BitVec.ofBool d.base.isJal := by
    rw [← hOfBoolBne isJal]; exact congrArg (fun x => BitVec.ofBool x.base.isJal) hDecFull
  have hisJalr : isJalr = BitVec.ofBool d.base.isJalr := by
    rw [← hOfBoolBne isJalr]; exact congrArg (fun x => BitVec.ofBool x.base.isJalr) hDecFull
  have hisLoad : isLoad = BitVec.ofBool d.base.isLoad := by
    rw [← hOfBoolBne isLoad]; exact congrArg (fun x => BitVec.ofBool x.base.isLoad) hDecFull
  have hisStore : isStore = BitVec.ofBool d.base.isStore := by
    rw [← hOfBoolBne isStore]; exact congrArg (fun x => BitVec.ofBool x.base.isStore) hDecFull
  have hisEcall : isEcall = BitVec.ofBool d.base.isEcall := by
    rw [← hOfBoolBne isEcall]; exact congrArg (fun x => BitVec.ofBool x.base.isEcall) hDecFull
  have hisEbreak : isEbreak = BitVec.ofBool d.base.isEbreak := by
    rw [← hOfBoolBne isEbreak]; exact congrArg (fun x => BitVec.ofBool x.base.isEbreak) hDecFull
  have hisIll : isIll = BitVec.ofBool d.base.isIllegal := by
    rw [← hOfBoolBne isIll]; exact congrArg (fun x => BitVec.ofBool x.base.isIllegal) hDecFull
  have hregWe : regWe = BitVec.ofBool d.base.regWe := by
    rw [← hOfBoolBne regWe]; exact congrArg (fun x => BitVec.ofBool x.base.regWe) hDecFull
  have hisM : isM = BitVec.ofBool d.isMulDiv := by
    rw [← hOfBoolBne isM]; exact congrArg (fun x => BitVec.ofBool x.isMulDiv) hDecFull
  have hmdOp : MulDivOp.ofBv mdOp = d.mulDivOp :=
    congrArg (fun x => x.mulDivOp) hDecFull
  have hmemF3 : memF3 = d.base.memFunct3 :=
    congrArg (fun x => x.base.memFunct3) hDecFull
  have hrd : rd = d.base.rd := congrArg (fun x => x.base.rd) hDecFull
  have hrs1 : rs1 = d.base.rs1 := congrArg (fun x => x.base.rs1) hDecFull
  have hrs2 : rs2 = d.base.rs2 := congrArg (fun x => x.base.rs2) hDecFull
  have himm : imm = d.base.imm := congrArg (fun x => x.base.imm) hDecFull
  have hrStep : r =
      let rv1 := readReg s.regs d.base.rs1
      let rv2 := readReg s.regs d.base.rs2
      let opB := if d.base.useImm then d.base.imm else rv2
      let aluOut := AluOp.eval d.base.aluOp rv1 opB
      let mdOut := MulDivOp.eval d.mulDivOp rv1 rv2
      let execRes := if d.isMulDiv then mdOut else aluOut
      let brTakenRaw := d.base.isBranch && BranchOp.eval d.base.branchOp rv1 rv2
      let pc4 := pc + 4#32
      let pcImm := pc + d.base.imm
      let memAddr := rv1 + d.base.imm
      let memWidth := d.base.memFunct3.extractLsb' 0 2
      let jalrTgt := memAddr &&& 0xFFFFFFFE#32
      let rawNextPc :=
        if d.base.isJal then pcImm
        else if d.base.isJalr then jalrTgt
        else if brTakenRaw then pcImm
        else pc4
      let pcMis := pc.extractLsb' 0 2 != 0#2
      let loadMis := d.base.isLoad && memAddrMisaligned memWidth memAddr
      let storeMis := d.base.isStore && memAddrMisaligned memWidth memAddr
      let tgtMis := (d.base.isJal || d.base.isJalr || brTakenRaw) &&
        (rawNextPc.extractLsb' 0 2 != 0#2)
      let trapRaw := pcMis || d.base.isIllegal || d.base.isEcall || d.base.isEbreak ||
        loadMis || storeMis || tgtMis
      let trapCauseRaw : BitVec 4 :=
        if pcMis then mcauseInstrAddrMisaligned
        else if d.base.isIllegal then mcauseIllegalInstr
        else if d.base.isEcall then mcauseEcallM
        else if d.base.isEbreak then mcauseBreakpoint
        else if loadMis then mcauseLoadAddrMisaligned
        else if storeMis then mcauseStoreAddrMisaligned
        else if tgtMis then mcauseInstrAddrMisaligned
        else 0#4
      let trapValRaw : BitVec 32 :=
        if pcMis then pc
        else if d.base.isIllegal then instr
        else if d.base.isEcall then 0#32
        else if d.base.isEbreak then pc
        else if loadMis || storeMis then memAddr
        else if tgtMis then rawNextPc
        else 0#32
      let loadData := memLoadExtract d.base.memFunct3 memRData
      let wbDataStep :=
        if d.base.isLui then d.base.imm
        else if d.base.isAuipc then pcImm
        else if d.base.isJal || d.base.isJalr then pc4
        else if d.base.isLoad then loadData
        else execRes
      let effRegWe := !trapRaw && d.base.regWe
      let effMemReq := !trapRaw && (d.base.isLoad || d.base.isStore)
      let effMemWe := !trapRaw && d.base.isStore
      let effBrTaken := !trapRaw && brTakenRaw
      let nextPcStep := if trapRaw then mtvec else rawNextPc
      let nextMepc := if trapRaw then pc else mepc
      let nextMcause := if trapRaw then trapCauseRaw else mcause
      let nextMtval := if trapRaw then trapValRaw else mtval
      if rst then
        ((QVec.replicate 32 0#32, 0#32, mtvec, 0#32, 0#4, 0#32, 0#1, ()),
         ((0#32, 0#32, 0#32, pc, 0#1, 0#5, 0#1, ()),
          (0#1, 0#1, 0#32, 0#32, 0#2, 0#1, 0#4, 0#32, ()), ()))
      else
        let st' :=
          if effRegWe then
            (regs.set d.base.rd.toNat wbDataStep, nextPcStep, mtvec, nextMepc, nextMcause,
             nextMtval, BitVec.ofBool trapRaw, ())
          else
            (regs, nextPcStep, mtvec, nextMepc, nextMcause, nextMtval, BitVec.ofBool trapRaw, ())
        (st',
         ((execRes, wbDataStep, nextPcStep, pc, BitVec.ofBool effBrTaken, d.base.rd,
           BitVec.ofBool effRegWe, ()),
          (BitVec.ofBool effMemReq, BitVec.ofBool effMemWe, memAddr, rv2, memWidth,
           BitVec.ofBool trapRaw, trapCauseRaw, trapValRaw, ()), ())) := by
    dsimp only [r, QSeqModule.stepFn, rv32imFullCore, rv32imFullCoreStep, rv32imFullExecStepBody,
      mkFullIn, QFns.interp, QEExpr.interp, QExpr.interp]
    rw [rv32imTrapBody_interp, qMkTrapIn_interp_local, qMkCoreOut32_interp_local,
      qMkMemTrapOut_interp_local]
    simp only [qMemLoadExtract_interp, evalTrapSpec,
      QExpr.interp, qReadRegFwd32, qEqConst,
      qfst, qsnd, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      pFullInInstr, pFullInMemRData, pFullInRst,
      pFStPc, pFStRegs, pFStMtvec, pFStMepc, pFStMcause, pFStMtval, pFStTrapped, pFStRegElem,
      pSCtrlAluOp, pSCtrlBrOp, pSCtrlUseImm, pSCtrlIsBranch, pSCtrlIsLui, pSCtrlIsAuipc,
      pSCtrlIsJal, pSCtrlIsJalr, pSCtrlIsLoad, pSCtrlIsStore, pSCtrlIsIllegal, pSCtrlIsEcall,
      pSCtrlIsEbreak, pSCtrlRegWe, pSCtrlIsMulDiv, pSCtrlMulDivOp,
      pSOpsMemF3, pSOpsRd, pSOpsRs1, pSOpsRs2, pSOpsImm, pFOutCore, pFOutBus,
      pTOutTrap, pTOutCause, pTOutVal,
      rv32imFullStateTy, rv32imFullOutTy, QType.default, QType.defaultStruct,
      QUnop.interp, QBinop.interp, hctrl, hops, rv32iAluFn_eval, rv32iBranchFn_eval,
      rv32imMulDivFn_eval,
      halu, hbr, huseImm, hisBr, hisLui, hisAuipc, hisJal, hisJalr,
      hisLoad, hisStore, hisEcall, hisEbreak, hisIll, hregWe, hisM, hmdOp, hmemF3, hrd, hrs1,
      hrs2, himm, hAnd, hOr, hNot, ofBool_bne_zero, BitVec.zero_and, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hread (idx : BitVec 5) :
        (if (idx == 0#5) = true then 0#32 else regs.getD 0#32 idx.toNat) = readReg s.regs idx := by
      simp [readReg, s, fullStateToSpec]
    simp only [hread, Bool.or_assoc]
    cases rst <;> rfl
  have hnot : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
  dsimp only [outSpec, mem']
  rw [hrStep]
  cases rst
  · dsimp only [rv32imFullStepFetchWithRst, rv32imFullStepFetch, rv32imFullStep,
      applyMemBusWrite, fullOutToSpec, coreOutToSpec]
    simp only [Bool.false_eq_true, ↓reduceIte, ofBool_bne_zero, hnot, Bool.or_assoc]
    refine ⟨?_, rfl⟩
    have hRegEq (c : Bool) (hd : c = true → d.base.regWe = true) (wb : BitVec 32)
        (npc : BitVec 32) (m' : Mem32) (mepc' : BitVec 32) (mc' : BitVec 4)
        (mtv' : BitVec 32) (tr' : Bool) :
        fullStateToSpec
          (if c = true then
            (regs.set d.base.rd.toNat wb, npc, mtvec, mepc', mc', mtv', BitVec.ofBool tr', ())
          else (regs, npc, mtvec, mepc', mc', mtv', BitVec.ofBool tr', ())) m' =
        { pc := npc
          regs := if c = true then writeReg (fun i => regs.getD 0#32 i.val) d.base.rd wb
            else fun i => regs.getD 0#32 i.val
          mem := m'
          mtvec := mtvec
          mepc := mepc'
          mcause := mc'
          mtval := mtv'
          trapped := tr' } := by
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, fullStateToSpec, ofBool_bne_zero]
      · simp only [↓reduceIte, fullStateToSpec, ofBool_bne_zero]
        congr 1
        exact qvec_write_eq_fun regs d.base.rd wb (decodeRv32imStrict_rd_ne_zero instr (hd rfl))
    exact hRegEq _ (fun h => (Bool.and_eq_true _ _ |>.mp h).2) _ _ _ _ _ _ _
  · have h0ne0 : (0#1 != 0#1) = false := rfl
    dsimp only [rv32imFullStepFetchWithRst, Rv32FullState.init, Rv32FullOut.resetOut,
      applyMemBusWrite, fullStateToSpec, fullOutToSpec, coreOutToSpec]
    simp only [↓reduceIte, h0ne0, Bool.false_eq_true]
    refine ⟨?_, rfl⟩
    congr 1
    funext i
    exact qvec_getD_replicate 0#32 32 i.val

/-- Closed-loop multi-cycle hardware execution of `rv32imFullCore` coupled to external `Mem32`. -/
def rv32imFullCoreRunWithMem (st0 : rv32imFullStateTy.interp) (mem0 : Mem32) :
    List Bool → rv32imFullStateTy.interp × Mem32 × List Rv32FullOut
  | [] => (st0, mem0, [])
  | rst :: rest =>
      let s := fullStateToSpec st0 mem0
      let instr := fetchInstr mem0 s.pc
      let d := decodeRv32imStrict instr
      let memRData := readWord mem0 (readReg s.regs d.base.rs1 + d.base.imm)
      let (st1, o1Raw) := rv32imFullCore.stepFn st0 (mkFullIn instr memRData rst)
      let o1 := fullOutToSpec o1Raw
      let mem1 := applyMemBusWrite mem0 o1
      let (stF, memF, os) := rv32imFullCoreRunWithMem st1 mem1 rest
      (stF, memF, o1 :: os)

/-- Arbitrary-length closed-loop multi-cycle trace refinement: `(rv32imFullCore, mem)` matches
`Isa.rv32imFullRunFetchTrace` bit-for-bit across registers, PC, memory, trap CSRs, and outputs. -/
theorem rv32imFullCore_runTrace_equiv_spec (st0 : rv32imFullStateTy.interp) (mem0 : Mem32) :
    ∀ (tr : List Bool),
      let (stF, memF, os) := rv32imFullCoreRunWithMem st0 mem0 tr
      let (sF, osSpec) := rv32imFullRunFetchTrace (fullStateToSpec st0 mem0) tr
      fullStateToSpec stF memF = sF ∧ os = osSpec
  | [] => ⟨rfl, rfl⟩
  | rst :: rest => by
      have hs := rv32imFullCore_step_equiv_spec st0 mem0 rst
      dsimp only at hs
      let s := fullStateToSpec st0 mem0
      let instr := fetchInstr mem0 s.pc
      let d := decodeRv32imStrict instr
      let memRData := readWord mem0 (readReg s.regs d.base.rs1 + d.base.imm)
      let r := rv32imFullCore.stepFn st0 (mkFullIn instr memRData rst)
      let mem1 := applyMemBusWrite mem0 (fullOutToSpec r.2)
      have hrest := rv32imFullCore_runTrace_equiv_spec r.1 mem1 rest
      dsimp only [rv32imFullCoreRunWithMem, rv32imFullRunFetchTrace]
      rw [hs.1] at hrest
      refine ⟨hrest.1, ?_⟩
      change fullOutToSpec r.2 :: (rv32imFullCoreRunWithMem r.1 mem1 rest).2.2 =
        (rv32imFullStepFetchWithRst s rst).2 ::
          (rv32imFullRunFetchTrace (rv32imFullStepFetchWithRst s rst).1 rest).2
      rw [hs.2, hrest.2]

private theorem rv32imFullExecStepBody_x0_zero (st : rv32imFullStateTy.interp)
    (rst : Bool) (instr memRData : BitVec 32)
    (ctrlFn : BitVec 32 → rv32imStrictCtrlTy.interp)
    (opsFn : BitVec 32 → rv32imStrictOpsTy.interp)
    (aluFn : BitVec 4 × BitVec 32 × BitVec 32 → BitVec 32)
    (brFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 1)
    (mulDivFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 32)
    (trapFn : rv32imTrapInTy.interp → rv32imTrapOutTy.interp)
    (h0 : st.1.getD 0#32 0 = 0#32)
    (hRdNz : (pSCtrlRegWe.get (ctrlFn instr) 0#0 != 0#1) = true →
      pSOpsRd.get (opsFn instr) 0#0 ≠ 0#5) :
    (rv32imFullExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool rst) instr memRData ctrlFn opsFn aluFn brFn mulDivFn trapFn).interp.1.1.getD
      0#32 0 = 0#32 := by
  rcases st with ⟨regs, pc, mtvec, mepc, mcause, mtval, trapped, u⟩
  cases u
  dsimp only at h0
  dsimp only [rv32imFullExecStepBody, QEExpr.interp, QExpr.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    pFStPc, pFStRegs, pFStMtvec, pFStMepc, pFStMcause, pFStMtval, pFStTrapped, pFStRegElem,
    rv32imFullStateTy, QType.default, QType.defaultStruct]
  cases rst
  · simp only [ofBool_bne_zero, Bool.false_eq_true, ↓reduceIte]
    generalize htr : trapFn _ = trOut
    dsimp only [QExpr.tt, QExpr.interp, QUnop.interp]
    by_cases hwe :
        ((~~~(pTOutTrap.get trOut 0#0) &&& pSCtrlRegWe.get (ctrlFn instr) 0#0) != 0#1) = true
    · simp only [hwe, ↓reduceIte]
      have hregWeT : (pSCtrlRegWe.get (ctrlFn instr) 0#0 != 0#1) = true := by
        rcases QType.bool_cases (pSCtrlRegWe.get (ctrlFn instr) 0#0) with h0b | h1b
        · rw [h0b] at hwe; simp at hwe
        · rw [h1b]; rfl
      have hrdNz := hRdNz hregWeT
      have hrdPos : (pSOpsRd.get (opsFn instr) 0#0).toNat ≠ 0 := fun hz =>
        hrdNz (BitVec.eq_of_toNat_eq (by simpa using hz))
      change (regs.set (pSOpsRd.get (opsFn instr) 0#0).toNat _).getD 0#32 0 = 0#32
      rw [QVec.getD_set_ne (j := 0) 0#32 regs _ hrdPos]
      exact h0
    · simp only [hwe]
      exact h0
  · simp only [ofBool_bne_zero, ↓reduceIte]
    exact qvec_getD_replicate 0#32 32 0

/-- Unbounded `x0 == 0` architectural & safety invariant (`badAt = false`) for `rv32imFullCore`
across all cycles `k : Nat` and arbitrary instruction/memory/reset inputs. -/
theorem rv32imFullCore_x0_invariant (s0 : rv32imFullStateTy.interp)
    (hm : rv32imFullCore.initState.matchesState s0)
    (inputs : Nat → rv32imFullInTy.interp) (k : Nat) :
    (rv32imFullCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 ∧
    rv32imFullCore.badAt s0 inputs k = false := by
  have hwf : ∀ t, (rv32imFullCore.stateAt s0 inputs t).1.getD 0#32 0 = 0#32 := by
    intro t
    induction t with
    | zero => exact rv32imFullReset_x0_zero s0 hm
    | succ t ih =>
      rcases hin : inputs t with ⟨instr, memRData, rst, clk, u⟩
      cases u
      have hrst : BitVec.ofBool (rst != 0#1) = rst := by
        rcases QType.bool_cases rst with rfl | rfl <;> rfl
      have hDec := rv32imStrictDecodeFns_equiv_spec instr
      dsimp only [rv32imStrictDecodeFns, QFns.interp, QEExpr.interp, QExpr.interp,
        QPath.upd, QType.structUpdAt, pSDecCtrl, pSDecOps, rv32imStrictDecOutTy,
        QType.default, QType.defaultStruct] at hDec
      have hRdNz :
          (pSCtrlRegWe.get (rv32imStrictCtrlBody (var := QType.interp) (fn := QType.interpFn)
            (.var instr)).interp 0#0 != 0#1) = true →
          pSOpsRd.get (rv32imStrictOpsBody (var := QType.interp) (fn := QType.interpFn)
            (.var instr)).interp 0#0 ≠ 0#5 := by
        rcases hctrl : (rv32imStrictCtrlBody (var := QType.interp) (fn := QType.interpFn)
            (.var instr)).interp with
          ⟨aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr, isLoad, isStore, isFence,
           isEcall, isEbreak, isIll, regWe, isM, mdOp, uc⟩
        cases uc
        rcases hops : (rv32imStrictOpsBody (var := QType.interp) (fn := QType.interpFn)
            (.var instr)).interp with ⟨memF3, rd, rs1, rs2, imm, uo⟩
        cases uo
        rw [hctrl, hops] at hDec
        have hregWe : (regWe != 0#1) = (decodeRv32imStrict instr).base.regWe :=
          congrArg (fun x => x.base.regWe) hDec
        have hrd : rd = (decodeRv32imStrict instr).base.rd :=
          congrArg (fun x => x.base.rd) hDec
        intro hw
        change (regWe != 0#1) = true at hw
        rw [hregWe] at hw
        change rd ≠ 0#5
        exact hrd ▸ decodeRv32imStrict_rd_ne_zero instr hw
      have hstep : rv32imFullCore.stateAt s0 inputs (t + 1) =
          (rv32imFullExecStepBody (var := QType.interp) (fn := QType.interpFn)
            (rv32imFullCore.stateAt s0 inputs t) (BitVec.ofBool (rst != 0#1)) instr memRData
            (fun i => (rv32imStrictCtrlBody (var := QType.interp) (fn := QType.interpFn)
              (.var i)).interp)
            (fun i => (rv32imStrictOpsBody (var := QType.interp) (fn := QType.interpFn)
              (.var i)).interp)
            (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
              (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
              (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
              (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
            (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
              (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
              (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
              (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
            (fun mdi => (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
              (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi))
              (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))
              (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) mdi)))).interp)
            (fun ti => (rv32imTrapBody (var := QType.interp)
              (fn := QType.interpFn) ti).interp)).interp.1 := by
        dsimp only [QSeqModule.stateAt]
        rw [hin]
        simp only [QSeqModule.stepFn, rv32imFullCore, rv32imFullCoreStep, QFns.interp,
          QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
          pFullInRst, pFullInInstr, pFullInMemRData, hrst]
      rw [hstep]
      exact rv32imFullExecStepBody_x0_zero _ (rst != 0#1) instr memRData _ _ _ _ _ _ ih hRdNz
  have h0 : (rv32imFullCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 := hwf k
  refine ⟨h0, ?_⟩
  dsimp only [QSeqModule.badAt]
  rcases hst : rv32imFullCore.stateAt s0 inputs k with
    ⟨regs, pc, mtvec, mepc, mcause, mtval, trapped, u⟩
  cases u
  have h0' : regs.getD 0#32 0 = 0#32 := by simpa [hst] using h0
  simp only [rv32imFullCore, rv32imFullBadX0, List.any_cons, List.any_nil,
    Bool.or_false, QFns.interp, QEExpr.interp, QExpr.interp, qfst, qNot, qEqConst,
    QPath.get, pFStRegElem, QPath.plug, QType.default, QUnop.interp, QBinop.interp,
    QType.structGetAt]
  have htz : (0#5 : BitVec 5).toNat = 0 := rfl
  rw [htz, h0']
  rfl

/-- Silicon-ready flattened sequential `WordModule` netlist `rv32imFullCoreWordNetlist` refines
`Isa.rv32imFullStepFetchWithRst` bit-for-bit on every cycle (`<= std3`). -/
theorem rv32imFullCoreWordNetlist_refines_isa_step (st : rv32imFullStateTy.interp)
    (mem : Mem32) (rst : Bool) :
    let s := fullStateToSpec st mem
    let instr := fetchInstr mem s.pc
    let d := decodeRv32imStrict instr
    let memRData := readWord mem (readReg s.regs d.base.rs1 + d.base.imm)
    let res := rv32imFullCoreWordNetlist.step
      (rv32imFullInTy.pack (mkFullIn instr memRData rst), ()) (rv32imFullStateTy.pack st, ())
    let outSpec := fullOutToSpec (rv32imFullOutTy.unpack res.2.1)
    let mem' := applyMemBusWrite mem outSpec
    fullStateToSpec (rv32imFullStateTy.unpack res.1.1) mem' =
      (rv32imFullStepFetchWithRst s rst).1 ∧
    outSpec = (rv32imFullStepFetchWithRst s rst).2 := by
  have hs := flattenQSeq_sound rv32imFullCore rv32imFullCore_wf st
    (mkFullIn (fetchInstr mem (fullStateToSpec st mem).pc)
      (readWord mem (readReg (fullStateToSpec st mem).regs
        (decodeRv32imStrict (fetchInstr mem (fullStateToSpec st mem).pc)).base.rs1 +
        (decodeRv32imStrict (fetchInstr mem (fullStateToSpec st mem).pc)).base.imm)) rst)
  dsimp only [rv32imFullCoreWordNetlist]
  rw [hs, QType.unpack_pack, QType.unpack_pack]
  exact rv32imFullCore_step_equiv_spec st mem rst

/-- Unbounded `x0 == 0` safety (`WordModule.Safe 0`) of the silicon-ready flattened
`rv32imFullCoreWordNetlist` across all reset-valid initial bit-states and all cycles `k : Nat`. -/
theorem rv32imFullCoreWordNetlist_x0_safe : rv32imFullCoreWordNetlist.Safe 0 := by
  have hnpS : rv32imFullStateTy.hasNoPadding = true := by
    simp [rv32imFullStateTy, QType.hasNoPadding, QType.hasNoPaddingStruct]
  have hnpI : rv32imFullInTy.hasNoPadding = true := by
    simp [rv32imFullInTy, QType.hasNoPadding, QType.hasNoPaddingStruct]
  exact flattenQSeq_safe0_of_badAt rv32imFullCore rv32imFullCore_wf hnpS hnpI (by decide)
    fun s0 hm inputs k => by
      have h := (rv32imFullCore_x0_invariant s0 hm inputs k).2
      simp only [QSeqModule.badAt, rv32imFullCore, List.any_cons, List.any_nil, Bool.or_false] at h
      exact h

end

end LeanQbe.T.Examples.Quartz.Rv32im.Refinement
