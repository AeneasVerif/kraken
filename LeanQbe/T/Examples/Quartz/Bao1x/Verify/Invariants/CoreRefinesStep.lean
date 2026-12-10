/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs

@[expose] public section

/-!
# Concrete Single-Step ISA Refinement on Live `CoreBridge.CoreWithRamsStep`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
concrete single-step ISA refinement theorems connecting live `CoreBridge.CoreWithRamsStep` and
`CoreBridge.absIsa` directly to `Rv32IsaSpec.Rv32Step` by reusing the O(N) DAG-preserving
`CoreInvPreservation.CoreStepView` decomposition:

1. **Unit-to-ISA Bridge Lemmas:**
   - `dcacheNext_lrScReserved_unchanged_of_noFire`: preserves `lrRes` whenever `rst = 0` and
     `¬(wb.isValid ∧ wb.isFiring ∧ ¬abortFault)` (directly on live `DataCache.dcacheNextMod`).
   - `regFileNext_regs_noFire` & `regFileNext_regs_writeReg`: connects live `RegFile.qRegFileNext`
     directly to `ArchState.regs` and `ArchState.writeReg` (including `x0 = 0` write masking).
   - `wbStageComb_noValid_noFire`, `wbStageComb_alu_spec`, `wbStageComb_mul_spec`: exact
     WriteBack result & fire characterization directly on live `RegFile.qWbStageComb`.
   - `csrTrapEarly_effPriv_of_noGodmode` & `csrTrapNext_file_stutter`: live `CsrTrap` early/next
     characterization for stutter cycles (`mcycle' = mcycle + 1#64`, all architectural CSRs held).
   - `packTrapCause_eq_rv32Cause` & `absCsrFile` lifting of `csrTrap_eventPatchMerge_spec`.
2. **Stutter-Step Refinement (`coreStep_stutter_refines_rv32`):**
   Proves `Rv32Step caveats .stutter (absIsa s.1 mem) (absIsa s'.1 mem)` + `mcycle` increment
   directly on live `CoreBridge.CoreWithRamsStep`.
3. **Normal Retirement Refinement (`coreStep_alu_commit_refines_rv32`):**
   Proves `Rv32Step caveats (.retire inst isRvc rd wbRfData nextPc)` + `lrRes` preservation +
   `mcycle` increment directly on live `CoreWithRamsStep` + `coreInvConcrete.pipeStagesInv`.
4. **Trap & xRET Refinement (`coreStep_trap_xret_refines_rv32`):**
   Wires `CsrMmuSpecs.csrTrap_eventPatchMerge_spec` into live `CoreBridge.CoreWithRamsStep` +
   `CoreBridge.absIsa` across all `4` privileged control-transfer events (`MRET`, `SRET`, M-Trap,
   S-Trap), preserving `lrRes` (`SiliconCsrSemantics`) and exact `minstret` semantics.
5. **Datapath ISA Refinement Corollaries (`DatapathIsaSpecs` × `CoreRefinesStep`):**
   Connects `intAlu_eq_rv32i`, `branchUnit_eq_rv32i`, `mul_3stage_eq_rv32m`, `div_rv32m_spec`,
   and `amoAlu_eq_rv32a` directly to live `Rv32Step` retirement on `CoreBridge.absIsa`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs

/-! ## 1. Unit-to-ISA Bridge Lemmas -/

private theorem feedRamsToCpuAclk_rst (rams : CacheRams16) (inp : CpuAclkIn.interp) :
    (feedRamsToCpuAclk rams inp).1 = inp.1 := by
  rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl

private theorem feedRamsToCpuAclk_dbgGodmode (rams : CacheRams16) (inp : CpuAclkIn.interp) :
    (feedRamsToCpuAclk rams inp).2.2.2.2.2.2.1.1.2.2.1 = inp.2.2.2.2.2.2.1.1.2.2.1 := by
  rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl

private theorem qvecGet_qvecUpd {w n : Nat} (v : QVec (BitVec w) n) (i j : Fin n)
    (x : BitVec w) :
    qvecGet (QVec.modify v i.val (fun _ => x)) j =
      if j = i then x else qvecGet v j := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [QVec.modify, Fin.val_zero, Fin.succ_ne_zero, ↓reduceIte]
        rfl
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hNe : (0 : Fin (_ + 1)) ≠ i'.succ := fun h => absurd h.symm (Fin.succ_ne_zero i')
        simp only [QVec.modify, Fin.val_succ, hNe, ↓reduceIte]
        rfl
      | succ j' =>
        simp only [QVec.modify, Fin.val_succ, Fin.succ_inj]
        exact ih i' j'

/-- **`DataCache` `lrScReserved` Preservation (No LR/SC Fire):**
Directly on live `DataCache.dcacheNextMod`, when `rst = 0#1` and
`¬(wb.isValid = 1 ∧ wb.isFiring = 1 ∧ abortFault = 0)`, `lrScReserved` is strictly unchanged. -/
theorem dcacheNext_lrScReserved_unchanged_of_noFire (dcIn : DataCache.DCacheNextIn.interp)
    (hNoRst : dcIn.1 = 0#1)
    (hNoFire : dcIn.2.2.2.2.2.1.1 = 0#1 ∨ dcIn.2.2.2.2.2.1.2.2.1 = 0#1 ∨
      dcIn.2.2.1.2.1 = 1#1) :
    (DataCache.dcacheNextMod.eval dcIn).1.2.2.2.1.2.2.2.2.2.1 =
      dcIn.2.1.2.2.2.1.2.2.2.2.2.1 := by
  let rst := dcIn.1
  let lrsc := dcIn.2.1.2.2.2.1.2.2.2.2.2.1
  let sBWr := dcIn.2.1.2.2.1.2.1.1
  let sBLrsc := dcIn.2.1.2.2.1.2.1.2.2.1
  let wbV := dcIn.2.2.2.2.2.1.1
  let wbF := dcIn.2.2.2.2.2.1.2.2.1
  let abt := dcIn.2.2.1.2.1
  let lrFire := wbV &&& (wbF &&& BitVec.ofBool (abt == 0#1))
  have hDef : (DataCache.dcacheNextMod.eval dcIn).1.2.2.2.1.2.2.2.2.2.1 =
      (BitVec.ofBool (rst == 0#1) &&&
        if (lrFire != 0#1) = true then
          (BitVec.ofBool (sBWr == 0#1) &&& (sBLrsc ||| lrsc))
        else lrsc) := rfl
  rw [hDef]
  have hr : rst = 0#1 := hNoRst
  have hFire0 : lrFire = 0#1 := by
    dsimp only [lrFire]
    rcases hNoFire with h1 | h2 | h3
    · have hv : wbV = 0#1 := h1; rw [hv]; simp
    · have hf : wbF = 0#1 := h2; rw [hf]; simp
    · have ha : abt = 1#1 := h3; rw [ha]; simp
  rw [hr, hFire0]
  simp only [show (0#1 == 0#1) = true by decide, bv1_ofBool_true,
    show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, bv1_one_and]
  rfl

/-- **`RegFile` Preservation on Stutter (`bootX0Clr = 0 ∧ wbFire = 0`):**
Directly on live `RegFile.qRegFileNext`, all 32 architectural registers are strictly unchanged. -/
theorem regFileNext_regs_noFire (rf : RegFile.RegFileState.interp)
    (rst : BitVec 1) (wbRd : BitVec 5) (wbFinal : BitVec 32)
    (hNoBoot : rf.1 = 0#1) :
    qvecGet (RegFile.qRegFileNext.stepFn rf (rst, wbRd, wbFinal, 0#1, ())).1.2.2.1 =
      qvecGet rf.2.2.1 := by
  rcases rf with ⟨clr, buf, regs, ⟨⟩⟩
  dsimp only at hNoBoot; subst hNoBoot
  dsimp only [QSeqModule.stepFn, RegFile.qRegFileNext, mkSeq, RegFile.regFileNext,
    RegFile.RegFileState, RegFile.RegFileStateRec.qtype,
    RegFile.RegFileNextIn, RegFile.RegFileNextInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_zero_or, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

/-- **`RegFile` Exact `ArchState.writeReg` Semantics (`bootX0Clr = 0 ∧ wbFire = 1 ∧ rd ≠ 0`):**
Directly on live `RegFile.qRegFileNext`, writing `wbFinal` to `wbRd ≠ 0#5` updates the
abstracted register file identically to `ArchState.writeReg`. -/
theorem regFileNext_regs_fire_ne_zero (rf : RegFile.RegFileState.interp)
    (rst : BitVec 1) (wbRd : BitVec 5) (wbFinal : BitVec 32)
    (hNoBoot : rf.1 = 0#1) (hRdNe0 : wbRd ≠ 0#5) :
    qvecGet (RegFile.qRegFileNext.stepFn rf (rst, wbRd, wbFinal, 1#1, ())).1.2.2.1 =
      fun r : Fin 32 =>
        if r = ⟨wbRd.toNat, wbRd.isLt⟩ ∧ wbRd.toNat ≠ 0 then wbFinal
        else qvecGet rf.2.2.1 r := by
  rcases rf with ⟨clr, buf, regs, ⟨⟩⟩
  dsimp only at hNoBoot; subst hNoBoot
  dsimp only [QSeqModule.stepFn, RegFile.qRegFileNext, mkSeq, RegFile.regFileNext,
    RegFile.RegFileState, RegFile.RegFileStateRec.qtype,
    RegFile.RegFileNextIn, RegFile.RegFileNextInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_zero_or, show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  have hNatNe0 : wbRd.toNat ≠ 0 := by
    intro h0; exact hRdNe0 (BitVec.eq_of_toNat_eq h0)
  funext r
  have hMod :
      qvecGet (QVec.modify regs (⟨wbRd.toNat, wbRd.isLt⟩ : Fin 32).val (fun _ => wbFinal)) r =
      if r = ⟨wbRd.toNat, wbRd.isLt⟩ then wbFinal else qvecGet regs r :=
    qvecGet_qvecUpd regs ⟨wbRd.toNat, wbRd.isLt⟩ r wbFinal
  exact hMod.trans (by simp only [hNatNe0, ne_eq, not_false_eq_true, and_true])

/-- **`WbStageComb` No-Fire when `wbValid = 0` or `wbRfWe = 0`:**
Directly on live `RegFile.qWbStageComb`, `wbValid = 0#1 ∨ wbRfWe = 0#1 → wbFire = 0#1`. -/
theorem wbStageComb_noFire_of_invalid_or_noWe (wbIn : RegFile.WbStageIn.interp)
    (h : wbIn.1 = 0#1 ∨ wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 = 0#1 := by
  let wbV := wbIn.1
  let wbWe := wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let wbMem := wbV &&& wbIn.2.2.2.2.2.2.2.2.1
  let redo := wbMem &&& wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let exc := wbMem &&& (BitVec.ofBool (wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1) &&&
    (wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |||
     (wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ||| wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
  let stk := wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 &&&
    (wbMem ||| wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hDef : (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      (wbWe &&& (wbV &&& BitVec.ofBool ((redo ||| (stk ||| exc)) == 0#1))) := rfl
  rw [hDef]
  rcases h with hv0 | hw0
  · have hv : wbV = 0#1 := hv0; rw [hv]; simp
  · have hw : wbWe = 0#1 := hw0; rw [hw]; simp

/-- **`WbStageComb` ALU/Shift/CSR/DIV Exact WriteBack Spec:**
Directly on live `RegFile.qWbStageComb`, for a non-AES, non-MUL, non-memory instruction with
`wbValid = 1#1` and `wbIsDbusSharing = 0#1`, `wbFinal = wbRfData` and `wbFire = wbRfWe`. -/
theorem wbStageComb_alu_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1)
    (hNoAes : wbIn.2.2.2.1 = 0#1)
    (hNoMul : wbIn.2.2.2.2.2.1 = 0#1)
    (hNoMem : wbIn.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoPtw : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 = wbIn.2.2.1 ∧
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hNoAes hNoMul hNoMem hNoPtw
  subst hV; subst hNoAes; subst hNoMul; subst hNoMem; subst hNoPtw
  dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp [bv1_and_one]

/-- **`WbStageComb` RV32M Multiplier Exact WriteBack Spec:**
Directly on live `RegFile.qWbStageComb`, for a valid `MUL`/`MULH`/`MULHSU`/`MULHU` instruction
(`wbValid = 1`, `wbIsAes = 0`, `wbIsMul = 1`, `wbMemEn = 0`, `wbIsDbusSharing = 0`),
`wbFinal` equals `evalQFns MulDiv.mulWbResultFn (wbFunct3[1:0], wbMulLow, wbMulHh, ())` and
`wbFire = wbRfWe`. -/
theorem wbStageComb_mul_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1)
    (hNoAes : wbIn.2.2.2.1 = 0#1)
    (hMul : wbIn.2.2.2.2.2.1 = 1#1)
    (hNoMem : wbIn.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoPtw : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 =
      evalQFns MulDiv.mulWbResultFn
        (wbIn.2.1.extractLsb' 0 2, wbIn.2.2.2.2.2.2.1, wbIn.2.2.2.2.2.2.2.1, ()) ∧
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hNoAes hMul hNoMem hNoPtw
  subst hV; subst hNoAes; subst hMul; subst hNoMem; subst hNoPtw
  dsimp only [evalQFns, RegFile.wbStageCombFn, MulDiv.mulWbResultFn,
    RegFile.wbStageComb, MulDiv.mulWbResultCore,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    MulDiv.MulWbResultIn, MulDiv.MulWbResultIn.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp [MulOp.toQ, bv1_and_one]
  have hHiSext : (BitVec.signExtend 64 mLo).extractLsb' 32 32 =
      BitVec.signExtend 32 (mLo.extractLsb' 32 20) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true,
      Bool.true_and, show 32 + i < 64 by omega, BitVec.msb_eq_getLsbD_last]
    by_cases h20 : i < 20
    · have h52 : 32 + i < 52 := by omega
      simp only [h20, h52, ↓reduceIte, decide_true, Bool.true_and]
    · have h52 : ¬(32 + i < 52) := by omega
      simp only [h20, h52, ↓reduceIte, show 19 < 20 by omega, decide_true, Bool.true_and]
  have hLoSext : (BitVec.signExtend 64 mLo).extractLsb' 0 32 = mLo.extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_signExtend, hi,
      decide_true, Bool.true_and, show i < 64 by omega, show i < 52 by omega, ↓reduceIte]
  have hAddHi : (BitVec.signExtend 64 mLo + (mHh ++ 0#32)).extractLsb' 32 32 =
      BitVec.signExtend 32 (mLo.extractLsb' 32 20) + mHh := by
    rw [← hHiSext]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
    have h1 := (BitVec.signExtend 64 mLo).isLt
    have h2 := mHh.isLt
    omega
  have hAddLo : (BitVec.signExtend 64 mLo + (mHh ++ 0#32)).extractLsb' 0 32 =
      mLo.extractLsb' 0 32 := by
    rw [← hLoSext]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add,
      BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
    have h1 := (BitVec.signExtend 64 mLo).isLt
    have h2 := mHh.isLt
    omega
  rw [hAddHi, hAddLo]

/-- **`CsrTrapEarly` Effective Privilege without Debug Godmode:**
Directly on live `CsrTrap.csrTrapEarlyMod`, when `dbgCtrl.godmode = 0#1`, `effPriv = privilege`. -/
theorem csrTrapEarly_effPriv_of_noGodmode (eIn : CsrTrap.CsrTrapEarlyIn.interp)
    (hNoGod : eIn.2.1.2.2.1 = 0#1) :
    (CsrTrap.csrTrapEarlyMod.eval eIn).1 = eIn.1.1.1 := by
  have hDef : (CsrTrap.csrTrapEarlyMod.eval eIn).1 =
      if (eIn.2.1.2.2.1 != 0#1) = true then 3#2 else eIn.1.1.1 := rfl
  rw [hDef, hNoGod]
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

/-- **`CsrTrapNext` Stutter / Normal-Retire CSR File Spec:**
Directly on live `CsrTrap.csrTrapNextMod`, when `rst = 0#1`, `csrWrFire = 0#1`, and none of
`{mretRaw, sretRaw, mTrapEnter, sTrapEnter}` fire, all architectural CSRs (`privilege`, `mstatus`,
`satp`, `medeleg`, `mTrap`, `sTrap`) are strictly preserved, `mcycle` increments by `1#64`, and
`minstret` increments by `1#64` iff `wb.isValid ∧ ¬wbStuck ∧ ¬wbRedo ∧ ¬wbDcExc`. -/
theorem csrTrapNext_file_noEvent (arg : CsrTrap.CsrTrapNextIn.interp)
    (hNoRst : arg.1 = 0#1)
    (hNoWr : csrWrFireOf arg = 0#1)
    (hNoMret : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1) :
    let cf := arg.2.1.1
    let f' := (CsrTrap.csrTrapNextMod.eval arg).1
    let wbDcE := arg.2.2.1.2.2.2.2.2.2.1
    let wbRedo := arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
    let wbStuck := arg.2.2.2.2.1.2.2.2.2.1
    let wbV := arg.2.2.2.2.2.2.2.2.1.1
    let minstretInc := is1 wbV && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE
    f'.1 = cf.1 ∧
    f'.2.1 = cf.2.1 ∧
    f'.2.2.1 = cf.2.2.1 ∧
    f'.2.2.2.2.2.2.2.2.1 = cf.2.2.2.2.2.2.2.2.1 + 1#64 ∧
    f'.2.2.2.2.2.2.2.2.2.1 =
      if minstretInc then cf.2.2.2.2.2.2.2.2.2.1 + 1#64 else cf.2.2.2.2.2.2.2.2.2.1 := by
  have hCnt := (csrTrap_eventPatchMerge_spec arg hNoRst hNoWr).2.2.2.2
  let rst := arg.1
  let cf := arg.2.1.1
  let ms := cf.2.1
  let oh := arg.2.1.2.1.2.2.2.1
  let wr := csrWrFireOf arg
  let wt := arg.2.2.1.2.2.2.2.2.2.2.1
  let mTrapE := wt.2.2.2.1
  let sTrapE := wt.2.2.2.2.1
  let mretR := wt.2.2.2.2.2.2.1
  let sretR := wt.2.2.2.2.2.2.2.1
  let clrMprv := sretR ||| (mretR &&& BitVec.ofBool (BitVec.ofBool (asBv2 ms.1 == 3#2) == 0#1))
  have hPrivDef : (CsrTrap.csrTrapNextMod.eval arg).1.1 =
      if (rst != 0#1) = true then 3#2
      else if (mretR != 0#1) = true then ms.1
      else if (sretR != 0#1) = true then BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
      else if (mTrapE != 0#1) = true then 3#2
      else if (sTrapE != 0#1) = true then 1#2
      else cf.1 := rfl
  have hMsDef : (CsrTrap.csrTrapNextMod.eval arg).1.2.1 =
      let wdata := arg.2.2.2.1.1
      let wMpp := wdata.extractLsb' 11 2
      let effP := arg.2.2.1.1
      let wrMst := wr &&& oh.extractLsb' 9 1
      let wrSst := wr &&& (oh.extractLsb' 9 1 ||| oh.extractLsb' 0 1)
      (if (rst != 0#1) = true then 3#2
       else if ((wrMst &&& BitVec.ofBool (BitVec.ofBool (wMpp == 2#2) == 0#1)) != 0#1) = true
       then wMpp
       else if (mretR != 0#1) = true then 0#2
       else if (mTrapE != 0#1) = true then effP else ms.1,
       if (rst != 0#1) = true then 1#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 8 1
       else if (sretR != 0#1) = true then 0#1
       else if (sTrapE != 0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrMst != 0#1) = true then wdata.extractLsb' 3 1
       else if (mretR != 0#1) = true then ms.2.2.2.1
       else if (mTrapE != 0#1) = true then 0#1 else ms.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrMst != 0#1) = true then wdata.extractLsb' 7 1
       else if (mretR != 0#1) = true then 1#1
       else if (mTrapE != 0#1) = true then ms.2.2.1 else ms.2.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 1 1
       else if (sretR != 0#1) = true then ms.2.2.2.2.2.1
       else if (sTrapE != 0#1) = true then 0#1 else ms.2.2.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 5 1
       else if (sretR != 0#1) = true then 1#1
       else if (sTrapE != 0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 19 1 else ms.2.2.2.2.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 18 1 else ms.2.2.2.2.2.2.2.1,
       if (rst != 0#1) = true then 0#1
       else if (wrSst != 0#1) = true then wdata.extractLsb' 17 1
       else if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()) := rfl
  have hSatpDef : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.1 =
      let wdata := arg.2.2.2.1.1
      let wrSatp := wr &&& oh.extractLsb' 8 1
      (if (rst != 0#1) = true then 0#1 else if (wrSatp != 0#1) = true then wdata.extractLsb' 31 1
       else cf.2.2.1.1,
       if (rst != 0#1) = true then 0#9 else if (wrSatp != 0#1) = true then wdata.extractLsb' 22 9
       else cf.2.2.1.2.1,
       if (rst != 0#1) = true then 0#22 else if (wrSatp != 0#1) = true then wdata.extractLsb' 0 22
       else cf.2.2.1.2.2.1, ()) := rfl
  have hr : rst = 0#1 := hNoRst
  have hw : wr = 0#1 := hNoWr
  have hm : mretR = 0#1 := hNoMret
  have hs : sretR = 0#1 := hNoSret
  have hmt : mTrapE = 0#1 := hNoMTrap
  have hst : sTrapE = 0#1 := hNoSTrap
  have hClr : clrMprv = 0#1 := by dsimp only [clrMprv]; rw [hm, hs]; simp
  refine ⟨?_, ?_, ?_, hCnt.1, hCnt.2⟩
  · rw [hPrivDef, hr, hm, hs, hmt, hst]
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [hMsDef, hr, hw, hm, hs, hmt, hst, hClr]
    simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hEta : ∀ x : CsrTrap.MstatusState.interp,
        (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
         x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, ()) = x := by
      intro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨⟩⟩; rfl
    exact hEta ms
  · rw [hSatpDef, hr, hw]
    simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hEta : ∀ x : CsrTrap.SatpState.interp, (x.1, x.2.1, x.2.2.1, ()) = x := by
      intro ⟨a1, a2, a3, ⟨⟩⟩; rfl
    exact hEta cf.2.2.1

/-- Exact bitvector equivalence between `CoreBridge.packTrapCause` and `Rv32Step.trap`'s
`causeWord` (`(if isIrq then 0x80000000#32 else 0#32) ||| BitVec.zeroExtend 32 cause`). -/
theorem packTrapCause_eq_rv32Cause (isIrq : Bool) (cause : BitVec 4) :
    packTrapCause (BitVec.ofBool isIrq) cause =
      (if isIrq then 0x80000000#32 else 0#32) ||| BitVec.zeroExtend 32 cause := by
  unfold packTrapCause
  revert isIrq cause; decide

private theorem privBitsIsArch_cases (p : BitVec 2) (h : Specs.CoreStageSpecs.privBitsIsArch p) :
    p = 0#2 ∨ p = 1#2 ∨ p = 3#2 := by
  have h4 : p = 0#2 ∨ p = 1#2 ∨ p = 2#2 ∨ p = 3#2 := by clear h; revert p; decide
  rcases h4 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso
    simp [Specs.CoreStageSpecs.privBitsIsArch, PrivMode.ofQ, PrivMode.isArch] at h
  · exact Or.inr (Or.inr rfl)

private theorem absPriv_sret (spp : BitVec 1) :
    absPriv (BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ spp)) =
      if (spp != 0#1) then .S else .U := by
  rcases bv1_cases spp with rfl | rfl <;> decide

private theorem absCsrFile_mret_mstatus (f f' : CsrTrap.CsrFile.interp)
    (hMppArch : f.2.1.1 = 0#2 ∨ f.2.1.1 = 1#2 ∨ f.2.1.1 = 3#2)
    (hMs : f'.2.1 =
      (0#2, f.2.1.2.1, f.2.1.2.2.2.1, 1#1, f.2.1.2.2.2.2.1, f.2.1.2.2.2.2.2.1,
       f.2.1.2.2.2.2.2.2.1, f.2.1.2.2.2.2.2.2.2.1,
       if asBv2 f.2.1.1 != 3#2 then 0#1 else f.2.1.2.2.2.2.2.2.2.2.1, ())) :
    (absCsrFile f').mstatus = (mstatusOnXret (absCsrFile f).mstatus true).2 := by
  rcases f with ⟨p, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ⟨⟩⟩, ⟨sa1, sa2, sa3, ⟨⟩⟩, med,
    ⟨mt1, mt2, mt3, mt4, mt5, mt6, mt7, ⟨⟩⟩, ⟨st1, st2, st3, st4, st5, st6, st7, ⟨⟩⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, ⟨⟩⟩, ⟨mi1, mi2, ⟨⟩⟩, cy, ins, ⟨⟩⟩
  rcases f' with ⟨p', ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, ⟨⟩⟩, ⟨sa1', sa2', sa3', ⟨⟩⟩, med',
    ⟨mt1', mt2', mt3', mt4', mt5', mt6', mt7', ⟨⟩⟩, ⟨st1', st2', st3', st4', st5', st6', st7', ⟨⟩⟩,
    ⟨i1', i2', i3', i4', i5', i6', i7', i8', ⟨⟩⟩, ⟨mi1', mi2', ⟨⟩⟩, cy', ins', ⟨⟩⟩
  dsimp only at hMppArch hMs
  injection hMs with e1 hMs; injection hMs with e2 hMs; injection hMs with e3 hMs
  injection hMs with e4 hMs; injection hMs with e5 hMs; injection hMs with e6 hMs
  injection hMs with e7 hMs; injection hMs with e8 hMs; injection hMs with e9 _
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
  rcases hMppArch with rfl | rfl | rfl <;>
    simp [absCsrFile, mstatusOnXret, absPriv, asBv2]

private theorem absCsrFile_sret_mstatus (f f' : CsrTrap.CsrFile.interp)
    (hMs : f'.2.1 =
      (f.2.1.1, 0#1, f.2.1.2.2.1, f.2.1.2.2.2.1, f.2.1.2.2.2.2.2.1, 1#1,
       f.2.1.2.2.2.2.2.2.1, f.2.1.2.2.2.2.2.2.2.1, 0#1, ())) :
    (absCsrFile f').mstatus = (mstatusOnXret (absCsrFile f).mstatus false).2 := by
  rcases f with ⟨p, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ⟨⟩⟩, ⟨sa1, sa2, sa3, ⟨⟩⟩, med,
    ⟨mt1, mt2, mt3, mt4, mt5, mt6, mt7, ⟨⟩⟩, ⟨st1, st2, st3, st4, st5, st6, st7, ⟨⟩⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, ⟨⟩⟩, ⟨mi1, mi2, ⟨⟩⟩, cy, ins, ⟨⟩⟩
  rcases f' with ⟨p', ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, ⟨⟩⟩, ⟨sa1', sa2', sa3', ⟨⟩⟩, med',
    ⟨mt1', mt2', mt3', mt4', mt5', mt6', mt7', ⟨⟩⟩, ⟨st1', st2', st3', st4', st5', st6', st7', ⟨⟩⟩,
    ⟨i1', i2', i3', i4', i5', i6', i7', i8', ⟨⟩⟩, ⟨mi1', mi2', ⟨⟩⟩, cy', ins', ⟨⟩⟩
  dsimp only at hMs
  injection hMs with e1 hMs; injection hMs with e2 hMs; injection hMs with e3 hMs
  injection hMs with e4 hMs; injection hMs with e5 hMs; injection hMs with e6 hMs
  injection hMs with e7 hMs; injection hMs with e8 hMs; injection hMs with e9 _
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
  simp [absCsrFile, mstatusOnXret]

private theorem absCsrFile_mTrap_mstatus (f f' : CsrTrap.CsrFile.interp)
    (hMs : f'.2.1 =
      (f.1, f.2.1.2.1, 0#1, f.2.1.2.2.1, f.2.1.2.2.2.2.1, f.2.1.2.2.2.2.2.1,
       f.2.1.2.2.2.2.2.2.1, f.2.1.2.2.2.2.2.2.2.1, f.2.1.2.2.2.2.2.2.2.2.1, ())) :
    (absCsrFile f').mstatus = mstatusOnTrap (absCsrFile f).privilege (absCsrFile f).mstatus .M := by
  rcases f with ⟨p, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ⟨⟩⟩, ⟨sa1, sa2, sa3, ⟨⟩⟩, med,
    ⟨mt1, mt2, mt3, mt4, mt5, mt6, mt7, ⟨⟩⟩, ⟨st1, st2, st3, st4, st5, st6, st7, ⟨⟩⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, ⟨⟩⟩, ⟨mi1, mi2, ⟨⟩⟩, cy, ins, ⟨⟩⟩
  rcases f' with ⟨p', ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, ⟨⟩⟩, ⟨sa1', sa2', sa3', ⟨⟩⟩, med',
    ⟨mt1', mt2', mt3', mt4', mt5', mt6', mt7', ⟨⟩⟩, ⟨st1', st2', st3', st4', st5', st6', st7', ⟨⟩⟩,
    ⟨i1', i2', i3', i4', i5', i6', i7', i8', ⟨⟩⟩, ⟨mi1', mi2', ⟨⟩⟩, cy', ins', ⟨⟩⟩
  dsimp only at hMs
  injection hMs with e1 hMs; injection hMs with e2 hMs; injection hMs with e3 hMs
  injection hMs with e4 hMs; injection hMs with e5 hMs; injection hMs with e6 hMs
  injection hMs with e7 hMs; injection hMs with e8 hMs; injection hMs with e9 _
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
  simp [absCsrFile, mstatusOnTrap]

private theorem absCsrFile_sTrap_mstatus (f f' : CsrTrap.CsrFile.interp)
    (hPrivUS : f.1 = 0#2 ∨ f.1 = 1#2)
    (hMs : f'.2.1 =
      (f.2.1.1, (asBv2 f.1).extractLsb' 0 1, f.2.1.2.2.1, f.2.1.2.2.2.1, 0#1,
       f.2.1.2.2.2.2.1, f.2.1.2.2.2.2.2.2.1, f.2.1.2.2.2.2.2.2.2.1,
       f.2.1.2.2.2.2.2.2.2.2.1, ())) :
    (absCsrFile f').mstatus = mstatusOnTrap (absCsrFile f).privilege (absCsrFile f).mstatus .S := by
  rcases f with ⟨p, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ⟨⟩⟩, ⟨sa1, sa2, sa3, ⟨⟩⟩, med,
    ⟨mt1, mt2, mt3, mt4, mt5, mt6, mt7, ⟨⟩⟩, ⟨st1, st2, st3, st4, st5, st6, st7, ⟨⟩⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, ⟨⟩⟩, ⟨mi1, mi2, ⟨⟩⟩, cy, ins, ⟨⟩⟩
  rcases f' with ⟨p', ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, ⟨⟩⟩, ⟨sa1', sa2', sa3', ⟨⟩⟩, med',
    ⟨mt1', mt2', mt3', mt4', mt5', mt6', mt7', ⟨⟩⟩, ⟨st1', st2', st3', st4', st5', st6', st7', ⟨⟩⟩,
    ⟨i1', i2', i3', i4', i5', i6', i7', i8', ⟨⟩⟩, ⟨mi1', mi2', ⟨⟩⟩, cy', ins', ⟨⟩⟩
  dsimp only at hPrivUS hMs
  injection hMs with e1 hMs; injection hMs with e2 hMs; injection hMs with e3 hMs
  injection hMs with e4 hMs; injection hMs with e5 hMs; injection hMs with e6 hMs
  injection hMs with e7 hMs; injection hMs with e8 hMs; injection hMs with e9 _
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
  rcases hPrivUS with rfl | rfl <;>
    simp [absCsrFile, mstatusOnTrap, absPriv, asBv2]

private theorem absCsrFile_mTrap_frame (f' : CsrTrap.CsrFile.interp)
    (epc tval : BitVec 32) (isIrq : Bool) (code : BitVec 4)
    (hMT : f'.2.2.2.2.1.2.2.1 = epc ∧
           f'.2.2.2.2.1.2.2.2.1 = BitVec.ofBool isIrq ∧
           f'.2.2.2.2.1.2.2.2.2.1 = code ∧
           f'.2.2.2.2.1.2.2.2.2.2.1 = tval) :
    (absCsrFile f').mepc = epc ∧
    (absCsrFile f').mcause = ((if isIrq then 0x80000000#32 else 0#32) |||
      BitVec.zeroExtend 32 code) ∧
    (absCsrFile f').mtval = tval := by
  rcases f' with ⟨p', ms', satp', med', ⟨mt1, mt2, mt3, mt4, mt5, mt6, mt7, ⟨⟩⟩,
    st', ic', mi', cy', ins', ⟨⟩⟩
  dsimp only at hMT
  obtain ⟨h1, h2, h3, h4⟩ := hMT
  subst h1; subst h2; subst h3; subst h4
  exact ⟨rfl, packTrapCause_eq_rv32Cause isIrq _, rfl⟩

private theorem absCsrFile_sTrap_frame (f' : CsrTrap.CsrFile.interp)
    (epc tval : BitVec 32) (isIrq : Bool) (code : BitVec 4)
    (hST : f'.2.2.2.2.2.1.2.2.1 = epc ∧
           f'.2.2.2.2.2.1.2.2.2.1 = BitVec.ofBool isIrq ∧
           f'.2.2.2.2.2.1.2.2.2.2.1 = code ∧
           f'.2.2.2.2.2.1.2.2.2.2.2.1 = tval) :
    (absCsrFile f').sepc = epc ∧
    (absCsrFile f').scause = ((if isIrq then 0x80000000#32 else 0#32) |||
      BitVec.zeroExtend 32 code) ∧
    (absCsrFile f').stval = tval := by
  rcases f' with ⟨p', ms', satp', med', mt', ⟨st1, st2, st3, st4, st5, st6, st7, ⟨⟩⟩,
    ic', mi', cy', ins', ⟨⟩⟩
  dsimp only at hST
  obtain ⟨h1, h2, h3, h4⟩ := hST
  subst h1; subst h2; subst h3; subst h4
  exact ⟨rfl, packTrapCause_eq_rv32Cause isIrq _, rfl⟩

private theorem absCsrFile_fields_of_eq (f1 f2 : CsrTrap.CsrFile.interp)
    (hPriv : f1.1 = f2.1) (hMs : f1.2.1 = f2.2.1) (hSatp : f1.2.2.1 = f2.2.2.1)
    (hMinstret : f1.2.2.2.2.2.2.2.2.2.1 = f2.2.2.2.2.2.2.2.2.2.1) :
    (absCsrFile f1).privilege = (absCsrFile f2).privilege ∧
    (absCsrFile f1).mstatus = (absCsrFile f2).mstatus ∧
    (absCsrFile f1).satp = (absCsrFile f2).satp ∧
    (absCsrFile f1).minstret = (absCsrFile f2).minstret := by
  rcases f1 with ⟨p1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨⟩⟩, ⟨s1, s2, s3, ⟨⟩⟩,
    m1, mt1, st1, ic1, mi1, cy1, ins1, ⟨⟩⟩
  rcases f2 with ⟨p2, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨⟩⟩, ⟨t1, t2, t3, ⟨⟩⟩,
    m2, mt2, st2, ic2, mi2, cy2, ins2, ⟨⟩⟩
  dsimp only at hPriv hMs hSatp hMinstret
  subst hPriv; subst hMinstret
  injection hMs with e1 hMs; subst e1
  injection hMs with e2 hMs; subst e2
  injection hMs with e3 hMs; subst e3
  injection hMs with e4 hMs; subst e4
  injection hMs with e5 hMs; subst e5
  injection hMs with e6 hMs; subst e6
  injection hMs with e7 hMs; subst e7
  injection hMs with e8 hMs; subst e8
  injection hMs with e9 _; subst e9
  injection hSatp with u1 hSatp; subst u1
  injection hSatp with u2 hSatp; subst u2
  injection hSatp with u3 _; subst u3
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Concrete Stutter-Step Refinement on Live `CoreBridge.CoreWithRamsStep` -/

/-- **Concrete Stutter-Step ISA Refinement (`coreStep_stutter_refines_rv32`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`, whenever:
- `caveats.holds`, `inp.rst = 0#1`, `regFile.bootX0Clr = 0#1`,
- no WriteBack register write fires (`wb.valid = 0 ∨ wb.ctrl.rfWe = 0`),
- no DataCache LR/SC reservation update fires (`dcWbValid = 0 ∨ wbCommit.fire = 0 ∨ abortFault`),
- no CSR write fires (`csrWrFire = 0`), no trap or xRET fires (`mretR = sretR = mTrapE = sTrapE`),
- no `minstret` increment occurs (`wb.valid = 0 ∨ wbStuck = 1 ∨ wbRedo = 1 ∨ wbDcExc = 1`), and
- `absPc s'.1 = absPc s.1`,
the concrete RTL step refines `Rv32Step caveats .stutter (absIsa s.1 mem) (absIsa s'.1 mem)` and
advances `mcycle` by `1#64`! -/
theorem coreStep_stutter_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hNoRfFire : (cpuStages s.1).2.2.1.1 = 0#1 ∨
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoLrFire : v.dcIn.2.2.2.2.2.1.1 = 0#1 ∨ v.dcIn.2.2.2.2.2.1.2.2.1 = 0#1 ∨
      v.dcIn.2.2.1.2.1 = 1#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoInstret :
      (is1 v.csrNextIn.2.2.2.2.2.2.2.2.1.1 &&
       !is1 v.csrNextIn.2.2.2.2.1.2.2.2.2.1 &&
       !is1 v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 &&
       !is1 v.csrNextIn.2.2.1.2.2.2.2.2.2.1) = false)
    (hPcEq : absPc s'.1 = absPc s.1)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    Rv32Step caveats .stutter (absIsa s.1 mem) (absIsa s'.1 mem) ∧
    (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hWbFire0 : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 = 0#1 := by
    apply wbStageComb_noFire_of_invalid_or_noWe
    rcases hNoRfFire with hv0 | hw0
    · left; exact v.hWbIn.1.trans hv0
    · right; exact v.hWbIn.2.2.2.2.2.trans hw0
  have hRegsEq : (absIsa s'.1 mem).regs = (absIsa s.1 mem).regs := by
    dsimp only [absIsa]
    change qvecGet (cpuRegFile s'.1).2.2.1 = qvecGet (cpuRegFile s.1).2.2.1
    rw [hCpu, v.hRegFile, hWbFire0]
    exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
  have hLrEq : (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes := by
    dsimp only [absIsa]
    change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) =
           ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.1 != 0#1)
    rw [hCpu, v.hDCache]
    have hDc := dcacheNext_lrScReserved_unchanged_of_noFire v.dcIn
      (v.hDcIn.1.trans hFeedRst) hNoLrFire
    rw [hDc, v.hDcIn.2.1]
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hCsrEq : (cpuCsrTrap s'.1).1.1 = (cpuCsrTrap s.1).1.1 ∧
      (cpuCsrTrap s'.1).1.2.1 = (cpuCsrTrap s.1).1.2.1 ∧
      (cpuCsrTrap s'.1).1.2.2.1 = (cpuCsrTrap s.1).1.2.2.1 ∧
      (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.1 = (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.1 + 1#64 ∧
      (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 = (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 := by
    rw [hCpu, v.hCsrTrap]
    have hSt := v.hCsrNextIn.2.1
    refine ⟨hCsrFile.1.trans (by rw [hSt]), hCsrFile.2.1.trans (by rw [hSt]),
      hCsrFile.2.2.1.trans (by rw [hSt]), hCsrFile.2.2.2.1.trans (by rw [hSt]), ?_⟩
    rw [hCsrFile.2.2.2.2, hNoInstret]
    simp only [Bool.false_eq_true, ↓reduceIte, hSt]
  have hAbsCsr := absCsrFile_fields_of_eq (cpuCsrTrap s'.1).1 (cpuCsrTrap s.1).1
    hCsrEq.1 hCsrEq.2.1 hCsrEq.2.2.1 hCsrEq.2.2.2.2
  refine ⟨⟨hCav, hPcEq, hRegsEq, rfl, hLrEq, hAbsCsr.1, hAbsCsr.2.1, hAbsCsr.2.2.1,
    hAbsCsr.2.2.2⟩, ?_⟩
  exact hCsrEq.2.2.2.1

/-! ## 3. Concrete ALU / Normal Retirement Refinement on Live `CoreBridge.CoreWithRamsStep` -/

/-- **Concrete Normal-Retirement ISA Refinement (`coreStep_alu_commit_refines_rv32`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`, under
`coreInvConcrete.pipeStagesInv s` (`wb.valid = 1 → wb.ctrl.rfWe = 1 → wb.inst.rd ≠ 0#5` and
`ptwShare.wb = 1 → wb.valid = 0`), whenever a valid non-AES, non-MUL, non-memory instruction
retires in WriteBack (`wb.valid = 1`, `wbStuck = 0`, `wbRedo = 0`, `wbDcExc = 0`, `csrWrFire = 0`,
no trap/xRET, `rst = 0`, `bootX0Clr = 0`) with `absPc s'.1 = nextPc &&& 0xfffffffe#32`:
1. `Rv32Step caveats (.retire inst isRvc rd wbRfData nextPc) (absIsa s.1 mem) (absIsa s'.1 mem)`
   holds (with `rd = if wb.ctrl.rfWe = 1#1 then ⟨wb.inst.rd.toNat, _⟩ else ⟨0, _⟩`),
2. `lrRes` is strictly preserved (since `dcWbValid = 0#1`), and
3. `mcycle` increments by `1#64`! -/
theorem coreStep_alu_commit_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst nextPc : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    Rv32Step caveats (.retire inst isRvc rd wb.2.2.2.2.1 nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) ∧
    (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes ∧
    (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hPtwWb0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := by
    rcases bv1_cases (cpuStages s.1).2.2.2.1.2.1 with h0 | h1
    · exact h0
    · exfalso
      have hWb0 : (cpuStages s.1).2.2.1.1 = 0#1 := (hPipe.2.2.2.2.1 h1).1
      exact absurd (hWbValid.symm.trans hWb0) (by decide)
  have hWbSpec := wbStageComb_alu_spec v.wbIn
    (v.hWbIn.1.trans hWbValid)
    (v.hWbIn.2.2.1.trans hNoAes)
    (v.hWbIn.2.2.2.1.trans hNoMul)
    (v.hWbIn.2.2.2.2.1.trans hNoMem)
    hNoWbPtw
  have hWbFin : (evalQFns RegFile.wbStageCombFn v.wbIn).1 = (cpuStages s.1).2.2.1.2.2.2.2.1 :=
    hWbSpec.1.trans v.hWbIn.2.1
  have hWbFire : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 =
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 :=
    hWbSpec.2.trans v.hWbIn.2.2.2.2.2
  have hRegs : (absIsa s'.1 mem).regs =
      (absIsa s.1 mem).writeReg
        (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩)
        (cpuStages s.1).2.2.1.2.2.2.2.1 := by
    change qvecGet (cpuRegFile s'.1).2.2.1 = fun r =>
      if r = (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩) ∧
         (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else (⟨0, by decide⟩ : Fin 32)).val ≠ 0
      then (cpuStages s.1).2.2.1.2.2.2.2.1
      else qvecGet (cpuRegFile s.1).2.2.1 r
    rw [hCpu, v.hRegFile, hWbFin, hWbFire]
    rcases bv1_cases (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 with hWe0 | hWe1
    · rw [hWe0]
      simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false]
      exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
    · have hRdNe0 : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 :=
        hPipe.2.2.1 hWbValid hWe1
      rw [hWe1]
      simp only [↓reduceIte]
      exact regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hNoBoot hRdNe0
  have hLrEq : (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes := by
    dsimp only [absIsa]
    change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) =
           ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.1 != 0#1)
    rw [hCpu, v.hDCache]
    have hDcV0 : v.dcIn.2.2.2.2.2.1.1 = 0#1 := by
      rw [v.hDcIn.2.2, hWbValid, hNoMem, hPtwWb0]; decide
    have hDc := dcacheNext_lrScReserved_unchanged_of_noFire v.dcIn
      (v.hDcIn.1.trans hFeedRst) (Or.inl hDcV0)
    rw [hDc, v.hDcIn.2.1]
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hInstret : (absIsa s'.1 mem).csr.minstret = (absIsa s.1 mem).csr.minstret + 1#64 := by
    dsimp only [absIsa, absCsrFile]
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.2]
    have hWbV' : v.csrNextIn.2.2.2.2.2.2.2.2.1.1 = 1#1 :=
      v.hCsrNextIn.2.2.2.2.2.2.1.trans hWbValid
    rw [hWbV', hNoWbStuck, hNoWbRedo, hNoWbDcExc, v.hCsrNextIn.2.1]
    simp [is1]
  have hMcycle : (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.1, v.hCsrNextIn.2.1]
  exact ⟨⟨hCav, hPcNext, hRegs, hInstret⟩, hLrEq, hMcycle⟩

/-! ## 4. Concrete Trap & xRET Refinement on Live `CoreBridge.CoreWithRamsStep` -/

/-- **Concrete Trap & xRET ISA Refinement (`coreStep_trap_xret_refines_rv32`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`, connecting
`CsrMmuSpecs.csrTrap_eventPatchMerge_spec` under `coreInvConcrete.csrTrapInv s`, `rst = 0`,
`bootX0Clr = 0`, `godmode = 0`, `csrWrFire = 0`, no RF write (`wbFire = 0`), and no LR/SC
update (`lrScFire = 0`), proves ALL `4` privileged control-transfer transitions:
1. **`MRET`** → `Rv32Step caveats (.xret true (mepc &&& 0xfffffffe#32))` (`minstret + 1`),
2. **`SRET`** → `Rv32Step caveats (.xret false (sepc &&& 0xfffffffe#32))` (`minstret + 1`),
3. **M-Trap** → `Rv32Step caveats (.trap .M isIrq trapCode4 mTval wbPc)` (`minstret` held,
   `lrRes` held per `SiliconCsrSemantics`),
4. **S-Trap** → `Rv32Step caveats (.trap .S isIrq trapCode4 sTval wbPc)` (`minstret` held,
   `lrRes` held per `SiliconCsrSemantics`). -/
theorem coreStep_trap_xret_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (hCsrInv : coreInvConcrete.csrTrapInv s)
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hNoGod : inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hNoRfFire : (cpuStages s.1).2.2.1.1 = 0#1 ∨
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoLrFire : v.dcIn.2.2.2.2.2.1.1 = 0#1 ∨ v.dcIn.2.2.2.2.2.1.2.2.1 = 0#1 ∨
      v.dcIn.2.2.1.2.1 = 1#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wt := v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1
    let mTrapE := wt.2.2.2.1
    let sTrapE := wt.2.2.2.2.1
    let mretR := wt.2.2.2.2.2.2.1
    let sretR := wt.2.2.2.2.2.2.2.1
    let wbRedo := wt.2.2.2.2.2.2.2.2.1
    let wbDcE := v.csrNextIn.2.2.1.2.2.2.2.2.2.1
    let wbStuck := v.csrNextIn.2.2.2.2.1.2.2.2.2.1
    let wbV := (cpuStages s.1).2.2.1.1
    let wbPc := (cpuStages s.1).2.2.1.2.1
    let ep := (cpuCsrTrap s.1).2.1.2.2.1
    let pi := (cpuCsrTrap s.1).2.1.1
    let isIrq : Bool := ep.2.2.2.1 == 0#1
    let trapCode4 : BitVec 4 :=
      if is1 ep.2.2.2.1 then ep.2.1
      else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
    let mTval : BitVec 32 :=
      if is1 ep.2.2.2.1 then ep.2.2.1 else (absIsa s.1 mem).csr.mtval
    let sTval : BitVec 32 :=
      if is1 ep.2.2.2.1 then ep.2.2.1 else (absIsa s.1 mem).csr.stval
    let a := absIsa s.1 mem
    let a' := absIsa s'.1 mem
    -- (1) MRET refinement
    (mretR = 1#1 → sretR = 0#1 → mTrapE = 0#1 → sTrapE = 0#1 →
     wbV = 1#1 → wbStuck = 0#1 → wbRedo = 0#1 → wbDcE = 0#1 →
     absPc s'.1 = (a.csr.mepc &&& 0xfffffffe#32) →
     Rv32Step caveats (.xret true (a.csr.mepc &&& 0xfffffffe#32)) a a') ∧
    -- (2) SRET refinement
    (mretR = 0#1 → sretR = 1#1 → mTrapE = 0#1 → sTrapE = 0#1 →
     wbV = 1#1 → wbStuck = 0#1 → wbRedo = 0#1 → wbDcE = 0#1 →
     absPc s'.1 = (a.csr.sepc &&& 0xfffffffe#32) →
     Rv32Step caveats (.xret false (a.csr.sepc &&& 0xfffffffe#32)) a a') ∧
    -- (3) M-Trap refinement
    (mretR = 0#1 → sretR = 0#1 → mTrapE = 1#1 → sTrapE = 0#1 →
     (is1 wbV && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE) = false →
     absPc s'.1 = trapTargetPc a.csr .M →
     Rv32Step caveats (.trap .M isIrq trapCode4 mTval wbPc) a a') ∧
    -- (4) S-Trap refinement (RISC-V delegation: S-traps originate from U/S mode, never M mode)
    (mretR = 0#1 → sretR = 0#1 → mTrapE = 0#1 → sTrapE = 1#1 →
     ((cpuCsrTrap s.1).1.1 = 0#2 ∨ (cpuCsrTrap s.1).1.1 = 1#2) →
     (is1 wbV && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE) = false →
     absPc s'.1 = trapTargetPc a.csr .S →
     Rv32Step caveats (.trap .S isIrq trapCode4 sTval wbPc) a a') := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hFeedGod : (feedRamsToCpuAclk s.2 inp).2.2.2.2.2.2.1.1.2.2.1 = 0#1 :=
    (feedRamsToCpuAclk_dbgGodmode s.2 inp).trans hNoGod
  have hEffPriv : v.csrNextIn.2.2.1.1 = (cpuCsrTrap s.1).1.1 := by
    rw [v.hCsrNextIn.2.2.1]
    exact (csrTrapEarly_effPriv_of_noGodmode v.csrEIn (v.hCsrEIn.2.trans hFeedGod)).trans
      (by rw [v.hCsrEIn.1])
  have hWbFire0 : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 = 0#1 := by
    apply wbStageComb_noFire_of_invalid_or_noWe
    rcases hNoRfFire with hv0 | hw0
    · left; exact v.hWbIn.1.trans hv0
    · right; exact v.hWbIn.2.2.2.2.2.trans hw0
  have hRegsEq : (absIsa s'.1 mem).regs = (absIsa s.1 mem).regs := by
    dsimp only [absIsa]
    change qvecGet (cpuRegFile s'.1).2.2.1 = qvecGet (cpuRegFile s.1).2.2.1
    rw [hCpu, v.hRegFile, hWbFire0]
    exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
  have hLrEq : (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes := by
    dsimp only [absIsa]
    change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) =
           ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.1 != 0#1)
    rw [hCpu, v.hDCache]
    have hDc := dcacheNext_lrScReserved_unchanged_of_noFire v.dcIn
      (v.hDcIn.1.trans hFeedRst) hNoLrFire
    rw [hDc, v.hDcIn.2.1]
  have hMerge := csrTrap_eventPatchMerge_spec v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst) hNoCsrWr
  have hCsrSt := v.hCsrNextIn.2.1
  have hWbVEq := v.hCsrNextIn.2.2.2.2.2.2.1
  have hWbPcEq := v.hCsrNextIn.2.2.2.2.2.2.2
  have hMppArch : (cpuCsrTrap s.1).1.2.1.1 = 0#2 ∨ (cpuCsrTrap s.1).1.2.1.1 = 1#2 ∨
      (cpuCsrTrap s.1).1.2.1.1 = 3#2 := privBitsIsArch_cases _ hCsrInv.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) MRET
    intro hM hS hMT0 hST0 hWbV hStk hRedo hDcE hPc
    obtain ⟨hP, hMs, _, _, _, _⟩ := hMerge.1 hM hS hMT0 hST0
    have hIns := hMerge.2.2.2.2.2
    refine ⟨hCav, rfl, hPc, hRegsEq, rfl, hLrEq, ?_, ?_, ?_⟩
    · change absPriv (cpuCsrTrap s'.1).1.1 = absPriv (cpuCsrTrap s.1).1.2.1.1
      rw [hCpu, v.hCsrTrap, hP, hCsrSt]
    · exact absCsrFile_mret_mstatus (cpuCsrTrap s.1).1 (cpuCsrTrap s'.1).1 hMppArch (by
        rw [hCpu, v.hCsrTrap, hMs, hCsrSt])
    · change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
             (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
      rw [hCpu, v.hCsrTrap, hIns, hWbVEq, hWbV, hStk, hRedo, hDcE, hCsrSt]
      simp [is1]
  · -- (2) SRET
    intro hM hS hMT0 hST0 hWbV hStk hRedo hDcE hPc
    obtain ⟨hP, hMs, _, _, _, _⟩ := hMerge.2.1 hM hS hMT0 hST0
    have hIns := hMerge.2.2.2.2.2
    refine ⟨hCav, rfl, hPc, hRegsEq, rfl, hLrEq, ?_, ?_, ?_⟩
    · change absPriv (cpuCsrTrap s'.1).1.1 =
        if ((cpuCsrTrap s.1).1.2.1.2.1 != 0#1) = true then .S else .U
      rw [hCpu, v.hCsrTrap, hP, hCsrSt]
      exact absPriv_sret _
    · exact absCsrFile_sret_mstatus (cpuCsrTrap s.1).1 (cpuCsrTrap s'.1).1 (by
        rw [hCpu, v.hCsrTrap, hMs, hCsrSt])
    · change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
             (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
      rw [hCpu, v.hCsrTrap, hIns, hWbVEq, hWbV, hStk, hRedo, hDcE, hCsrSt]
      simp [is1]
  · -- (3) M-Trap
    intro hM hS hMT1 hST0 hNoInc hPc
    obtain ⟨hP, hMs, _, _, hMT, _⟩ := hMerge.2.2.1 hM hS hMT1 hST0
    have hIns := hMerge.2.2.2.2.2
    refine ⟨hCav, Or.inl rfl, hPc, hRegsEq, rfl, hLrEq, ?_, ?_, ?_, ?_⟩
    · change absPriv (cpuCsrTrap s'.1).1.1 = .M
      rw [hCpu, v.hCsrTrap, hP]; decide
    · exact absCsrFile_mTrap_mstatus (cpuCsrTrap s.1).1 (cpuCsrTrap s'.1).1 (by
        rw [hCpu, v.hCsrTrap, hMs, hEffPriv, hCsrSt])
    · apply absCsrFile_mTrap_frame (cpuCsrTrap s'.1).1
      rw [hCpu, v.hCsrTrap, hMT, hWbPcEq, hCsrSt]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
             (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1
      rw [hCpu, v.hCsrTrap, hIns, hWbVEq, hNoInc, hCsrSt]
      simp only [Bool.false_eq_true, ↓reduceIte]
  · -- (4) S-Trap
    intro hM hS hMT0 hST1 hPrivUS hNoInc hPc
    obtain ⟨hP, hMs, _, _, _, hST⟩ := hMerge.2.2.2.1 hM hS hMT0 hST1
    have hIns := hMerge.2.2.2.2.2
    refine ⟨hCav, Or.inr rfl, hPc, hRegsEq, rfl, hLrEq, ?_, ?_, ?_, ?_⟩
    · change absPriv (cpuCsrTrap s'.1).1.1 = .S
      rw [hCpu, v.hCsrTrap, hP]; decide
    · exact absCsrFile_sTrap_mstatus (cpuCsrTrap s.1).1 (cpuCsrTrap s'.1).1 hPrivUS (by
        rw [hCpu, v.hCsrTrap, hMs, hEffPriv, hCsrSt])
    · apply absCsrFile_sTrap_frame (cpuCsrTrap s'.1).1
      rw [hCpu, v.hCsrTrap, hST, hWbPcEq, hCsrSt]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
             (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1
      rw [hCpu, v.hCsrTrap, hIns, hWbVEq, hNoInc, hCsrSt]
      simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## 5. Datapath ISA Refinement Corollaries (`DatapathIsaSpecs` × `CoreRefinesStep`) -/

/-- **RV32I Integer ALU Retirement Refinement (`coreStep_rv32i_alu_retire_refines`):**
Combines live `DatapathIsaSpecs.intAlu_eq_rv32i` with `coreStep_alu_commit_refines_rv32`:
when `wb.rfData` carries the Execute-stage `qIntAlu` ADD result `s1 + s2`, WriteBack commits
the exact RV32I sum `s1 + s2` into `rd` via `Rv32Step .retire`. -/
theorem coreStep_rv32i_alu_retire_refines
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst nextPc s1 s2 : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1) (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hRfDataAlu : (cpuStages s.1).2.2.1.2.2.2.2.1 =
      evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, AluBitwiseCtrl.xorOp.toQ,
        evalQFns AluBranchShift.srcPluginFn (0#1, s1, s2, 0#32, 0#25,
          Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1, 0#1, ()), ()))
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    Rv32Step caveats (.retire inst isRvc rd (s1 + s2) nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) := by
  have hRet := (coreStep_alu_commit_refines_rv32 caveats hCav s s' inp mem v inst nextPc isRvc
    hPipe hNoRst hNoBoot hWbValid hNoAes hNoMul hNoMem hNoWbPtw hNoWbStuck hNoWbRedo hNoWbDcExc
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap hPcNext hStep).1
  have hAlu := (intAlu_eq_rv32i s1 s2).1
  rw [hRfDataAlu, hAlu] at hRet
  exact hRet

/-- **RV32M 3-Stage Multiplier Retirement Refinement (`coreStep_rv32m_mul_retire_refines`):**
Combines live `DatapathIsaSpecs.mul_3stage_eq_rv32m` with `wbStageComb_mul_spec` and
`CoreBridge.CoreWithRamsStep`: when WriteBack retires a `MUL`/`MULH`/`MULHSU`/`MULHU`
instruction carrying the 2-stage multiplier registers `(s2.1, s2.2.1)`, `absIsa` commits the
exact 32-bit RV32M product `rv32mMulSpec op a b` into `rd` via `Rv32Step .retire`! -/
theorem coreStep_rv32m_mul_retire_refines
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (op : MulOp) (inst nextPc a b : BitVec 32) (isRvc : Bool)
    (s1Init : MulDiv.MulStage1State.qtype.interp) (wbInit : MulDiv.MulWbState.qtype.interp)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1) (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hIsMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 1#1)
    (hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hMulF3 : v.wbIn.2.1.extractLsb' 0 2 = op.toQ)
    (hMulRegs :
      let s1 := (MulDiv.mulStage1Next (var := QType.interp) (fn := QType.interpFn)
                  (.const 0#1) (.const op.toQ) (.const a) (.const b) (.const s1Init)).interp
      let s2 := (MulDiv.mulStage2Next (var := QType.interp) (fn := QType.interpFn)
                  (.const 0#1) (.const s1) (.const wbInit)).interp
      v.wbIn.2.2.2.2.2.2.1 = s2.1 ∧ v.wbIn.2.2.2.2.2.2.2.1 = s2.2.1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    Rv32Step caveats (.retire inst isRvc rd (rv32mMulSpec op a b) nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hWbSpec := wbStageComb_mul_spec v.wbIn
    (v.hWbIn.1.trans hWbValid) (v.hWbIn.2.2.1.trans hNoAes)
    (v.hWbIn.2.2.2.1.trans hIsMul) (v.hWbIn.2.2.2.2.1.trans hNoMem) hNoWbPtw
  have hMulRes : (evalQFns RegFile.wbStageCombFn v.wbIn).1 = rv32mMulSpec op a b := by
    rw [hWbSpec.1, hMulF3, hMulRegs.1, hMulRegs.2]
    exact mul_3stage_eq_rv32m op a b s1Init wbInit
  have hWbFire : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 =
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 :=
    hWbSpec.2.trans v.hWbIn.2.2.2.2.2
  have hRegs : (absIsa s'.1 mem).regs =
      (absIsa s.1 mem).writeReg
        (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩)
        (rv32mMulSpec op a b) := by
    change qvecGet (cpuRegFile s'.1).2.2.1 = fun r =>
      if r = (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩) ∧
         (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else (⟨0, by decide⟩ : Fin 32)).val ≠ 0
      then rv32mMulSpec op a b
      else qvecGet (cpuRegFile s.1).2.2.1 r
    rw [hCpu, v.hRegFile, hMulRes, hWbFire]
    rcases bv1_cases (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 with hWe0 | hWe1
    · rw [hWe0]
      simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false]
      exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
    · have hRdNe0 : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 :=
        hPipe.2.2.1 hWbValid hWe1
      rw [hWe1]; simp only [↓reduceIte]
      exact regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hNoBoot hRdNe0
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hInstret : (absIsa s'.1 mem).csr.minstret = (absIsa s.1 mem).csr.minstret + 1#64 := by
    dsimp only [absIsa, absCsrFile]
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.2]
    have hWbV' : v.csrNextIn.2.2.2.2.2.2.2.2.1.1 = 1#1 :=
      v.hCsrNextIn.2.2.2.2.2.2.1.trans hWbValid
    rw [hWbV', hNoWbStuck, hNoWbRedo, hNoWbDcExc, v.hCsrNextIn.2.1]
    simp [is1]
  exact ⟨hCav, hPcNext, hRegs, hInstret⟩

/-- **RV32M Unsigned Divider Retirement Refinement (`coreStep_rv32m_div_retire_refines`):**
Combines live `DatapathIsaSpecs.div_rv32m_spec` with `coreStep_alu_commit_refines_rv32`:
when `wb.rfData` carries the 33-cycle unsigned `DIVU` result `divRun 0#1 0#1 a b`, WriteBack
commits `(if b = 0#32 then 0xFFFFFFFF#32 else a / b)` into `rd` via `Rv32Step .retire`. -/
theorem coreStep_rv32m_div_retire_refines
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst nextPc a b : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1) (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hRfDataDiv : (cpuStages s.1).2.2.1.2.2.2.2.1 = divRun 0#1 0#1 a b)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    Rv32Step caveats (.retire inst isRvc rd (if b = 0#32 then 0xFFFFFFFF#32 else a / b) nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) := by
  have hRet := (coreStep_alu_commit_refines_rv32 caveats hCav s s' inp mem v inst nextPc isRvc
    hPipe hNoRst hNoBoot hWbValid hNoAes hNoMul hNoMem hNoWbPtw hNoWbStuck hNoWbRedo hNoWbDcExc
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap hPcNext hStep).1
  rw [hRfDataDiv, (div_rv32m_spec a b).1] at hRet
  exact hRet

/-- **RV32I JALR Branch-Target Retirement Refinement (`coreStep_rv32i_branch_retire_refines`):**
Combines live `DatapathIsaSpecs.branchUnit_eq_rv32i` with `coreStep_alu_commit_refines_rv32`:
when a `JALR` instruction redirects PC to `qBranchUnit.targetPcHi ++ 0#1`, WriteBack commits
the link register `wb.rfData` and jumps to the exact RV32I `(rs1 + immI) &&& 0xfffffffe#32`. -/
theorem coreStep_rv32i_branch_retire_refines
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst rs1 s1 s2 : BitVec 32) (pcHi : BitVec 31) (instHi : BitVec 25)
    (pred isRvcB : BitVec 1) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1) (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcJalr : absPc s'.1 =
      let mkSrc := evalQFns AluBranchShift.srcPluginFn (0#1, s1, s2, 0#32, 0#25,
        Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1, 1#1, ())
      let hi := (evalQFns AluBranchShift.branchUnitFn
        (BranchCtrl.jalr.toQ, pred, isRvcB, rs1, pcHi, instHi, mkSrc, ())).2.1
      BitVec.cast (by decide : 31 + 1 = 32) (hi ++ 0#1))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    let jalrTarget := rs1 + BitVec.signExtend 32 (instHi.extractLsb' 13 12)
    Rv32Step caveats (.retire inst isRvc rd wb.2.2.2.2.1 jalrTarget)
      (absIsa s.1 mem) (absIsa s'.1 mem) := by
  have hBr := (branchUnit_eq_rv32i s1 s2 rs1 pcHi instHi pred isRvcB).2.2.2.1
  dsimp only at hBr
  have hPcAlign : absPc s'.1 =
      ((rs1 + BitVec.signExtend 32 (instHi.extractLsb' 13 12)) &&& 0xfffffffe#32) := by
    rw [hPcJalr]
    dsimp only
    rw [hBr]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, show (0 : Nat) < 1 by omega,
        ↓reduceIte, BitVec.getLsbD_and, show (0#1 : BitVec 1).getLsbD 0 = false by decide,
        show (0xfffffffe#32 : BitVec 32).getLsbD 0 = false by decide, Bool.and_false]
    · have hgt : ¬(i < 1) := by omega
      have hsub : i - 1 < 31 := by omega
      have hff : (0xfffffffe#32 : BitVec 32).getLsbD i = true := by
        revert i hi h0; decide
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, hgt, ↓reduceIte,
        BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and,
        show 1 + (i - 1) = i by omega, BitVec.getLsbD_and, hff, Bool.and_true]
  exact (coreStep_alu_commit_refines_rv32 caveats hCav s s' inp mem v inst
    (rs1 + BitVec.signExtend 32 (instHi.extractLsb' 13 12)) isRvc
    hPipe hNoRst hNoBoot hWbValid hNoAes hNoMul hNoMem hNoWbPtw hNoWbStuck hNoWbRedo hNoWbDcExc
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap hPcAlign hStep).1

/-- **RV32A AMO Writeback & Memory-Update Bridge (`coreStep_rv32a_amo_spec`):**
Connects live `DatapathIsaSpecs.amoAlu_eq_rv32a` directly to `PhysMem.writeMasked32`:
applying `DataCache.amoAluMod` to the old memory word `mem.readWord32 addr` and writing the
result back with full word mask `0xf#4` yields the exact RV32A AMOADD/AMOSWAP/AMOXOR/AMOOR/
AMOAND/AMOMIN/AMOMAX/AMOMINU/AMOMAXU word at `addr`. -/
theorem coreStep_rv32a_amo_spec (mem : PhysMem) (addr stVal : BitVec 32) :
    let oldW := mem.readWord32 addr
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 0#3, ())) 0xf#4).readWord32
      addr = stVal + oldW ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 1#1, 0#3, ())) 0xf#4).readWord32
      addr = stVal ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 1#3, ())) 0xf#4).readWord32
      addr = (stVal ^^^ oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 2#3, ())) 0xf#4).readWord32
      addr = (stVal ||| oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 3#3, ())) 0xf#4).readWord32
      addr = (stVal &&& oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 4#3, ())) 0xf#4).readWord32
      addr = (if stVal.slt oldW then stVal else oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 5#3, ())) 0xf#4).readWord32
      addr = (if !stVal.slt oldW then stVal else oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 6#3, ())) 0xf#4).readWord32
      addr = (if stVal.ult oldW then stVal else oldW) ∧
    (mem.writeMasked32 addr (Lsu.amoAluMod.eval (stVal, oldW, 0#1, 7#3, ())) 0xf#4).readWord32
      addr = (if !stVal.ult oldW then stVal else oldW) := by
  have hAmo := amoAlu_eq_rv32a stVal (mem.readWord32 addr)
  simp only [readWord32_writeMasked32_full]
  exact hAmo

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep

end
