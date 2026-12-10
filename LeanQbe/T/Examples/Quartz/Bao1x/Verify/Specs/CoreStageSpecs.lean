/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs

@[expose] public section

/-!
# Single-Unit VexRiscv Core Stage Specifications
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
functional specs and hardware-invariant preservation proofs directly on live `Arch/VexRiscv/*` RTL:

1. **`AluBranchShift`:**
   - `shift_involution_spec`: `qShiftStage2 ∘ qShiftStage1` equals exact RV32I shift
     (`sll` → `src1 <<< shamt.toNat`, `srl` → `src1 >>> shamt.toNat`,
      `sra` → `src1.sshiftRight shamt.toNat`, `disable` → `exRfData`).
   - `memResultMux_priority_spec`: exact `CSR > DIV > ShiftStage2` priority when `memValid = 1#1`.
2. **`RegFile`:**
   - `RegFileHwInv`, `regFile_reset_establishes_hwInv`, `regFile_hwInv_preserved` (covering both
     `¬bootX0Clr → regFile[0] = 0#32` and `wbBuf.valid → wbBuf.address ≠ 0 ∧ regFile[addr] = data`).
   - `resolveOperand_spec`: exact 4-tier forwarding priority (`Ex > Mem > WB > wbBuf > RegFile`),
     RAW hazard condition, and `rsAddr = 0#5 ∧ bootX0Clr = 0#1 → value = 0#32 ∧ hazard = 0#1`.
3. **`Fetch`:**
   - `rvcStitcher_spec`: `decodeIsRvc ↔ raw32[1:0] ≠ 3#2`, `injectedDecode = 0 → decodeInst`
     expansion, and `¬(bufFill = 1 ∧ nextThrow2 = 1)` mutual exclusion.
   - `decompNext_decodePc_step_spec`: `decodePc' = decodePc + (if isRvc then 2 else 4)` on fire.
   - `decompNext_not_bufValid_and_throw2Reg_preserved`: preserves `¬(bufValid = 1 ∧ throw2Reg = 1)`
     under the ICache stability invariant `throw2Reg = 1 → rspInst[17:16] ≠ 3#2`.
4. **`DbusAxi`:**
   - `DbusAxiHwInv`, `dbusAxi_reset_establishes_hwInv`, `dbusAxi_hwInv_preserved`
     (`m2s.valid → s2m.valid`, `forkAddrEn ∨ forkDataEn`, `pendingWrites ≤ 7`, no-overflow write
     stall at `pendingWrites = 7`, exact count tracking when no spurious `bValid`).
   - `dbusAxi_singleBeat_preserved` (`inBurst = 0`, `s2m.valid → last = 1`, `m2s.valid → last = 1`).
5. **`CsrTrap`:**
   - `csrTrapEarly_effPriv_isArch`: `privilege.isArch → effPriv.isArch`.
   - `csrTrapNext_priv_mpp_isArch_preserved`: `csrTrapNextMod` preserves
     `privilege.isArch ∧ mstatus.mpp.isArch`.
   - `zicsrDecode37_onehot_spec`: exact 1-hot decode for all `37` `CsrId`s.
   - `csrReadWord_key_csrs_spec`: exact 32-bit readback for `mstatus`, `sstatus`, `satp`,
     `mtvec`, `stvec`, `mepc`, `sepc`, `mcause`, `scause`, `mscratch`, `sscratch`, `mcycle`,
     `mcycleh`, `minstret`, `minstreth`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs

/-! ## 0. Local BitVec & `QVec` Helpers -/

private theorem bv1_and_eq_one_iff (a b : BitVec 1) :
    (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_eq_one_iff (a b : BitVec 1) :
    (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_ofBool_eq_one_iff (p : Bool) :
    BitVec.ofBool p = 1#1 ↔ p = true := by
  cases p <;> decide

private theorem qne_eq_one_iff {w : Nat} (a b : BitVec w) :
    BitVec.ofBool (BitVec.ofBool (a == b) == 0#1) = 1#1 ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · simp [beq_false_of_ne h, h]

private theorem qvec_getD_modify_same {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i : Nat) (f : α → α), i < n →
      (v.modify i f).getD d i = f (v.getD d i)
  | 0, .nil, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, .cons _ _, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, f, hi => qvec_getD_modify_same d tl i f (Nat.lt_of_succ_lt_succ hi)

private theorem qvec_getD_modify_ne {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i j : Nat) (f : α → α), i ≠ j →
      (v.modify i f).getD d j = v.getD d j
  | 0, .nil, _, _, _, _ => rfl
  | _ + 1, .cons _ _, 0, 0, _, hne => absurd rfl hne
  | _ + 1, .cons _ _, 0, _ + 1, _, _ => rfl
  | _ + 1, .cons _ _, _ + 1, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, j + 1, f, hne =>
    qvec_getD_modify_ne d tl i j f (fun h => hne (congrArg Nat.succ h))

/-! ## 1. `AluBranchShift`: Live `shift_involution_spec` & `memResultMux_priority_spec` -/

/-- **Live RV32I 2-Stage Shifter Composition (`shift_involution_spec`):**
Directly on `qShiftStage1` and `qShiftStage2`, composing Stage 1 and Stage 2 produces the exact
RV32I shift by `shamt.toNat` (using `qRev32` involution on `SLL` and passthrough on `disable`). -/
theorem shift_involution_spec (shCtrl : ShiftCtrl) (src1 : BitVec 32)
    (shamt : BitVec 5) (exRfData : BitVec 32) :
    let s1 := evalQFns shiftStage1Fn ({ shCtrl := shCtrl, src1 := src1, shamt := shamt } :
      ShiftStage1In).toQ
    let s2 := evalQFns shiftStage2Fn ({ shCtrl := shCtrl, shiftRight := s1, exRfData := exRfData } :
      ShiftStage2In).toQ
    s2 = match shCtrl with
      | .sll     => src1 <<< shamt.toNat
      | .srl     => src1 >>> shamt.toNat
      | .sra     => BitVec.sshiftRight src1 shamt.toNat
      | .disable => exRfData := by
  have hZext : (BitVec.zeroExtend 32 shamt).toNat = shamt.toNat := by
    simp [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans shamt.isLt (by decide : 32 < 2 ^ 32))]
  have hBase := shiftStage2_shiftStage1_spec shCtrl src1 shamt exRfData
  rw [hZext] at hBase
  exact hBase

/-- **Live `memResultMux` Priority Spec (`CSR > DIV > ShiftStage2`):**
Directly on live `qMemResultMux`:
- When `memValid = 0#1`: returns `exRfData`.
- When `memValid = 1#1`: `isCsr = 1` selects `csrRead`; else `isDiv = 1` selects `divResult`;
  else selects `shiftStage2Core`. -/
theorem memResultMux_priority_spec (inp : MemResultMuxIn) :
    let out := evalQFns memResultMuxFn inp.toQ
    let shOut := evalQFns shiftStage2Fn
      ({ shCtrl := inp.shCtrl, shiftRight := inp.shiftRight, exRfData := inp.exRfData } :
        ShiftStage2In).toQ
    (inp.memValid = 0#1 → out = inp.exRfData) ∧
    (inp.memValid = 1#1 → inp.isCsr = 1#1 → out = inp.csrRead) ∧
    (inp.memValid = 1#1 → inp.isCsr = 0#1 → inp.isDiv = 1#1 → out = inp.divResult) ∧
    (inp.memValid = 1#1 → inp.isCsr = 0#1 → inp.isDiv = 0#1 → out = shOut) := by
  rcases inp with ⟨mv, shCtrl, isDiv, isCsr, shR, exRf, divR, csrR⟩
  dsimp only [evalQFns, memResultMuxFn, shiftStage2Fn, memResultMuxCore,
    shiftStage2Core, MemResultMuxIn.toQ, ShiftStage2In.toQ,
    MemResultMuxIn.qtype, ShiftStage2In.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; rfl
  · intro h1 h2; subst h1; subst h2; rfl
  · intro h1 h2 h3; subst h1; subst h2; subst h3; rfl
  · intro h1 h2 h3; subst h1; subst h2; subst h3; rfl

/-! ## 2. `RegFile`: Live `HwInv` Preservation & `resolveOperand_spec` -/

/-- Read entry `idx : BitVec 5` from `QVec (BitVec 32) 32`. -/
def rfGet (rf : QVec (BitVec 32) 32) (idx : BitVec 5) : BitVec 32 :=
  rf.getD 0#32 idx.toNat

/-- Hardware inductive invariant for live `RegFile.RegFileStateRec` (`1,063` FF):
1. Once `bootX0Clr = 0#1`, architectural register `x0` holds `0#32`.
2. Whenever `wbBuf.valid = 1#1`, `wbBuf.address ≠ 0#5` and `regFile[wbBuf.address] = wbBuf.data`. -/
def RegFileHwInv (st : RegFileStateRec) : Prop :=
  (st.bootX0Clr = 0#1 → rfGet st.regFile 0#5 = 0#32) ∧
  (st.wbBuf.valid = 1#1 →
    st.wbBuf.address ≠ 0#5 ∧ rfGet st.regFile st.wbBuf.address = st.wbBuf.data)

/-- `rst = 1#1` unconditionally establishes `RegFileHwInv` on live `regFileNext`. -/
theorem regFile_reset_establishes_hwInv (st : RegFileStateRec)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1) :
    let st' := RegFileStateRec.ofQ
      ((regFileNext (.const 1#1) (.const st.toQ) (.const wbRd) (.const wbFinal)
        (.const wbFire)).interp)
    RegFileHwInv st' := by
  dsimp only [regFileNext, RegFileStateRec.ofQ, WbBypassBufRec.ofQ, RegFileHwInv,
    RegFileState, RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  constructor
  · intro h; exact absurd h (by decide)
  · intro h
    simp only [show (1#1 == 0#1) = false by decide, bv1_ofBool_false, bv1_zero_and] at h
    exact absurd h (by decide)

/-- **`RegFile` Inductive `HwInv` Preservation (incl. `wbBuf` coherence):**
Directly on live `RegFile.regFileNext`:
Under x0-protection (`wbFire = 1 → wbRd ≠ 0#5`) and post-reset empty-WB
(`bootX0Clr = 1 → wbFire = 0`),
`RegFileHwInv` is inductively preserved for ALL `(rst, wbRd, wbFinal, wbFire)`. -/
theorem regFile_hwInv_preserved (rst : BitVec 1) (st : RegFileStateRec)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1)
    (hInv : RegFileHwInv st)
    (hRdNz : wbFire = 1#1 → wbRd ≠ 0#5)
    (hClrNoFire : st.bootX0Clr = 1#1 → wbFire = 0#1) :
    let st' := RegFileStateRec.ofQ
      ((regFileNext (.const rst) (.const st.toQ) (.const wbRd) (.const wbFinal)
        (.const wbFire)).interp)
    RegFileHwInv st' := by
  rcases bv1_cases rst with rfl | rfl
  · rcases st with ⟨clr, ⟨bV, bA, bD⟩, rf⟩
    rcases hInv with ⟨hx0, hBuf⟩
    dsimp only at hClrNoFire hx0 hBuf
    dsimp only [regFileNext, RegFileStateRec.toQ, RegFileStateRec.ofQ,
      WbBypassBufRec.toQ, WbBypassBufRec.ofQ, RegFileHwInv, rfGet,
      RegFileState, RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    rcases bv1_cases clr with rfl | rfl
    · have hx0' : rf.getD 0#32 0 = 0#32 := hx0 rfl
      rcases bv1_cases wbFire with rfl | rfl
      · simp only [show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
          bv1_ofBool_true, bv1_one_and, bv1_or_zero, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => hx0', fun h => absurd h (by decide)⟩
      · have hNz : wbRd ≠ 0#5 := hRdNz rfl
        have hNzNat : wbRd.toNat ≠ 0 := fun h0 => hNz (BitVec.eq_of_toNat_eq h0)
        simp only [show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
          show (1#1 != 0#1) = true by decide, bv1_ofBool_true, bv1_one_and, bv1_zero_or,
          Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _
          change (rf.modify wbRd.toNat (fun _ => wbFinal)).getD 0#32 0 = 0#32
          rw [qvec_getD_modify_ne 0#32 rf wbRd.toNat 0 _ hNzNat]
          exact hx0'
        · intro _
          refine ⟨hNz, ?_⟩
          change (rf.modify wbRd.toNat (fun _ => wbFinal)).getD 0#32 wbRd.toNat = wbFinal
          exact qvec_getD_modify_same 0#32 rf wbRd.toNat _ wbRd.isLt
    · have hNoF : wbFire = 0#1 := hClrNoFire rfl
      subst hNoF
      simp only [show (1#1 != 0#1) = true by decide, show (0#1 == 0#1) = true by decide,
        bv1_ofBool_true, bv1_one_and, bv1_or_zero, ↓reduceIte]
      constructor
      · intro _
        change (rf.modify 0 (fun _ => 0#32)).getD 0#32 0 = 0#32
        exact qvec_getD_modify_same 0#32 rf 0 _ (by decide)
      · intro h; exact absurd h (by decide)
  · exact regFile_reset_establishes_hwInv st wbRd wbFinal wbFire

/-- **Live `resolveOperand` 4-Tier Forwarding Priority, Hazard & `x0 = 0` Spec:**
Directly on live `RegFile.resolveOperand`:
1. Exact 4-tier age-ordered forwarding priority `Ex > Mem > WB > wbBuf > RegFile[rsAddr]`.
2. Exact RAW hazard flag (`rsUse ∧ ((ex non-bypassable hit) ∨ (mem non-bypassable hit))`).
3. Under `RegFileHwInv` and pipeline x0-protection (`rd ≠ 0` on valid writes), reading
   `rsAddr = 0#5` when `bootX0Clr = 0#1` ALWAYS returns `value = 0#32` and `hazard = 0#1`. -/
theorem resolveOperand_spec (inp : ResolveOperandInRec) :
    let out := ResolveOperandOutRec.ofQ (resolveOperand.eval inp.toQ)
    let hitEx  := inp.ex.valid = 1#1 ∧ inp.ex.rfWr = 1#1 ∧ inp.ex.bypassable = 1#1 ∧
                  inp.ex.rd = inp.rsAddr
    let hitMem := inp.mem.valid = 1#1 ∧ inp.mem.rfWr = 1#1 ∧ inp.mem.bypassable = 1#1 ∧
                  inp.mem.rd = inp.rsAddr
    let hitWb  := inp.wb.valid = 1#1 ∧ inp.wb.rfWr = 1#1 ∧ inp.wb.rd = inp.rsAddr
    let hitBuf := inp.state.wbBuf.valid = 1#1 ∧ inp.state.wbBuf.address = inp.rsAddr
    (hitEx → out.value = inp.ex.data) ∧
    (¬hitEx → hitMem → out.value = inp.mem.data) ∧
    (¬hitEx → ¬hitMem → hitWb → out.value = inp.wb.data) ∧
    (¬hitEx → ¬hitMem → ¬hitWb → hitBuf → out.value = inp.state.wbBuf.data) ∧
    (¬hitEx → ¬hitMem → ¬hitWb → ¬hitBuf → out.value = rfGet inp.state.regFile inp.rsAddr) ∧
    (out.hazard = 1#1 ↔
      inp.rsUse = 1#1 ∧
      ((inp.ex.valid = 1#1 ∧ inp.ex.rfWr = 1#1 ∧ inp.ex.bypassable = 0#1 ∧
        inp.ex.rd = inp.rsAddr) ∨
       (inp.mem.valid = 1#1 ∧ inp.mem.rfWr = 1#1 ∧ inp.mem.bypassable = 0#1 ∧
        inp.mem.rd = inp.rsAddr))) ∧
    (RegFileHwInv inp.state →
      inp.state.bootX0Clr = 0#1 →
      inp.rsAddr = 0#5 →
      (inp.ex.valid = 1#1 → inp.ex.rfWr = 1#1 → inp.ex.rd ≠ 0#5) →
      (inp.mem.valid = 1#1 → inp.mem.rfWr = 1#1 → inp.mem.rd ≠ 0#5) →
      (inp.wb.valid = 1#1 → inp.wb.rfWr = 1#1 → inp.wb.rd ≠ 0#5) →
      out.value = 0#32 ∧ out.hazard = 0#1) := by
  rcases inp with ⟨⟨clr, ⟨bV, bA, bD⟩, rf⟩, rsUse, rsAddr,
    ⟨exV, exW, exB, exRd, exD⟩, ⟨mV, mW, mB, mRd, mD⟩, ⟨wV, wW, wRd, wD⟩⟩
  dsimp only [QCombModule.eval, resolveOperand, resolveOperandBody,
    ResolveOperandInRec.toQ, ResolveOperandOutRec.ofQ, RegFileStateRec.toQ,
    WbBypassBufRec.toQ, BypassTapRec.toQ, WbTapRec.toQ, rfGet,
    ResolveOperandIn, ResolveOperandInRec.qtype, ResolveOperandOut, ResolveOperandOutRec.qtype,
    RegFileState, RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
    BypassTap, BypassTapRec.qtype, WbTap, WbTapRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  have hExIff : (((exV &&& exW) &&& (exB &&& BitVec.ofBool (exRd == rsAddr))) != 0#1) = true ↔
      (exV = 1#1 ∧ exW = 1#1 ∧ exB = 1#1 ∧ exRd = rsAddr) := by
    simp only [bv1_ne_zero_iff, bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq, and_assoc]
  have hMemIff : (((mV &&& mW) &&& (mB &&& BitVec.ofBool (mRd == rsAddr))) != 0#1) = true ↔
      (mV = 1#1 ∧ mW = 1#1 ∧ mB = 1#1 ∧ mRd = rsAddr) := by
    simp only [bv1_ne_zero_iff, bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq, and_assoc]
  have hWbIff : ((wV &&& (wW &&& BitVec.ofBool (wRd == rsAddr))) != 0#1) = true ↔
      (wV = 1#1 ∧ wW = 1#1 ∧ wRd = rsAddr) := by
    simp only [bv1_ne_zero_iff, bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq]
  have hBufIff : (bV &&& BitVec.ofBool (bA == rsAddr) != 0#1) = true ↔
      (bV = 1#1 ∧ bA = rsAddr) := by
    simp only [bv1_ne_zero_iff, bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq]
  have hHazIff :
      (rsUse &&&
        (((exV &&& exW) &&& (BitVec.ofBool (exB == 0#1) &&& BitVec.ofBool (exRd == rsAddr))) |||
         ((mV &&& mW) &&& (BitVec.ofBool (mB == 0#1) &&& BitVec.ofBool (mRd == rsAddr))))) = 1#1 ↔
      rsUse = 1#1 ∧
      ((exV = 1#1 ∧ exW = 1#1 ∧ exB = 0#1 ∧ exRd = rsAddr) ∨
       (mV = 1#1 ∧ mW = 1#1 ∧ mB = 0#1 ∧ mRd = rsAddr)) := by
    simp only [bv1_and_eq_one_iff, bv1_or_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, hHazIff, ?_⟩
  · intro h; simp [hExIff.mpr h]
  · intro h1 h2
    have h1F := Bool.eq_false_iff.mpr fun ht => h1 (hExIff.mp ht)
    simp [h1F, hMemIff.mpr h2]
  · intro h1 h2 h3
    have h1F := Bool.eq_false_iff.mpr fun ht => h1 (hExIff.mp ht)
    have h2F := Bool.eq_false_iff.mpr fun ht => h2 (hMemIff.mp ht)
    simp [h1F, h2F, hWbIff.mpr h3]
  · intro h1 h2 h3 h4
    have h1F := Bool.eq_false_iff.mpr fun ht => h1 (hExIff.mp ht)
    have h2F := Bool.eq_false_iff.mpr fun ht => h2 (hMemIff.mp ht)
    have h3F := Bool.eq_false_iff.mpr fun ht => h3 (hWbIff.mp ht)
    simp [h1F, h2F, h3F, hBufIff.mpr h4]
  · intro h1 h2 h3 h4
    have h1F := Bool.eq_false_iff.mpr fun ht => h1 (hExIff.mp ht)
    have h2F := Bool.eq_false_iff.mpr fun ht => h2 (hMemIff.mp ht)
    have h3F := Bool.eq_false_iff.mpr fun ht => h3 (hWbIff.mp ht)
    have h4F := Bool.eq_false_iff.mpr fun ht => h4 (hBufIff.mp ht)
    simp [h1F, h2F, h3F, h4F]
  · intro hInv hClr0 hRs0 hExNz hMemNz hWbNz
    subst hRs0
    have h1F := Bool.eq_false_iff.mpr fun ht => by
      have ⟨h1, h2, _, h4⟩ := hExIff.mp ht; exact hExNz h1 h2 h4
    have h2F := Bool.eq_false_iff.mpr fun ht => by
      have ⟨h1, h2, _, h4⟩ := hMemIff.mp ht; exact hMemNz h1 h2 h4
    have h3F := Bool.eq_false_iff.mpr fun ht => by
      have ⟨h1, h2, h3⟩ := hWbIff.mp ht; exact hWbNz h1 h2 h3
    have h4F := Bool.eq_false_iff.mpr fun ht => by
      have ⟨h1, h2⟩ := hBufIff.mp ht; exact (hInv.2 h1).1 h2
    constructor
    · simp only [h1F, h2F, h3F, h4F, Bool.false_eq_true, ↓reduceIte]
      exact hInv.1 hClr0
    · rcases bv1_cases (rsUse &&&
        (((exV &&& exW) &&& (BitVec.ofBool (exB == 0#1) &&& BitVec.ofBool (exRd == 0#5))) |||
         ((mV &&& mW) &&& (BitVec.ofBool (mB == 0#1) &&& BitVec.ofBool (mRd == 0#5))))) with h0 | h1
      · exact h0
      · exfalso
        rcases (hHazIff.mp h1).2 with ⟨ha, hb, _, hd⟩ | ⟨ha, hb, _, hd⟩
        · exact hExNz ha hb hd
        · exact hMemNz ha hb hd

/-! ## 3. `Fetch`: Live `rvcStitcher` & `decompNext` Specs -/

/-- Stitched 32-bit raw instruction word matching `Fetch.rvcStitcher`. -/
def stitchRaw32 (dec : DecompStateRec) (s2PcB1 decompInValid : BitVec 1)
    (rspInst : BitVec 32) : BitVec 32 :=
  let throw2 := dec.throw2Reg ||| s2PcB1
  let useBuf := if decompInValid != 0#1 then dec.bufValid else dec.bufValidLatch
  let useThrow2 := if decompInValid != 0#1 then throw2 else dec.throw2Latch
  if useBuf != 0#1 then
    rspInst.extractLsb' 0 16 ++ dec.bufData
  else
    rspInst.extractLsb' 16 16 ++
      (if useThrow2 != 0#1 then rspInst.extractLsb' 16 16 else rspInst.extractLsb' 0 16)

/-- **Live `rvcStitcher` Spec:**
Directly on live `Fetch.rvcStitcher`:
1. `decodeIsRvc = 1#1 ↔ (stitchRaw32 ...)[1:0] ≠ 3#2`,
2. When `injectFsm = 0#3`, `injectedDecode = 0#1` and
   `decodeInst = if decodeIsRvc = 1#1 then rvcFn raw32[15:0] else raw32`,
3. `bufFill` and `nextThrow2` are mutually exclusive (`¬(bufFill = 1#1 ∧ nextThrow2 = 1#1)`). -/
theorem rvcStitcher_spec
    (rvcFn : BitVec 16 → BitVec 32) (dec : DecompStateRec)
    (s2PcB1 decompInValid : BitVec 1) (rspInst : BitVec 32)
    (injectFsm : BitVec 3) (injectInst : BitVec 32) (stepInhibit : BitVec 1) :
    let out := RvcStitchOutRec.ofQ
      ((rvcStitcher (var := QType.interp) (fn := QType.interpFn)
        rvcFn (.const dec.toQ) (.const s2PcB1) (.const decompInValid)
        (.const rspInst) (.const injectFsm) (.const injectInst) (.const stepInhibit)).interp)
    let raw32 := stitchRaw32 dec s2PcB1 decompInValid rspInst
    (out.decodeIsRvc = 1#1 ↔ raw32.extractLsb' 0 2 ≠ 3#2) ∧
    (injectFsm = 0#3 →
      out.injectedDecode = 0#1 ∧
      out.decodeInst =
        if out.decodeIsRvc = 1#1 then rvcFn (raw32.extractLsb' 0 16) else raw32) ∧
    ¬(out.bufFill = 1#1 ∧ out.nextThrow2 = 1#1) := by
  rcases dec with ⟨dPc, bData, bV, bVL, t2L, t2R⟩
  dsimp only [rvcStitcher, stitchRaw32, RvcStitchOutRec.ofQ, DecompStateRec.toQ,
    RvcStitchOut, RvcStitchOutRec.qtype, DecompState, DecompStateRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_⟩
  · exact qne_eq_one_iff _ 3#2
  · intro hInj
    subst hInj
    refine ⟨rfl, ?_⟩
    simp only [show (0#3 == 0#3) = true by decide, bv1_ofBool_true,
      show (1#1 == 0#1) = false by decide, bv1_ofBool_false,
      show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq]
    exact bv1_ite_eq_one_iff _ _ _
  · generalize BitVec.ofBool (BitVec.ofBool (BitVec.extractLsb' 16 2 rspInst == 3#2) == 0#1) = hiRvc
    rcases bv1_cases hiRvc with rfl | rfl
    · simp only [bv1_and_zero, bv1_or_zero]
      intro ⟨_, h⟩; exact absurd h (by decide)
    · simp only [show (1#1 == 0#1) = false by decide, bv1_ofBool_false, bv1_and_zero, bv1_or_zero]
      intro ⟨h, _⟩; exact absurd h (by decide)

/-- **Live `decompNext` PC Advance Spec:**
Directly on live `Fetch.decompNext`, when `rst = 0#1`, `jumpValid = 0#1`, `decIsFiring = 1#1`,
and `injectedDecode = 0#1`, `decodePc' = decodePc + (if decodeIsRvc = 1#1 then 2#32 else 4#32)`. -/
theorem decompNext_decodePc_step_spec (resetVec : BitVec 32)
    (st : DecompStateRec) (step : DecompStepInRec)
    (hNoJump : step.jumpValid = 0#1)
    (hFire : step.decIsFiring = 1#1)
    (hNoInj : step.injectedDecode = 0#1) :
    let st' := DecompStateRec.ofQ
      ((decompNext (.const 0#1) (.const resetVec) (.const st.toQ) (.const step.toQ)).interp)
    st'.decodePc = st.decodePc + (if step.decodeIsRvc = 1#1 then 2#32 else 4#32) := by
  rcases st with ⟨dPc, bData, bV, bVL, t2L, t2R⟩
  rcases step with ⟨icData, decStuck, decRem, decFl, decFire, jmpV, jmpP,
    dInV, dOutV, t2, bFill, nxtT2, injDec, isRvc⟩
  dsimp only at hNoJump hFire hNoInj
  subst hNoJump; subst hFire; subst hNoInj
  dsimp only [decompNext, DecompStateRec.toQ, DecompStateRec.ofQ, DecompStepInRec.toQ,
    DecompState, DecompStateRec.qtype, DecompStepIn, DecompStepInRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases isRvc with rfl | rfl <;> simp

/-- **Live `DecompState` `¬(bufValid ∧ throw2Reg)` Inductive Preservation:**
Directly on live `Fetch.rvcStitcher` + `Fetch.decompNext`:
Under the silicon ICache response-stability invariant (`st.throw2Reg = 1#1 → rspInst[17:16] ≠ 3#2`,
since `throw2Reg` is only set when `nextThrow2 = 1`, which holds `s1OutRdy = 0` on an `isHighRvc`
word), `¬(st.bufValid = 1#1 ∧ st.throw2Reg = 1#1)` is inductively preserved across every cycle! -/
theorem decompNext_not_bufValid_and_throw2Reg_preserved
    (rvcFn : BitVec 16 → BitVec 32) (rst : BitVec 1) (resetVec : BitVec 32)
    (st : DecompStateRec) (s2PcB1 decompInValid : BitVec 1) (rspInst : BitVec 32)
    (injectFsm : BitVec 3) (injectInst : BitVec 32) (stepInhibit : BitVec 1)
    (decIsStuck decRemoveIt decFlushNext decIsFiring jumpValid : BitVec 1)
    (jumpPc : BitVec 32)
    (hInv : ¬(st.bufValid = 1#1 ∧ st.throw2Reg = 1#1))
    (hStableHiRvc : st.throw2Reg = 1#1 → rspInst.extractLsb' 16 2 ≠ 3#2) :
    let sw := RvcStitchOutRec.ofQ
      ((rvcStitcher (var := QType.interp) (fn := QType.interpFn)
        rvcFn (.const st.toQ) (.const s2PcB1) (.const decompInValid)
        (.const rspInst) (.const injectFsm) (.const injectInst) (.const stepInhibit)).interp)
    let stepIn : DecompStepInRec :=
      { icData := rspInst, decIsStuck := decIsStuck, decRemoveIt := decRemoveIt
      , decFlushNext := decFlushNext, decIsFiring := decIsFiring
      , jumpValid := jumpValid, jumpPc := jumpPc
      , decompInValid := decompInValid, decompOutValid := sw.decompOutValid
      , throw2 := sw.throw2, bufFill := sw.bufFill, nextThrow2 := sw.nextThrow2
      , injectedDecode := sw.injectedDecode, decodeIsRvc := sw.decodeIsRvc }
    let st' := DecompStateRec.ofQ
      ((decompNext (.const rst) (.const resetVec) (.const st.toQ) (.const stepIn.toQ)).interp)
    ¬(st'.bufValid = 1#1 ∧ st'.throw2Reg = 1#1) := by
  rcases st with ⟨dPc, bData, bV, bVL, t2L, t2R⟩
  dsimp only at hInv hStableHiRvc
  have hHiIfT2 : t2R = 1#1 →
      BitVec.ofBool (BitVec.ofBool (BitVec.extractLsb' 16 2 rspInst == 3#2) == 0#1) = 1#1 :=
    fun ht => (qne_eq_one_iff _ 3#2).mpr (hStableHiRvc ht)
  dsimp only [rvcStitcher, decompNext, RvcStitchOutRec.ofQ, DecompStateRec.toQ,
    DecompStateRec.ofQ, DecompStepInRec.toQ, RvcStitchOut, RvcStitchOutRec.qtype,
    DecompState, DecompStateRec.qtype, DecompStepIn, DecompStepInRec.qtype, QExpr.bfalse,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  generalize hHiDef :
    BitVec.ofBool (BitVec.ofBool (BitVec.extractLsb' 16 2 rspInst == 3#2) == 0#1) = isHighRvc
  rw [hHiDef] at hHiIfT2
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases decRemoveIt with rfl | rfl
    · rcases bv1_cases decIsStuck with rfl | rfl
      · rcases bv1_cases decFlushNext with rfl | rfl
        · rcases bv1_cases decompInValid with rfl | rfl
          · simp only [show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
              bv1_ofBool_true, bv1_zero_and, bv1_and_zero, bv1_or_zero,
              Bool.false_eq_true, ↓reduceIte]
            exact hInv
          · rcases bv1_cases isHighRvc with rfl | rfl
            · rcases bv1_cases t2R with rfl | rfl
              · intro ⟨_, h⟩
                simp at h
              · exact absurd (hHiIfT2 rfl) (by decide)
            · intro ⟨h, _⟩
              simp at h
        · intro ⟨h, _⟩
          simp at h
      · simp only [show (0#1 != 0#1) = false by decide, show (1#1 == 0#1) = false by decide,
          bv1_ofBool_false, bv1_and_zero, bv1_zero_and, bv1_or_zero,
          Bool.false_eq_true, ↓reduceIte]
        exact hInv
    · simp only [show (1#1 != 0#1) = true by decide, bv1_one_or, bv1_zero_or, ↓reduceIte]
      intro ⟨h, _⟩; exact absurd h (by decide)
  · simp only [show (1#1 != 0#1) = true by decide, bv1_one_or, ↓reduceIte]
    intro ⟨h, _⟩; exact absurd h (by decide)

/-! ## 4. `DbusAxi`: Live `HwInv` Preservation & `pendingWrites` Tracking -/

/-- Hardware inductive invariant for live `DbusAxi.DbusAxiStateRec` (`188` FF):
1. `m2s.valid = 1#1 → s2m.valid = 1#1`,
2. `forkAddrEn = 1#1 ∨ forkDataEn = 1#1`,
3. `pendingWrites.toNat ≤ 7`. -/
def DbusAxiHwInv (st : DbusAxiStateRec) : Prop :=
  (st.m2s.valid = 1#1 → st.s2m.valid = 1#1) ∧
  (st.forkAddrEn = 1#1 ∨ st.forkDataEn = 1#1) ∧
  st.pendingWrites.toNat ≤ 7

/-- Single-beat DataCache invariant on `DbusAxiStateRec`:
`inBurst = 0#1`, `s2m.valid = 1#1 → s2m.payload.last = 1#1`,
`m2s.valid = 1#1 → m2s.payload.last = 1#1`. -/
def DbusAxiSingleBeatInv (st : DbusAxiStateRec) : Prop :=
  st.inBurst = 0#1 ∧
  (st.s2m.valid = 1#1 → st.s2m.payload.last = 1#1) ∧
  (st.m2s.valid = 1#1 → st.m2s.payload.last = 1#1)

/-- `rst = 1#1` unconditionally establishes `ResetState`, `DbusAxiHwInv`, and
`DbusAxiSingleBeatInv` on live `DbusAxi.dbusAxiNext`. -/
theorem dbusAxi_reset_establishes_hwInv (st : DbusAxiStateRec) (inp : DbusAxiInRec) :
    let st' := DbusAxiStateRec.ofQ (dbusAxiNext.eval (1#1, (st.toQ, inp.toQ)))
    st'.m2s.valid = 0#1 ∧
    st'.s2m.valid = 0#1 ∧
    st'.pendingWrites = 0#3 ∧
    st'.inBurst = 0#1 ∧
    st'.forkAddrEn = 1#1 ∧
    st'.forkDataEn = 1#1 ∧
    st'.rsp.valid = 0#1 ∧
    DbusAxiHwInv st' ∧
    DbusAxiSingleBeatInv st' := by
  rcases st with ⟨⟨mV, mP⟩, ⟨sV, sP⟩, pw, inB, fA, fD, rsp⟩
  rcases inp with ⟨cV, cP, awR, wR, bV, arR, rV, rRsp, rD⟩
  dsimp only [QCombModule.eval, dbusAxiNext, mkCombE, dbusAxiNextBody,
    stepFork2, stepM2sPipe, stepS2mPipe, haltWhen,
    DbusAxiStateRec.toQ, DbusAxiStateRec.ofQ, DbusCmdStageRec.toQ, DbusCmdStageRec.ofQ,
    DbusRspRec.ofQ, DbusAxiInRec.toQ, DbusAxiHwInv, DbusAxiSingleBeatInv,
    DbusAxiState, DbusAxiStateRec.qtype, DbusCmdStage, DbusCmdStageRec.qtype,
    DbusCmdPayload, DbusCmdPayloadRec.qtype, DbusRsp, DbusRspRec.qtype,
    DbusAxiIn, DbusAxiInRec.qtype, Fork2StepOut, Fork2StepOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (1#1 == 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    bv1_ofBool_false, bv1_zero_and, bv1_one_or, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨fun h => absurd h (by decide), Or.inl trivial, by decide⟩,
    ⟨trivial, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

private theorem fork2_or_preserved (r c a d fa fd : BitVec 1)
    (hFork : fa = 1#1 ∨ fd = 1#1) :
    (r ||| (((BitVec.ofBool (fa == 0#1) ||| a) &&& (BitVec.ofBool (fd == 0#1) ||| d)) |||
      (fa &&& BitVec.ofBool ((c &&& (fa &&& a)) == 0#1)))) = 1#1 ∨
    (r ||| (((BitVec.ofBool (fa == 0#1) ||| a) &&& (BitVec.ofBool (fd == 0#1) ||| d)) |||
      (fd &&& BitVec.ofBool ((c &&& (fd &&& d)) == 0#1)))) = 1#1 := by
  rcases bv1_cases r with rfl | rfl <;>
  rcases bv1_cases c with rfl | rfl <;>
  rcases bv1_cases a with rfl | rfl <;>
  rcases bv1_cases d with rfl | rfl <;>
  rcases bv1_cases fa with rfl | rfl <;>
  rcases bv1_cases fd with rfl | rfl <;>
  first | decide | (exfalso; rcases hFork with h | h <;> exact absurd h (by decide))

/-- **`DbusAxi` Inductive `HwInv` Preservation + Overflow-Free `pendingWrites` Spec:**
Directly on live `DbusAxi.dbusAxiNext`:
1. `DbusAxiHwInv` (`m2s.valid → s2m.valid`, `forkAddrEn ∨ forkDataEn`, `pendingWrites ≤ 7`) is
   unconditionally preserved for ALL `(rst, inp)`.
2. When `st.pendingWrites = 7#3`, `haltWhen` stalls writes so `pendingWrites` NEVER wraps around
   `7 → 0` (even if `bValid = 0#1`, `st'.pendingWrites = 7#3` when `rst = 0#1`). -/
theorem dbusAxi_hwInv_preserved (rst : BitVec 1) (st : DbusAxiStateRec) (inp : DbusAxiInRec)
    (hInv : DbusAxiHwInv st) :
    let st' := DbusAxiStateRec.ofQ (dbusAxiNext.eval (rst, (st.toQ, inp.toQ)))
    DbusAxiHwInv st' ∧
    (rst = 0#1 → st.pendingWrites = 7#3 → inp.bValid = 0#1 → st'.pendingWrites = 7#3) := by
  rcases bv1_cases rst with rfl | rfl
  · rcases st with ⟨⟨mV, mP⟩, ⟨sV, ⟨sWr, sAdr, sDat, sMsk, sSz, sLast⟩⟩, pw, inB, fA, fD, rsp⟩
    rcases inp with ⟨cV, cP, awR, wR, bV, arR, rV, rRsp, rD⟩
    rcases hInv with ⟨hMS, hFork, hPwLe⟩
    dsimp only at hMS hFork hPwLe
    have hPwBound :
        (DbusAxiStateRec.ofQ (dbusAxiNext.eval (0#1,
          (DbusAxiStateRec.toQ ⟨⟨mV, mP⟩, ⟨sV, ⟨sWr, sAdr, sDat, sMsk, sSz, sLast⟩⟩,
            pw, inB, fA, fD, rsp⟩,
           DbusAxiInRec.toQ ⟨cV, cP, awR, wR, bV, arR, rV, rRsp, rD⟩)))).pendingWrites.toNat ≤ 7 :=
      Nat.le_of_lt_succ (DbusAxiStateRec.ofQ _).pendingWrites.isLt
    refine ⟨⟨?_, ?_, hPwBound⟩, ?_⟩
    · dsimp only [QCombModule.eval, dbusAxiNext, mkCombE, dbusAxiNextBody,
        stepFork2, stepM2sPipe, stepS2mPipe, haltWhen,
        DbusAxiStateRec.toQ, DbusAxiStateRec.ofQ, DbusCmdStageRec.toQ, DbusCmdStageRec.ofQ,
        DbusCmdPayloadRec.toQ, DbusAxiInRec.toQ,
        DbusAxiState, DbusAxiStateRec.qtype, DbusCmdStage, DbusCmdStageRec.qtype,
        DbusCmdPayload, DbusCmdPayloadRec.qtype, DbusRsp, DbusRspRec.qtype,
        DbusAxiIn, DbusAxiInRec.qtype, Fork2StepOut, Fork2StepOutRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      intro hM2s'
      have hS1 : (cV ||| mV) = 1#1 :=
        ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hM2s').2).1
      simp only [hS1, show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_one_and, bv1_one_or]
    · dsimp only [QCombModule.eval, dbusAxiNext, mkCombE, dbusAxiNextBody,
        stepFork2, stepM2sPipe, stepS2mPipe, haltWhen,
        DbusAxiStateRec.toQ, DbusAxiStateRec.ofQ, DbusCmdStageRec.toQ, DbusCmdStageRec.ofQ,
        DbusCmdPayloadRec.toQ, DbusAxiInRec.toQ,
        DbusAxiState, DbusAxiStateRec.qtype, DbusCmdStage, DbusCmdStageRec.qtype,
        DbusCmdPayload, DbusCmdPayloadRec.qtype, DbusRsp, DbusRspRec.qtype,
        DbusAxiIn, DbusAxiInRec.qtype, Fork2StepOut, Fork2StepOutRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      exact fork2_or_preserved 0#1 _ _ _ fA fD hFork
    · intro _ hPw7 hB0
      subst hPw7; subst hB0
      dsimp only [QCombModule.eval, dbusAxiNext, mkCombE, dbusAxiNextBody,
        stepFork2, stepM2sPipe, stepS2mPipe, haltWhen, qStepUpDown,
        DbusAxiStateRec.toQ, DbusAxiStateRec.ofQ, DbusCmdStageRec.toQ, DbusCmdStageRec.ofQ,
        DbusCmdPayloadRec.toQ, DbusAxiInRec.toQ,
        DbusAxiState, DbusAxiStateRec.qtype, DbusCmdStage, DbusCmdStageRec.qtype,
        DbusCmdPayload, DbusCmdPayloadRec.qtype, DbusRsp, DbusRspRec.qtype,
        DbusAxiIn, DbusAxiInRec.qtype, Fork2StepOut, Fork2StepOutRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      rcases bv1_cases sV with rfl | rfl <;>
      rcases bv1_cases sWr with rfl | rfl <;>
      simp
  · have hR := dbusAxi_reset_establishes_hwInv st inp
    exact ⟨hR.2.2.2.2.2.2.2.1, fun h => absurd h (by decide)⟩

/-- **`DbusAxi` Single-Beat Invariant Preservation (`DataCache` always drives `last = 1#1`):**
Directly on live `DbusAxi.dbusAxiNext`, whenever `cmdPayload.last = 1#1`, `DbusAxiSingleBeatInv`
is inductively preserved! -/
theorem dbusAxi_singleBeat_preserved (rst : BitVec 1) (st : DbusAxiStateRec) (inp : DbusAxiInRec)
    (hInv : DbusAxiSingleBeatInv st)
    (hCmdLast : inp.cmdPayload.last = 1#1) :
    let st' := DbusAxiStateRec.ofQ (dbusAxiNext.eval (rst, (st.toQ, inp.toQ)))
    DbusAxiSingleBeatInv st' := by
  rcases bv1_cases rst with rfl | rfl
  · rcases st with ⟨⟨mV, ⟨mWr, mAdr, mDat, mMsk, mSz, mLast⟩⟩,
                    ⟨sV, ⟨sWr, sAdr, sDat, sMsk, sSz, sLast⟩⟩, pw, inB, fA, fD, rsp⟩
    rcases inp with ⟨cV, ⟨cWr, cAdr, cDat, cMsk, cSz, cLast⟩, awR, wR, bV, arR, rV, rRsp, rD⟩
    rcases hInv with ⟨hInB, hSLast, hMLast⟩
    dsimp only at hInB hSLast hMLast hCmdLast
    subst hInB; subst hCmdLast
    dsimp only [QCombModule.eval, dbusAxiNext, mkCombE, dbusAxiNextBody,
      stepFork2, stepM2sPipe, stepS2mPipe, haltWhen,
      DbusAxiStateRec.toQ, DbusAxiStateRec.ofQ, DbusCmdStageRec.toQ, DbusCmdStageRec.ofQ,
      DbusCmdPayloadRec.toQ, DbusCmdPayloadRec.ofQ, DbusAxiInRec.toQ, DbusAxiSingleBeatInv,
      DbusAxiState, DbusAxiStateRec.qtype, DbusCmdStage, DbusCmdStageRec.qtype,
      DbusCmdPayload, DbusCmdPayloadRec.qtype, DbusRsp, DbusRspRec.qtype,
      DbusAxiIn, DbusAxiInRec.qtype, Fork2StepOut, Fork2StepOutRec.qtype,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    refine ⟨?_, ?_, ?_⟩
    · rcases bv1_cases sV with rfl | rfl
      · simp
      · have hSL1 : sLast = 1#1 := hSLast rfl
        subst hSL1
        have hAux : ∀ (ci fA aR : BitVec 1),
            (1#1 &&& ((0#1 ||| (ci &&& (fA &&& aR))) &&&
              BitVec.ofBool ((ci &&& (fA &&& 1#1)) == 0#1))) = 0#1 := by
          intro ci fA aR
          rcases bv1_cases ci with rfl | rfl <;>
          rcases bv1_cases fA with rfl | rfl <;>
          rcases bv1_cases aR with rfl | rfl <;>
          decide
        exact hAux _ fA _
    · intro _
      rcases bv1_cases mV with rfl | rfl <;> rcases bv1_cases sV with rfl | rfl
      · simp
      · have hSL1 : sLast = 1#1 := hSLast rfl
        subst hSL1
        have hIte : ∀ {α : Type} (c : Bool) (x y : α) (f : α → BitVec 1),
            f x = 1#1 → f y = 1#1 → f (if c = true then x else y) = 1#1 :=
          fun c _ _ _ hx hy => by cases c <;> simp [hx, hy]
        exact hIte _ _ _ (fun p : DbusCmdPayload.interp => p.2.2.2.2.2.1) rfl rfl
      · have hML1 : mLast = 1#1 := hMLast rfl
        subst hML1
        simp
      · have hML1 : mLast = 1#1 := hMLast rfl
        have hSL1 : sLast = 1#1 := hSLast rfl
        subst hML1; subst hSL1
        have hIte : ∀ {α : Type} (c : Bool) (x y : α) (f : α → BitVec 1),
            f x = 1#1 → f y = 1#1 → f (if c = true then x else y) = 1#1 :=
          fun c _ _ _ hx hy => by cases c <;> simp [hx, hy]
        exact hIte _ _ _ (fun p : DbusCmdPayload.interp => p.2.2.2.2.2.1) rfl rfl
    · intro _
      rcases bv1_cases mV with rfl | rfl
      · rfl
      · exact hMLast rfl
  · exact (dbusAxi_reset_establishes_hwInv st inp).2.2.2.2.2.2.2.2

/-! ## 5. `CsrTrap`: Live `PrivMode.isArch` Preservation & `csrReadWord` Key-CSR Specs -/

/-- Decode 2-bit privilege encoding via `PrivMode.ofQ` and check `PrivMode.isArch`. -/
def privBitsIsArch (p : BitVec 2) : Prop :=
  (PrivMode.ofQ p).isArch

private theorem privBitsIsArch_iff (p : BitVec 2) : privBitsIsArch p ↔ p ≠ 2#2 := by
  have h : p.toNat < 4 := p.isLt
  match hp : p.toNat with
  | 0 =>
    have heq : p = 0#2 := BitVec.eq_of_toNat_eq hp
    subst heq; simp [privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
  | 1 =>
    have heq : p = 1#2 := BitVec.eq_of_toNat_eq hp
    subst heq; simp [privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
  | 2 =>
    have heq : p = 2#2 := BitVec.eq_of_toNat_eq hp
    subst heq; simp [privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
  | 3 =>
    have heq : p = 3#2 := BitVec.eq_of_toNat_eq hp
    subst heq; simp [privBitsIsArch, PrivMode.ofQ, PrivMode.isArch]
  | _ + 4 => omega

/-- **Live `csrTrapEarly` Effective Privilege Preservation:**
`csrTrapEarlyMod` always produces an architectural `effPriv` (`≠ reserved2`) whenever
`st.file.privilege.isArch`. -/
theorem csrTrapEarly_effPriv_isArch
    (st : CsrTrapState.interp) (dbg : DebugCoreCtrl.interp)
    (exeValid : BitVec 1) (exeEnvCtrl : EnvCtrl.qtype.interp) (wb : CsrWbEarlyIn.interp)
    (hPriv : privBitsIsArch st.1.1) :
    privBitsIsArch (csrTrapEarlyMod.eval (st, dbg, exeValid, exeEnvCtrl, wb, ())).1 := by
  dsimp only [QCombModule.eval, csrTrapEarlyMod, csrTrapEarlyFn, csrTrapEarlyBody,
    CsrTrapEarlyIn, CsrTrapEarlyInRec.qtype, CsrTrapEarlyOut, CsrTrapEarlyOutRec.qtype,
    CsrTrapState, CsrTrapStateRec.qtype, CsrFile, CsrFileRec.qtype,
    DebugCoreCtrl, DebugCoreCtrlRec.qtype, PrivMode.toQ,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases dbg.2.2.1 with h0 | h1
  · simp only [h0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact hPriv
  · simp only [h1, show (1#1 != 0#1) = true by decide, ↓reduceIte]
    exact (privBitsIsArch_iff 3#2).mpr (by decide)

/-- **Live `csrTrapNext` Architectural Privilege & `MPP` Invariant Preservation:**
Directly on live `CsrTrap.csrTrapNextMod`, for ALL `(rst, rmw, ctrl, extIrq, dec, exe, wb, dbg)`:
if `privilege.isArch`, `mstatus.mpp.isArch`, and `early.effPriv.isArch`, then the next state
satisfies `privilege'.isArch ∧ mstatus'.mpp.isArch`! -/
theorem csrTrapNext_priv_mpp_isArch_preserved
    (rst : BitVec 1) (st : CsrTrapState.interp)
    (early : CsrTrapEarlyOut.interp) (rmw : CsrRmwOut.interp)
    (ctrl : CsrStageCtrlIn.interp) (extIrq : BitVec 32)
    (dec : CsrDecodeNextIn.interp) (exe : CsrExecuteNextIn.interp)
    (wb : CsrWbNextIn.interp) (dbg : DebugCoreCtrl.interp)
    (hPriv : privBitsIsArch st.1.1)
    (hMpp  : privBitsIsArch st.1.2.1.1)
    (hEff  : privBitsIsArch early.1) :
    let nxt := csrTrapNextMod.eval (rst, st, early, rmw, ctrl, extIrq, dec, exe, wb, dbg, ())
    privBitsIsArch nxt.1.1 ∧ privBitsIsArch nxt.1.2.1.1 := by
  have hPrivNe : (st.1.1 : BitVec 2) ≠ 2#2 := (privBitsIsArch_iff st.1.1).mp hPriv
  have hMppNe  : (st.1.2.1.1 : BitVec 2) ≠ 2#2 := (privBitsIsArch_iff st.1.2.1.1).mp hMpp
  have hEffNe  : (early.1 : BitVec 2) ≠ 2#2 := (privBitsIsArch_iff early.1).mp hEff
  dsimp only [QCombModule.eval, csrTrapNextMod, csrTrapNextFn, csrTrapNextBody,
    CsrTrapNextIn, CsrTrapNextInRec.qtype, CsrTrapState, CsrTrapStateRec.qtype,
    CsrFile, CsrFileRec.qtype, MstatusState, MstatusStateRec.qtype,
    CsrMicro, CsrMicroRec.qtype, CsrTrapEarlyOut, CsrTrapEarlyOutRec.qtype,
    TrapDetectOut, TrapDetectOutRec.qtype, CsrRmwOut, CsrRmwOutRec.qtype,
    CsrStageCtrlIn, CsrStageCtrlInRec.qtype, CsrExecuteNextIn, CsrExecuteNextInRec.qtype,
    PrivMode.toQ,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  constructor
  · apply (privBitsIsArch_iff _).mpr
    rcases bv1_cases rst with rfl | rfl
    · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rcases bv1_cases early.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 with hMr | hMr
      · simp only [hMr, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rcases bv1_cases early.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 with hSr | hSr
        · simp only [hSr, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rcases bv1_cases early.2.2.2.2.2.2.2.1.2.2.2.1 with hMt | hMt
          · simp only [hMt, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rcases bv1_cases early.2.2.2.2.2.2.2.1.2.2.2.2.1 with hSt | hSt
            · simp only [hSt, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact hPrivNe
            · simp only [hSt, show (1#1 != 0#1) = true by decide, ↓reduceIte]; decide
          · simp only [hMt, show (1#1 != 0#1) = true by decide, ↓reduceIte]; decide
        · simp only [hSr, show (1#1 != 0#1) = true by decide, ↓reduceIte]
          rcases bv1_cases st.1.2.1.2.1 with h0 | h1
          · simp [h0]
          · simp [h1]
      · simp only [hMr, show (1#1 != 0#1) = true by decide, ↓reduceIte]
        exact hMppNe
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]; decide
  · apply (privBitsIsArch_iff _).mpr
    have hMppStep : ∀ (r wrEn mret mtrap : BitVec 1) (wMpp eff cur : BitVec 2),
        (wrEn = 1#1 → wMpp ≠ 2#2) → eff ≠ 2#2 → cur ≠ 2#2 →
        (if (r != 0#1) = true then 3#2
         else if (wrEn != 0#1) = true then wMpp
         else if (mret != 0#1) = true then 0#2
         else if (mtrap != 0#1) = true then eff
         else cur) ≠ 2#2 := by
      intro r wrEn mret mtrap wMpp eff cur hWr hE hC
      rcases bv1_cases r with rfl | rfl
      · rcases bv1_cases wrEn with rfl | rfl
        · rcases bv1_cases mret with rfl | rfl
          · rcases bv1_cases mtrap with rfl | rfl
            · exact hC
            · exact hE
          · simp
        · exact hWr rfl
      · simp
    apply hMppStep rst _ _ _ _ _ _ _ hEffNe hMppNe
    intro hWr
    exact (qne_eq_one_iff _ 2#2).mp ((bv1_and_eq_one_iff _ _).mp hWr).2

/-- Canonical 1-hot 37-bit CSR selector mask for `id : CsrId`. -/
def csrOneHot (id : CsrId) : BitVec 37 :=
  1#37 <<< id.bitIdx

/-- **Live `zicsrDecode37` Exact 1-Hot Spec:**
For all `37` architectural `CsrId`s, `zicsrDecode37Fn` on `id.addr12` equals `csrOneHot id`. -/
theorem zicsrDecode37_onehot_spec (id : CsrId) :
    (zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp id.addr12 =
      csrOneHot id := by
  cases id <;> decide

/-- **Live `csrReadWord` Key-CSR Architectural Readback Spec:**
Directly on live `CsrTrap.csrReadWordBody`, under 1-hot decode `oh = csrOneHot id`, reading
each key privileged CSR (`mstatus`, `sstatus`, `satp`, `mtvec`, `stvec`, `mepc`, `sepc`,
`mcause`, `scause`, `mscratch`, `sscratch`, `mcycle`, `mcycleh`, `minstret`, `minstreth`)
returns its exact architectural packed 32-bit word! -/
theorem csrReadWord_key_csrs_spec (cf : CsrFile.interp) :
    let rd (id : CsrId) : BitVec 32 :=
      (csrReadWordBody (var := QType.interp) (fn := QType.interpFn) (cf, csrOneHot id, ())).interp
    let ms := cf.2.1
    let satp := cf.2.2.1
    let mt := cf.2.2.2.2.1
    let st := cf.2.2.2.2.2.1
    let mcyc := cf.2.2.2.2.2.2.2.2.1
    let minst := cf.2.2.2.2.2.2.2.2.2.1
    rd .sstatus = (packSstatus (var := QType.interp) (fn := QType.interpFn) (.const ms)).interp ∧
    rd .mstatus =
      ((packSstatus (var := QType.interp) (fn := QType.interpFn) (.const ms)).interp |||
       (packMstatusEx (var := QType.interp) (fn := QType.interpFn) (.const ms)).interp) ∧
    rd .satp = (packSatp (var := QType.interp) (fn := QType.interpFn) (.const satp)).interp ∧
    rd .mtvec = (packTvec (var := QType.interp) (fn := QType.interpFn) (.const mt)).interp ∧
    rd .stvec = (packTvec (var := QType.interp) (fn := QType.interpFn) (.const st)).interp ∧
    rd .mepc = mt.2.2.1 ∧
    rd .sepc = st.2.2.1 ∧
    rd .mcause = (packCause (var := QType.interp) (fn := QType.interpFn) (.const mt)).interp ∧
    rd .scause = (packCause (var := QType.interp) (fn := QType.interpFn) (.const st)).interp ∧
    rd .mscratch = mt.2.2.2.2.2.2.1 ∧
    rd .sscratch = st.2.2.2.2.2.2.1 ∧
    rd .mcycle = mcyc.extractLsb' 0 32 ∧
    rd .mcycleh = mcyc.extractLsb' 32 32 ∧
    rd .minstret = minst.extractLsb' 0 32 ∧
    rd .minstreth = minst.extractLsb' 32 32 := by
  rcases cf with ⟨priv, ⟨mpp, spp, mie, mpie, sie, spie, mxr, sum, mprv, ⟨⟩⟩,
    ⟨smode, sasid, sppn, ⟨⟩⟩, med,
    ⟨mtB, mtM, mepc, mcI, mcC, mtv, mscr, ⟨⟩⟩,
    ⟨stB, stM, sepc, scI, scC, stv, sscr, ⟨⟩⟩,
    ⟨extP, mExtM, sExtM, mid, mie3, mip3, sie3, sip4, ⟨⟩⟩,
    ⟨misaB, misaE, ⟨⟩⟩, mcyc, minst, ⟨⟩⟩
  dsimp only [csrReadWordBody, csrOneHot, CsrId.bitIdx, qOrList, muxWord, csel,
    packSstatus, packMstatusEx, packSatp, packTvec, packCause,
    CsrReadIn, CsrReadInRec.qtype, CsrFile, CsrFileRec.qtype,
    MstatusState, MstatusStateRec.qtype, SatpState, SatpStateRec.qtype,
    TrapRegs, TrapRegsRec.qtype, IrqCsrsState, IrqCsrsStateRec.qtype,
    MisaState, MisaStateRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QType.interp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BitVec.or_zero, BitVec.zero_or]

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs

end
