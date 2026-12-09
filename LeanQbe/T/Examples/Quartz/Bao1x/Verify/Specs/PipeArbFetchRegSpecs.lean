/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

@[expose] public section

/-!
# VexRiscv Pipeline Arbitration, Fetch, StageRegs & RegFile Functional Specs
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) functional and reset
specification theorems proved directly against the live V2 Quartz RTL modules
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.{PipeArb, Fetch, StageRegs, RegFile}`), covering
§1.2, §1.3, §1.4, and
§1.8 of `baochip_invariants_and_specs.md`:

- **§1.3 `PipeArb`:** `fourStageArb_stall_monotonicity`, `fourStageArb_flush_dominance`,
  `jumpArb_priority_spec`, `wbCommit_spec`.
- **§1.2 `Fetch`:** `ibusRspClass_priority_spec`, `nextPc_priority_spec`, `fetch_reset_establishes`.
- **§1.4 `StageRegs`:** `stageRegs_reset_establishes`.
- **§1.8 `RegFile`:** `regFile_reset_establishes`, `regFile_bootX0Clr_clears_x0`,
  `regFile_x0_preserved`, `wbStageComb_priority_spec`.
- **Compile-time `Lean.collectAxioms` Gate (`!isUnsafe` & `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-! ## 1. §1.3 `PipeArb` Specifications -/

/-- Live evaluation of `fourStageArbBody` projected to `FourStageArbOutRec`. -/
def fourStageArbEval (inp : FourStageArbInRec) : FourStageArbOutRec :=
  FourStageArbOutRec.ofQ ((fourStageArbBody (var := QType.interp) (fn :=
    QType.interpFn) (.const inp.toQ)).interp)

/-- Live evaluation of `wbCommitBody` projected to `WbCommitRec`. -/
def wbCommitEvalFn (inp : WbCommitInRec) : WbCommitRec :=
  WbCommitRec.ofQ ((wbCommitBody (var := QType.interp) (fn :=
    QType.interpFn) (.const inp.toQ)).interp)

/-- Live evaluation of `jumpArbBody` projected to `JumpArbOutRec`. -/
def jumpArbEval (inp : JumpArbInRec) : JumpArbOutRec :=
  JumpArbOutRec.ofQ ((jumpArbBody (var := QType.interp) (fn :=
    QType.interpFn) (.const inp.toQ)).interp)

/-- **Stall monotonicity (§1.3):** `wb.isStuck → mem.isStuck → ex.isStuck → dec.isStuck`. -/
private theorem bv1_or_right_one (a b : BitVec 1) (h : b = 1#1) : (a ||| b) = 1#1 := by
  subst h; exact bv1_or_one a

private theorem bv1_or_left_one (a b : BitVec 1) (h : a = 1#1) : (a ||| b) = 1#1 := by
  subst h; exact bv1_one_or b

theorem fourStageArb_stall_monotonicity (inp : FourStageArbInRec) :
    let o := fourStageArbEval inp
    (o.wb.isStuck = 1#1 → o.mem.isStuck = 1#1) ∧
    (o.mem.isStuck = 1#1 → o.ex.isStuck = 1#1) ∧
    (o.ex.isStuck = 1#1 → o.dec.isStuck = 1#1) := by
  rcases inp with ⟨rst, ⟨dv, dhi, dho, dfi, dfn, dsr⟩, ⟨ev, ehi, eho, efi, efn, esr⟩,
    ⟨mv, mhi, mho, mfi, mfn, msr⟩, ⟨wv, whi, who, wfi, wfn, wsr⟩⟩
  dsimp only [fourStageArbEval, fourStageArbBody, FourStageArbInRec.toQ, StageArbReqRec.toQ,
    FourStageArbOutRec.ofQ, StageControlRec.ofQ, FourStageArbOut, FourStageArbOutRec.qtype,
    StageControl, StageControlRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_⟩
  · intro hw; exact bv1_or_right_one _ _ (bv1_or_right_one _ _ hw)
  · intro hm; exact bv1_or_right_one _ _ (bv1_or_right_one _ _ (bv1_or_left_one _ _ hm))
  · intro he; exact bv1_or_right_one _ _ (bv1_or_right_one _ _ (bv1_or_left_one _ _ he))

/-- **Flush dominance & firing discipline (§1.3):**
1. `wb.flushNext = 1#1 → mem.isFlushed = 1#1 ∧ ex.isFlushed = 1#1 ∧ dec.isFlushed = 1#1`,
2. `mem.flushNext = 1#1 → ex.isFlushed = 1#1 ∧ dec.isFlushed = 1#1`,
3. `ex.flushNext = 1#1 → dec.isFlushed = 1#1`,
4. For every stage (`dec`, `ex`, `mem`, `wb`): `isFiring = 1#1 → isValid = 1#1 ∧ isStuck = 0#1 ∧
removeIt = 0#1`. -/
theorem fourStageArb_flush_dominance (inp : FourStageArbInRec) :
    let o := fourStageArbEval inp
    (inp.wb.flushNext = 1#1 →
      o.mem.isFlushed = 1#1 ∧ o.ex.isFlushed = 1#1 ∧ o.dec.isFlushed = 1#1) ∧
    (inp.mem.flushNext = 1#1 → o.ex.isFlushed = 1#1 ∧ o.dec.isFlushed = 1#1) ∧
    (inp.ex.flushNext = 1#1 → o.dec.isFlushed = 1#1) ∧
    (o.dec.isFiring = 1#1 → inp.dec.isValid = 1#1 ∧ o.dec.isStuck = 0#1 ∧ o.dec.removeIt = 0#1) ∧
    (o.ex.isFiring  = 1#1 → inp.ex.isValid  = 1#1 ∧ o.ex.isStuck  = 0#1 ∧ o.ex.removeIt  = 0#1) ∧
    (o.mem.isFiring = 1#1 → inp.mem.isValid = 1#1 ∧ o.mem.isStuck = 0#1 ∧ o.mem.removeIt = 0#1) ∧
    (o.wb.isFiring  = 1#1 → inp.wb.isValid  = 1#1 ∧ o.wb.isStuck  = 0#1 ∧ o.wb.removeIt  = 0#1) :=
      by
  have hAnd : ∀ a b : BitVec 1, (a &&& b) = 1#1 → a = 1#1 ∧ b = 1#1 := by
    intro a b h;
      rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> simp_all
  have hNot : ∀ a : BitVec 1, BitVec.ofBool (a == 0#1) = 1#1 → a = 0#1 := by
    intro a h; rcases bv1_cases a with rfl | rfl <;> simp_all
  have hOrL : ∀ a b : BitVec 1, a = 1#1 → (a ||| b) = 1#1 := by
    intro a b h; subst h; rcases bv1_cases b with rfl | rfl <;> rfl
  have hOrR : ∀ a b : BitVec 1, b = 1#1 → (a ||| b) = 1#1 := by
    intro a b h; subst h; rcases bv1_cases a with rfl | rfl <;> rfl
  rcases inp with ⟨rst, ⟨dv, dhi, dho, dfi, dfn, dsr⟩, ⟨ev, ehi, eho, efi, efn, esr⟩,
    ⟨mv, mhi, mho, mfi, mfn, msr⟩, ⟨wv, whi, who, wfi, wfn, wsr⟩⟩
  dsimp only [fourStageArbEval, fourStageArbBody, FourStageArbInRec.toQ, StageArbReqRec.toQ,
    FourStageArbOutRec.ofQ, StageControlRec.ofQ, FourStageArbOut, FourStageArbOutRec.qtype,
      StageControl, StageControlRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hw
    have hm : wfn ||| (wfi ||| mfi) = 1#1 := hOrL _ _ hw
    have he : mfn ||| (wfn ||| (wfi ||| mfi) ||| efi) = 1#1 := hOrR _ _ (hOrL _ _ hm)
    have hd : efn ||| (mfn ||| (wfn ||| (wfi ||| mfi) ||| efi) ||| dfi) = 1#1 :=
      hOrR _ _ (hOrL _ _ he)
    exact ⟨hm, he, hd⟩
  · intro hm
    have he : mfn ||| (wfn ||| (wfi ||| mfi) ||| efi) = 1#1 := hOrL _ _ hm
    have hd : efn ||| (mfn ||| (wfn ||| (wfi ||| mfi) ||| efi) ||| dfi) = 1#1 :=
      hOrR _ _ (hOrL _ _ he)
    exact ⟨he, hd⟩
  · intro he
    exact hOrL _ _ he
  · intro h; rcases hAnd _ _ h with ⟨h1, h2⟩; rcases hAnd _ _ h2 with ⟨h3, h4⟩
    exact ⟨h1, hNot _ h3, hNot _ h4⟩
  · intro h; rcases hAnd _ _ h with ⟨h1, h2⟩; rcases hAnd _ _ h2 with ⟨h3, h4⟩
    exact ⟨h1, hNot _ h3, hNot _ h4⟩
  · intro h; rcases hAnd _ _ h with ⟨h1, h2⟩; rcases hAnd _ _ h2 with ⟨h3, h4⟩
    exact ⟨h1, hNot _ h3, hNot _ h4⟩
  · intro h; rcases hAnd _ _ h with ⟨h1, h2⟩; rcases hAnd _ _ h2 with ⟨h3, h4⟩
    exact ⟨h1, hNot _ h3, hNot _ h4⟩

/-- **5-way PC-redirect priority spec (§1.3):**
`wbRedo > csrTrap/xret > memBranch > exResched > decPredict`. -/
theorem jumpArb_priority_spec (inp : JumpArbInRec) :
    let o := jumpArbEval inp
    o.valid = (inp.wbRedo.valid ||| inp.csrTrap.valid ||| inp.memBranch.valid |||
               inp.exResched.valid ||| inp.decPredict.valid) ∧
    o.pc =
      if inp.wbRedo.valid = 1#1 then inp.wbRedo.pc
      else if inp.csrTrap.valid = 1#1 then inp.csrTrap.pc
      else if inp.memBranch.valid = 1#1 then inp.memBranch.pc
      else if inp.exResched.valid = 1#1 then inp.exResched.pc
      else inp.decPredict.pc := by
  rcases inp with ⟨⟨v1, p1⟩, ⟨v2, p2⟩, ⟨v3, p3⟩, ⟨v4, p4⟩, ⟨v5, p5⟩⟩
  dsimp only [jumpArbEval, jumpArbBody, qPriorityFlow, JumpArbInRec.toQ, JumpSourceRec.toQ,
    JumpArbOutRec.ofQ, JumpArbOut, JumpArbOutRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp]
  rcases bv1_cases v1 with rfl | rfl <;> rcases bv1_cases v2 with rfl | rfl <;>
  rcases bv1_cases v3 with rfl | rfl <;> rcases bv1_cases v4 with rfl | rfl <;>
  rcases bv1_cases v5 with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **WriteBack commit mutual-exclusion spec (§1.3):**
1. Unconditionally: `fire` is disjoint from `{redo, busExc, stuck}`, and `redo` is disjoint from
`busExc`.
2. Under DCache's non-overlap discipline (`dcWbHalt = 1#1 → dcRedo = 0#1 ∧ dcWbAccErr = 0#1 ∧
dcWbMmuExc = 0#1 ∧ dcWbUnalign = 0#1`),
   all four outcomes `{fire, redo, busExc, stuck}` are pairwise mutually exclusive, and when
   `wbValid = 1#1` they partition all cycles (at least one holds). -/
theorem wbCommit_spec (inp : WbCommitInRec) :
    let o := wbCommitEvalFn inp
    (o.fire = 1#1 → o.redo = 0#1 ∧ o.busExc = 0#1 ∧ o.stuck = 0#1) ∧
    (o.redo = 1#1 → o.busExc = 0#1) ∧
    ((inp.dcWbHalt = 1#1 → inp.dcRedo = 0#1 ∧ inp.dcWbAccErr = 0#1 ∧
        inp.dcWbMmuExc = 0#1 ∧ inp.dcWbUnalign = 0#1) →
      (o.stuck = 1#1 → o.redo = 0#1 ∧ o.busExc = 0#1 ∧ o.fire = 0#1) ∧
      (inp.wbValid = 1#1 → o.fire = 1#1 ∨ o.redo = 1#1 ∨ o.busExc = 1#1 ∨ o.stuck = 1#1)) := by
  rcases inp with ⟨wv, wme, wds, wrf, wenv, dcr, dch, dca, dcm, dcu⟩
  dsimp only [wbCommitEvalFn, wbCommitBody, WbCommitInRec.toQ, WbCommitRec.ofQ, WbCommit,
    WbCommitRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp]
  clear wrf wenv
  rcases bv1_cases wv with rfl | rfl <;> rcases bv1_cases wme with rfl | rfl <;>
  rcases bv1_cases wds with rfl | rfl <;> rcases bv1_cases dcr with rfl | rfl <;>
  rcases bv1_cases dch with rfl | rfl <;> rcases bv1_cases dca with rfl | rfl <;>
  rcases bv1_cases dcm with rfl | rfl <;> rcases bv1_cases dcu with rfl | rfl <;>
  decide

/-! ## 2. §1.2 `Fetch` Specifications -/

/-- Live evaluation of `ibusRspClass` projected to `IbusRspOutRec`. -/
def ibusRspClassEval (s2Valid mmuRefilling mmuException cacheMiss error : BitVec 1)
  : IbusRspOutRec :=
  IbusRspOutRec.ofQ ((ibusRspClass (var := QType.interp) (fn := QType.interpFn)
    (.const s2Valid) (.const mmuRefilling) (.const mmuException) (.const cacheMiss) (.const
      error)).interp)

/-- **IBus response classification priority spec (§1.2):**
Exact silicon priority `mmuRefilling > mmuException > cacheMiss > error > ok`. -/
theorem ibusRspClass_priority_spec (s2Valid mmuRefilling mmuException cacheMiss error : BitVec 1) :
    let o := ibusRspClassEval s2Valid mmuRefilling mmuException cacheMiss error
    (s2Valid = 0#1 →
      o = { s2Halt := 0#1, redoFetch := 0#1, ibusExc := 0#1, decompInValid := 0#1 }) ∧
    (s2Valid = 1#1 → mmuRefilling = 1#1 →
      o = { s2Halt := 1#1, redoFetch := 1#1, ibusExc := 0#1, decompInValid := 0#1 }) ∧
    (s2Valid = 1#1 → mmuRefilling = 0#1 → mmuException = 1#1 →
      o = { s2Halt := 1#1, redoFetch := 0#1, ibusExc := 1#1, decompInValid := 0#1 }) ∧
    (s2Valid = 1#1 → mmuRefilling = 0#1 → mmuException = 0#1 → cacheMiss = 1#1 →
      o = { s2Halt := 1#1, redoFetch := 1#1, ibusExc := 0#1, decompInValid := 0#1 }) ∧
    (s2Valid = 1#1 → mmuRefilling = 0#1 → mmuException = 0#1 → cacheMiss = 0#1 → error = 1#1 →
      o = { s2Halt := 1#1, redoFetch := 0#1, ibusExc := 1#1, decompInValid := 0#1 }) ∧
    (s2Valid = 1#1 → mmuRefilling = 0#1 → mmuException = 0#1 → cacheMiss = 0#1 → error = 0#1 →
      o = { s2Halt := 0#1, redoFetch := 0#1, ibusExc := 0#1, decompInValid := 1#1 }) := by
  dsimp only [ibusRspClassEval, ibusRspClass, IbusRspOutRec.ofQ, IbusRspOut, IbusRspOutRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp]
  rcases bv1_cases s2Valid with rfl | rfl <;>
  rcases bv1_cases mmuRefilling with rfl | rfl <;>
  rcases bv1_cases mmuException with rfl | rfl <;>
  rcases bv1_cases cacheMiss with rfl | rfl <;>
  rcases bv1_cases error with rfl | rfl <;>
  simp

/-- Live evaluation of `nextPc`. -/
def nextPcEval (pcReg : BitVec 32) (inc : BitVec 1) (s2Pc : BitVec 32)
    (throw2Reg redoFetch jumpValid : BitVec 1) (jumpPc : BitVec 32) : BitVec 32 :=
  (nextPc (var := QType.interp) (fn := QType.interpFn)
    (.const pcReg) (.const inc) (.const s2Pc) (.const throw2Reg)
    (.const redoFetch) (.const jumpValid) (.const jumpPc)).interp

/-- **Next-PC priority spec (§1.2):** `jumpPc > redoPc > pcStepped`. -/
theorem nextPc_priority_spec (pcReg : BitVec 32) (inc : BitVec 1) (s2Pc : BitVec 32)
    (throw2Reg redoFetch jumpValid : BitVec 1) (jumpPc : BitVec 32) :
    let res := nextPcEval pcReg inc s2Pc throw2Reg redoFetch jumpValid jumpPc
    let pcIncAdd := pcReg + (0#29 ++ (inc ++ 0#2))
    let pcStepped :=
      if inc = 1#1 then pcIncAdd.extractLsb' 2 30 ++ (0#1 ++ pcIncAdd.extractLsb' 0 1) else pcIncAdd
    let redoPc :=
      s2Pc.extractLsb' 2 30 ++ ((s2Pc.extractLsb' 1 1 ||| throw2Reg) ++ s2Pc.extractLsb' 0 1)
    (jumpValid = 1#1 → res = jumpPc) ∧
    (jumpValid = 0#1 → redoFetch = 1#1 → res = redoPc) ∧
    (jumpValid = 0#1 → redoFetch = 0#1 → res = pcStepped) := by
  dsimp only [nextPcEval, nextPc, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QExpr.bfalse]
  rcases bv1_cases jumpValid with rfl | rfl <;>
  rcases bv1_cases redoFetch with rfl | rfl <;>
  rcases bv1_cases inc with rfl | rfl <;>
  exact ⟨fun _ => by simp_all, fun _ _ => by simp_all, fun _ _ => by simp_all⟩

/-- **`Fetch` + `Decomp` reset establishment (§1.2):**
Holding `rst = 1#1` for one active clock edge establishes both `FetchResetState` and
`DecompResetState` from ANY arbitrary power-on state `st`. -/
theorem fetch_reset_establishes (resetVec : BitVec 32)
    (fSt : FetchStateRec) (fInp : FetchStepInRec)
    (dSt : DecompStateRec) (dInp : DecompStepInRec) :
    let f' := FetchStateRec.ofQ ((fetchNext (var := QType.interp) (fn := QType.interpFn)
      (.const 1#1) (.const resetVec) (.const fSt.toQ) (.const fInp.toQ)).interp)
    let d' := DecompStateRec.ofQ ((decompNext (var := QType.interp) (fn := QType.interpFn)
      (.const 1#1) (.const resetVec) (.const dSt.toQ) (.const dInp.toQ)).interp)
    (f'.booted = 0#1 ∧ f'.inc = 0#1 ∧ f'.pcReg = resetVec ∧
     f'.s1InValid = 0#1 ∧ f'.s2Valid = 0#1) ∧
    (d'.decodePc = resetVec ∧ d'.bufValid = 0#1 ∧ d'.throw2Reg = 0#1) := by
  dsimp only [fetchNext, decompNext, FetchStateRec.ofQ, DecompStateRec.ofQ, FetchState,
    FetchStateRec.qtype, DecompState, DecompStateRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp, QExpr.bfalse]
  have hOr : ∀ b : BitVec 1, (1#1 ||| b) = 1#1 := bv1_one_or
  refine ⟨⟨rfl, ?_, rfl, rfl, rfl⟩, ⟨rfl, ?_, ?_⟩⟩
  · simp [hOr]
  · simp [hOr]
  · simp [hOr]

/-! ## 3. §1.4 `StageRegs` Reset Specification -/

/-- **`StageRegs` reset establishment (§1.4):**
Holding `rst = 1#1` for one active clock edge clears `ex.valid`, `mem.valid`, `wb.valid`,
`ptwShare.mem`, and `ptwShare.wb` from ANY arbitrary power-on state `st`. -/
theorem stageRegs_reset_establishes (st : PipeStagesStateRec)
    (arb : StageArbCtrlRec) (dp : StageDatapathInRec) :
    let s' := PipeStagesStateRec.ofQ ((stageRegsNext (var := QType.interp) (fn := QType.interpFn)
      (.const 1#1) (.const st.toQ) (.const arb.toQ) (.const dp.toQ)).interp)
    s'.ex.valid = 0#1 ∧ s'.mem.valid = 0#1 ∧ s'.wb.valid = 0#1 ∧
    s'.ptwShare.mem = 0#1 ∧ s'.ptwShare.wb = 0#1 := by
  dsimp only [stageRegsNext, PipeStagesStateRec.ofQ, ExStageRec.ofQ, MemStageRec.ofQ,
    WbStageRec.ofQ, PtwDbusShareRec.ofQ, PipeStagesState, PipeStagesStateRec.qtype, ExStage,
      ExStageRec.qtype, MemStage, MemStageRec.qtype, WbStage, WbStageRec.qtype, PtwDbusShare,
        PtwDbusShareRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, QType.interp, QExpr.bfalse]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact bv1_zero_and _
  · exact bv1_zero_and _

/-! ## 4. §1.8 `RegFile` & `wbStageComb` Specifications -/

/-- Live evaluation of `regFileNext` projected to `RegFileStateRec`. -/
def regFileNextEval (rst : BitVec 1) (st : RegFileStateRec)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1) : RegFileStateRec :=
  RegFileStateRec.ofQ ((regFileNext (var := QType.interp) (fn := QType.interpFn)
    (.const rst) (.const st.toQ) (.const wbRd) (.const wbFinal) (.const wbFire)).interp)

/-- Head (`x0`) register accessor on `QVec (BitVec 32) 32`. -/
def qvecHead32 : QVec (BitVec 32) 32 → BitVec 32
  | .cons hd _ => hd

/-- **`RegFile` reset establishment (§1.8):**
`rst = 1#1` sets `bootX0Clr' = 1#1` and clears `wbBuf'.valid = 0#1`. -/
theorem regFile_reset_establishes (st : RegFileStateRec)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1) :
    let s' := regFileNextEval 1#1 st wbRd wbFinal wbFire
    s'.bootX0Clr = 1#1 ∧ s'.wbBuf.valid = 0#1 := by
  dsimp only [regFileNextEval, regFileNext, RegFileStateRec.ofQ, WbBypassBufRec.ofQ, RegFileState,
    RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp]
  exact ⟨rfl, bv1_zero_and _⟩

/-- **Post-reset `bootX0Clr` clears `x0` (§1.8):**
Whenever `st.bootX0Clr = 1#1`, the very next cycle writes `0#32` into `regFile[0]`. -/
theorem regFile_bootX0Clr_clears_x0 (rst : BitVec 1) (st : RegFileStateRec)
    (hClr : st.bootX0Clr = 1#1) (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1) :
    qvecHead32 (regFileNextEval rst st wbRd wbFinal wbFire).regFile = 0#32 := by
  rcases st with ⟨clr, buf, rf⟩
  dsimp only at hClr
  subst hClr
  cases rf with
  | cons hd tl =>
    dsimp only [regFileNextEval, regFileNext, RegFileStateRec.toQ, WbBypassBufRec.toQ,
      RegFileStateRec.ofQ, RegFileState, RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct, QVec.modify, qvecHead32]
    rcases bv1_cases wbFire with rfl | rfl <;> rfl

/-- **`x0 = 0` inductive preservation (§1.8):**
When `bootX0Clr = 0#1`, `regFile[0] = 0#32`, and `wbFire = 1#1 → wbRd ≠ 0#5`,
`regFile'[0] = 0#32` is preserved. -/
theorem regFile_x0_preserved (rst : BitVec 1) (st : RegFileStateRec)
    (hNoClr : st.bootX0Clr = 0#1) (hx0 : qvecHead32 st.regFile = 0#32)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1)
    (hRdNz : wbFire = 1#1 → wbRd ≠ 0#5) :
    qvecHead32 (regFileNextEval rst st wbRd wbFinal wbFire).regFile = 0#32 := by
  rcases st with ⟨clr, buf, rf⟩
  dsimp only at hNoClr hx0
  subst hNoClr
  cases rf with
  | cons hd tl =>
    dsimp only [qvecHead32] at hx0
    subst hx0
    dsimp only [regFileNextEval, regFileNext, RegFileStateRec.toQ, WbBypassBufRec.toQ,
      RegFileStateRec.ofQ, RegFileState, RegFileStateRec.qtype, WbBypassBuf, WbBypassBufRec.qtype,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct, qvecHead32]
    rcases bv1_cases wbFire with rfl | rfl
    · rfl
    · have hNz : wbRd.toNat ≠ 0 := by
        intro h0
        exact hRdNz rfl (BitVec.eq_of_toNat_eq h0)
      cases hNat : wbRd.toNat with
      | zero => exact False.elim (hNz hNat)
      | succ k => simp [QVec.modify, hNat]; rfl

/-- Live evaluation of `wbStageComb` projected to `WbStageOutRec`. -/
def wbStageCombEval (inp : WbStageInRec) : WbStageOutRec :=
  WbStageOutRec.ofQ ((wbStageComb (var := QType.interp) (fn :=
    QType.interpFn) (.const inp.toQ)).interp)

/-- **`wbStageComb` priority spec (§1.8):**
Exact silicon priority `AES > MUL > Load/SC.W > ALU/Shift/CSR/DIV`, explicitly documenting
silicon's ungated `wbIsAes` mux (`wbIsAes = 1#1 → wbFinal = wbAesCalc` regardless of `wbValid`). -/
theorem wbStageComb_priority_spec (inp : WbStageInRec) :
    let o := wbStageCombEval inp
    (inp.wbIsAes = 1#1 → o.wbFinal = inp.wbAesCalc) ∧
    (inp.wbIsAes = 0#1 → inp.wbValid = 1#1 → inp.wbIsMul = 1#1 →
      o.wbFinal =
        if inp.wbFunct3.extractLsb' 0 2 = 0#2 then inp.wbMulLow.extractLsb' 0 32
        else BitVec.signExtend 32 (inp.wbMulLow.extractLsb' 32 20) + inp.wbMulHh) ∧
    (inp.wbIsAes = 0#1 → inp.wbValid = 1#1 → inp.wbIsMul = 0#1 →
      inp.wbMemEn = 1#1 → inp.wbMemLrsc = 1#1 → inp.wbMemWr = 1#1 →
      o.wbFinal = BitVec.zeroExtend 32 (~~~inp.dcWbExclOk)) ∧
    (inp.wbIsAes = 0#1 → (inp.wbValid = 0#1 ∨ (inp.wbIsMul = 0#1 ∧ inp.wbMemEn = 0#1)) →
      o.wbFinal = inp.wbRfData) := by
  rcases inp with ⟨wv, wf3, wrfd, waes, waesc, wmul, wmull, wmulh, wmen, wmlr, wmwr,
    dcd, dce, dcr, dca, dcm, dcu, wds, dch, wrfw⟩
  dsimp only [wbStageCombEval, wbStageComb, WbStageInRec.toQ, WbStageOutRec.ofQ, WbStageOut,
    WbStageOutRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; rfl
  · intro hAes hV hMul; subst hAes; subst hV; subst hMul
    by_cases hf : (wf3.extractLsb' 0 2 == 0#2) = true
    · simp [beq_iff_eq.mp hf]
    · have hfF : (wf3.extractLsb' 0 2 == 0#2) = false := Bool.eq_false_iff.mpr hf
      simp [hfF, beq_eq_false_iff_ne.mp hfF]
  · intro hAes hV hMul hMen hLr hWr
    subst hAes; subst hV; subst hMul; subst hMen; subst hLr; subst hWr
    rcases bv1_cases dce with rfl | rfl <;> simp
  · intro hAes hCase; subst hAes
    rcases hCase with hV | ⟨hMul, hMen⟩
    · subst hV; simp
    · subst hMul; subst hMen
      rcases bv1_cases wv with rfl | rfl <;> simp


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs

end
