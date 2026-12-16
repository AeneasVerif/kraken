/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.CTByteSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Core Constant-Time Refinement (`Kraken.RISCV.CT` → Live RTL)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefines`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) CT-2 Core
connection linking `Kraken.RISCV.CT` (`ByteIsConstantTimeAt`, `byteStepCT`,
`byteStepsCT_lockstep_deltas`, `CtProfile.zkt`, `CtProfile.bao1x`) directly to live Bao1x RTL
(`coreBusStep_pubStateEq_lockstep`, `CoreTimingObs`, `coreTimingTrace`) on BOTH:
- `CoreBusStep` (`Core.stepCpuAclk`, 4,213 FF), and
- 3-clock-domain `VexCoreBusStep` (`Core.qVexRiscvCore`, 4,625 FF).

## Main Theorems
1. **`bao1xCore_ct_lockstep_of_kraken`:** Simultaneous cycle-by-cycle lockstep induction across
   two live `CoreBusStep` traces from `Bao1xCleanCoreEntry` + `ICacheNoTagError` + `CorePubStateEq`
   with arbitrarily different secret registers & `extMem`, proving exact cycle equality `t₁ = t₂`,
   cycle-by-cycle `CorePubStateEq`, bit-exact `coreTimingTrace₁ = coreTimingTrace₂`, and
   `funcPost` on both final hardware states.
2. **`bao1xCore_ct_refines_kraken_zkt` & `bao1xVexCore_ct_refines_kraken_zkt`:** Single-copy
   `ct.pdf` public hardware timing predictors (`hwCycles`, `hwObs`) + two-run hardware timing
   noninterference (`t₁ = t₂ ∧ coreTimingTrace₁ = coreTimingTrace₂`) on `CoreBusStep` and
   `VexCoreBusStep`.
3. **`bao1xVexCore_ct_joint_lockstep`:** Joint-induction CT lockstep driver parameterized by
   `Bao1xProgGuardPolicy` (ZERO `CoreStepGuard`, ZERO `PipeGhost`, ZERO `hNoEbreakAll`) for CT-3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

/-! ## 1. Hardware Auxiliary Invariants & Lockstep Helpers -/

/-- Pipeline bare-M-mode `Ex` control invariant required by `coreBusStep_pubStateEq_lockstep`. -/
@[expose] def ExBareInv (s : CoreBridge.CoreWithRams) : Prop :=
  let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
  ex.valid = 1#1 →
    ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
    (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ)

/-- `FullCoreInv` directly implies the `Mem`-stage bare-M-mode condition of
`coreBusStep_pubStateEq_lockstep`. -/
theorem memBare_of_fullCoreInv {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g) :
    let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
      mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
      mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ := by
  dsimp only
  intro hV hM
  obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hV)
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  have hSt := hMs.stageMatch
  have hM1 : m.ctrl.memEn = 1#1 := hSt.2.2.2.2.2.2.1.symm.trans hM
  have hDecP := (rv32Decode_bareMMode_props m.inst hMs.execMatch.1).2.2.2.1 hM1
  refine ⟨hSt.2.2.2.2.2.2.2.2.2.2.2.1,
    hSt.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDecP.2.1,
    hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg ShiftCtrl.toQ hDecP.2.2.2.2.1)⟩

/-- Two-run speculative / post-return `Ex`-stage leakage agreement: whenever `ex` is valid on a
speculative shadow (`mem.valid = 1 ∧ mem.branchDo = 1`), behind a `mem` already at `ra`, or outside
`img`, its `Ex`-stage effective memory address (on `memEn = 1`) and branch decision/target (on
`branchCtrl ≠ inc`) agree across the two runs. -/
@[expose] def SpecExLeakAgree (img : ByteArray) (baseAddr ra : BitVec 32)
    (s₁ s₂ : CoreBridge.CoreWithRams) : Prop :=
  let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
  let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
  let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
  ex₁.valid = 1#1 →
    ((mem₁.valid = 1#1 ∧ (mem₁.branchDo = 1#1 ∨ mem₁.pc = ra)) ∨
      ¬ AddrInRange baseAddr img.size ex₁.pc) →
    let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
      ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
      ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
    let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
      ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
      ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
    let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
      ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
      ex₁.inst.extractLsb' 7 25, src₁, ())
    let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
      ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
      ex₂.inst.extractLsb' 7 25, src₂, ())
    (ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
    (ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1))

/-- Single-run sufficient condition for `SpecExLeakAgree`: any speculative or post-return `Ex`
instruction is non-memory and non-branch (e.g., `nopPad16` or ALU ops). -/
@[expose] def SpecExCtSafe (img : ByteArray) (baseAddr ra : BitVec 32)
    (s : CoreBridge.CoreWithRams) : Prop :=
  let stg := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
  stg.ex.valid = 1#1 →
    ((stg.mem.valid = 1#1 ∧ (stg.mem.branchDo = 1#1 ∨ stg.mem.pc = ra)) ∨
      ¬ AddrInRange baseAddr img.size stg.ex.pc) →
    stg.ex.ctrl.mem.wb.memEn = 0#1 ∧ stg.ex.ctrl.branchCtrl = BranchCtrl.inc.toQ

theorem specExLeakAgree_of_ctSafe {img : ByteArray} {baseAddr ra : BitVec 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} (h : SpecExCtSafe img baseAddr ra s₁) :
    SpecExLeakAgree img baseAddr ra s₁ s₂ := by
  intro hV hCond
  obtain ⟨hMem0, hBrInc⟩ := h hV hCond
  exact ⟨fun hMem1 => absurd (hMem0.symm.trans hMem1) (by decide), fun hNe => absurd hBrInc hNe⟩

/-- Public Moore-output equivalence on idle `DebugAclkState` (excludes secret-latched
`plugin.busReadDataReg`). -/
@[expose] def DebugMoorePubEq (d₁ d₂ : Debug.DebugAclkState.interp) : Prop :=
  d₁.1.1 = d₂.1.1 ∧
  d₁.1.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
  d₂.1.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
  d₁.2.1 = d₂.2.1 ∧
  d₁.2.2.1.2.1 = d₂.2.2.1.2.1 ∧
  d₁.2.2.2.1 = d₂.2.2.2.1

private theorem debugMoorePubEq_of_eq {d₁ d₂ : Debug.DebugAclkState.interp}
    (h : d₁ = d₂) (hCmd0 : qget(d₁.plugin.busCmdFireReg) = 0#1) :
    DebugMoorePubEq d₁ d₂ := by
  subst h
  exact ⟨rfl, hCmd0, hCmd0, rfl, rfl, rfl⟩

private theorem debugAclkMooreOut_eval_eq (d : Debug.DebugAclkState.interp) :
    Debug.debugAclkMooreOut.eval d =
      ((d.1.2.2.1, d.1.2.2.2.1, d.1.2.2.2.2.1, d.1.2.2.2.2.2.1,
        d.1.2.2.2.2.2.2.2.2.2.2.1, ()),
       d.1.1,
       d.2.2.2.1,
       (d.2.1.1.extractLsb' 2 6, d.2.1.1.extractLsb' 32 32, d.2.1.1.extractLsb' 64 1,
        d.2.1.2.2.2.1 &&& BitVec.ofBool (d.2.1.2.1 == 0#8), ()),
       d.1.2.2.2.2.2.2.2.2.2.1,
       d.2.2.1.2.1, ()) := by
  rcases d with ⟨⟨bps, bd, dU, dEb, gm, hIt, hBr, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
                 ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩, ⟨f, rsp, ⟨⟩⟩, inj, ⟨⟩⟩
  rfl

theorem debugAclkMooreOut_eq_of_pubEq {d₁ d₂ : Debug.DebugAclkState.interp}
    (hIdle₁ : DebugAclkIdle d₁) (hIdle₂ : DebugAclkIdle d₂) (hPub : DebugMoorePubEq d₁ d₂) :
    Debug.debugAclkMooreOut.eval d₁ = Debug.debugAclkMooreOut.eval d₂ := by
  rw [debugAclkMooreOut_eval_eq d₁, debugAclkMooreOut_eval_eq d₂]
  rcases hIdle₁ with ⟨⟨_, hdU1, hdEb1, hgm1, hhIt1, _, hrItN1, hsIt1⟩, _, _, _⟩
  rcases hIdle₂ with ⟨⟨_, hdU2, hdEb2, hgm2, hhIt2, _, hrItN2, hsIt2⟩, _, _, _⟩
  rcases hPub with ⟨hBps, _, _, hSys, hRsp, hInj⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  rw [hdU1, hdEb1, hgm1, hhIt1, hrItN1, hsIt1, hdU2, hdEb2, hgm2, hhIt2, hrItN2, hsIt2,
    hBps, hSys, hRsp, hInj]

private theorem stepDebugPluginBody_bps_indep
    (dbgRst : BitVec 1) (fsm : BitVec 3) (stepInh : BitVec 1)
    (c₁ c₂ : Debug.DebugCoreTapIn.interp) (wr : Debug.DbgWrite.interp)
    (hWrBp : wr.2.2.1 = 0#1)
    (bps : (HwBreakpointRec.qtype.array 4).interp)
    (bd₁ bd₂ : BitVec 32) (dU₁ dEb₁ gm₁ hIt₁ hBr₁ pB₁ rIt₁ rItN₁ sIt₁ cF₁ rLo₁ : BitVec 1)
    (dU₂ dEb₂ gm₂ hIt₂ hBr₂ pB₂ rIt₂ rItN₂ sIt₂ cF₂ rLo₂ : BitVec 1) :
    (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const fsm) (.const stepInh) (.const c₁) (.const wr)
      (.const (bps, bd₁, dU₁, dEb₁, gm₁, hIt₁, hBr₁, pB₁, rIt₁, rItN₁, sIt₁,
        cF₁, rLo₁, ()))).interp.1.1 =
    (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const fsm) (.const stepInh) (.const c₂) (.const wr)
      (.const (bps, bd₂, dU₂, dEb₂, gm₂, hIt₂, hBr₂, pB₂, rIt₂, rItN₂, sIt₂,
        cF₂, rLo₂, ()))).interp.1.1 := by
  cases bps with | cons bp0 tl1 => cases tl1 with | cons bp1 tl2 =>
  cases tl2 with | cons bp2 tl3 => cases tl3 with | cons bp3 tl4 => cases tl4 with | nil =>
  rcases bp0 with ⟨v0, p0, ⟨⟩⟩; rcases bp1 with ⟨v1, p1, ⟨⟩⟩
  rcases bp2 with ⟨v2, p2, ⟨⟩⟩; rcases bp3 with ⟨v3, p3, ⟨⟩⟩
  rcases wr with ⟨w1, w2, w3, w4, w5, w6, w7, w8, ⟨⟩⟩
  dsimp only at hWrBp; subst hWrBp
  change QVec.cons _ (QVec.cons _ (QVec.cons _ (QVec.cons _ QVec.nil))) =
         QVec.cons _ (QVec.cons _ (QVec.cons _ (QVec.cons _ QVec.nil)))
  rfl

private theorem stepDebugAclk_sysDbg_eq
    (dbgRst : BitVec 1) (m2sP₁ m2sP₂ : Debug.JtagCmdPayload.interp) (rdy₁ rdy₂ : BitVec 1)
    (dSh : BitVec 67) (hSh : BitVec 8) (cnt : BitVec 3) (hLd : BitVec 1) :
    (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const (0#1, m2sP₁, ())) (.const rdy₁)
      (.const (dSh, hSh, cnt, 0#1, hLd, ()))).interp =
    (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const (0#1, m2sP₂, ())) (.const rdy₂)
      (.const (dSh, hSh, cnt, 0#1, hLd, ()))).interp := by
  refine Prod.ext (by change (if (0#1 &&& hLd) != 0#1 then _ else dSh) =
      (if (0#1 &&& hLd) != 0#1 then _ else dSh); simp)
    (Prod.ext (by change (if (0#1 &&& BitVec.ofBool (hLd == 0#1)) != 0#1 then _ else hSh) =
      (if (0#1 &&& BitVec.ofBool (hLd == 0#1)) != 0#1 then _ else hSh); simp)
    (Prod.ext (by change (if dbgRst != 0#1 then 0#3 else
        if (0#1 &&& (BitVec.ofBool (hLd == 0#1) ||| m2sP₁.1)) != 0#1 then
          (if m2sP₁.1 != 0#1 then 0#3 else BitVec.add cnt 1#3) else cnt) =
      (if dbgRst != 0#1 then 0#3 else
        if (0#1 &&& (BitVec.ofBool (hLd == 0#1) ||| m2sP₂.1)) != 0#1 then
          (if m2sP₂.1 != 0#1 then 0#3 else BitVec.add cnt 1#3) else cnt); simp)
    (Prod.ext (by
      change (BitVec.ofBool (dbgRst == 0#1) &&&
        (BitVec.ofBool ((hLd &&& (0#1 &&& _)) == 0#1) &&& ((0#1 &&& m2sP₁.1) ||| 0#1))) =
      (BitVec.ofBool (dbgRst == 0#1) &&&
        (BitVec.ofBool ((hLd &&& (0#1 &&& _)) == 0#1) &&& ((0#1 &&& m2sP₂.1) ||| 0#1)))
      simp only [bv1_zero_and, bv1_and_zero, bv1_zero_or])
    (Prod.ext (by
      change (BitVec.ofBool (dbgRst == 0#1) &&&
        (BitVec.ofBool ((hLd &&& (0#1 &&& _)) == 0#1) &&&
          ((0#1 &&& (BitVec.ofBool (cnt == 7#3) ||| m2sP₁.1)) ||| hLd))) =
      (BitVec.ofBool (dbgRst == 0#1) &&&
        (BitVec.ofBool ((hLd &&& (0#1 &&& _)) == 0#1) &&&
          ((0#1 &&& (BitVec.ofBool (cnt == 7#3) ||| m2sP₂.1)) ||| hLd)))
      simp only [bv1_zero_and, bv1_and_zero, bv1_zero_or]) (Subsingleton.elim _ _)))))

private theorem stepDebugAclk_inject_eq
    (rst dbgRst ds₁ ds₂ df₁ df₂ : BitVec 1) (dSh : BitVec 67) (inj₁ inj₂ : BitVec 32) :
    (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
      (.const rst) (.const dbgRst) (.const 0#1) (.const (BitVec.extractLsb' 32 32 dSh))
      (.const 0#1) (.const ds₁) (.const df₁) (.const (0#3, 0#1, inj₁, ()))).interp =
    (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
      (.const rst) (.const dbgRst) (.const 0#1) (.const (BitVec.extractLsb' 32 32 dSh))
      (.const 0#1) (.const ds₂) (.const df₂) (.const (0#3, 0#1, inj₂, ()))).interp := by
  refine Prod.ext (by
      change (if rst != 0#1 then 0#3 else
          if 0#3 == 0#3 then (if (0#1 : BitVec 1) != 0#1 then 1#3 else 0#3)
          else if 0#3 == 1#3 then 2#3 else if 0#3 == 2#3 then 3#3
          else if 0#3 == 3#3 then (if BitVec.ofBool (ds₁ == 0#1) != 0#1 then 4#3 else 3#3)
          else if 0#3 == 4#3 then 0#3 else if 0#3 == 5#3 then 5#3
          else if 0#3 == 6#3 then 6#3 else if 0#3 == 7#3 then 7#3 else 0#3) =
        (if rst != 0#1 then 0#3 else
          if 0#3 == 0#3 then (if (0#1 : BitVec 1) != 0#1 then 1#3 else 0#3)
          else if 0#3 == 1#3 then 2#3 else if 0#3 == 2#3 then 3#3
          else if 0#3 == 3#3 then (if BitVec.ofBool (ds₂ == 0#1) != 0#1 then 4#3 else 3#3)
          else if 0#3 == 4#3 then 0#3 else if 0#3 == 5#3 then 5#3
          else if 0#3 == 6#3 then 6#3 else if 0#3 == 7#3 then 7#3 else 0#3)
      simp)
    (Prod.ext (by change (BitVec.ofBool (dbgRst == 0#1) &&& (0#1 &&& df₁)) =
        (BitVec.ofBool (dbgRst == 0#1) &&& (0#1 &&& df₂)); simp)
      (Prod.ext rfl (Subsingleton.elim _ _)))

private theorem stepDebugAclk_rsp_eq
    (dbgRst : BitVec 1) (sT₁ sT₂ : BitVec 1) (sD₁ sD₂ : Debug.JtagCmdPayload.interp)
    (m2sP₁ m2sP₂ : Debug.JtagCmdPayload.interp) (rv re : BitVec 1) (rd : BitVec 32)
    (d₁ d₂ : BitVec 32) :
    (Debug.stepJtagBridgeAclkBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const (sT₁, sD₁, ())) (.const (0#1, d₁, ()))
      (.const ((sT₁, sT₁, sT₁, 0#1, m2sP₁, ()), (rv, re, rd, ()), ()))).interp.2.1 =
    (Debug.stepJtagBridgeAclkBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst) (.const (sT₂, sD₂, ())) (.const (0#1, d₂, ()))
      (.const ((sT₂, sT₂, sT₂, 0#1, m2sP₂, ()), (rv, re, rd, ()), ()))).interp.2.1 := by
  change (0#1 ||| (rv &&& BitVec.ofBool (0#1 == 0#1)),
          if (0#1 : BitVec 1) != 0#1 then 0#1 else re,
          if (0#1 : BitVec 1) != 0#1 then d₁ else rd, ()) =
         (0#1 ||| (rv &&& BitVec.ofBool (0#1 == 0#1)),
          if (0#1 : BitVec 1) != 0#1 then 0#1 else re,
          if (0#1 : BitVec 1) != 0#1 then d₂ else rd, ())
  simp

private theorem stepDebugAclk_preserves_debugMoorePubEq_aux
    (rst1 dbgRst1 : BitVec 1) (bps1 : (HwBreakpointRec.qtype.array 4).interp)
    (bd1 bd2 : BitVec 32) (hBr1 pB1 rLo1 hBr2 pB2 rLo2 : BitVec 1)
    (dSh1 : BitVec 67) (hSh1 : BitVec 8) (cnt1 : BitVec 3) (hLd1 : BitVec 1)
    (sT1 sT2 : BitVec 1) (sD1 sD2 m2sP1 m2sP2 : Debug.JtagCmdPayload.interp)
    (rv re : BitVec 1) (rd : BitVec 32) (injInst1 injInst2 : BitVec 32)
    (c1 c2 : Debug.DebugCoreTapIn.interp) (ds1 df1 ds2 df2 : BitVec 1) :
    DebugMoorePubEq
      (Debug.stepDebugAclk.eval
        (((bps1, bd1, 0#1, 0#1, 0#1, 0#1, hBr1, pB1, 0#1, 0#1, 0#1, 0#1, rLo1, ()),
          (dSh1, hSh1, cnt1, 0#1, hLd1, ()),
          ((sT1, sT1, sT1, 0#1, m2sP1, ()), (rv, re, rd, ()), ()),
          (0#3, 0#1, injInst1, ()), ()),
         (rst1, dbgRst1, (sT1, sD1, ()), c1, ds1, df1, ()))).1
      (Debug.stepDebugAclk.eval
        (((bps1, bd2, 0#1, 0#1, 0#1, 0#1, hBr2, pB2, 0#1, 0#1, 0#1, 0#1, rLo2, ()),
          (dSh1, hSh1, cnt1, 0#1, hLd1, ()),
          ((sT2, sT2, sT2, 0#1, m2sP2, ()), (rv, re, rd, ()), ()),
          (0#3, 0#1, injInst2, ()), ()),
         (rst1, dbgRst1, (sT2, sD2, ()), c2, ds2, df2, ()))).1 := by
  let busCmd : Debug.DebugBusCmd.interp :=
    (BitVec.extractLsb' 2 6 dSh1, BitVec.extractLsb' 32 32 dSh1, BitVec.extractLsb' 64 1 dSh1,
     0#1 &&& BitVec.ofBool (hSh1 == 0#8), ())
  let wr : Debug.DbgWrite.interp :=
    (Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn) (.const busCmd)).interp
  have hWrV : wr.2.2.2.2.2.1 = 0#1 := by
    change 0#1 &&& BitVec.ofBool (hSh1 == 0#8) = 0#1; simp
  have hWrInj : wr.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh1 == 0#8)) &&& BitVec.extractLsb' 64 1 dSh1) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 6 dSh1 == 1#6) = 0#1; simp
  have hWrBp : wr.2.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh1 == 0#8)) &&& BitVec.extractLsb' 64 1 dSh1) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 4 (BitVec.extractLsb' 2 6 dSh1) == 4#4) = 0#1; simp
  refine ⟨stepDebugPluginBody_bps_indep dbgRst1 Debug.InjectFsm.idle.toQ 0#1 c1 c2 wr hWrBp bps1
      bd1 bd2 0#1 0#1 0#1 0#1 hBr1 pB1 0#1 0#1 0#1 0#1 rLo1
      0#1 0#1 0#1 0#1 hBr2 pB2 0#1 0#1 0#1 0#1 rLo2, ?_, ?_, ?_, ?_, ?_⟩
  · change BitVec.ofBool (dbgRst1 == 0#1) &&& (wr.2.2.2.2.2.1 &&&
      (BitVec.ofBool (wr.2.1 == 0#1) ||| BitVec.ofBool ((0#3 : BitVec 3) == 4#3))) = 0#1
    rw [hWrV]; simp
  · change BitVec.ofBool (dbgRst1 == 0#1) &&& (wr.2.2.2.2.2.1 &&&
      (BitVec.ofBool (wr.2.1 == 0#1) ||| BitVec.ofBool ((0#3 : BitVec 3) == 4#3))) = 0#1
    rw [hWrV]; simp
  · let dp1 := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst1) (.const Debug.InjectFsm.idle.toQ) (.const 0#1) (.const c1) (.const wr)
      (.const (bps1, bd1, 0#1, 0#1, 0#1, 0#1, hBr1, pB1, 0#1, 0#1, 0#1, 0#1, rLo1, ()))).interp
    let dp2 := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst1) (.const Debug.InjectFsm.idle.toQ) (.const 0#1) (.const c2) (.const wr)
      (.const (bps1, bd2, 0#1, 0#1, 0#1, 0#1, hBr2, pB2, 0#1, 0#1, 0#1, 0#1, rLo2, ()))).interp
    exact stepDebugAclk_sysDbg_eq dbgRst1 m2sP1 m2sP2 dp1.2.1 dp2.2.1 dSh1 hSh1 cnt1 hLd1
  · let dp1 := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst1) (.const Debug.InjectFsm.idle.toQ) (.const 0#1) (.const c1) (.const wr)
      (.const (bps1, bd1, 0#1, 0#1, 0#1, 0#1, hBr1, pB1, 0#1, 0#1, 0#1, 0#1, rLo1, ()))).interp
    let dp2 := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.const dbgRst1) (.const Debug.InjectFsm.idle.toQ) (.const 0#1) (.const c2) (.const wr)
      (.const (bps1, bd2, 0#1, 0#1, 0#1, 0#1, hBr2, pB2, 0#1, 0#1, 0#1, 0#1, rLo2, ()))).interp
    exact stepDebugAclk_rsp_eq dbgRst1 sT1 sT2 sD1 sD2 m2sP1 m2sP2 rv re rd dp1.2.2.2.1 dp2.2.2.2.1
  · change (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
        (.const rst1) (.const dbgRst1) (.const wr.2.1) (.const (BitVec.extractLsb' 32 32 dSh1))
        (.const 0#1) (.const ds1) (.const df1) (.const (0#3, 0#1, injInst1, ()))).interp =
      (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
        (.const rst1) (.const dbgRst1) (.const wr.2.1) (.const (BitVec.extractLsb' 32 32 dSh1))
        (.const 0#1) (.const ds2) (.const df2) (.const (0#3, 0#1, injInst2, ()))).interp
    rw [hWrInj]
    exact stepDebugAclk_inject_eq rst1 dbgRst1 ds1 ds2 df1 df2 dSh1 injInst1 injInst2

theorem stepDebugAclk_preserves_debugMoorePubEq
    {d₁ d₂ : Debug.DebugAclkState.interp} {i₁ i₂ : Debug.DebugAclkIn.interp}
    (hIdle₁ : DebugAclkIdle d₁) (hIdle₂ : DebugAclkIdle d₂)
    (hPub : DebugMoorePubEq d₁ d₂)
    (hRst : i₁.1 = i₂.1) (hDbgRst : i₁.2.1 = i₂.2.1)
    (hFcc₁ : i₁.2.2.1.1 = d₁.2.2.1.1.1) (hFcc₂ : i₂.2.2.1.1 = d₂.2.2.1.1.1) :
    DebugMoorePubEq
      (Debug.stepDebugAclk.eval (d₁, i₁)).1
      (Debug.stepDebugAclk.eval (d₂, i₂)).1 := by
  rcases d₁ with ⟨⟨bps1, bd1, dU1, dEb1, gm1, hIt1, hBr1, pB1, rIt1, rItN1, sIt1, cF1, rLo1, ⟨⟩⟩,
                  ⟨dSh1, hSh1, cnt1, dLd1, hLd1, ⟨⟩⟩,
                  ⟨⟨b0_1, b1_1, hit1, m2sV1, m2sP1, ⟨⟩⟩, ⟨rv1, re1, rd1, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨fsm1, stepInh1, injInst1, ⟨⟩⟩, ⟨⟩⟩
  rcases d₂ with ⟨⟨bps2, bd2, dU2, dEb2, gm2, hIt2, hBr2, pB2, rIt2, rItN2, sIt2, cF2, rLo2, ⟨⟩⟩,
                  ⟨dSh2, hSh2, cnt2, dLd2, hLd2, ⟨⟩⟩,
                  ⟨⟨b0_2, b1_2, hit2, m2sV2, m2sP2, ⟨⟩⟩, rsp2, ⟨⟩⟩,
                  ⟨fsm2, stepInh2, injInst2, ⟨⟩⟩, ⟨⟩⟩
  rcases i₁ with ⟨rst1, dbgRst1, ⟨sT1, sD1, ⟨⟩⟩, c1, ds1, df1, ⟨⟩⟩
  rcases i₂ with ⟨rst2, dbgRst2, ⟨sT2, sD2, ⟨⟩⟩, c2, ds2, df2, ⟨⟩⟩
  rcases hIdle₁ with ⟨⟨_, hdU1, hdEb1, hgm1, hhIt1, hrIt1, hrItN1, hsIt1⟩,
                      hdLd1, ⟨hb01_1, hb1h_1, hm2s1⟩, ⟨hfsm1, hsi1⟩⟩
  rcases hIdle₂ with ⟨⟨_, hdU2, hdEb2, hgm2, hhIt2, hrIt2, hrItN2, hsIt2⟩,
                      hdLd2, ⟨hb01_2, hb1h_2, hm2s2⟩, ⟨hfsm2, hsi2⟩⟩
  rcases hPub with ⟨hBps, hcF1, hcF2, hSys, hRsp, _⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  rw [hdU1, hdEb1, hgm1, hhIt1, hrIt1, hrItN1, hsIt1, hdLd1, ← hb1h_1, ← hb01_1, hm2s1,
    hfsm1, hsi1, hcF1, hFcc₁, hdU2, hdEb2, hgm2, hhIt2, hrIt2, hrItN2, hsIt2, hdLd2,
    ← hb1h_2, ← hb01_2, hm2s2, hfsm2, hsi2, hcF2, hFcc₂, ← hRst, ← hDbgRst, ← hBps, ← hRsp]
  have hdSh : dSh2 = dSh1 := (congrArg Prod.fst hSys).symm
  have hhSh : hSh2 = hSh1 := (congrArg (fun x => x.2.1) hSys).symm
  have hcnt : cnt2 = cnt1 := (congrArg (fun x => x.2.2.1) hSys).symm
  have hhLd : hLd2 = hLd1 := (congrArg (fun x => x.2.2.2.2.1) hSys).symm
  rw [hdSh, hhSh, hcnt, hhLd]
  exact stepDebugAclk_preserves_debugMoorePubEq_aux rst1 dbgRst1 bps1 bd1 bd2 hBr1 pB1 rLo1
    hBr2 pB2 rLo2 dSh1 hSh1 cnt1 hLd1 b0_1 b0_2 sD1 sD2 m2sP1 m2sP2 rv1 re1 rd1
    injInst1 injInst2 c1 c2 ds1 df1 ds2 df2

/-- `absPc` depends only on public `(stages, decomp, csrTrap)` projections. -/
private theorem absPc_eq_of_stages_decomp_csr
    {c₁ c₂ : Core.CpuAclkState.interp}
    (hS : StageRegsPubEq (cpuStages c₁) (cpuStages c₂))
    (hDec : cpuDecomp c₁ = cpuDecomp c₂)
    (hCsr : cpuCsrTrap c₁ = cpuCsrTrap c₂) :
    absPc c₁ = absPc c₂ := by
  unfold absPc
  apply congrArg absPcFromPipe
  unfold pipePcSnapshotOf
  have hDecP : qget(c₁.decomp.decodePc) = qget(c₂.decomp.decodePc) := by
    change (cpuDecomp c₁).1 = (cpuDecomp c₂).1; rw [hDec]
  have hCsr' : qget(c₁.csrTrap) = qget(c₂.csrTrap) := hCsr
  have hWv : qget(c₁.stages.wb.valid) = qget(c₂.stages.wb.valid) := hS.2.2.1.1
  have hWp : qget(c₁.stages.wb.pc) = qget(c₂.stages.wb.pc) := hS.2.2.1.2.1
  have hMv : qget(c₁.stages.mem.valid) = qget(c₂.stages.mem.valid) := hS.2.1.1
  have hMp : qget(c₁.stages.mem.pc) = qget(c₂.stages.mem.pc) := hS.2.1.2.1
  have hEv : qget(c₁.stages.ex.valid) = qget(c₂.stages.ex.valid) := hS.1.1
  have hEp : qget(c₁.stages.ex.pc) = qget(c₂.stages.ex.pc) := hS.1.2.1
  have hH : qget(c₁.csrTrap.micro.excPipe.hadException) =
            qget(c₂.csrTrap.micro.excPipe.hadException) := by
    change qget((qget(c₁.csrTrap)) .micro.excPipe.hadException) =
           qget((qget(c₂.csrTrap)) .micro.excPipe.hadException); rw [hCsr']
  have hE : qget(c₁.csrTrap.micro.excPipe.excValids) =
            qget(c₂.csrTrap.micro.excPipe.excValids) := by
    change qget((qget(c₁.csrTrap)) .micro.excPipe.excValids) =
           qget((qget(c₂.csrTrap)) .micro.excPipe.excValids); rw [hCsr']
  have hL : qget(c₁.csrTrap.micro.excPipe.libPcValids) =
            qget(c₂.csrTrap.micro.excPipe.libPcValids) := by
    change qget((qget(c₁.csrTrap)) .micro.excPipe.libPcValids) =
           qget((qget(c₂.csrTrap)) .micro.excPipe.libPcValids); rw [hCsr']
  rw [hWv, hWp, hMv, hMp, hEv, hEp, hDecP, hH, hE, hL]

/-- `absPc` is a pure function of public pipeline state (`CorePubStateEq` implies equal `absPc`). -/
theorem absPc_eq_of_corePubStateEq
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEq s₁ env₁ s₂ env₂) :
    absPc s₁.1 = absPc s₂.1 :=
  absPc_eq_of_stages_decomp_csr hPub.stagesEq hPub.decompEq hPub.csrTrapEq

private theorem mmuNext_ptwRspValid_zero
    (m : Mmu.MmuState.qtype.interp)
    (hPtw0 : qget(m.ptw.state) = 0#3) (hRsp0 : qget(m.ptw.rsp.valid) = 0#1)
    (comb : Mmu.MmuLookupOut.qtype.interp)
    (hIr0 : comb.1.2.2.2.1 = 0#1) (hDr0 : comb.2.1.2.2.2.2.2.1 = 0#1)
    (late : Mmu.MmuLateIn.qtype.interp) (hDb0 : late.2.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1) :
    qget((Mmu.mmuNext.eval (0#1, (m, (comb, late)))) .ptw.rsp.valid) = 0#1 := by
  rcases m with ⟨it, dt, ⟨ps, po, v1, v0, p1, p0, ⟨rv, re, rr, rp, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases comb with ⟨⟨ia, ip, ie, ir, ipa, ⟨⟩⟩, ⟨dio, dip, daw, dar, de, dr, dpa, ⟨⟩⟩, pa, pv, ⟨⟩⟩
  rcases late with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, ⟨dbv, dbe, dbr, dbp, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hPtw0 hRsp0 hIr0 hDr0 hDb0 ⊢
  subst hPtw0 hRsp0 hIr0 hDr0 hDb0
  dsimp only [QCombModule.eval, Mmu.mmuNext, Mmu.mmuNextFns]
  repeat rw [qfns_interp_letFn]
  dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype, Mmu.MmuLateIn.qtype, Mmu.PtwRsp.qtype,
    PtwState.toQ, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse,
    QType.default, QType.defaultStruct]
  simp only [bv1_and_zero, show (0#1 == 0#1) = true by decide, bv1_ofBool_true]

/-- Bare-M-mode `CoreBusStep` preserves `qget((cpuMmu s.1) .ptw.rsp.valid) = 0#1`. -/
theorem ptwRspValid_zero_preserve
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s)
    (hRsp0 : qget((cpuMmu s.1) .ptw.rsp.valid) = 0#1)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore)) :
    qget((cpuMmu s'.1) .ptw.rsp.valid) = 0#1 := by
  let eff := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v⟩ := stepCpuAclk_ctView s.1 eff
  have hGod0 : eff.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by
    have hZ := hDbgIdle.1
    change eff.2.2.2.2.2.2.1.1 = (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ
    rw [hZ]
  have hSatp0 : v.csrEarly.2.1.1.1 = 0#1 := by
    rw [v.hW1.2.2.2.2.1]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hBare.satpBare
  have hMmuBy := mmu_bareMMode_bypass_and_ptwIdle 0#1 (cpuMmu s.1)
    (cpuMmu s.1,
      (v.csrEarly.2.1.1.1, v.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v.csrEarly.2.1.2.1,
       v.csrEarly.2.1.2.2.1, v.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s.1).1.1, (cpuCsrTrap s.1).1.2.1.1,
      eff.2.2.2.2.2.2.1.1.2.2.1, (cpuFetch s.1).2.2.1.extractLsb' 12 20,
      (cpuStages s.1).2.2.2.1.1, (cpuDCache s.1).1.1.1,
      (cpuStages s.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) v.mmuLateIn rfl hSatp0 hBare.ptwIdle
  have hCpu : s'.1 = (cpuAclkStepFn s.1 eff).1 := hStep.1.1
  have hMmuEq : cpuMmu s'.1 = Mmu.mmuNext.eval (0#1, (cpuMmu s.1, (v.mmuComb, v.mmuLateIn))) := by
    rw [hCpu, v.hW4PrivMem.2.2.1, show eff.1 = 0#1 from hNoRst]
  rw [hMmuEq]
  refine mmuNext_ptwRspValid_zero (cpuMmu s.1) hBare.ptwIdle hRsp0 v.mmuComb
    (by rw [v.hW1.2.2.2.2.2]; exact hMmuBy.2.2.2.1)
    (by rw [v.hW1.2.2.2.2.2]; exact hMmuBy.2.2.2.2.2.2.1) v.mmuLateIn
    (v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBare.ptwShareZero.2)

/-- `ExBareInv` holds trivially at `Bao1xCleanCoreEntry` (`ex.valid = 0`). -/
theorem exBareInv_of_cleanEntry {img : ByteArray} {baseAddr pc0 : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0) :
    ExBareInv s :=
  fun hV => absurd (hClean.exInvalid.symm.trans hV) (by decide)

private theorem stageRegsNext_preserves_exBareInv
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hInv :
      let ex := (StageRegs.PipeStagesStateRec.ofQ st).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hDecOk : arb.1 = 1#1 →
      let c := StageRegs.ExCtrlRec.ofQ dp.2.2.2.1
      c.mem.isCsr = 0#1 ∧ c.memMgmt = 0#1 ∧
      (c.mem.wb.memEn = 1#1 → c.aluCtrl = AluCtrl.addSub.toQ)) :
    let ex' := (StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1).ex
    ex'.valid = 1#1 →
      ex'.ctrl.mem.isCsr = 0#1 ∧ ex'.ctrl.memMgmt = 0#1 ∧
      (ex'.ctrl.mem.wb.memEn = 1#1 → ex'.ctrl.aluCtrl = AluCtrl.addSub.toQ) := by
  rcases st with ⟨⟨exV, exPc, exIns, exRvc, exC, exRs1, exRs2, ⟨⟩⟩, mem, wb, ptw, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with
    ⟨dPc, dIns, dRvc, dC, dRs1, dRs2, aOut, bDo, bHi, shR, stD, mRf, fDp, pAdr, dcR, mCl, ⟨⟩⟩
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ] at hInv hDecOk
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.ofQ,
    StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype,
    StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype,
    StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype,
    StageRegs.StageRegsStepIn, StageRegs.StageRegsStepInRec.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  intro hV'
  rcases bv1_cases exS with rfl | rfl
  · rcases bv1_cases dV with rfl | rfl
    · simp at hV'
    · exact hDecOk rfl
  · rcases bv1_cases exV with rfl | rfl
    · simp at hV'
    · exact hInv rfl

private theorem rvcStitcher_32bit_eq (dPc : BitVec 32) (bD : BitVec 16) (t2 rPc : BitVec 1)
    (fd injI : BitVec 32) (stI : BitVec 1) (h32 : fd.extractLsb' 0 2 = 3#2) :
    (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
      (.var (dPc, bD, 0#1, t2, rPc, 0#1, ()))
      (.var 0#1) (.var 1#1) (.var fd) (.var 0#3) (.var injI) (.var stI)).interp.2.2.2.2.2.2.2.1 =
    fd := by
  have hRec : BitVec.cast (by decide : 16 + 16 = 32)
      (fd.extractLsb' 16 16 ++ fd.extractLsb' 0 16) = fd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h16 : i < 16
    · simp [h16]
    · simp [h16, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]
  dsimp only [Fetch.rvcStitcher, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct]
  simp only [show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    show ((0#3 : BitVec 3) == 0#3) = true by decide, bv1_ofBool_true, bv1_zero_or,
    show (1#1 == 0#1) = false by decide, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte,
    hRec, h32, beq_self_eq_true]
  rfl

private theorem exCtrl_bare_of_rv32Decode (inst : BitVec 32) (eb : BitVec 1)
    (hBare : IsBareMModeRv32imInst inst) :
    let c := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
      (.const (Decode.rv32Decode.eval inst).2.2.2.1) (.const eb)).interp
    c.mem.isCsr = 0#1 ∧ c.memMgmt = 0#1 ∧
    (c.mem.wb.memEn = 1#1 → c.aluCtrl = AluCtrl.addSub.toQ) := by
  have hProps := rv32Decode_bareMMode_props inst hBare
  have hDecEq : Decode.rv32Decode.eval inst = DecodeSpecs.rv32DecodeEval inst := rfl
  dsimp only
  rw [hDecEq]
  rcases hD : DecodeSpecs.rv32DecodeEval inst with
    ⟨_, _, _, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, ⟨⟩⟩, ⟨⟩⟩
  have hCsr : a11 = 0#1 := by
    have h := hBare.2.2.1; rw [hD] at h; exact h
  have hMgmt : a22 = 0#1 := by
    have h := hBare.2.2.2.2.2.1; rw [hD] at h; exact h
  refine ⟨hCsr, hMgmt, fun hM => ?_⟩
  have hM' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 1#1 := by
    rw [hD]; exact hM
  have hA := (hProps.2.2.2.1 hM').2.2.2.1
  rw [hD] at hA
  have hA' := congrArg AluCtrl.toQ hA
  have hRt : ∀ x : BitVec 2, (AluCtrl.ofQ x).toQ = x := fun x => by
    have h4 : ∀ y : BitVec 2, y = 0#2 ∨ y = 1#2 ∨ y = 2#2 ∨ y = 3#2 := by decide
    rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
  change a2 = AluCtrl.addSub.toQ
  dsimp only [Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ] at hA'
  rw [hRt a2] at hA'
  exact hA'

/-- `ExBareInv` is preserved across every bare-M-mode `CoreBusStep` under `decInImg`. -/
theorem exBareInv_preserve
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    (hInv : ExBareInv s)
    (hBare : CoreBareMModeInv s)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hDecBare :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData)) :
    ExBareInv s' := by
  let eff := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v⟩ := stepCpuAclk_ctView s.1 eff
  have hCpu : s'.1 = (cpuAclkStepFn s.1 eff).1 := hStep.1.1
  have hStgEq : cpuStages s'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
      (0#1, v.stgArb, v.stgDp, ())).1 := by
    rw [hCpu, v.hW4Pipe.1, show eff.1 = 0#1 from hNoRst]
  unfold ExBareInv
  rw [hStgEq]
  refine stageRegsNext_preserves_exBareInv (cpuStages s.1) v.stgArb v.stgDp hInv (fun hDV => ?_)
  have hInj0 : qget((eff.2.2.2.2.2.2.1) .inject.injectFsm) = Debug.InjectFsm.idle.toQ :=
    hDbgIdle.2.1
  have hInh0 : qget((eff.2.2.2.2.2.2.1) .inject.stepInhibit) = 0#1 := hDbgIdle.2.2
  have hDecValid1 : v.stitch.2.2.2.2.2.1 = 1#1 := by
    rw [v.hW4Pipe.2.1] at hDV; exact hDV
  have hS2Hit : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 ∧
      v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) := by
    have hSt := v.hW2.2.2.2.2.1
    have hIb := v.hW2.2.2.2.1
    have hIc := v.hW2.2.1
    have hBuf0 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).bufValid = 0#1 := hBare.decompBufZero
    have hTh0 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).throw2Reg = 0#1 := hBare.decompThrow2Zero
    have hInj0' : eff.2.2.2.2.2.2.1.2.2.1.1 = 0#3 := hInj0
    have hInh0' : eff.2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 := hInh0
    rcases hD : cpuDecomp s.1 with ⟨dPc, bD, bV, t2, rPc, th2, ⟨⟩⟩
    rw [hD] at hBuf0 hTh0 hSt
    dsimp only [Fetch.DecompStateRec.ofQ] at hBuf0 hTh0
    subst hBuf0 hTh0
    have hClean : v.ibusCls.2.2.2.1 = 1#1 := by
      rw [hSt, hInj0', hInh0'] at hDecValid1
      rcases bv1_cases v.ibusCls.2.2.2.1 with h0 | h1
      · exfalso; rw [h0] at hDecValid1
        have hZ : (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
            (Decode.rvcDecomp.body QType.interp QType.interpFn).interp
            (.var (dPc, bD, 0#1, t2, rPc, 0#1, ()))
            (.var ((cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1))
            (.var 0#1) (.var v.icRes.2.2.1) (.var 0#3)
            (.var eff.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var 0#1)).interp.2.2.2.2.2.1 = 0#1 := by
          change (BitVec.ofBool (0#1 == 0#1) &&&
            (BitVec.ofBool (0#3 == 2#3) ||| (BitVec.ofBool (0#3 == 3#3) ||| (0#1 &&& _)))) = 0#1
          simp
        rw [hZ] at hDecValid1; exact absurd hDecValid1 (by decide)
      · exact h1
    have hCleanCopy : v.ibusCls.2.2.2.1 = 1#1 := hClean
    rw [hIb] at hClean
    have hS2 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 := by
      rcases bv1_cases (cpuFetch s.1).2.2.2.2.1 with h0 | h1
      · exfalso; rw [h0] at hClean
        change (0#1 &&& _) = 1#1 at hClean; simp at hClean
      · exact h1
    have hNotMiss : v.icRes.2.2.2.1 = 0#1 := by
      rcases bv1_cases v.icRes.2.2.2.1 with h0 | h1
      · exact h0
      · exfalso; rw [h1] at hClean
        have hS2' : (cpuFetch s.1).2.2.2.2.1 = 1#1 := hS2
        rw [hS2'] at hClean
        change (1#1 &&&
          BitVec.ofBool ((1#1 &&& (_ ||| (_ ||| (1#1 ||| _)))) == 0#1)) = 1#1 at hClean
        simp only [bv1_one_or, bv1_or_one, bv1_one_and] at hClean
        exact absurd hClean (by decide)
    have hHit : qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 := by
      rw [hIc] at hNotMiss
      rcases bv1_cases qget((icDecode (cpuICache s.1)) .hitValid) with h0 | h1
      · exfalso
        rcases hIcSt : cpuICache s.1 with ⟨⟨fD, mmu, hV, hE, ⟨⟩⟩, ld, ⟨⟩⟩
        rw [hIcSt] at h0 hNotMiss
        dsimp only [icDecode, QPath.get, QType.structGetAt] at h0
        subst h0
        have hMiss1 : ∀ (fD' : BitVec 32) (mmu' : ICache.ICacheMmuLatch.interp) (hE' : BitVec 1)
            (ld' : ICache.ICacheLoaderState.interp) (pc' : BitVec 32)
            (icM : ICache.ICacheMmuLatch.interp)
            (b' : (QType.array (QType.bits 64) 4).interp)
            (t' : (QType.array (QType.bits 22) 4).interp),
            (evalQFns ICache.icacheLookupFn
              (((fD', mmu', 0#1, hE', ()), ld', ()), 0#1, pc', icM, b', t', ())).2.2.2.1 = 1#1 :=
          fun _ _ _ _ _ _ _ _ => rfl
        rw [hMiss1] at hNotMiss
        exact absurd hNotMiss (by decide)
      · exact h1
    have hFetchEq : v.icRes.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) := by
      rw [hIc]; rfl
    have hInstEq : v.stitch.2.2.2.2.2.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData) := by
      rw [hSt, hFetchEq, hInj0', hCleanCopy]
      have hRvc0 : (qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 3#2 :=
        (hDecBare hS2 hHit).1
      have hPc1 : (cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1 = 0#1 :=
        (bv32_extract01_of_extract02 _ hBare.s2PcAligned).2
      rw [hPc1]
      exact rvcStitcher_32bit_eq dPc bD t2 rPc _ _ _ hRvc0
    exact ⟨hS2, hHit, hInstEq⟩
  have hBareInst := hDecBare hS2Hit.1 hS2Hit.2.1
  have hDpEq := v.hW4Pipe.2.2.1
  have hDecEq := v.hW2.2.2.2.2.2.1
  rw [hDpEq, hDecEq, hS2Hit.2.2]
  exact exCtrl_bare_of_rv32Decode _ _ hBareInst

/-! ## 2. `byteStepDelta` Equality → Live `Ex`-Stage Hardware Leakage Agreement -/

private theorem branchUnitFn_pred_lift
    (brCtrl : BitVec 2) (pred isRvc : BitVec 1) (pcHi : BitVec 31) (instHi : BitVec 25)
    (rs1₁ rs1₂ : BitVec 32) (src₁ src₂ : AluBranchShift.SrcOut.qtype.interp)
    (hBr0 :
      let b₁ := evalQFns AluBranchShift.branchUnitFn
        (brCtrl, 0#1, isRvc, rs1₁, pcHi, instHi, src₁, ())
      let b₂ := evalQFns AluBranchShift.branchUnitFn
        (brCtrl, 0#1, isRvc, rs1₂, pcHi, instHi, src₂, ())
      b₁.1 = b₂.1 ∧ (b₁.1 = 1#1 → b₁.2.1 = b₂.2.1)) :
    let b₁ := evalQFns AluBranchShift.branchUnitFn
      (brCtrl, pred, isRvc, rs1₁, pcHi, instHi, src₁, ())
    let b₂ := evalQFns AluBranchShift.branchUnitFn
      (brCtrl, pred, isRvc, rs1₂, pcHi, instHi, src₂, ())
    b₁.1 = b₂.1 ∧ (b₁.1 = 1#1 → b₁.2.1 = b₂.2.1) := by
  rcases bv1_cases pred with rfl | rfl
  · exact hBr0
  · dsimp only [evalQFns, AluBranchShift.branchUnitFn, AluBranchShift.branchUnitCore,
      AluBranchShift.BranchUnitIn.qtype, AluBranchShift.BranchOut.qtype,
      AluBranchShift.SrcOut.qtype, BranchCtrl.toQ, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct] at hBr0 ⊢
    rcases hBr0 with ⟨hCond, hTgt⟩
    have hXor : ∀ x y : BitVec 1, x ^^^ 0#1 = y ^^^ 0#1 → x ^^^ 1#1 = y ^^^ 1#1 := by decide
    refine ⟨hXor _ _ hCond, fun _ => ?_⟩
    have h4 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
    rcases h4 brCtrl with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · simp only [show (3#2 == 3#2) = true by decide, show (1#1 != 0#1) = true by decide,
        bv1_ofBool_true, ↓reduceIte] at hTgt ⊢
      exact hTgt (by change (1#1 ^^^ 0#1) = 1#1; decide)

private def accessStartCt? : Kraken.RISCV.Effects 32 → Option Nat
  | .require_read_access span _ => some span.lower.val
  | .require_write_access span _ => some span.lower.val
  | _ => none

private theorem accessStartCt?_req_read (addr bytes : BitVec 32)
    (ok : Unit → Kraken.RISCV.Effects 32) :
    accessStartCt? (Kraken.require_access .require_read_access addr bytes ok) =
      some addr.toNat := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem accessStartCt?_req_write (addr bytes : BitVec 32)
    (ok : Unit → Kraken.RISCV.Effects 32) :
    accessStartCt? (Kraken.require_access .require_write_access addr bytes ok) =
      some addr.toNat := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem accessStartCt?_load {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32} {a : BitVec 32}
    (h : accessStartCt? (d.load addr mw ret) = some a.toNat) : a = addr := by
  unfold MachineData.load at h
  split at h
  · cases h
  · rw [accessStartCt?_req_read] at h
    exact BitVec.eq_of_toNat_eq (Option.some.inj h).symm

private theorem accessStartCt?_store {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {v : mw.type} {ret : MachineData 32 → Kraken.RISCV.Effects 32} {a : BitVec 32}
    (h : accessStartCt? (d.store addr v ret) = some a.toNat) : a = addr := by
  unfold MachineData.store at h
  split at h
  · cases h
  · rw [accessStartCt?_req_write] at h
    exact BitVec.eq_of_toNat_eq (Option.some.inj h).symm

private theorem none_ne_some {α : Type} {x : Option α} {a : α}
    (h0 : x = none) (h1 : x = some a) : False := by
  rw [h0] at h1; cases h1

private theorem accessStartCt?_ite_none {p : Prop} [Decidable p]
    {t e : Kraken.RISCV.Effects 32} {a : Nat}
    (ht : accessStartCt? t = none) (he : accessStartCt? e = none)
    (h : accessStartCt? (if p then t else e) = some a) : False := by
  split at h
  · exact none_ne_some ht h
  · exact none_ne_some he h

private theorem accessStartCt?_boolMatch_none {b : Bool} {f t : Kraken.RISCV.Effects 32} {a : Nat}
    (hf : accessStartCt? f = none) (ht : accessStartCt? t = none)
    (h : accessStartCt? (match b with | false => f | true => t) = some a) : False := by
  cases b
  · exact none_ne_some hf h
  · exact none_ne_some ht h

private theorem opInterp_accessStart_eq_of_leakEvents_eq [Kraken.Labels]
    (op : Operation) (p : Std.Rco Int64) (d₁ d₂ : MachineData 32)
    (next : MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32)
    (hNext : ∀ s, accessStartCt? (next s) = none)
    (hJmp : ∀ t s, accessStartCt? (jmp t s) = none)
    (hLeak : op.leakEvents .rv32im .bao1x p d₁ = op.leakEvents .rv32im .bao1x p d₂)
    {a₁ a₂ : BitVec 32}
    (h₁ : accessStartCt? (op.interp .rv32im p d₁ next jmp) = some a₁.toNat)
    (h₂ : accessStartCt? (op.interp .rv32im p d₂ next jmp) = some a₂.toNat) :
    a₁ = a₂ := by
  have hLd {addr₁ addr₂ : BitVec 32} {mw : MemWidth}
      {r₁ r₂ : mw.type → MachineData 32 → Kraken.RISCV.Effects 32}
      (ha₁ : accessStartCt? (d₁.load addr₁ mw r₁) = some a₁.toNat)
      (ha₂ : accessStartCt? (d₂.load addr₂ mw r₂) = some a₂.toNat)
      (he : addr₁ = addr₂) : a₁ = a₂ :=
    (accessStartCt?_load ha₁).trans (he.trans (accessStartCt?_load ha₂).symm)
  have hSt {addr₁ addr₂ : BitVec 32} {mw : MemWidth} {v₁ v₂ : mw.type}
      {r₁ r₂ : MachineData 32 → Kraken.RISCV.Effects 32}
      (ha₁ : accessStartCt? (d₁.store addr₁ v₁ r₁) = some a₁.toNat)
      (ha₂ : accessStartCt? (d₂.store addr₂ v₂ r₂) = some a₂.toNat)
      (he : addr₁ = addr₂) : a₁ = a₂ :=
    (accessStartCt?_store ha₁).trans (he.trans (accessStartCt?_store ha₂).symm)
  cases op <;> first
    | exact False.elim (none_ne_some rfl h₁)
    | exact False.elim (none_ne_some (hNext _) h₁)
    | exact False.elim (none_ne_some (hJmp _ _) h₁)
    | exact False.elim (accessStartCt?_ite_none (hJmp _ _) (hNext _) h₁)
    | exact False.elim (accessStartCt?_ite_none rfl (hJmp _ _) h₁)
    | exact False.elim (accessStartCt?_boolMatch_none rfl (hNext _) h₁)
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits] at h₁ h₂
       exact hLd h₁ h₂ (LeakEvent.load.inj (List.cons.inj hLeak).1).1)
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits] at h₁ h₂
       exact hSt h₁ h₂ (LeakEvent.store.inj (List.cons.inj hLeak).1).1)

private theorem opInterp_branchEff_eq_of_leakEvents_eq [Kraken.Labels]
    (op : Operation) (p : Std.Rco Int64) (d₁ d₂ : MachineData 32)
    (hLeak : op.leakEvents .rv32im .bao1x p d₁ = op.leakEvents .rv32im .bao1x p d₂)
    (hNotMem : match op.ctClass with
      | .memLoad _ _ | .memStore _ _ => False
      | _ => True) :
    op.interp .rv32im p d₁ (fun _ => .divide_error)
      (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7) =
    op.interp .rv32im p d₂ (fun _ => .divide_error)
      (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7) := by
  cases op <;> solve
    | exact Eq.refl Kraken.Effects.divide_error
    | exact False.elim hNotMem
    | (dsimp only [Operation.interp, MachineData.setReg, Config.rv32im, Config.bits, Xlen.bits]
       try rfl)
    | (dsimp only [Operation.leakEvents, Operation.isSilent, Operation.ctClass, Operation.isTaken,
         Operation.interp, MachineData.setReg, Config.rv32im, Config.bits, Xlen.bits,
         CtProfile.bao1x] at hLeak ⊢
       injection hLeak with hEv _
       injection hEv with hT
       rw [hT])

private def padByteZeroCt (m : Mem 32) (a : BitVec 32) : Mem 32 :=
  match m.get? a with
  | some _ => m
  | none   => m.insert a 0

private def padWordZeroCt (m : Mem 32) (wa : BitVec 32) : Mem 32 :=
  padByteZeroCt (padByteZeroCt (padByteZeroCt (padByteZeroCt m wa) (wa + 1#32)) (wa + 2#32))
    (wa + 3#32)

private theorem padByteZeroCt_sub (m : Mem 32) (a : BitVec 32) :
    ∀ k b, m.get? k = some b → (padByteZeroCt m a).get? k = some b := by
  intro k b hk; unfold padByteZeroCt
  cases hg : m.get? a with
  | some _ => exact hk
  | none =>
    have hne : a ≠ k := fun heq => by subst heq; rw [hg] at hk; cases hk
    rw [Std.ExtHashMap.get?_eq_getElem?] at hk ⊢
    change (m.insert a 0)[k]? = some b
    rw [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
    exact hk

private theorem padByteZeroCt_isSome_self (m : Mem 32) (a : BitVec 32) :
    ((padByteZeroCt m a).get? a).isSome = true := by
  unfold padByteZeroCt
  cases hg : m.get? a with
  | some _ => rw [hg]; rfl
  | none =>
    rw [Std.ExtHashMap.get?_eq_getElem?]
    change ((m.insert a 0)[a]?).isSome = true
    rw [Std.ExtHashMap.getElem?_insert_self]; rfl

private theorem padWordZeroCt_readWord32?_isSome (m : Mem 32) (wa : BitVec 32) :
    (readWord32? (padWordZeroCt m wa) wa).isSome = true := by
  have h0 : ∃ b, (padWordZeroCt m wa).get? wa = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZeroCt_isSome_self m wa)
    exact ⟨b, padByteZeroCt_sub _ (wa + 3#32) _ _
      (padByteZeroCt_sub _ (wa + 2#32) _ _ (padByteZeroCt_sub _ (wa + 1#32) _ _ hb))⟩
  have h1 : ∃ b, (padWordZeroCt m wa).get? (wa + 1#32) = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZeroCt_isSome_self _ (wa + 1#32))
    exact ⟨b, padByteZeroCt_sub _ (wa + 3#32) _ _ (padByteZeroCt_sub _ (wa + 2#32) _ _ hb)⟩
  have h2 : ∃ b, (padWordZeroCt m wa).get? (wa + 2#32) = some b := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (padByteZeroCt_isSome_self _ (wa + 2#32))
    exact ⟨b, padByteZeroCt_sub _ (wa + 3#32) _ _ hb⟩
  have h3 : ∃ b, (padWordZeroCt m wa).get? (wa + 3#32) = some b :=
    Option.isSome_iff_exists.mp (padByteZeroCt_isSome_self _ (wa + 3#32))
  rcases h0 with ⟨b0, hb0⟩; rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩; rcases h3 with ⟨b3, hb3⟩
  unfold readWord32?; rw [hb0, hb1, hb2, hb3]; rfl

private theorem int64_ofBitVec_zeroExtend_toNat_ct (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64)]

private theorem int64_ofBitVec_zeroExtend_setWidth_ct (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt x.isLt]

private theorem readU32LE_eq_readWord32_ct {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hGe : baseAddr.toNat ≤ pc.toNat)
    (h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) = codeMem.readWord32 pc := by
  let off := pc.toNat - baseAddr.toNat
  have hnw := hM2.no_wrap
  have hByte : ∀ k < 4, (byteAt img (off + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
    intro k hk
    have hlt : off + k < img.size := by omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hAddr, hImg (off + k) hlt]; simp [byteAt, hlt]
  unfold readU32LE PhysMem.readWord32
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]; grind

private theorem unpack_byteStep1_ct {img : ByteArray} {baseAddr pc : BitVec 32}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hM2 : InM2Aperture baseAddr img.size)
    (hRange : AddrInRange baseAddr img.size pc)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hPc : ks.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hStep : byteStep1 .rv32im img baseAddr ks Q) :
    pcInImage baseAddr img.size ks.pc ∧
    ks.pc.toUInt64.toNat % 4 = 0 ∧
    (pc.toNat - baseAddr.toNat) + 4 ≤ img.size ∧
    ∃ ins, decode32 .RV32 (readU32LE img (pc.toNat - baseAddr.toNat)) = some ins ∧
      (execDecoded .rv32im ks 4 ins .done).All Q := by
  have hAligned : pc.toNat % 4 = 0 := by
    simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
  have hIn : pcInImage baseAddr img.size ks.pc := by
    rw [hPc]; have hnw := hM2.no_wrap
    refine ⟨by omega, ?_, ?_⟩
    · rw [int64_ofBitVec_zeroExtend_toNat_ct]; exact hRange.1
    · rw [int64_ofBitVec_zeroExtend_toNat_ct]; exact hRange.2
  have hAlKs : ks.pc.toUInt64.toNat % 4 = 0 := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat_ct]; exact hAligned
  have hPcNat : ks.pc.toUInt64.toNat = pc.toNat := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat_ct]
  unfold byteStep1 stepB at hStep
  simp only [hIn, Config.rv32im, Config.ialign, Bool.false_eq_true, ↓reduceIte, hAlKs] at hStep
  split at hStep <;> try exact False.elim hStep
  split at hStep <;> try exact False.elim hStep
  split at hStep <;> try exact False.elim hStep
  rename_i h4
  rw [hPcNat] at h4 hStep
  cases hdec : decode32 .RV32 (readU32LE img (pc.toNat - baseAddr.toNat)) with
  | none => rw [hdec] at hStep; exact False.elim hStep
  | some ins => rw [hdec] at hStep; exact ⟨hIn, hAlKs, h4, ins, rfl, hStep⟩

private theorem accessStartCt?_dmem_indep [Kraken.Labels]
    (op : Operation) (p : Std.Rco Int64) (regs : RegFile 32) (csrs : CsrFile 32) (m₁ m₂ : Mem 32) :
    accessStartCt? (op.interp .rv32im p ⟨regs, m₁, csrs⟩ (fun _ => .divide_error)
      (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7)) =
    accessStartCt? (op.interp .rv32im p ⟨regs, m₂, csrs⟩ (fun _ => .divide_error)
      (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7)) := by
  have hLd : ∀ (addr : BitVec 32) (mw : MemWidth)
      (r1 r2 : mw.type → MachineData 32 → Kraken.RISCV.Effects 32),
      accessStartCt? (MachineData.load ⟨regs, m₁, csrs⟩ addr mw r1) =
      accessStartCt? (MachineData.load ⟨regs, m₂, csrs⟩ addr mw r2) := by
    intro addr mw r1 r2; unfold MachineData.load
    split
    · rfl
    · rw [accessStartCt?_req_read, accessStartCt?_req_read]
  have hSt : ∀ (addr : BitVec 32) (mw : MemWidth) (v : mw.type)
      (r1 r2 : MachineData 32 → Kraken.RISCV.Effects 32),
      accessStartCt? (MachineData.store ⟨regs, m₁, csrs⟩ addr v r1) =
      accessStartCt? (MachineData.store ⟨regs, m₂, csrs⟩ addr v r2) := by
    intro addr mw v r1 r2; unfold MachineData.store
    split
    · rfl
    · rw [accessStartCt?_req_write, accessStartCt?_req_write]
  cases op <;> first
    | exact Eq.refl none
    | rfl
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits]; exact hLd _ _ _ _)
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits]; exact hSt _ _ _ _ _)

private theorem not_memOp_of_no_accessStart [Kraken.Labels]
    (op : Operation) (p : Std.Rco Int64) (d : MachineData 32) {Q : MachineState 32 → Prop}
    {next : MachineData 32 → Kraken.RISCV.Effects 32}
    {jmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32}
    (hSafe : (op.interp .rv32im p d next jmp).All Q)
    (hNoAcc : accessStartCt? (op.interp .rv32im p d (fun _ => .divide_error)
      (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7)) = none) :
    match op.ctClass with
    | .memLoad _ _ | .memStore _ _ => False
    | _ => True := by
  have hLoadNo : ∀ (addr : BitVec 32) (mw : MemWidth)
      (r1 r2 : mw.type → MachineData 32 → Kraken.RISCV.Effects 32),
      (d.load addr mw r1).All Q → accessStartCt? (d.load addr mw r2) = none → False := by
    intro addr mw r1 r2 hs hn; unfold MachineData.load at hs hn
    split at hs
    · exact False.elim hs
    · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte] at hn
      rw [accessStartCt?_req_read] at hn; cases hn
  have hStoreNo : ∀ (addr : BitVec 32) (mw : MemWidth) (v : mw.type)
      (r1 r2 : MachineData 32 → Kraken.RISCV.Effects 32),
      (d.store addr v r1).All Q → accessStartCt? (d.store addr v r2) = none → False := by
    intro addr mw v r1 r2 hs hn; unfold MachineData.store at hs hn
    split at hs
    · exact False.elim hs
    · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte] at hn
      rw [accessStartCt?_req_write] at hn; cases hn
  cases op <;> first
    | trivial
    | exact False.elim hSafe
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits] at hSafe hNoAcc
       exact hLoadNo _ _ _ _ hSafe hNoAcc)
    | (dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits] at hSafe hNoAcc
       exact hStoreNo _ _ _ _ _ hSafe hNoAcc)

/-- **Core ISA-to-RTL `Ex`-Stage Leakage Bridge (`exLeak_of_byteStepDelta_eq`):**
Equal `.bao1x` `byteStepDelta` across two safe RV32IM states at the same bare-M-mode instruction
`w` implies identical Bao1x `Ex`-stage effective memory address (`src.2.2.1`, when `memEn = 1`)
and identical `Ex`-stage `(branchDo, targetPcHi)` (when `branchCtrl ≠ inc`). -/
private theorem exLeak_of_byteStepDelta_eq
    {img : ByteArray} {baseAddr pc w : BitVec 32} {codeMem : PhysMem}
    {regs₁ regs₂ : Fin 32 → BitVec 32}
    {ks₁ ks₂ : MachineState 32} {Q₁ : MachineState 32 → Prop}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hFetch : codeMem.readWord32 pc = w)
    (hRange : AddrInRange baseAddr img.size pc)
    (hAl : pc.extractLsb' 0 2 = 0#2)
    (hBare : IsBareMModeRv32imInst w)
    (hRegs₁ : regsAgree32 regs₁ ks₁.data.regs) (hRegs₂ : regsAgree32 regs₂ ks₂.data.regs)
    (hPc₁ : ks₁.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hPc₂ : ks₂.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hStep₁ : byteStep1 .rv32im img baseAddr ks₁ Q₁)
    (hDelta : byteStepDelta .rv32im .bao1x img baseAddr ks₁ =
      byteStepDelta .rv32im .bao1x img baseAddr ks₂)
    (hMis₁ :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      let rs1 := regs₁ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
      let rs2 := regs₁ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
      let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
        c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      c.memEn = 1#1 →
        Lsu.lsuIsMisalignedMod.eval (src.2.2.1.extractLsb' 0 2, w.extractLsb' 12 2, ()) = 0#1)
    (hMis₂ :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      let rs1 := regs₂ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
      let rs2 := regs₂ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
      let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
        c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      c.memEn = 1#1 →
        Lsu.lsuIsMisalignedMod.eval (src.2.2.1.extractLsb' 0 2, w.extractLsb' 12 2, ()) = 0#1)
    (hTgtAl₁ :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      let rs1 := regs₁ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
      let rs2 := regs₁ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
      let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
        c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, w.extractLsb' 7 25, src, ()))
      c.memEn = 0#1 → br0.branchDo = 1#1 →
        (BitVec.cast (by decide : 31 + 1 = 32) (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2)
    (hTgtAl₂ :
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      let rs1 := regs₂ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
      let rs2 := regs₂ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
      let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
        c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, w.extractLsb' 7 25, src, ()))
      c.memEn = 0#1 → br0.branchDo = 1#1 →
        (BitVec.cast (by decide : 31 + 1 = 32) (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let rs1₁ := regs₁ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
    let rs2₁ := regs₁ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
    let rs1₂ := regs₂ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
    let rs2₂ := regs₂ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
    let src₁ := evalQFns AluBranchShift.srcPluginFn (0#1, rs1₁, rs2₁, pc, w.extractLsb' 7 25,
      c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let src₂ := evalQFns AluBranchShift.srcPluginFn (0#1, rs1₂, rs2₂, pc, w.extractLsb' 7 25,
      c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let br₁ := evalQFns AluBranchShift.branchUnitFn (c.branchCtrl.toQ, c.predBranched, 0#1,
      rs1₁, pc.extractLsb' 1 31, w.extractLsb' 7 25, src₁, ())
    let br₂ := evalQFns AluBranchShift.branchUnitFn (c.branchCtrl.toQ, c.predBranched, 0#1,
      rs1₂, pc.extractLsb' 1 31, w.extractLsb' 7 25, src₂, ())
    (c.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
    (c.branchCtrl.toQ ≠ BranchCtrl.inc.toQ →
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
  obtain ⟨hIn₁, hAl₁, h4, ins, hdecImg, _⟩ := unpack_byteStep1_ct hM2 hRange hAl hPc₁ hStep₁
  have hWordEq : readU32LE img (pc.toNat - baseAddr.toNat) = w :=
    (readU32LE_eq_readWord32_ct hImg hM2 hRange.1 h4).trans hFetch
  have hdec : decode32 .RV32 w = some ins := by rwa [← hWordEq]
  have hFd₁ : fetchDecode .rv32im img baseAddr ks₁.pc = some (4, ins) := by
    refine fetchDecode_of_fetch32 hIn₁ hAl₁ ?_ ?_
    · rwa [hPc₁, int64_ofBitVec_zeroExtend_toNat_ct]
    · rwa [hPc₁, int64_ofBitVec_zeroExtend_toNat_ct]
  have hFd₂ : fetchDecode .rv32im img baseAddr ks₂.pc = some (4, ins) := by
    rw [hPc₂, ← hPc₁]; exact hFd₁
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let nextPc64 : Int64 := Int64.ofBitVec ((pc + 4#32).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨Int64.ofBitVec (pc.zeroExtend 64), nextPc64⟩
  have hLeak : ins.op.leakEvents .rv32im .bao1x p ks₁.data =
      ins.op.leakEvents .rv32im .bao1x p ks₂.data := by
    unfold byteStepDelta at hDelta
    rw [hFd₁, hFd₂, hPc₁, hPc₂] at hDelta
    dsimp only at hDelta
    rw [int64_ofBitVec_zeroExtend_setWidth_ct] at hDelta
    injection hDelta
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  let rs1₁ := regs₁ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
  let rs2₁ := regs₁ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
  let rs1₂ := regs₂ ⟨(w.extractLsb' 15 5).toNat, (w.extractLsb' 15 5).isLt⟩
  let rs2₂ := regs₂ ⟨(w.extractLsb' 20 5).toNat, (w.extractLsb' 20 5).isLt⟩
  let src₁ := evalQFns AluBranchShift.srcPluginFn (0#1, rs1₁, rs2₁, pc, w.extractLsb' 7 25,
    c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let src₂ := evalQFns AluBranchShift.srcPluginFn (0#1, rs1₂, rs2₂, pc, w.extractLsb' 7 25,
    c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let sFull₁ : MachineData 32 :=
    { ks₁.data with dmem := padWordZeroCt ks₁.data.dmem (src₁.2.2.1 &&& ~~~3#32) }
  let sFull₂ : MachineData 32 :=
    { ks₂.data with dmem := padWordZeroCt ks₂.data.dmem (src₂.2.2.1 &&& ~~~3#32) }
  have hLeakFull : ins.op.leakEvents .rv32im .bao1x p sFull₁ =
      ins.op.leakEvents .rv32im .bao1x p sFull₂ := by
    rw [Operation.leakEvents_dmem_indep .rv32im .bao1x ins.op p ks₁.data.regs _
          ks₁.data.dmem ks₁.data.csrs,
        Operation.leakEvents_dmem_indep .rv32im .bao1x ins.op p ks₂.data.regs _
          ks₂.data.dmem ks₂.data.csrs]
    exact hLeak
  have hF : ∀ x : BitVec 5, (Reg.ofBitVec5 x).toFin = ⟨x.toNat, x.isLt⟩ := by decide
  have hRs1Eq₁ : sFull₁.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) = rs1₁ := by
    change ks₁.data.regs.get _ = rs1₁; rw [hRegs₁, hF]
  have hRs2Eq₁ : sFull₁.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)) = rs2₁ := by
    change ks₁.data.regs.get _ = rs2₁; rw [hRegs₁, hF]
  have hRs1Eq₂ : sFull₂.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) = rs1₂ := by
    change ks₂.data.regs.get _ = rs1₂; rw [hRegs₂, hF]
  have hRs2Eq₂ : sFull₂.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)) = rs2₂ := by
    change ks₂.data.regs.get _ = rs2₂; rw [hRegs₂, hF]
  have hMap₁ : bao1xMemWordMapped w pc sFull₁ := by
    unfold bao1xMemWordMapped bao1xMemWordMappedOfCtrl; dsimp only; rw [hRs1Eq₁, hRs2Eq₁]
    intro _ _; exact padWordZeroCt_readWord32?_isSome _ _
  have hMap₂ : bao1xMemWordMapped w pc sFull₂ := by
    unfold bao1xMemWordMapped bao1xMemWordMappedOfCtrl; dsimp only; rw [hRs1Eq₂, hRs2Eq₂]
    intro _ _; exact padWordZeroCt_readWord32?_isSome _ _
  have hLsb0 : pc.getLsbD 0 = false := by
    change pc.toNat.testBit 0 = false; rw [Nat.testBit_zero]
    have h4p : pc.toNat % 4 = 0 := by
      simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
    have : pc.toNat % 2 = 0 := by omega
    simp [this]
  have hF3Lo2 : (w.extractLsb' 12 3).extractLsb' 0 2 = w.extractLsb' 12 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
  have hEnvNone : c.envCtrl = .none := hBare.2.2.2.2.2.2.2.2.1
  have hIsCsr0 : c.isCsr = 0#1 := hBare.2.2.1
  have hMemMgmt0 : c.memMgmt = 0#1 := hBare.2.2.2.2.2.1
  have hMemLA : c.memEn = 1#1 → c.memLrsc = 0#1 ∧ c.memAmo = 0#1 := hBare.2.2.2.2.1
  have hNoA :
      ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn == 1#1 &&
        ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memLrsc == 1#1 ||
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memAmo == 1#1)) =
      false := by
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn with
      h0 | h1
    · rw [h0]; rfl
    · obtain ⟨hl, ha⟩ := hMemLA h1; rw [h1, hl, ha]; rfl
  constructor
  · intro hMem1
    have hDp₁ := bao1x_datapath_eq_kraken_rv32im w ins p pc sFull₁
      (fun _ => .divide_error) (fun _ _ => .divide_error) hdec
      (int64_ofBitVec_zeroExtend_setWidth_ct pc) (int64_ofBitVec_zeroExtend_setWidth_ct (pc + 4#32))
      hLsb0 hMap₁
    have hDp₂ := bao1x_datapath_eq_kraken_rv32im w ins p pc sFull₂
      (fun _ => .divide_error) (fun _ _ => .divide_error) hdec
      (int64_ofBitVec_zeroExtend_setWidth_ct pc) (int64_ofBitVec_zeroExtend_setWidth_ct (pc + 4#32))
      hLsb0 hMap₂
    have hS₁ : accessStartCt? (ins.op.interp .rv32im p sFull₁
        (fun _ => .divide_error) (fun _ _ => .divide_error)) = some src₁.2.2.1.toNat := by
      rw [← hDp₁]; unfold bao1xDatapathStep bao1xDatapathStepOfCtrl; dsimp only
      rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.isCsr = 0#1 from
          hIsCsr0,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memMgmt = 0#1 from
          hMemMgmt0,
        hNoA,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.envCtrl = .none from
        hEnvNone]
      simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hRs1Eq₁, hRs2Eq₁]
      simp only [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn =
          1#1 from hMem1, beq_self_eq_true, ↓reduceIte, hF3Lo2]
      rw [hMis₁ hMem1]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rcases bv1_cases
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memWr with hW0 | hW1
      · simp only [hW0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact accessStartCt?_req_read _ _ _
      · simp only [hW1, beq_self_eq_true, ↓reduceIte]
        exact accessStartCt?_req_write _ _ _
    have hS₂ : accessStartCt? (ins.op.interp .rv32im p sFull₂
        (fun _ => .divide_error) (fun _ _ => .divide_error)) = some src₂.2.2.1.toNat := by
      rw [← hDp₂]; unfold bao1xDatapathStep bao1xDatapathStepOfCtrl; dsimp only
      rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.isCsr = 0#1 from
          hIsCsr0,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memMgmt = 0#1 from
          hMemMgmt0,
        hNoA,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.envCtrl = .none from
        hEnvNone]
      simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hRs1Eq₂, hRs2Eq₂]
      simp only [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn =
          1#1 from hMem1, beq_self_eq_true, ↓reduceIte, hF3Lo2]
      rw [hMis₂ hMem1]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rcases bv1_cases
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memWr with hW0 | hW1
      · simp only [hW0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact accessStartCt?_req_read _ _ _
      · simp only [hW1, beq_self_eq_true, ↓reduceIte]
        exact accessStartCt?_req_write _ _ _
    exact opInterp_accessStart_eq_of_leakEvents_eq ins.op p sFull₁ sFull₂
      (fun _ => .divide_error) (fun _ _ => .divide_error) (fun _ => rfl) (fun _ _ => rfl)
      hLeakFull hS₁ hS₂
  · intro hBrNe
    have hMem0 : c.memEn = 0#1 := by
      rcases bv1_cases c.memEn with h0 | h1
      · exact h0
      · have hB := (rv32Decode_bareMMode_props w hBare).2.2.2.1 h1 |>.2.2.1
        exact absurd (congrArg BranchCtrl.toQ hB) hBrNe
    have hDp₁ := bao1x_datapath_eq_kraken_rv32im w ins p pc sFull₁
      (fun _ => .divide_error) (fun t _ => .gp_unaligned t 7) hdec
      (int64_ofBitVec_zeroExtend_setWidth_ct pc) (int64_ofBitVec_zeroExtend_setWidth_ct (pc + 4#32))
      hLsb0 hMap₁
    have hDp₂ := bao1x_datapath_eq_kraken_rv32im w ins p pc sFull₂
      (fun _ => .divide_error) (fun t _ => .gp_unaligned t 7) hdec
      (int64_ofBitVec_zeroExtend_setWidth_ct pc) (int64_ofBitVec_zeroExtend_setWidth_ct (pc + 4#32))
      hLsb0 hMap₂
    have hNoAcc : accessStartCt? (ins.op.interp .rv32im p sFull₁
        (fun _ => .divide_error) (fun t _ => .gp_unaligned (t.toBitVec.setWidth 32) 7)) = none := by
      rw [← hDp₁]; unfold bao1xDatapathStep bao1xDatapathStepOfCtrl; dsimp only
      rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.isCsr = 0#1 from
          hIsCsr0,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memMgmt = 0#1 from
          hMemMgmt0,
        hNoA,
        show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.envCtrl = .none from
        hEnvNone]
      simp only [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn =
          0#1 from hMem0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · split <;> rfl
        · rfl
      · rfl
    have hNotMem : match ins.op.ctClass with
        | .memLoad _ _ | .memStore _ _ => False
        | _ => True := by
      obtain ⟨_, _, _, ins', hdec', hexec'⟩ := unpack_byteStep1_ct hM2 hRange hAl hPc₁ hStep₁
      rw [hWordEq, hdec] at hdec'; injection hdec' with hi; subst hi
      have hNextPcEq :
          Int64.ofBitVec (((ks₁.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
            nextPc64 := by
        rw [hPc₁, int64_ofBitVec_zeroExtend_setWidth_ct]
      dsimp only [execDecoded, Instr.interp, Config.rv32im, Config.bits, Config.ialign,
        Xlen.bits] at hexec'
      rw [hNextPcEq, hPc₁] at hexec'
      exact not_memOp_of_no_accessStart ins.op p ks₁.data hexec'
        (by
          have := accessStartCt?_dmem_indep ins.op p ks₁.data.regs ks₁.data.csrs
            ks₁.data.dmem sFull₁.dmem
          exact this.trans hNoAcc)
    have hEffEq : bao1xDatapathStep w pc sFull₁ (fun _ => .divide_error)
          (fun t _ => .gp_unaligned t 7) =
        bao1xDatapathStep w pc sFull₂ (fun _ => .divide_error)
          (fun t _ => .gp_unaligned t 7) := by
      rw [hDp₁, hDp₂]
      exact opInterp_branchEff_eq_of_leakEvents_eq ins.op p sFull₁ sFull₂ hLeakFull hNotMem
    unfold bao1xDatapathStep bao1xDatapathStepOfCtrl at hEffEq
    dsimp only at hEffEq
    rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.isCsr = 0#1 from
        hIsCsr0,
      show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memMgmt = 0#1 from
        hMemMgmt0,
      hNoA,
      show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.envCtrl = .none from
      hEnvNone] at hEffEq
    rw [hRs1Eq₁, hRs2Eq₁, hRs1Eq₂, hRs2Eq₂] at hEffEq
    simp only [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.memEn = 0#1 from
      hMem0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hEffEq
    let br0₁ := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1₁, pc.extractLsb' 1 31, w.extractLsb' 7 25, src₁, ()))
    let br0₂ := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1₂, pc.extractLsb' 1 31, w.extractLsb' 7 25, src₂, ()))
    have hLsb1 : ∀ x : BitVec 32, x.extractLsb' 0 2 = 0#2 → x.getLsbD 1 = false := fun x h => by
      simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 2 => v.getLsbD 1) h
    have hHiEq : ∀ a b : BitVec 31,
        BitVec.cast (by decide : 31 + 1 = 32) (a ++ 0#1) =
        BitVec.cast (by decide : 31 + 1 = 32) (b ++ 0#1) → a = b := fun a b h => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : BitVec 32 => x.getLsbD (i + 1)) h
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append] at hb
      simpa [show ¬(i + 1 < 1) by omega] using hb
    have hBr0 : br0₁.branchDo = br0₂.branchDo ∧
        (br0₁.branchDo = 1#1 → br0₁.targetPcHi = br0₂.targetPcHi) := by
      rcases bv1_cases br0₁.branchDo with h1_0 | h1_1 <;>
        rcases bv1_cases br0₂.branchDo with h2_0 | h2_1
      · exact ⟨h1_0.trans h2_0.symm, fun h => absurd (h1_0.symm.trans h) (by decide)⟩
      · exfalso
        have hAl2 := hLsb1 _ (hTgtAl₂ hMem0 h2_1)
        change (if br0₁.branchDo == 1#1 then _
            else (Kraken.Effects.divide_error : Kraken.RISCV.Effects 32)) =
          (if br0₂.branchDo == 1#1 then _ else Kraken.Effects.divide_error) at hEffEq
        rw [h1_0, h2_1] at hEffEq
        simp only [show (0#1 == 1#1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hEffEq
        cases hB : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.branchCtrl with
        | jalr =>
          rw [hB] at hEffEq hAl2; dsimp only at hEffEq hAl2
          rw [hAl2] at hEffEq; cases hEffEq
        | _ => rw [hB] at hEffEq; cases hEffEq
      · exfalso
        have hAl1 := hLsb1 _ (hTgtAl₁ hMem0 h1_1)
        change (if br0₁.branchDo == 1#1 then _
            else (Kraken.Effects.divide_error : Kraken.RISCV.Effects 32)) =
          (if br0₂.branchDo == 1#1 then _ else Kraken.Effects.divide_error) at hEffEq
        rw [h1_1, h2_0] at hEffEq
        simp only [show (0#1 == 1#1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hEffEq
        cases hB : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.branchCtrl with
        | jalr =>
          rw [hB] at hEffEq hAl1; dsimp only at hEffEq hAl1
          rw [hAl1] at hEffEq; cases hEffEq
        | _ => rw [hB] at hEffEq; cases hEffEq
      · refine ⟨h1_1.trans h2_1.symm, fun _ => ?_⟩
        have hAl1 := hLsb1 _ (hTgtAl₁ hMem0 h1_1)
        have hAl2 := hLsb1 _ (hTgtAl₂ hMem0 h2_1)
        change (if br0₁.branchDo == 1#1 then _
            else (Kraken.Effects.divide_error : Kraken.RISCV.Effects 32)) =
          (if br0₂.branchDo == 1#1 then _ else Kraken.Effects.divide_error) at hEffEq
        rw [h1_1, h2_1] at hEffEq
        simp only [beq_self_eq_true, ↓reduceIte] at hEffEq
        have hTgt32 : BitVec.cast (by decide : 31 + 1 = 32) (br0₁.targetPcHi ++ 0#1) =
            BitVec.cast (by decide : 31 + 1 = 32) (br0₂.targetPcHi ++ 0#1) := by
          cases hB : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl.branchCtrl with
          | jalr =>
            dsimp only [br0₁, br0₂, c] at hEffEq hAl1 hAl2 ⊢
            rw [hB] at hEffEq hAl1 hAl2 ⊢
            rw [hAl1, hAl2] at hEffEq; injection hEffEq
          | _ =>
            dsimp only [br0₁, br0₂, c] at hEffEq ⊢
            rw [hB] at hEffEq ⊢
            injection hEffEq
        exact hHiEq _ _ hTgt32
    exact branchUnitFn_pred_lift c.branchCtrl.toQ c.predBranched 0#1 (pc.extractLsb' 1 31)
      (w.extractLsb' 7 25) rs1₁ rs1₂ src₁ src₂ hBr0

/-! ## 3. Pipeline CT Lookahead & Single-Cycle Lockstep Driver -/

theorem int64_zeroExtend_ne_ct {a b : BitVec 32} (h : a ≠ b) :
    Int64.ofBitVec (a.zeroExtend 64) ≠ Int64.ofBitVec (b.zeroExtend 64) := fun heq =>
  h (by
    have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) heq
    simpa [int64_ofBitVec_zeroExtend_setWidth_ct] using h32)

theorem addrInRange_of_pcInImage_ct {baseAddr pc : BitVec 32} {len : Nat}
    (h : pcInImage baseAddr len (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr len pc := by
  rcases h with ⟨_, hLo, hHi⟩
  rw [int64_ofBitVec_zeroExtend_toNat_ct] at hLo hHi
  exact ⟨hLo, hHi⟩

theorem not_pcInImage_of_raOutside32_ct {baseAddr ra : BitVec 32} {len : Nat}
    (h : RaOutside32 baseAddr len ra) :
    ¬pcInImage baseAddr len (Int64.ofBitVec (ra.zeroExtend 64)) := fun hin =>
  h.not_in_range (addrInRange_of_pcInImage_ct hin)

theorem regsAgree32_x0_ct {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) : regs ⟨0, by decide⟩ = 0#32 :=
  (h .x0).symm.trans (RegFile.get_x0 kr)

theorem step_of_eventually_ct_ne {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : MachineState 32 → Prop} {L : LeakTrace 32}
    {st : MachineStateCT 32}
    (hev : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun s => s.ms.pc = ra ∧ P s.ms ∧ s.leak = L) st)
    (hne : st.ms.pc ≠ ra) :
    ∃ mid_p, byteStepCT .rv32im .bao1x img baseAddr st mid_p ∧
      ∀ m, mid_p m →
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun s => s.ms.pc = ra ∧ P s.ms ∧ s.leak = L) m := by
  cases hev with
  | done _ hp => exact absurd hp.1 hne
  | step _ mid_p hs hcont => exact ⟨mid_p, hs, hcont⟩

theorem pcInImage_of_eventually_ct_ne {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : MachineState 32 → Prop} {L : LeakTrace 32}
    {st : MachineStateCT 32}
    (hev : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun s => s.ms.pc = ra ∧ P s.ms ∧ s.leak = L) st)
    (hne : st.ms.pc ≠ ra) :
    pcInImage baseAddr img.size st.ms.pc := by
  have hev1 : Eventually (byteStep1 .rv32im img baseAddr)
      (fun ms => ms.pc = ra ∧ P ms) st.ms := by
    rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr st.ms st.leak]
    exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev
  generalize hms : st.ms = ms at hev1 hne ⊢
  clear hms
  induction hev1 with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs; simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

/-- **Stepwise Delta Lockstep from `Eventually (byteStepCT ...)`:**
Two `Eventually (byteStepCT .rv32im .bao1x ...)` derivations starting from equal accumulated
leakage prefix `kPref` and terminating with the same final trace `L` at `ra64` emit the EXACT
SAME `byteStepDelta` at the current step whenever `ks₁.pc ≠ ra64`. -/
theorem byteStepDelta_eq_of_eventually_ct
    {img : ByteArray} {baseAddr : BitVec 32} {ra64 : Int64}
    {P₁ P₂ : MachineState 32 → Prop} {kPref L : LeakTrace 32}
    {ks₁ ks₂ : MachineState 32}
    (hev₁ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = ra64 ∧ P₁ st.ms ∧ st.leak = L) ⟨ks₁, kPref⟩)
    (hev₂ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = ra64 ∧ P₂ st.ms ∧ st.leak = L) ⟨ks₂, kPref⟩)
    (hne₁ : ks₁.pc ≠ ra64) :
    byteStepDelta .rv32im .bao1x img baseAddr ks₁ =
      byteStepDelta .rv32im .bao1x img baseAddr ks₂ := by
  obtain ⟨st₁', hs₁, hpc₁, _, hl₁⟩ := byte_eventually_ct_exists_steps hev₁
  obtain ⟨st₂', hs₂, _, _, hl₂⟩ := byte_eventually_ct_exists_steps hev₂
  obtain ⟨n, hn₁, hn₂, hall⟩ := byteStepsCT_lockstep_deltas hs₁ hs₂ rfl (hl₁.trans hl₂.symm)
  cases n with
  | zero =>
    cases hn₁
    exact absurd hpc₁ hne₁
  | succ m =>
    obtain ⟨t₁, t₂, ht₁, _, ht₂, _, _, _, _, _, hΔ⟩ := hall 0 (Nat.zero_lt_succ m)
    have heq₁ : t₁ = ⟨ks₁, kPref⟩ := byteStepsCTN_det ht₁ (.zero _)
    have heq₂ : t₂ = ⟨ks₂, kPref⟩ := byteStepsCTN_det ht₂ (.zero _)
    subst heq₁ heq₂
    exact hΔ

/-- Step one in-flight `StageGhostEntry` forward through `Eventually (byteStepCT .rv32im .bao1x)`.
-/
private theorem kraken_step_one_ghost_ct
    {img : ByteArray} {baseAddr ra : BitVec 32}
    {P : MachineState 32 → Prop} {codeMem : PhysMem}
    {regs : Fin 32 → BitVec 32} {mem : PhysMem} {e : StageGhostEntry}
    {ks : MachineState 32} {kPref L : LeakTrace 32}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hFetch : codeMem.readWord32 e.pc = e.inst)
    (hRange : AddrInRange baseAddr img.size e.pc)
    (hAl : e.pc.extractLsb' 0 2 = 0#2)
    (hExec : InstExecMatchesDatapath e.pc e.inst regs mem e.rd e.wbData e.nextPc (e.applyMem mem))
    (hRegs : regsAgree32 regs ks.data.regs)
    (hMem : memAgrees32 mem ks.data.dmem)
    (hPc : ks.pc = Int64.ofBitVec (e.pc.zeroExtend 64))
    (hev : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st.ms ∧ st.leak = L)
      ⟨ks, kPref⟩) :
    ∃ ks',
      regsAgree32 (e.applyRegs regs) ks'.data.regs ∧
      memAgrees32 (e.applyMem mem) ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (e.nextPc.zeroExtend 64) ∧
      Eventually (byteStepCT .rv32im .bao1x img baseAddr)
        (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st.ms ∧ st.leak = L)
        ⟨ks', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks⟩ := by
  have hNe : e.pc ≠ ra := fun heq => hRaOut.not_in_range (heq ▸ hRange)
  have hKsNe : ks.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) := hPc ▸ int64_zeroExtend_ne_ct hNe
  obtain ⟨mid_p, hStep, hCont⟩ := step_of_eventually_ct_ne hev hKsNe
  have hStep1 : byteStep1 .rv32im img baseAddr ks
      (fun ms' => mid_p ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks⟩) :=
    (byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks, kPref⟩ mid_p).mp hStep
  have hMod4 : e.pc.toNat % 4 = 0 := by
    simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat hAl
  obtain ⟨ks', hMid', hRegs', hMem', hPc'⟩ :=
    instExec_refines_kraken_byteStep1 img baseAddr e.pc e.inst codeMem regs mem
      e.rd e.wbData e.nextPc (e.applyMem mem) ks
      (fun ms' => mid_p ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks⟩)
      hImg hM2 hFetch hRange hMod4 hExec hRegs hMem hPc hStep1
  exact ⟨ks', hRegs', hMem', hPc', hCont _ hMid'⟩

/-- **Shared Non-Speculative Pipeline `Ex`-Stage Leakage Agreement
(`exLeakNS_of_stages_ct_pipeline`):**
Requires only `StageRegsPubEq` + equal `absPc`, unifying `CorePubStateEq` (`exLeak_of_ct_pipeline`)
and `CorePubStateEqNS` (`exLeakNS_of_ct_pipeline`) without duplicating pipeline lookahead. -/
theorem exLeakNS_of_stages_ct_pipeline
    {img : ByteArray} {baseAddr ra : BitVec 32}
    {P₁ P₂ : MachineState 32 → Prop} {kPref L : LeakTrace 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    {g₁ g₂ : PipeGhost} {ks₁ ks₂ : MachineState 32}
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hStages : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1))
    (hAbsPc : absPc s₁.1 = absPc s₂.1)
    (hPipe₁ : PipeGhostInv img baseAddr s₁ env₁ g₁)
    (hPipe₂ : PipeGhostInv img baseAddr s₂ env₂ g₂)
    (hRel₁ : Bao1xKrakenRel s₁ env₁ g₁ ks₁)
    (hRel₂ : Bao1xKrakenRel s₂ env₂ g₂ ks₂)
    (hev₁ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₁ st.ms ∧ st.leak = L)
      ⟨ks₁, kPref⟩)
    (hev₂ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₂ st.ms ∧ st.leak = L)
      ⟨ks₂, kPref⟩)
    (hNotRa : absPc s₁.1 ≠ ra)
    (hSpecEx : SpecExLeakAgree img baseAddr ra s₁ s₂) :
    let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
    let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
    let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
    let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
      ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
      ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
    let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
      ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
      ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
    let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
      ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
      ex₁.inst.extractLsb' 7 25, src₁, ())
    let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
      ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
      ex₂.inst.extractLsb' 7 25, src₂, ())
    ¬(mem₁.valid = 1#1 ∧ mem₁.branchDo = 1#1) →
    (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
    (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
  extract_lets mem₁ ex₁ ex₂ src₁ src₂ br₁ br₂
  intro hNoSpec₁
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  have hMain : ex₁.valid = 1#1 →
      (ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
    intro hExV₁
    let stg₁ := StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)
    let stg₂ := StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)
    by_cases hSpecCase : (stg₁.mem.valid = 1#1 ∧ stg₁.mem.pc = ra) ∨
        ¬ AddrInRange baseAddr img.size stg₁.ex.pc
    · exact hSpecEx hExV₁ (hSpecCase.elim (fun h => Or.inl ⟨h.1, Or.inr h.2⟩) Or.inr)
    · have hMemNeRa : stg₁.mem.valid = 1#1 → stg₁.mem.pc ≠ ra := fun hv hpc =>
        hSpecCase (Or.inl ⟨hv, hpc⟩)
      have hExRange : AddrInRange baseAddr img.size stg₁.ex.pc :=
        Classical.byContradiction fun h => hSpecCase (Or.inr h)
      have hExV₂ : stg₂.ex.valid = 1#1 := hStages.1.1.symm.trans hExV₁
      obtain ⟨e₁, hEG₁⟩ := Option.isSome_iff_exists.mp (hPipe₁.exPresence.mpr hExV₁)
      obtain ⟨e₂, hEG₂⟩ := Option.isSome_iff_exists.mp (hPipe₂.exPresence.mpr hExV₂)
      have hMemV_eq : stg₁.mem.valid = stg₂.mem.valid := hStages.2.1.1
      have hWbV_eq : stg₁.wb.valid = stg₂.wb.valid := hStages.2.2.1.1
      have hNoMB₁ : stg₁.mem.valid = 1#1 → stg₁.mem.branchDo = 0#1 := fun hMV => by
        rcases bv1_cases stg₁.mem.branchDo with h0 | h1
        · exact h0
        · exact absurd ⟨hMV, h1⟩ hNoSpec₁
      have hNoMB₂ : stg₂.mem.valid = 1#1 → stg₂.mem.branchDo = 0#1 := fun hMV₂ => by
        have hMV₁ : stg₁.mem.valid = 1#1 := hMemV_eq.trans hMV₂
        exact (hStages.2.1.2.2.2.2.1 hMV₁).1.symm.trans (hNoMB₁ hMV₁)
      have hStepWb : ∃ ks₁_1 ks₂_1 kP1,
          regsAgree32 g₁.archReg1 ks₁_1.data.regs ∧ memAgrees32 g₁.archMem1 ks₁_1.data.dmem ∧
          regsAgree32 g₂.archReg1 ks₂_1.data.regs ∧ memAgrees32 g₂.archMem1 ks₂_1.data.dmem ∧
          ks₁_1.pc = Int64.ofBitVec
            ((match g₁.memG with | some m => m.pc | none => e₁.pc).zeroExtend 64) ∧
          ks₂_1.pc = Int64.ofBitVec
            ((match g₂.memG with | some m => m.pc | none => e₂.pc).zeroExtend 64) ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₁ st.ms ∧ st.leak = L) ⟨ks₁_1, kP1⟩ ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₂ st.ms ∧ st.leak = L) ⟨ks₂_1, kP1⟩ := by
        cases hWG₁ : g₁.wbG with
        | none =>
          have hWb0₁ : stg₁.wb.valid = 0#1 := by
            rcases bv1_cases stg₁.wb.valid with h0 | h1
            · exact h0
            · have := hPipe₁.wbPresence.mpr h1; simp [hWG₁] at this
          have hWG₂ : g₂.wbG = none := by
            cases h2 : g₂.wbG with
            | none => rfl
            | some _ =>
              have := hPipe₂.wbPresence.mp (by simp [h2])
              exact absurd (hWb0₁.symm.trans (hWbV_eq.trans this)) (by decide)
          refine ⟨ks₁, ks₂, kPref, by simp [PipeGhost.archReg1, hWG₁, hRel₁.regsEq],
            by simp [PipeGhost.archMem1, hWG₁, hRel₁.memEq],
            by simp [PipeGhost.archReg1, hWG₂, hRel₂.regsEq],
            by simp [PipeGhost.archMem1, hWG₂, hRel₂.memEq], ?_, ?_, hev₁, hev₂⟩
          · rw [hRel₁.pcEq, hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁, hEG₁]
            cases g₁.memG <;> rfl
          · rw [hRel₂.pcEq, hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂, hEG₂]
            cases g₂.memG <;> rfl
        | some w₁ =>
          have hWb1₁ : stg₁.wb.valid = 1#1 := hPipe₁.wbPresence.mp (by simp [hWG₁])
          obtain ⟨w₂, hWG₂⟩ :=
            Option.isSome_iff_exists.mp (hPipe₂.wbPresence.mpr (hWbV_eq.symm.trans hWb1₁))
          have hWs₁ := hPipe₁.stageSpec.wbSpec w₁ hWG₁
          have hWs₂ := hPipe₂.stageSpec.wbSpec w₂ hWG₂
          have hPc1 : ks₁.pc = Int64.ofBitVec (w₁.pc.zeroExtend 64) := by
            rw [hRel₁.pcEq, hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁]
          have hPc2 : ks₂.pc = Int64.ofBitVec (w₂.pc.zeroExtend 64) := by
            rw [hRel₂.pcEq, hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂]
          have hW1Ne : w₁.pc ≠ ra := by
            have hEq : absPc s₁.1 = w₁.pc := by rw [hPipe₁.absPcEq]; unfold ghostOldestPc; rw [hWG₁]
            exact hEq ▸ hNotRa
          have hKs1Ne : ks₁.pc ≠ ra64 := hPc1 ▸ int64_zeroExtend_ne_ct hW1Ne
          have hW2Ne : w₂.pc ≠ ra := by
            have hEq : absPc s₂.1 = w₂.pc := by rw [hPipe₂.absPcEq]; unfold ghostOldestPc; rw [hWG₂]
            exact hEq ▸ hAbsPc.symm ▸ hNotRa
          have hKs2Ne : ks₂.pc ≠ ra64 := hPc2 ▸ int64_zeroExtend_ne_ct hW2Ne
          have hW1Rng : AddrInRange baseAddr img.size w₁.pc :=
            addrInRange_of_pcInImage_ct (hPc1 ▸ pcInImage_of_eventually_ct_ne hev₁ hKs1Ne)
          have hW2Rng : AddrInRange baseAddr img.size w₂.pc :=
            addrInRange_of_pcInImage_ct (hPc2 ▸ pcInImage_of_eventually_ct_ne hev₂ hKs2Ne)
          have hΔ := byteStepDelta_eq_of_eventually_ct hev₁ hev₂ hKs1Ne
          obtain ⟨ks₁_1, hR1, hM1, hP1, hev1_1⟩ := kraken_step_one_ghost_ct hPipe₁.codeMemHasImg hM2
            hRaOut hWs₁.fetchedCode hW1Rng hWs₁.pcAligned hWs₁.execMatch hRel₁.regsEq hRel₁.memEq
            hPc1 hev₁
          obtain ⟨ks₂_1, hR2, hM2', hP2, hev2_1⟩ := kraken_step_one_ghost_ct
            hPipe₂.codeMemHasImg hM2
            hRaOut hWs₂.fetchedCode hW2Rng hWs₂.pcAligned hWs₂.execMatch hRel₂.regsEq hRel₂.memEq
            hPc2 hev₂
          rw [← hΔ] at hev2_1
          have hCh₁ := hPipe₁.stageSpec.pcChain.wbToNext w₁ hWG₁
          have hCh₂ := hPipe₂.stageSpec.pcChain.wbToNext w₂ hWG₂
          refine ⟨ks₁_1, ks₂_1, kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
            by simp [PipeGhost.archReg1, hWG₁, hR1], by simp [PipeGhost.archMem1, hWG₁, hM1],
            by simp [PipeGhost.archReg1, hWG₂, hR2], by simp [PipeGhost.archMem1, hWG₂, hM2'],
            ?_, ?_, hev1_1, hev2_1⟩
          · rw [hP1]; cases hMG₁ : g₁.memG <;> simp only [hMG₁, hEG₁] at hCh₁ ⊢ <;> rw [hCh₁]
          · rw [hP2]; cases hMG₂ : g₂.memG <;> simp only [hMG₂, hEG₂] at hCh₂ ⊢ <;> rw [hCh₂]
      obtain ⟨ks₁_1, ks₂_1, kP1, hR1₁, hM1₁, hR1₂, hM1₂, hP1₁, hP1₂, hev1₁, hev1₂⟩ := hStepWb
      have hStepMem : ∃ ks₁_2 ks₂_2 kP2,
          regsAgree32 g₁.archReg2 ks₁_2.data.regs ∧ regsAgree32 g₂.archReg2 ks₂_2.data.regs ∧
          ks₁_2.pc = Int64.ofBitVec (e₁.pc.zeroExtend 64) ∧
          ks₂_2.pc = Int64.ofBitVec (e₂.pc.zeroExtend 64) ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₁ st.ms ∧ st.leak = L) ⟨ks₁_2, kP2⟩ ∧
          Eventually (byteStepCT .rv32im .bao1x img baseAddr)
            (fun st => st.ms.pc = ra64 ∧ P₂ st.ms ∧ st.leak = L) ⟨ks₂_2, kP2⟩ := by
        cases hMG₁ : g₁.memG with
        | none =>
          have hMem0₁ : stg₁.mem.valid = 0#1 := by
            rcases bv1_cases stg₁.mem.valid with h0 | h1
            · exact h0
            · have := hPipe₁.memPresence.mpr h1; simp [hMG₁] at this
          have hMG₂ : g₂.memG = none := by
            cases h2 : g₂.memG with
            | none => rfl
            | some _ =>
              have := hPipe₂.memPresence.mp (by simp [h2])
              exact absurd (hMem0₁.symm.trans (hMemV_eq.trans this)) (by decide)
          rw [hMG₁] at hP1₁; rw [hMG₂] at hP1₂
          exact ⟨ks₁_1, ks₂_1, kP1, by simp [PipeGhost.archReg2, hMG₁, hR1₁],
            by simp [PipeGhost.archReg2, hMG₂, hR1₂], hP1₁, hP1₂, hev1₁, hev1₂⟩
        | some m₁ =>
          have hMem1₁ : stg₁.mem.valid = 1#1 := hPipe₁.memPresence.mp (by simp [hMG₁])
          have hMem1₂ : stg₂.mem.valid = 1#1 := hMemV_eq.symm.trans hMem1₁
          obtain ⟨m₂, hMG₂⟩ := Option.isSome_iff_exists.mp (hPipe₂.memPresence.mpr hMem1₂)
          rw [hMG₁] at hP1₁; rw [hMG₂] at hP1₂
          have hMs₁ := hPipe₁.stageSpec.memSpec m₁ hMG₁
          have hMs₂ := hPipe₂.stageSpec.memSpec m₂ hMG₂
          have hM1Ne : m₁.pc ≠ ra := hMs₁.stageMatch.1 ▸ hMemNeRa hMem1₁
          have hM2Ne : m₂.pc ≠ ra :=
            (hMs₂.stageMatch.1.symm.trans (hStages.2.1.2.1.symm.trans hMs₁.stageMatch.1)) ▸ hM1Ne
          have hKs1Ne : ks₁_1.pc ≠ ra64 := hP1₁ ▸ int64_zeroExtend_ne_ct hM1Ne
          have hKs2Ne : ks₂_1.pc ≠ ra64 := hP1₂ ▸ int64_zeroExtend_ne_ct hM2Ne
          have hM1Rng : AddrInRange baseAddr img.size m₁.pc :=
            addrInRange_of_pcInImage_ct (hP1₁ ▸ pcInImage_of_eventually_ct_ne hev1₁ hKs1Ne)
          have hM2Rng : AddrInRange baseAddr img.size m₂.pc :=
            addrInRange_of_pcInImage_ct (hP1₂ ▸ pcInImage_of_eventually_ct_ne hev1₂ hKs2Ne)
          have hΔ := byteStepDelta_eq_of_eventually_ct hev1₁ hev1₂ hKs1Ne
          obtain ⟨ks₁_2, hR2₁, _, hP2₁, hev2₁⟩ := kraken_step_one_ghost_ct hPipe₁.codeMemHasImg hM2
            hRaOut hMs₁.fetchedCode hM1Rng hMs₁.pcAligned hMs₁.execMatch hR1₁ hM1₁ hP1₁ hev1₁
          obtain ⟨ks₂_2, hR2₂, _, hP2₂, hev2₂⟩ := kraken_step_one_ghost_ct hPipe₂.codeMemHasImg hM2
            hRaOut hMs₂.fetchedCode hM2Rng hMs₂.pcAligned hMs₂.execMatch hR1₂ hM1₂ hP1₂ hev1₂
          rw [← hΔ] at hev2₂
          have hCh₁ := hPipe₁.stageSpec.pcChain.memToNext m₁ hMG₁ (hNoMB₁ hMem1₁)
          have hCh₂ := hPipe₂.stageSpec.pcChain.memToNext m₂ hMG₂ (hNoMB₂ hMem1₂)
          simp only [hEG₁] at hCh₁; simp only [hEG₂] at hCh₂
          exact ⟨ks₁_2, ks₂_2, kP1 ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁_1,
            by simp [PipeGhost.archReg2, hMG₁, hR2₁], by simp [PipeGhost.archReg2, hMG₂, hR2₂],
            hCh₁ ▸ hP2₁, hCh₂ ▸ hP2₂, hev2₁, hev2₂⟩
      obtain ⟨ks₁_2, ks₂_2, kP2, hR2₁, hR2₂, hP2₁, hP2₂, hev2₁, hev2₂⟩ := hStepMem
      have hEs₁ := hPipe₁.stageSpec.exSpec e₁ hEG₁
      have hEs₂ := hPipe₂.stageSpec.exSpec e₂ hEG₂
      have hNSFlag₁ : ((stg₁.mem.valid == 1#1) && (stg₁.mem.branchDo == 1#1)) = false := by
        rcases bv1_cases stg₁.mem.valid with h0 | h1
        · simp [h0]
        · simp [h1, hNoMB₁ h1]
      have hNSFlag₂ : ((stg₂.mem.valid == 1#1) && (stg₂.mem.branchDo == 1#1)) = false := by
        rcases bv1_cases stg₂.mem.valid with h0 | h1
        · simp [h0]
        · simp [h1, hNoMB₂ h1]
      have hNS₁ := hEs₁.nonSpecMatch hNSFlag₁
      have hNS₂ := hEs₂.nonSpecMatch hNSFlag₂
      have hExPcEq : e₁.pc = e₂.pc :=
        hEs₁.stageMatch.1.symm.trans (hStages.1.2.1.trans hEs₂.stageMatch.1)
      have hExInstEq : e₁.inst = e₂.inst :=
        hEs₁.stageMatch.2.1.symm.trans (hStages.1.2.2.1.trans hEs₂.stageMatch.2.1)
      have hE1Rng : AddrInRange baseAddr img.size e₁.pc := hEs₁.stageMatch.1 ▸ hExRange
      have hE1Ne : e₁.pc ≠ ra := fun heq => hRaOut.not_in_range (heq ▸ hE1Rng)
      have hKs1Ne : ks₁_2.pc ≠ ra64 := hP2₁ ▸ int64_zeroExtend_ne_ct hE1Ne
      have hΔEx := byteStepDelta_eq_of_eventually_ct hev2₁ hev2₂ hKs1Ne
      obtain ⟨mid_p₁, hKrStepCT₁, _⟩ := step_of_eventually_ct_ne hev2₁ hKs1Ne
      have hKrStep₁ : byteStep1 .rv32im img baseAddr ks₁_2
          (fun ms' => mid_p₁ ⟨ms', kP2 ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁_2⟩) :=
        (byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁_2, kP2⟩ mid_p₁).mp
          hKrStepCT₁
      have hF3Lo2 : (e₁.inst.extractLsb' 12 3).extractLsb' 0 2 = e₁.inst.extractLsb' 12 2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]
      have hMis₁ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          c.memEn = 1#1 →
            Lsu.lsuIsMisalignedMod.eval
              (src.2.2.1.extractLsb' 0 2, e₁.inst.extractLsb' 12 2, ()) = 0#1 := by
        dsimp only; intro hM1
        have hEx := hNS₁.2.2.2.2.2
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn =
            1#1 from hM1, ↓reduceIte] at hEx
        rw [← hF3Lo2]; exact hEx.1
      have hMis₂ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          c.memEn = 1#1 →
            Lsu.lsuIsMisalignedMod.eval
              (src.2.2.1.extractLsb' 0 2, e₁.inst.extractLsb' 12 2, ()) = 0#1 := by
        dsimp only; intro hM1
        have hEx := hNS₂.2.2.2.2.2
        rw [← hExPcEq, ← hExInstEq] at hEx
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn =
            1#1 from hM1, ↓reduceIte] at hEx
        rw [← hF3Lo2]; exact hEx.1
      have hTgtAl₁ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
            (c.branchCtrl.toQ, 0#1, 0#1, rs1, e₁.pc.extractLsb' 1 31,
             e₁.inst.extractLsb' 7 25, src, ()))
          c.memEn = 0#1 → br0.branchDo = 1#1 →
            (BitVec.cast (by decide : 31 + 1 = 32)
              (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2 := by
        dsimp only; intro hM0 hB1
        have hEx := hNS₁.2.2.2.2.2
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show ¬((Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn =
            1#1) from by rw [hM0]; decide, ↓reduceIte] at hEx
        have hNpc := hEx.2.2.1; rw [hB1] at hNpc; simp only [↓reduceIte] at hNpc
        rw [← hNpc]; exact hNS₁.1
      have hTgtAl₂ :
          let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl
          let rs1 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat, (e₁.inst.extractLsb' 15 5).isLt⟩
          let rs2 := g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat, (e₁.inst.extractLsb' 20 5).isLt⟩
          let src := evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, e₁.pc,
            e₁.inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero,
            c.srcLessUns, c.srcUseSubLess, ())
          let br0 := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
            (c.branchCtrl.toQ, 0#1, 0#1, rs1, e₁.pc.extractLsb' 1 31,
             e₁.inst.extractLsb' 7 25, src, ()))
          c.memEn = 0#1 → br0.branchDo = 1#1 →
            (BitVec.cast (by decide : 31 + 1 = 32)
              (br0.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2 := by
        dsimp only; intro hM0 hB1
        have hEx := hNS₂.2.2.2.2.2
        rw [← hExPcEq, ← hExInstEq] at hEx
        dsimp only [InstExecMatchesDatapath] at hEx
        simp only [show ¬((Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval e₁.inst)).ctrl.memEn =
            1#1) from by rw [hM0]; decide, ↓reduceIte] at hEx
        have hNpc := hEx.2.2.1; rw [hB1] at hNpc; simp only [↓reduceIte] at hNpc
        rw [← hNpc]; exact hNS₂.1
      have hBridge := exLeak_of_byteStepDelta_eq hPipe₁.codeMemHasImg hM2 hEs₁.fetchedCode hE1Rng
        hEs₁.pcAligned hNS₁.2.2.2.2.1 hR2₁ hR2₂ hP2₁ (hExPcEq ▸ hP2₂) hKrStep₁ hΔEx
        hMis₁ hMis₂ hTgtAl₁ hTgtAl₂
      have hSm₁ := hEs₁.stageMatch
      have hSm₂ := hEs₂.stageMatch
      rw [← hExPcEq, ← hExInstEq] at hSm₂
      have hRs1₁ : (DecodeSpecs.rv32DecodeEval e₁.inst).2.1 = 1#1 →
          stg₁.ex.rs1 = g₁.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat,
            (e₁.inst.extractLsb' 15 5).isLt⟩ := fun h => (hSm₁.2.2.2.2.1 h).trans hNS₁.2.1
      have hRs2₁ : (DecodeSpecs.rv32DecodeEval e₁.inst).2.2.1 = 1#1 →
          stg₁.ex.rs2 = g₁.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat,
            (e₁.inst.extractLsb' 20 5).isLt⟩ := fun h => (hSm₁.2.2.2.2.2 h).trans hNS₁.2.2.1
      have hRs1₂ : (DecodeSpecs.rv32DecodeEval e₁.inst).2.1 = 1#1 →
          stg₂.ex.rs1 = g₂.archReg2 ⟨(e₁.inst.extractLsb' 15 5).toNat,
            (e₁.inst.extractLsb' 15 5).isLt⟩ := fun h => by
        rw [hSm₂.2.2.2.2.1 h, hNS₂.2.1, ← hExInstEq]
      have hRs2₂ : (DecodeSpecs.rv32DecodeEval e₁.inst).2.2.1 = 1#1 →
          stg₂.ex.rs2 = g₂.archReg2 ⟨(e₁.inst.extractLsb' 20 5).toNat,
            (e₁.inst.extractLsb' 20 5).isLt⟩ := fun h => by
        rw [hSm₂.2.2.2.2.2 h, hNS₂.2.2.1, ← hExInstEq]
      have hCtrlF : ∀ d : Decode.Rv32Decoded.interp,
          let ec := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
            (fn := QType.interpFn) (.const d.2.2.2.1) (.const 0#1)).interp
          let c := (Decode.Rv32DecodedRec.ofQ d).ctrl
          ec.src1Ctrl = c.src1Ctrl.toQ ∧ ec.src2Ctrl = c.src2Ctrl.toQ ∧
          ec.src2ForceZero = c.src2ForceZero ∧ ec.srcLessUns = c.srcLessUns ∧
          ec.srcUseSubLess = c.srcUseSubLess ∧ ec.branchCtrl = c.branchCtrl.toQ ∧
          ec.predBranched = c.predBranched ∧ ec.mem.wb.memEn = c.memEn := by
        rintro ⟨_, _, _, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
          a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, ⟨⟩⟩, ⟨⟩⟩
        have h4 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
        have h2 : ∀ x : BitVec 2, x = (Src1Ctrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        have h2' : ∀ x : BitVec 2, x = (Src2Ctrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        have h2b : ∀ x : BitVec 2, x = (BranchCtrl.ofQ x).toQ := fun x => by
          rcases h4 x with rfl | rfl | rfl | rfl <;> rfl
        dsimp only [StageRegs.ExCtrlRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
          Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ, Core.mkDecExCtrl,
          QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt,
          QType.structUpdAt, QType.default, QType.defaultStruct]
        exact ⟨h2 _, h2' _, rfl, rfl, rfl, h2b _, rfl, rfl⟩
      obtain ⟨hS1c, hS2c, hFz, hLu, hUs, hBrC, hPrB, hMeC⟩ :=
        hCtrlF (DecodeSpecs.rv32DecodeEval e₁.inst)
      dsimp only [br₁, br₂, src₁, src₂, ex₁, ex₂]
      have hExC₁ := hSm₁.2.2.2.1
      have hExC₂ := hSm₂.2.2.2.1
      dsimp only [stg₁, stg₂] at hRs1₁ hRs2₁ hRs1₂ hRs2₂ hExC₁ hExC₂
      rw [hSm₁.1, hSm₁.2.1, hSm₁.2.2.1, hExC₁, hSm₂.1, hSm₂.2.1, hSm₂.2.2.1, hExC₂,
          hS1c, hS2c, hFz, hLu, hUs, hBrC, hPrB, hMeC,
          srcPluginFn_eq_of_rsUse e₁.inst e₁.pc _ _ _ _ hNS₁.2.2.2.2.1 hRs1₁ hRs2₁,
          srcPluginFn_eq_of_rsUse e₁.inst e₁.pc _ _ _ _ hNS₁.2.2.2.2.1 hRs1₂ hRs2₂,
          branchUnitFn_eq_of_rs1Use e₁.inst (e₁.pc.extractLsb' 1 31) _ _ _
            hNS₁.2.2.2.2.1 hRs1₁,
          branchUnitFn_eq_of_rs1Use e₁.inst (e₁.pc.extractLsb' 1 31) _ _ _
            hNS₁.2.2.2.2.1 hRs1₂]
      exact hBridge
  exact ⟨fun hV hM => (hMain hV).1 hM, fun hV hB => (hMain hV).2 hB⟩

/-- **Pipeline `Ex`-Stage Leakage Agreement from `Eventually (byteStepCT ...)`:**
Steps both Kraken states through in-flight `(wbG, memG)` to `exG`, obtains identical
`byteStepDelta`, and discharges the `hExLeak` obligation of `coreBusStep_pubStateEq_lockstep`. -/
theorem exLeak_of_ct_pipeline
    {img : ByteArray} {baseAddr ra : BitVec 32}
    {P₁ P₂ : MachineState 32 → Prop} {kPref L : LeakTrace 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    {g₁ g₂ : PipeGhost} {ks₁ ks₂ : MachineState 32}
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPub : CorePubStateEq s₁ env₁ s₂ env₂)
    (hPipe₁ : PipeGhostInv img baseAddr s₁ env₁ g₁)
    (hPipe₂ : PipeGhostInv img baseAddr s₂ env₂ g₂)
    (hRel₁ : Bao1xKrakenRel s₁ env₁ g₁ ks₁)
    (hRel₂ : Bao1xKrakenRel s₂ env₂ g₂ ks₂)
    (hev₁ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₁ st.ms ∧ st.leak = L)
      ⟨ks₁, kPref⟩)
    (hev₂ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₂ st.ms ∧ st.leak = L)
      ⟨ks₂, kPref⟩)
    (hNotRa : absPc s₁.1 ≠ ra)
    (hSpecEx : SpecExLeakAgree img baseAddr ra s₁ s₂) :
    let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
    let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
    let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
      ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
      ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
    let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
      ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
      ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
    let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
      ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
      ex₁.inst.extractLsb' 7 25, src₁, ())
    let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
      ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
      ex₂.inst.extractLsb' 7 25, src₂, ())
    (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
    (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
      br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)) := by
  by_cases hSpec : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 1#1
  · exact ⟨fun hV => (hSpecEx hV (Or.inl ⟨hSpec.1, Or.inl hSpec.2⟩)).1,
           fun hV => (hSpecEx hV (Or.inl ⟨hSpec.1, Or.inl hSpec.2⟩)).2⟩
  · exact exLeakNS_of_stages_ct_pipeline hM2 hRaOut hPub.stagesEq
      (absPc_eq_of_corePubStateEq hPub) hPipe₁ hPipe₂ hRel₁ hRel₂ hev₁ hev₂ hNotRa hSpecEx hSpec


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
