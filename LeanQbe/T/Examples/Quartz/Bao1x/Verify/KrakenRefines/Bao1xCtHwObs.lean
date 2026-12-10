/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x Hardware Timing-Observation & Live-RTL Data-Independence Lockstep
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) live-RTL 1-cycle data-independence lockstep
theorems on Baochip-1x (`Core.stepCpuAclk`, `CoreBusStep`, `VexCoreBusStep`):

1. **`CtStepViewAt` / `stepCpuAclk_ctView`:** O(N) DAG-preserving Wave 1–4 witness on live
   `Core.stepCpuAclk (st, inp)` exposing all 11 microarchitectural units' inputs, outputs, and
   SRAM/bus commands.
2. **`coreBusStep_pubStateEq_lockstep`:** Given two live `CoreBusStep` transitions from
   `CorePubStateEq`-equivalent bare-M-mode states agreeing on public inputs, deterministic public
   SRAM RDW resolution, and single-cycle ISA leakage on the in-flight `ex` stage (effective memory
   address when `ex` is a memory op; branch decision & target when `ex` is a branch/jump), proves:
   - `CorePubStateEq s₁' env₁' s₂' env₂'` (next-cycle public microarchitectural state agrees
     bit-for-bit across `Fetch`, `Decomp`, `ICache` + 8 SRAMs, `DataCache` control/tags + 4 tag
     SRAMs, `DbusAxi` handshakes, `MulDiv.{counter,divDone}`, `StageRegs` control/PC/valid,
     `RegFile.{bootX0Clr,wbBuf.{valid,rd}}`, `CsrTrap`, `Mmu`, and `Bao1xBusEnvState` bus FSM!)
   - `coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂` (bit-for-bit identical
     external bus, address, and retirement timing observation on this cycle!)
3. **`vexCoreBusStep_pubStateEq_lockstep`:** Lifts `coreBusStep_pubStateEq_lockstep` to the full
   3-clock-domain `VexCoreBusStep` (`qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) under
   `DebugAclkIdle`.
4. **Strict Axiom Audit (`<= std3`):** `#guard_msgs in #print axioms` on every exported theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep

/-! ## 1. Local `QEExpr` / `QExpr` DAG-Preserving Unfolding Helpers -/

private theorem qLet {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.letE nm a body).interp :=
  h a.interp rfl
private theorem qBind {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.bind nm a body).interp :=
  h a.interp rfl
private theorem qUpd {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)} {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2} {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp → ∀ u : (p.plug t).interp,
         u = p.upd s.interp idx.interp (fun _ => x) → P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl
private theorem qSL {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.letE nm a b).interp := h a.interp
private theorem qSB {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.bind nm a b).interp := h a.interp
abbrev bvEq {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a == b)
abbrev bvNe {n : Nat} (a b : BitVec n) : BitVec 1 :=
  BitVec.ofBool (BitVec.ofBool (a == b) == 0#1)
abbrev bvLt {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a.ult b)

private theorem eq_binop {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by rw [h1, h2]

private theorem qseq_bind_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp =
      m.stepFn st arg.interp := rfl
private theorem qseq_bind_pairL_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL Out) (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp = (m.stepFn st arg.interp).1 := rfl
private theorem qcomb_bind_eq {In Out : QType} (m : QCombModule In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (m.body QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      m.eval arg.interp := rfl
private theorem qcomb_call_eq {In Out : QType} (m : QCombModule In Out) (x : In.interp) :
    (QExpr.call (m.body QType.interp QType.interpFn).interp (QExpr.var x)).interp = m.eval x := rfl
private theorem qfns_bind_eq {In Out : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (f QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      evalQFns f arg.interp := rfl
private theorem qfns_bind_pairL_eq {In A B : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In (.pair A B))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL B) (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
        (QExpr.var anf_elem)))).interp) QExpr.tt).interp = (evalQFns f arg.interp).1 := rfl
private theorem qFetchStep_modIn_eq (ft : Fetch.FetchState.interp) (x : Fetch.FetchModIn.interp)
    (r : BitVec 1) (rv : BitVec 32) (h1 : x.1 = r) (h2 : x.2.1 = rv) :
    (Fetch.qFetchStep.stepFn ft x).1 = (Fetch.qFetchStep.stepFn ft (r, rv, x.2.2.1, ())).1 := by
  rcases x with ⟨a, b, c, ⟨⟩⟩; dsimp only at h1 h2; subst h1; subst h2; rfl
private theorem qDecompStep_modIn_eq (dc : Fetch.DecompState.interp) (x : Fetch.DecompModIn.interp)
    (r : BitVec 1) (rv : BitVec 32) (h1 : x.1 = r) (h2 : x.2.1 = rv) :
    (Fetch.qDecompStep.stepFn dc x).1 = (Fetch.qDecompStep.stepFn dc (r, rv, x.2.2.1, ())).1 := by
  rcases x with ⟨a, b, c, ⟨⟩⟩; dsimp only at h1 h2; subst h1; subst h2; rfl
private theorem qStageRegsStep_in_eq (st : StageRegs.PipeStagesState.interp)
    (x : StageRegs.StageRegsStepIn.interp) (r : BitVec 1) (h1 : x.1 = r) :
    (StageRegs.qStageRegsStep.stepFn st x).1 =
      (StageRegs.qStageRegsStep.stepFn st (r, x.2.1, x.2.2.1, ())).1 := by
  rcases x with ⟨x1, x2, x3, ⟨⟩⟩; dsimp only at h1; subst h1; rfl
private theorem qRegFileNext_in_eq (rf : RegFile.RegFileState.interp)
    (x : RegFile.RegFileNextIn.interp) (r : BitVec 1) (rd : BitVec 5) (dat : BitVec 32)
    (fi : BitVec 1) (h1 : x.1 = r) (h2 : x.2.1 = rd) (h3 : x.2.2.1 = dat) (h4 : x.2.2.2.1 = fi) :
    (RegFile.qRegFileNext.stepFn rf x).1 =
      (RegFile.qRegFileNext.stepFn rf (r, rd, dat, fi, ())).1 := by
  rcases x with ⟨a, b, c, d, ⟨⟩⟩; dsimp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl
private theorem bv1_and_one_r (a : BitVec 1) : (a &&& 1#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem qMmuNext_bind_eq (rst : BitVec 1) (m : Mmu.MmuState.qtype.interp)
    (c : Mmu.MmuLookupOut.qtype.interp)
    (arg : QEExpr QType.interp QType.interpFn Mmu.MmuLateIn.qtype) :
    (QExpr.var (QEExpr.bind "anf_elem"
      (QEExpr.bind "anf_elem"
        (QEExpr.bind "anf_elem" arg fun anf_elem =>
          QEExpr.ret (QExpr.binop QBinop.mkPair (QExpr.var c) (QExpr.var anf_elem)))
        fun anf_elem =>
        QEExpr.ret (QExpr.binop QBinop.mkPair (QExpr.var m) (QExpr.var anf_elem)))
      fun anf_elem =>
      QEExpr.ret (QExpr.call (Mmu.mmuNext.body QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var rst) (QExpr.var anf_elem)))).interp).interp =
      Mmu.mmuNext.eval (rst, (m, (c, arg.interp))) := rfl
private theorem qAxiNext_bind_eq (rst : BitVec 1) (axi : DbusAxi.DbusAxiState.interp)
    (arg : QEExpr QType.interp QType.interpFn DbusAxi.DbusAxiIn) :
    (QEExpr.bind "anf_elem"
      (QEExpr.bind "anf_elem" arg fun anf_elem =>
        QEExpr.ret (QExpr.binop QBinop.mkPair (QExpr.var axi) (QExpr.var anf_elem)))
      fun anf_elem =>
      QEExpr.ret (QExpr.call (DbusAxi.dbusAxiNext.body QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var rst) (QExpr.var anf_elem)))).interp =
      DbusAxi.dbusAxiNext.eval (rst, (axi, arg.interp)) := rfl
private theorem mkDcNextIn_exec_of_zero
    (rst : BitVec 1) (dc : DataCache.DataCacheState.interp)
    (dcComb : DataCache.DCacheWbCombOut.interp) (stages : StageRegs.PipeStagesState.interp)
    (arbOut : PipeArb.FourStageArbOut.interp) (wbCommit : PipeArb.WbCommit.interp)
    (axiOut : DbusAxi.DbusAxiOut.interp) (dtlbOut : Mmu.DtlbOut.qtype.interp)
    (sramRd : QExpr QType.interp QType.interpFn DataCache.DCacheSramRdIn) (srcAddSub : BitVec 32)
    (dcWbValid : BitVec 1) :
    (Core.mkDcNextIn (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var dc)
      (.var dcComb) (.var stages) (.var arbOut) (.var wbCommit) (.var axiOut) (.var dtlbOut)
      sramRd (.var srcAddSub) (.var 0#1) (.var 0#1) (.var dcWbValid)).interp.2.2.2.1 =
    ((stages.1.1 &&& stages.1.2.2.2.2.1.1.1.2.2.2.1),
     srcAddSub.extractLsb' 0 12,
     (stages.1.2.2.2.2.1.1.1.2.2.2.2.2.1, stages.1.2.2.1.extractLsb' 12 2,
      stages.1.2.2.2.2.1.1.1.2.2.2.2.1,
      stages.1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (stages.1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
      (stages.1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ()), ()) := by
  dsimp only [Core.mkDcNextIn, Lsu.mkDcExecReq, Lsu.dcReqOfCtrlBody,
    DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype,
    DataCache.DCacheExecIn, DataCache.DCacheExecInRec.qtype,
    Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Lsu.LsuCtrlIn, Lsu.LsuCtrlInRec.qtype,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype,
    StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  change ((stages.1.1 &&& stages.1.2.2.2.2.1.1.1.2.2.2.1) ||| 0#1,
    srcAddSub.extractLsb' 0 12,
    (stages.1.2.2.2.2.1.1.1.2.2.2.2.2.1 &&& BitVec.ofBool (0#1 == 0#1),
     if (0#1 != 0#1) = true then 2#2 else stages.1.2.2.1.extractLsb' 12 2,
     stages.1.2.2.2.2.1.1.1.2.2.2.2.1 &&& BitVec.ofBool (0#1 == 0#1),
     stages.1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 &&& BitVec.ofBool (0#1 == 0#1),
     (stages.1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
     (stages.1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ()), ()) = _
  simp only [show (0#1 != 0#1) = false by decide, show BitVec.ofBool (0#1 == 0#1) = 1#1 by decide,
    Bool.false_eq_true, ↓reduceIte, bv1_or_zero, bv1_and_one_r]

/-! ## 2. Complete O(N) DAG-Preserving CT Step View (`CtStepViewAt`) -/

/-- Complete O(N) DAG-preserving Wave 1–4 witness on live `Core.stepCpuAclk (st, inp)` exposing
all 11 microarchitectural units' combinational inputs/outputs, next-state updates, SRAM commands,
and external bus commands. -/
structure CtStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  axiOut      : DbusAxi.DbusAxiOut.interp
  dcWbValid   : BitVec 1
  dcComb      : DataCache.DCacheWbCombOut.interp
  csrEarly    : CsrTrap.CsrTrapEarlyOut.interp
  mmuComb     : Mmu.MmuLookupOut.qtype.interp
  icMmu       : ICache.ICacheMmuLatch.interp
  icRes       : ICache.ICacheLookupOut.interp
  ibusCls     : Fetch.IbusRspOut.interp
  stitch      : Fetch.RvcStitchOut.interp
  dec         : Decode.Rv32Decoded.interp
  icFlush     : BitVec 1
  srcOut      : AluBranchShift.SrcOut.qtype.interp
  exAluOut    : BitVec 32
  exBrOut     : AluBranchShift.BranchOut.qtype.interp
  exShift1    : BitVec 32
  exStoreData : BitVec 32
  csrRmw      : CsrTrap.CsrRmwOut.interp
  memRfComb   : BitVec 32
  wbOut       : RegFile.WbStageOut.interp
  wbCommit    : PipeArb.WbCommit.interp
  rs1Res      : RegFile.ResolveOperandOut.interp
  rs2Res      : RegFile.ResolveOperandOut.interp
  arbIn       : PipeArb.FourStageArbIn.interp
  arbOut      : PipeArb.FourStageArbOut.interp
  jumpIn      : PipeArb.JumpArbIn.interp
  jumpOut     : PipeArb.JumpArbOut.interp
  pcSel       : BitVec 32
  forceDp     : BitVec 1
  ptwShare    : BitVec 1
  mmuClr      : BitVec 1
  fIn         : Fetch.FetchStepIn.interp
  dIn         : Fetch.DecompStepIn.interp
  stgArb      : StageRegs.StageArbCtrl.interp
  stgDp       : StageRegs.StageDatapathIn.interp
  csrNextIn   : CsrTrap.CsrTrapNextIn.interp
  mmuLateIn   : Mmu.MmuLateIn.qtype.interp
  icNextIn    : ICache.ICacheNextModIn.interp
  dcIn        : DataCache.DCacheNextIn.interp
  axiNextIn   : DbusAxi.DbusAxiIn.interp
  hW1         :
    axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧
    qget(coreO.dbusAxi) = axiOut ∧
    dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
      (cpuStages st).2.2.2.1.2.1) ∧
    dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
      (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
      axiOut.2.1.2.1, ()) ∧
    csrEarly = CsrTrap.csrTrapEarlyMod.eval (cpuCsrTrap st,
      (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
       inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()),
      (cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.1.1,
      ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
       dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
       (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
       dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()), ()) ∧
    mmuComb = Mmu.mmuLookup.eval (cpuMmu st,
      (csrEarly.2.1.1.1, csrEarly.2.1.1.2.2.1.extractLsb' 0 20, csrEarly.2.1.2.1,
       csrEarly.2.1.2.2.1, csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap st).1.1, (cpuCsrTrap st).1.2.1.1, inp.2.2.2.2.2.2.1.1.2.2.1,
      (cpuFetch st).2.2.1.extractLsb' 12 20, (cpuStages st).2.2.2.1.1,
      (cpuDCache st).1.1.1, (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ())
  hW2         :
    icMmu = ((mmuComb.1.2.2.2.2.1, mmuComb.1.2.1, mmuComb.1.1, mmuComb.1.2.2.1,
              mmuComb.1.2.2.2.1, ()), (cpuFetch st).2.2.1.extractLsb' 0 12, ()) ∧
    icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1, icMmu,
      inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
    qget(coreO.ibusCmd) = (qget(icRes.memCmdValid), qget(icRes.memCmdAddr),
      qget(icRes.memCmdSize), ()) ∧
    ibusCls = (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
      (.var (cpuFetch st).2.2.2.2.1) (.var icRes.2.2.2.2.2.1)
      (.var icRes.2.2.2.2.2.2.1) (.var icRes.2.2.2.1)
      (.var icRes.2.2.2.2.1)).interp ∧
    stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp st))
      (.var ((cpuFetch st).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusCls.2.2.2.1)
      (.var icRes.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.1)
      (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.2.1)).interp ∧
    dec = Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1 ∧
    icFlush = (stitch.2.2.2.2.2.1 &&&
      (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 14 1 == 0#1) &&&
       (stitch.2.2.2.2.2.2.2.1.extractLsb' 12 1 &&&
        (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 6 1 == 0#1) &&&
         stitch.2.2.2.2.2.2.2.1.extractLsb' 3 1)))) ∧
    wbOut = evalQFns RegFile.wbStageCombFn ((cpuStages st).2.2.1.1,
      (cpuStages st).2.2.1.2.2.1.2.1, (cpuStages st).2.2.1.2.2.2.2.1,
      (cpuStages st).2.2.1.2.2.2.1.2.1, (cpuAesZkn st).2.1,
      (cpuStages st).2.2.1.2.2.2.1.2.2.1, (cpuMulDiv st).2.2.1.1,
      (cpuMulDiv st).2.2.1.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
      (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
      dcComb.1.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, ())
  hDp2        :
    let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
    let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
    srcOut = evalQFns AluBranchShift.srcPluginFn (ex.isRvc, ex.rs1, ex.rs2, ex.pc,
      ex.inst.extractLsb' 7 25, ex.ctrl.src1Ctrl, ex.ctrl.src2Ctrl,
      ex.ctrl.src2ForceZero, ex.ctrl.srcLessUns, ex.ctrl.srcUseSubLess, ()) ∧
    exAluOut = evalQFns AluBranchShift.intAluFn
      (ex.ctrl.aluCtrl, ex.ctrl.aluBwCtrl, srcOut, ()) ∧
    exBrOut = evalQFns AluBranchShift.branchUnitFn (ex.ctrl.branchCtrl,
      ex.ctrl.predBranched, ex.isRvc, ex.rs1, ex.pc.extractLsb' 1 31,
      ex.inst.extractLsb' 7 25, srcOut, ()) ∧
    exShift1 = evalQFns AluBranchShift.shiftStage1Fn
      (ex.ctrl.mem.shiftCtrl, srcOut.1, srcOut.2.1.extractLsb' 0 5, ()) ∧
    exStoreData = Lsu.lsuStoreAlignMod.eval (ex.inst.extractLsb' 12 2, ex.rs2, ()) ∧
    memRfComb = evalQFns AluBranchShift.memResultMuxFn (mem.valid, mem.ctrl.shiftCtrl,
      mem.ctrl.isDiv, mem.ctrl.isCsr, mem.shiftRight, mem.rfData,
      (cpuMulDiv st).1.2.2.1, csrEarly.2.2.2.2.1, ())
  hW3         :
    let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
    let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
    let wb := StageRegs.WbStageRec.ofQ (cpuStages st).2.2.1
    wbCommit = PipeArb.wbCommitEval.eval (wb.valid, wb.ctrl.memEn, (cpuStages st).2.2.2.1.2.1,
      wb.ctrl.rfWe, wb.ctrl.envCtrl, dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
    rs1Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.1,
      stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5,
      (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
      (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
      (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
    rs2Res = RegFile.resolveOperand.eval (cpuRegFile st, dec.2.2.1,
      stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5,
      (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
      (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
      (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
    arbOut = PipeArb.fourStageArb.eval arbIn ∧
    jumpOut = PipeArb.jumpArb.eval jumpIn ∧
    pcSel = evalQFns Fetch.nextPcFn ((cpuFetch st).2.2.1, (cpuFetch st).2.1,
      (cpuFetch st).2.2.2.2.2.1, (cpuDecomp st).2.2.2.2.2.1, ibusCls.2.1,
      jumpOut.1, jumpOut.2.1, ())
  hArbDet     :
    -- `arbIn`, `jumpIn`, `forceDp`, `ptwShare`, `mmuClr`, `fIn`, `dIn`, `icNextIn` depend ONLY
    -- on public state & public Wave 1–3 outputs!
    arbIn = (inp.1,
      (stitch.2.2.2.2.2.1,
       ((bvNe (cpuMmu st).2.2.1.1 0#3 &&&
         ((cpuMmu st).2.2.1.2.1.extractLsb' 1 1 &&& (stitch.2.2.2.2.2.1 &&&
           dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) |||
        (bvEq inp.2.2.2.2.2.2.1.2.2.1.1 2#3 |||
         (mmuComb.2.2.2.1 |||
          ((stitch.2.2.2.2.2.1 &&& (rs1Res.1 ||| rs2Res.1)) |||
           ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
             ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
                (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
              ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
               ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
                BitVec.ofBool (bvLt csrEarly.1
                  ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))) |||
            (((cpuCsrTrap st).2.1.1.1 &&&
              (BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
                inp.2.2.2.2.2.2.1.1.2.2.2.2.1) == 0#1) &&& stitch.2.2.2.2.2.1)) |||
             (wbCommit.2.2.2.2.1 |||
              (((cpuStages st).2.1.1 &&&
                BitVec.ofBool ((cpuStages st).2.1.2.2.2.1.1.1 == EnvCtrl.xret.toQ)) |||
               ((cpuStages st).1.1 &&&
                BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ)))))))))),
       0#1, inp.2.2.2.2.2.2.1.2.2.1.2.1,
       ((stitch.2.2.2.2.2.1 &&&
         dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) |||
        ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1)),
       ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1), ()),
      ((cpuStages st).1.1,
       (dcComb.1.1 ||| ((cpuStages st).1.1 &&&
         (dcComb.1.2.1 ||| ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 |||
          (((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 &&&
            BitVec.ofBool (dcComb.1.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) |||
           ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.wfi.toQ) &&&
             BitVec.ofBool ((cpuCsrTrap st).2.1.2.1 == 0#1)) |||
            (((cpuStages st).1.2.2.2.2.1.1.2.2.1 |||
              (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) &&&
             ((cpuStages st).2.1.1 ||| (cpuStages st).2.2.1.1)))))))),
       0#1,
       ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
         (BitVec.ofBool ((cpuStages st).2.1.1 == 0#1) &&&
          BitVec.ofBool ((cpuStages st).2.2.1.1 == 0#1)))),
       ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
         ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
            (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
          ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
           ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
            BitVec.ofBool (bvLt csrEarly.1
              ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))) |||
        ((cpuStages st).1.1 &&&
         (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
           (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) |||
            BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
              (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp |||
              ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
                (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp &&&
               (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
          ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
            bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2)) |||
           (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
            (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
             BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
               BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1))))))),
       ((cpuStages st).1.1 &&&
        (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
          (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) |||
           BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
             (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp |||
             ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
               (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp &&&
              (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
         ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
           bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2)) |||
          (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
           (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
            BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
              BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1)))))), ()),
      ((cpuStages st).2.1.1,
       ((cpuStages st).2.1.1 &&& ((cpuStages st).2.1.2.2.2.1.2.2.2.1 &&&
         BitVec.ofBool ((cpuMulDiv st).1.2.2.2.2.1 == 0#1))),
       0#1, 0#1, ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1), 0#1, ()),
      ((cpuStages st).2.2.1.1, wbCommit.2.2.2.1, 0#1, 0#1,
       (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
         (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))),
       (wbCommit.2.1 ||| wbCommit.2.2.1), ()), ())
  hJmpDet     :
    jumpIn.1 = (wbCommit.2.1, (cpuStages st).2.2.1.2.1, ()) ∧
    jumpIn.2.1.1 =
      (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
    jumpIn.2.1.2.1 = (if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 != 0#1) = true then
        (cpuCsrTrap st).1.2.2.2.2.1.2.2.1
      else if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 != 0#1) = true then
        (cpuCsrTrap st).1.2.2.2.2.2.1.2.2.1
      else BitVec.cast (by decide : 30 + 2 = 32)
        ((if ((if ((cpuCsrTrap st).2.1.2.2.1.2.2.2.1 != 0#1) = true then
            (BitVec.ofBool ((csrEarly.1 : BitVec 2).extractLsb' 1 1 == 0#1) &&&
             (CsrTrap.medelegHit (var := QType.interp) (fn := QType.interpFn)
               (.var (cpuCsrTrap st).1.2.2.2.1) (.var (cpuCsrTrap st).2.1.2.2.1.2.1)).interp)
          else BitVec.ofBool ((cpuCsrTrap st).2.1.1.2.1 == 0#1)) != 0#1) = true
         then (cpuCsrTrap st).1.2.2.2.2.2.1.1 else (cpuCsrTrap st).1.2.2.2.2.1.1) ++ 0#2)) ∧
    jumpIn.2.2.1 = (((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
      BitVec.cast (by decide : 31 + 1 = 32)
        ((cpuStages st).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1), ()) ∧
    jumpIn.2.2.2.1 = ((((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
      ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
         (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
       ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
        ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
         BitVec.ofBool (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))),
      (cpuDecomp st).1, ()) ∧
    jumpIn.2.2.2.2.1 =
      ((stitch.2.2.2.2.2.1 &&&
        dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       (cpuDecomp st).1 +
         (if (bvEq dec.2.2.2.1.2.2.1 BranchCtrl.jal.toQ != 0#1) = true
          then (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
                  (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp
          else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                  (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp), ())
  hW4Front    :
    cpuFetch cpuN = (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 ∧
    cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
    cpuICache cpuN = (evalQFns ICache.icacheNextFn icNextIn).1 ∧
    qget(coreO.sramCmd.icacheBanks) = (evalQFns ICache.icacheNextFn icNextIn).2.1 ∧
    qget(coreO.sramCmd.icacheTags) = (evalQFns ICache.icacheNextFn icNextIn).2.2 ∧
    fIn = ((icRes.1 ||| icFlush), (cpuDecomp st).2.2.2.2.2.1, arbOut.1.2.2.2.1,
      arbIn.2.1.2.2.2.2.1, stitch.2.2.2.1, ibusCls.1,
      (bvNe (cpuMmu st).2.2.1.1 0#3 &&& (cpuMmu st).2.2.1.2.1.extractLsb' 0 1),
      ((((BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
           ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)) |||
         ((BitVec.ofBool ((wbCommit.2.1 ||| (wbCommit.2.2.1 |||
             (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) == 0#1) &&&
           (cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 2 1) |||
          ((BitVec.ofBool (arbOut.2.1.1 == 0#1) &&&
            ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 1 1 ||| arbIn.2.2.1.2.2.2.2.2.1)) |||
           (BitVec.ofBool (arbOut.1.1 == 0#1) &&&
            ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 0 1 ||| arbIn.2.1.2.2.2.2.2.1))))) |||
        ((csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) |||
         (arbIn.2.2.1.2.2.2.1 ||| (inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
          (inp.2.2.2.2.2.2.1.1.2.2.2.2.1 &&&
           ((cpuFetch st).2.2.2.1 ||| (cpuFetch st).2.2.2.2.1))))))),
      (arbOut.1.2.1 ||| ((arbIn.2.1.2.2.2.2.1 &&& BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1)) |||
        ibusCls.2.1)),
      ibusCls.2.1, jumpOut.1, jumpOut.2.1, ()) ∧
    dIn = (icRes.2.2.1, arbOut.1.2.2.2.1, arbOut.1.2.1, arbIn.2.1.2.2.2.2.1,
      arbOut.1.2.2.2.2.2.1, jumpOut.1, jumpOut.2.1, ibusCls.2.2.2.1, stitch.1,
      stitch.2.1, stitch.2.2.1, stitch.2.2.2.1, stitch.2.2.2.2.1,
      stitch.2.2.2.2.2.2.1, ()) ∧
    icNextIn = (inp.1, cpuICache st, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
      (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
       (cpuFetch st).2.2.2.1,
       BitVec.ofBool (((BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1) &&&
         ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
           (arbIn.2.1.2.2.2.2.1 ||| BitVec.ofBool (stitch.2.2.2.1 == 0#1))) &&&
          BitVec.ofBool (ibusCls.1 == 0#1))) &&&
         BitVec.ofBool ((bvNe (cpuMmu st).2.2.1.1 0#3 &&&
           (cpuMmu st).2.2.1.2.1.extractLsb' 0 1) == 0#1)) == 0#1),
       BitVec.ofBool (((BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1) &&&
         ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
           (arbIn.2.1.2.2.2.2.1 ||| BitVec.ofBool (stitch.2.2.2.1 == 0#1))) &&&
          BitVec.ofBool (ibusCls.1 == 0#1))) == 0#1)),
       ((cpuFetch st).2.2.2.2.1 &&& (icRes.2.2.2.1 &&&
         (BitVec.ofBool (icRes.2.2.2.2.2.1 == 0#1) &&&
          BitVec.ofBool (icRes.2.2.2.2.2.2.1 == 0#1)))),
       inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
       bvNe inp.2.2.2.1.2.2.2.1 AxiResp.okay.toQ, ()), ())
  hW4Pipe     :
    cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1, stgArb, stgDp, ())).1 ∧
    stgArb = (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1, arbOut.2.1.2.2.2.2.1,
      arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1,
      arbOut.2.2.2.1.2.2.2.1, arbOut.2.2.2.1.2.1,
      (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()) ∧
    stgDp = ((cpuDecomp st).1, stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.2.1,
      (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn) (.const dec.2.2.2.1)
        (.const (BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.2.2.1 == 0#1) &&&
          ((bvEq qget(dec.ctrl.envCtrl) EnvCtrl.ebreak.toQ |||
            (Debug.anyBpHit (var := QType.interp) (fn := QType.interpFn)
              (.var inp.2.2.2.2.2.2.1.2.1) (.var (cpuDecomp st).1)).interp) &&&
           (inp.2.2.2.2.2.2.1.1.1 &&& BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)))))).interp,
      rs1Res.2.1, rs2Res.2.1, exAluOut, exBrOut.1, exBrOut.2.1, exShift1, exStoreData,
      memRfComb, forceDp, BitVec.cast (by decide : 30 + 2 = 32) (mmuComb.2.2.1 ++ 0#2),
      dcComb.1.2.1, mmuClr, ()) ∧
    (mmuComb.2.2.2.1 = 0#1 → forceDp = 0#1 ∧ ptwShare = 0#1) ∧
    ((cpuStages st).2.2.2.1.2.1 = 0#1 → mmuClr = 0#1) ∧
    cpuRegFile cpuN = (RegFile.qRegFileNext.stepFn (cpuRegFile st)
      (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1 ∧
    cpuMulDiv cpuN = (MulDiv.qMulDiv.stepFn (cpuMulDiv st)
      ((inp.1, arbOut.2.2.2.1.2.2.2.1, (cpuStages st).2.1.1,
        (cpuStages st).2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.1.2.2.1.2.2.2.1.extractLsb' 1 1,
        (cpuStages st).1.2.2.2.2.1.1.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 13 1,
        (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
        (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
        (cpuStages st).1.2.2.2.2.2.1, (cpuStages st).1.2.2.2.2.2.2.1, ()),
       arbOut.2.2.1.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 12 2,
       (cpuStages st).2.2.1.2.2.1.2.1.extractLsb' 0 2, ())).1
  hW4PrivMem  :
    cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
    csrNextIn = (inp.1, cpuCsrTrap st, csrEarly, csrRmw,
      (arbOut.1.2.2.2.1, arbOut.1.1, arbOut.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.1,
       arbOut.2.2.2.1.2.2.2.1, ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1),
       arbIn.2.2.1.2.2.2.1, ()),
      inp.2.2.1,
      (stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.1,
       (BitVec.ofBool (stitch.2.2.2.2.2.1 == 0#1) ||| dec.1),
       (cpuFetch st).2.2.2.2.1, icRes.2.2.2.1, icRes.2.2.2.2.2.1, icRes.2.2.2.2.2.2.1,
       icRes.2.2.2.2.1, (cpuFetch st).2.2.2.2.2.1.extractLsb' 2 30, ()),
      ((cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.2.2.1,
       (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1,
       (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1,
       (cpuStages st).1.2.2.2.2.1.1.1.1, (cpuStages st).1.2.2.1, ()),
      ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.1, (cpuStages st).2.2.1.2.1,
       (cpuStages st).2.2.1.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()),
      (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
       inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()), ()) ∧
    cpuMmu cpuN = Mmu.mmuNext.eval (inp.1, (cpuMmu st, (mmuComb, mmuLateIn))) ∧
    mmuLateIn.1 = (((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 &&&
      ((cpuStages st).1.1 &&& (BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) &&&
       BitVec.ofBool (arbOut.2.1.2.1 == 0#1)))) |||
      (((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
          (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
        ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
         ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
          BitVec.ofBool (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1))))) &&&
       BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1))) ∧
    mmuLateIn.2.1 =
      (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
    mmuLateIn.2.2.1 = BitVec.ofBool (((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 |||
      ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 2 1 |||
       (cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 1 1)) == 0#1) ∧
    mmuLateIn.2.2.2.1 = BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) ∧
    mmuLateIn.2.2.2.2.1 = (cpuStages st).1.1 ∧
    mmuLateIn.2.2.2.2.2.1 = (cpuStages st).2.1.1 ∧
    mmuLateIn.2.2.2.2.2.2.1 = (cpuStages st).2.1.2.2.2.1.1.2.2.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.1 = (cpuStages st).2.2.1.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.1 = dcComb.1.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.1 = (cpuFetch st).2.2.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.2.1 = (cpuFetch st).2.2.1.extractLsb' 12 20 ∧
    ((cpuStages st).2.2.2.1.2.1 = 0#1 → mmuLateIn.2.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1) ∧
    cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
    qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1 ∧
    dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
    (forceDp = 0#1 → ptwShare = 0#1 →
      dcIn.2.2.2.1 = (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.1),
        srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 12 2,
         (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (cpuStages st).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         (cpuStages st).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ())) ∧
    dcIn.2.2.2.2.1 =
      ((((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.1.1.2.2.2.1) |||
        (cpuStages st).2.2.2.1.1),
       arbOut.2.2.1.2.2.2.1, (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
       (BitVec.cast (by decide : 20 + 12 = 32) (mmuComb.2.1.2.2.2.2.2.2.1 ++
          (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
        mmuComb.2.1.1, mmuComb.2.1.2.1, mmuComb.2.1.2.2.2.1,
        mmuComb.2.1.2.2.1, mmuComb.2.1.2.2.2.2.1, mmuComb.2.1.2.2.2.2.2.1, ()), ()) ∧
    dcIn.2.2.2.2.2.1 = (dcWbValid, arbOut.2.2.2.1.2.2.2.1, wbCommit.1,
      (cpuStages st).2.2.1.2.2.2.2.2.1, ()) ∧
    dcIn.2.2.2.2.2.2.1 =
      (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       bvNe ((cpuStages st).1.2.2.1.extractLsb' 15 5) 0#5,
       (cpuStages st).1.2.2.2.2.2.1.extractLsb' 5 7, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
       axiOut.2.1.2.1, ()) ∧
    dcIn.2.2.2.2.2.2.2.1 = inp.2.2.2.2.2.1.2.2.1 ∧
    cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st, axiNextIn)) ∧
    axiNextIn = (dcComb.2.1.1,
      (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.1,
       dcComb.2.1.2.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.2.1, ()),
      inp.2.2.2.2.1.1, inp.2.2.2.2.1.2.1, inp.2.2.2.2.1.2.2.1.2.2.2.1, inp.2.2.2.2.1.2.2.2.1,
      inp.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1, inp.2.2.2.2.1.2.2.2.2.1.2.2.1,
      inp.2.2.2.2.1.2.2.2.2.1.2.1, ())

abbrev CtStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  CtStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

private def CtGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop := Nonempty (CtStepViewAt st inp out.1 out.2.1)
private def CtBody (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (cpuN : CpuAclkState.interp) : Prop :=
  Nonempty (CtStepViewAt st inp cpuN coreO)
private def CtBody2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) : Prop :=
  Nonempty (CtStepViewAt st inp cpuN coreO)

set_option maxHeartbeats 1200000 in
/-- **Complete O(N) DAG-Preserving `Core.stepCpuAclk` CT View (`stepCpuAclk_ctView`):**
Extracts all 11 microarchitectural unit transitions and outputs without exponential unfolding. -/
theorem stepCpuAclk_ctView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (CtStepView st inp) := by
  have hMain : CtGoal st inp (Core.combEval Core.stepCpuAclk (st, inp)) := by
    dsimp only [Core.combEval, Core.stepCpuAclk]; repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    refine qLet fun st_ hSt => qLet fun inp_ hInp => qLet fun rst hRst => qLet fun ft hFt =>
      qLet fun decSt hDecSt => qLet fun stages hStages => qLet fun ex hEx => qLet fun mem hMem =>
      qLet fun wb hWb => qLet fun ptwSh hPtwSh => qLet fun rf hRf => qLet fun md hMd =>
      qLet fun aes hAes => qLet fun csr hCsr => qLet fun mmu hMmu => qLet fun ic hIc =>
      qLet fun dc hDc => qLet fun axi hAxi => qLet fun dbgM hDbgM => qLet fun dbgCtrl hDbgCtrl =>
      qLet fun dbgInj hDbgInj => qLet fun axiOut hAxiOut => qLet fun dcWbValid hDcWbValid =>
      qBind fun dcComb hDcComb => qLet fun dcCpu hDcCpu => qLet fun dcMem hDcMem =>
      qBind fun dbgCtrlT hDbgCtrlT => qBind fun csrEarly hCsrEarly => qLet fun mmuView hMmuView =>
      qBind fun mmuRes hMmuRes => qLet fun itlbOut hItlbOut => qLet fun dtlbOut hDtlbOut =>
      qBind fun icMmu hIcMmu => qBind fun icRes hIcRes => qBind fun ibusCls hIbusCls =>
      qBind fun stitch hStitch => qLet fun dec hDec => qLet fun icFlush hIcFlush =>
      qLet fun icPrefHalt hIcPrefHalt => qBind fun srcOut hSrcOut => qBind fun exAluOut hExAluOut =>
      qBind fun exBrOut hExBrOut => qBind fun exShift1 hExShift1 =>
      qBind fun exStoreData hExStoreData => qBind fun csrRmw hCsrRmw =>
      qBind fun memRfComb hMemRfComb => qBind fun wbStageOut hWbStageOut =>
      qBind fun wbCommit hWbCommit => qBind fun exTap hExTap => qBind fun memTap hMemTap =>
      qBind fun wbTap hWbTap => qBind fun rs1Res hRs1Res => qBind fun rs2Res hRs2Res =>
      qLet fun effPriv hEffPriv => qLet fun allowIrq hAllowIrq => qLet fun wt hWt =>
      qLet fun csrJumpValid hCsrJumpValid => qLet fun exDbgBreakFire hExDbgBreakFire =>
      qLet fun branchJumpValid hBranchJumpValid => qLet fun oh hOh =>
      qLet fun privTooLow hPrivTooLow => qLet fun csrSelfExc hCsrSelfExc =>
      qLet fun csrWriteSatp hCsrWriteSatp => qLet fun reschedNxt hReschedNxt =>
      qLet fun mmuBusy hMmuBusy => qLet fun predJumpVal hPredJumpVal =>
      qLet fun anyDecExc hAnyDecExc => qLet fun decFlushNext hDecFlushNext =>
      qLet fun wbExcValid hWbExcValid => qLet fun exSelfStuck hExSelfStuck =>
      qLet fun decSelfStuck hDecSelfStuck => qBind fun arbOut hArbOut =>
      qLet fun medHitJump hMedHitJump => qLet fun tgtPrivIsS hTgtPrivIsS =>
      qLet fun csrJumpPc hCsrJumpPc => qLet fun dInstHi hDInstHi =>
      qLet fun predImmJ hPredImmJ => qLet fun predImmB hPredImmB =>
      qLet fun predJumpPc hPredJumpPc => qBind fun jumpOut hJumpOut =>
      qBind fun pcSel hPcSel => qLet fun wbFlushNext hWbFlushNext =>
      qLet fun anyExcVal hAnyExcVal => qLet fun ibusFlush hIbusFlush =>
      qLet fun fetcherHalt hFetcherHalt => qLet fun mmuIbusBusy hMmuIbusBusy =>
      qLet fun s1OutRdy hS1OutRdy => qLet fun s1InRdy hS1InRdy =>
      qLet fun pipeNoExcPending hPipeNoExc => qLet fun forceDp hForceDp =>
      qLet fun ptwDbusShare hPtwDbusShare => qLet fun mmuClr hMmuClr =>
      qBind fun fetchRes hFetchRes => qBind fun decompRes hDecompRes =>
      qLet fun bpHit hBpHit => qLet fun decDoEbreak hDecDoEbreak =>
      qBind fun decExCtrl hDecExCtrl => qBind fun stagesRes hStagesRes =>
      qBind fun rfRes hRfRes => qBind fun mdRes hMdRes => qSB fun _ =>
      qLet fun decFlCsr hDecFlCsr => qBind fun csrNextIn hCsrNextIn =>
      qLet fun csrNext hCsrNext => qBind fun dcWordLd hDcWordLd =>
      qLet fun dcRspData hDcRspData => qBind fun ptwPte hPtwPte =>
      qBind fun ptwRspDc hPtwRspDc => qLet fun mmuFlAll hMmuFlAll =>
      qBind fun mmuNext hMmuNext => qLet fun icFillV hIcFillV =>
      qBind fun icNext hIcNext => qLet fun dcExecAddr hDcExecAddr =>
      qBind fun dcNextIn hDcNextIn => qLet fun dcNext hDcNext =>
      qBind fun axiNext hAxiNext => qBind fun cpuNext hCpuNext =>
      qBind fun coreOut hCoreOut => qSB fun _ => ?_
    repeat first | (refine qLet fun _ _ => ?_) | (refine qBind fun _ _ => ?_)
    rename_i u7 hU7 u5 hU5 u3 hU3 u1 hU1
    have hStEq : st_ = st := hSt; have hInpEq : inp_ = inp := hInp; subst st_; subst inp_
    have hRstEq : rst = inp.1 := hRst; have hFtEq : ft = cpuFetch st := hFt
    have hDecEq : decSt = cpuDecomp st := hDecSt; have hStgEq : stages = cpuStages st := hStages
    have hExEq : ex = (cpuStages st).1 := by rw [hEx, hStgEq]; rfl
    have hMemEq : mem = (cpuStages st).2.1 := by rw [hMem, hStgEq]; rfl
    have hWbEq : wb = (cpuStages st).2.2.1 := by rw [hWb, hStgEq]; rfl
    have hPtwShEq : ptwSh = (cpuStages st).2.2.2.1 := by rw [hPtwSh, hStgEq]; rfl
    have hRfEq : rf = cpuRegFile st := hRf; have hMdEq : md = cpuMulDiv st := hMd
    have hAesEq : aes = cpuAesZkn st := hAes; have hCsrEq : csr = cpuCsrTrap st := hCsr
    have hMmuEq : mmu = cpuMmu st := hMmu; have hIcEq : ic = cpuICache st := hIc
    have hDcEq : dc = cpuDCache st := hDc; have hAxiEq : axi = cpuDbusAxi st := hAxi
    have hDbgCtrlEq : dbgCtrl = inp.2.2.2.2.2.2.1.1 := by rw [hDbgCtrl, hDbgM]; rfl
    have hDbgInjEq : dbgInj = inp.2.2.2.2.2.2.1.2.2.1 := by rw [hDbgInj, hDbgM]; rfl
    have hDbgCtrlTEq : dbgCtrlT = (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1,
        inp.2.2.2.2.2.2.1.1.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.1,
        inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()) := by rw [hDbgCtrlT, hDbgCtrlEq]; rfl
    have hAxiOutEq : axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) := by
      rw [hAxiOut, ← hAxiEq]; rfl
    have hDcWbValidEq : dcWbValid = (((cpuStages st).2.2.1.1 &&&
        (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) ||| (cpuStages st).2.2.2.1.2.1) := by
      rw [hDcWbValid, ← hWbEq, ← hPtwShEq]; rfl
    have hDcCombEq : dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
        (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
        axiOut.2.1.2.1, ()) := by
      rw [hDcComb, qcomb_bind_eq DataCache.dcacheWbCombMod, ← hDcEq, ← hWbEq]; rfl
    have hDcCpuEq : dcCpu = dcComb.1 := hDcCpu; have hDcMemEq : dcMem = dcComb.2.1 := hDcMem
    have hCsrEarlyEq : csrEarly = CsrTrap.csrTrapEarlyMod.eval (cpuCsrTrap st,
        (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
         inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()),
        (cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.1.1,
        ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
         dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
         (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
         dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()), ()) := by
      rw [hCsrEarly, qcomb_bind_eq CsrTrap.csrTrapEarlyMod, ← hCsrEq, ← hDbgCtrlTEq,
          ← hExEq, ← hWbEq, ← hDcCpuEq]; congr 1
    have hMmuCombEq : mmuRes = Mmu.mmuLookup.eval (cpuMmu st,
        (csrEarly.2.1.1.1, csrEarly.2.1.1.2.2.1.extractLsb' 0 20, csrEarly.2.1.2.1,
         csrEarly.2.1.2.2.1, csrEarly.2.1.2.2.2.1, ()),
        (cpuCsrTrap st).1.1, (cpuCsrTrap st).1.2.1.1, inp.2.2.2.2.2.2.1.1.2.2.1,
        (cpuFetch st).2.2.1.extractLsb' 12 20, (cpuStages st).2.2.2.1.1,
        (cpuDCache st).1.1.1, (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
      rw [hMmuRes, qcomb_bind_eq Mmu.mmuLookup, hMmuEq, hMmuView, hCsrEq, hDbgCtrlEq,
          hFtEq, hPtwShEq, hDcEq, hMemEq]; congr 1
    have hIcMmuEq : icMmu = ((mmuRes.1.2.2.2.2.1, mmuRes.1.2.1, mmuRes.1.1, mmuRes.1.2.2.1,
        mmuRes.1.2.2.2.1, ()), (cpuFetch st).2.2.1.extractLsb' 0 12, ()) := by
      rw [hIcMmu, hItlbOut, hFtEq]; rfl
    have hIcResEq : icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1,
        icMmu, inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) := by
      rw [hIcRes, qfns_bind_eq ICache.icacheLookupFn, hIcEq, hFtEq]; congr 1
    have hWbComEv : wbCommit = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
        (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
        (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
        dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
        dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) := by
      rw [hWbCommit, qcomb_bind_eq PipeArb.wbCommitEval]
      change PipeArb.wbCommitEval.eval (wb.1, wb.2.2.2.1.2.2.2.1, ptwSh.2.1,
        wb.2.2.2.1.2.2.2.2.2.2.1, wb.2.2.2.1.1, dcCpu.2.2.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.1,
        dcCpu.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.1, ()) = _
      rw [hWbEq, hPtwShEq, hDcCpuEq]
    dsimp only [CtGoal]; change CtBody st inp u1.2.1 u1.1
    have hU1_1 : u1.1 = cpuNext := by
      rw [hU1]; change u3.1 = cpuNext; rw [hU3]; change u5.1 = cpuNext
      rw [hU5]; change u7.1 = cpuNext; rw [hU7]; rfl
    have hU1_2 : u1.2.1 = coreOut := by
      rw [hU1]; change u3.2.1 = coreOut; rw [hU3]; change u5.2.1 = coreOut; rw [hU5]; rfl
    rw [hU1_1, hU1_2, hCpuNext]
    refine qUpd fun vFt hVFt cf0 hCf0 => qUpd fun vDec hVDec cf1 hCf1 =>
      qUpd fun vStg hVStg cf2 hCf2 => qUpd fun vRf hVRf cf3 hCf3 =>
      qUpd fun vMd hVMd cf4 hCf4 => qUpd fun _ _ cf5 hCf5 =>
      qUpd fun vCsr hVCsr cf6 hCf6 => qUpd fun vMmu hVMmu cf7 hCf7 =>
      qUpd fun vIc hVIc cf8 hCf8 => qUpd fun vDc hVDc cf9 hCf9 => ?_
    subst hCf0; subst hCf1; subst hCf2; subst hCf3; subst hCf4
    subst hCf5; subst hCf6; subst hCf7; subst hCf8; subst hCf9
    change CtBody2 st inp _ coreOut; rw [hCoreOut]
    refine qUpd fun _ _ co0 hCo0 => qUpd fun _ _ co1 hCo1 => qUpd fun _ _ co2 hCo2 =>
      qUpd fun _ _ co3 hCo3 => qUpd fun _ _ co4 hCo4 => qUpd fun vIbCmd hVIbCmd co5 hCo5 =>
      qUpd fun vCoreAxi hVCoreAxi co6 hCo6 => ?_
    subst hCo0; subst hCo1; subst hCo2; subst hCo3; subst hCo4; subst hCo5; subst hCo6
    dsimp only [CtBody2]
    refine ⟨{
      axiOut := axiOut, dcWbValid := dcWbValid, dcComb := dcComb, csrEarly := csrEarly
      mmuComb := mmuRes, icMmu := icMmu, icRes := icRes, ibusCls := ibusCls, stitch := stitch
      dec := dec, icFlush := icFlush, srcOut := srcOut, exAluOut := exAluOut, exBrOut := exBrOut
      exShift1 := exShift1, exStoreData := exStoreData, csrRmw := csrRmw, memRfComb := memRfComb
      wbOut := wbStageOut, wbCommit := wbCommit, rs1Res := rs1Res, rs2Res := rs2Res
      arbIn := _, arbOut := arbOut, jumpIn := _, jumpOut := jumpOut, pcSel := pcSel
      forceDp := forceDp, ptwShare := ptwDbusShare, mmuClr := mmuClr
      fIn := _, dIn := _, stgArb := _, stgDp := _, csrNextIn := csrNextIn, mmuLateIn := _
      icNextIn := _, dcIn := dcNextIn, axiNextIn := _
      hW1 := ⟨hAxiOutEq, by change vCoreAxi = axiOut; exact hVCoreAxi, hDcWbValidEq, hDcCombEq,
        hCsrEarlyEq, hMmuCombEq⟩
      hW2 := ⟨hIcMmuEq, hIcResEq, by change vIbCmd = _; rw [hVIbCmd]; rfl,
        by rw [hIbusCls, ← hFtEq]; rfl,
        by rw [hStitch, ← hDecEq, ← hFtEq, ← hDbgInjEq]; rfl,
        by rw [hDec]; rfl, hIcFlush, by
          rw [hWbStageOut, qfns_bind_eq RegFile.wbStageCombFn]
          change evalQFns RegFile.wbStageCombFn (wb.1, wb.2.2.1.2.1, wb.2.2.2.2.1, wb.2.2.2.1.2.1,
            aes.2.1, wb.2.2.2.1.2.2.1, md.2.2.1.1, md.2.2.1.2.1, wb.2.2.2.1.2.2.2.1,
            wb.2.2.2.1.2.2.2.2.1, wb.2.2.2.1.2.2.2.2.2.1, dcCpu.2.2.2.2.2.1,
            dcCpu.2.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.2.1,
            dcCpu.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.1, ptwSh.2.1, dcCpu.2.2.2.1,
            wb.2.2.2.1.2.2.2.2.2.2.1, ()) = _
          rw [hWbEq, hAesEq, hMdEq, hDcCpuEq, hPtwShEq]⟩
      hDp2 := ⟨by rw [hSrcOut, qfns_bind_eq AluBranchShift.srcPluginFn, ← hExEq]; rfl,
        by rw [hExAluOut, qfns_bind_eq AluBranchShift.intAluFn, ← hExEq]; rfl,
        by rw [hExBrOut, qfns_bind_eq AluBranchShift.branchUnitFn, ← hExEq]; rfl,
        by rw [hExShift1, qfns_bind_eq AluBranchShift.shiftStage1Fn, ← hExEq]; rfl,
        by rw [hExStoreData, qcomb_bind_eq Lsu.lsuStoreAlignMod, ← hExEq]; rfl,
        by rw [hMemRfComb, qfns_bind_eq AluBranchShift.memResultMuxFn, ← hMemEq, ← hMdEq]; rfl⟩
      hW3 := ⟨hWbComEv,
        by rw [hRs1Res, qcomb_bind_eq RegFile.resolveOperand, ← hRfEq]
           change RegFile.resolveOperand.eval (rf, dec.2.1, _, exTap, memTap, wbTap, ()) = _
           rw [hExTap, hMemTap, hWbTap, ← hExEq, ← hMemEq, ← hWbEq]; rfl,
        by rw [hRs2Res, qcomb_bind_eq RegFile.resolveOperand, ← hRfEq]
           change RegFile.resolveOperand.eval (rf, dec.2.2.1, _, exTap, memTap, wbTap, ()) = _
           rw [hExTap, hMemTap, hWbTap, ← hExEq, ← hMemEq, ← hWbEq]; rfl,
        hArbOut.trans (qcomb_bind_eq PipeArb.fourStageArb _),
        hJumpOut.trans (qcomb_bind_eq PipeArb.jumpArb _),
        by rw [hPcSel, qfns_bind_eq Fetch.nextPcFn, hFtEq, hDecEq]; congr 1⟩
      hArbDet := by
        refine Eq.trans (b := (rst,
          (stitch.2.2.2.2.2.1, decSelfStuck, 0#1, dbgInj.2.1, decFlushNext, anyDecExc, ()),
          (ex.1, exSelfStuck, 0#1, exDbgBreakFire, (reschedNxt ||| csrSelfExc), csrSelfExc, ()),
          (mem.1, (mem.1 &&& (mem.2.2.2.1.2.2.2.1 &&& BitVec.ofBool (md.1.2.2.2.2.1 == 0#1))),
           0#1, 0#1, branchJumpValid, 0#1, ()),
          (wb.1, wbCommit.2.2.2.1, 0#1, 0#1,
           (wbCommit.2.1 ||| (wbCommit.2.2.1 ||| csrJumpValid)),
           (wbCommit.2.1 ||| wbCommit.2.2.1), ()), ())) rfl ?_
        have hReschEq : reschedNxt =
            (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
             ((CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
                (.var (cpuCsrTrap st).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
              ((cpuStages st).1.1 &&& ((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
               ((cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
                BitVec.ofBool (bvLt csrEarly.1
                  ((cpuStages st).1.2.2.1.extractLsb' 28 2) == 0#1)))))) := by
          rw [hReschedNxt, hCsrWriteSatp, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq]; rfl
        have hCsrSelfEq : csrSelfExc =
            ((cpuStages st).1.1 &&&
             (((cpuStages st).1.2.2.2.2.1.1.2.2.1 &&&
               (bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2) |||
                BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
                  (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp |||
                  ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
                    (.var (cpuCsrTrap st).2.1.2.2.2.1)).interp &&&
                   (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
              ((BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
                bvLt csrEarly.1 ((cpuStages st).1.2.2.1.extractLsb' 28 2)) |||
               (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
                (BitVec.ofBool ((cpuStages st).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
                 BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
                   BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1)))))) := by
          rw [hCsrSelfExc, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq, ← hDbgCtrlEq]
          dsimp only [QExpr.interp, QBinop.interp]
          refine eq_binop (· &&& ·) rfl (eq_binop (· ||| ·) rfl (eq_binop (· ||| ·) rfl
            (eq_binop (· ||| ·) rfl rfl)))
        refine Prod.ext (by rw [hRstEq])
          (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))))
        · refine Prod.ext rfl
            (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))))
          · rw [hDecSelfStuck]; dsimp only [QExpr.interp, QBinop.interp]
            refine eq_binop (· ||| ·)
              (by rw [hMmuBusy, ← hMmuEq]; rfl) (eq_binop (· ||| ·)
              (by rw [← hDbgInjEq]; rfl) (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              hReschEq (eq_binop (· ||| ·)
              (by rw [hAllowIrq, ← hCsrEq, ← hDbgCtrlEq]; rfl) (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              (by rw [← hMemEq]; rfl) (by rw [← hExEq]; rfl))))))))
          · rw [← hDbgInjEq]
          · rw [hDecFlushNext, hPredJumpVal, hAnyDecExc]; rfl
          · rw [hAnyDecExc]; rfl
        · refine Prod.ext (by rw [← hExEq])
            (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))))
          · rw [hExSelfStuck, ← hDcCpuEq, ← hExEq, ← hCsrEq, ← hMemEq, ← hWbEq]; rfl
          · rw [hExDbgBreakFire, ← hExEq, ← hMemEq, ← hWbEq]; rfl
          · rw [hReschEq, hCsrSelfEq]
          · exact hCsrSelfEq
        · rw [hBranchJumpValid, ← hMemEq, ← hMdEq]; rfl
        · rw [hCsrJumpValid, hWt, ← hWbEq]; rfl
      hJmpDet := ⟨by rw [← hWbEq]; rfl, by rw [hCsrJumpValid, hWt]; rfl,
        by rw [hCsrJumpPc, hWt, hTgtPrivIsS, hMedHitJump, hEffPriv, ← hCsrEq]; rfl,
        by rw [hBranchJumpValid, ← hMemEq]; rfl,
        by rw [hReschedNxt, hCsrWriteSatp, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq,
               ← hDecEq]; rfl,
        by rw [hPredJumpVal, hPredJumpPc, hPredImmJ, hPredImmB, hDInstHi, hDecEq]
           refine Prod.ext rfl (Prod.ext ?_ rfl)
           dsimp only [QExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QType.structGetAt]
           rfl⟩
      hW4Front := ⟨by
          change vFt = _
          rw [hVFt, hFetchRes, ← hFtEq, ← hRstEq]
          exact (qseq_bind_pairL_eq Fetch.qFetchStep ft _).trans
            (qFetchStep_modIn_eq ft _ rst inp.2.1 rfl rfl),
        by change vDec = _
           rw [hVDec, hDecompRes, ← hDecEq, ← hRstEq]
           exact (qseq_bind_pairL_eq Fetch.qDecompStep decSt _).trans
             (qDecompStep_modIn_eq decSt _ rst inp.2.1 rfl rfl),
        by change vIc = _
           rw [hVIc, hIcNext]
           exact qfns_bind_pairL_eq ICache.icacheNextFn _,
        by change icNext.2.1 = _
           exact congrArg (fun p => p.2.1) (hIcNext.trans (qfns_bind_eq ICache.icacheNextFn _)),
        by change icNext.2.2 = _
           exact congrArg (fun p => p.2.2) (hIcNext.trans (qfns_bind_eq ICache.icacheNextFn _)),
        by rw [hIcPrefHalt, hMmuIbusBusy, hMmuBusy, hFetcherHalt, hAnyExcVal,
               hWbExcValid, hWbFlushNext, hCsrJumpValid, hWt, hIbusFlush,
               ← hDecEq, ← hMmuEq, ← hCsrEq, ← hDbgCtrlEq, ← hFtEq]; rfl,
        rfl,
        by refine Eq.trans (b := (rst, ic, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
             (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
              ft.2.2.2.1, BitVec.ofBool (s1InRdy == 0#1), BitVec.ofBool (s1OutRdy == 0#1),
              icFillV, inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
              bvNe inp.2.2.2.1.2.2.2.1 AxiResp.okay.toQ, ()), ())) rfl ?_
           rw [hS1InRdy, hS1OutRdy, hMmuIbusBusy, hMmuBusy, hIcFillV,
               ← hRstEq, ← hIcEq, ← hFtEq, ← hMmuEq]; rfl⟩
      hW4Pipe := ⟨by
          change vStg = _
          rw [hVStg, hStagesRes, ← hStgEq, ← hRstEq]
          exact (qseq_bind_pairL_eq StageRegs.qStageRegsStep stages _).trans
            (qStageRegsStep_in_eq stages _ rst rfl),
        by rw [hWbExcValid, ← hCsrEq]; rfl,
        by rw [hDecExCtrl, hDecDoEbreak, hBpHit, hDbgM, ← hDbgCtrlEq, ← hDecEq, ← hDcCpuEq]; rfl,
        fun hP0 => by
          have hF : forceDp = 0#1 := by
            rw [hForceDp]; change (mmuRes.2.2.2.1 &&& _) = 0#1; rw [hP0]; simp
          refine ⟨hF, ?_⟩
          rw [hPtwDbusShare]; change (_ &&& forceDp) = 0#1; rw [hF]; simp,
        fun hW0 => by
          rw [hMmuClr]; change (ptwSh.2.1 &&& _) = 0#1; rw [hPtwShEq, hW0]; simp,
        by change vRf = _
           rw [hVRf, hRfRes, ← hRfEq, ← hRstEq, ← hWbEq]
           exact (qseq_bind_pairL_eq RegFile.qRegFileNext rf _).trans
             (qRegFileNext_in_eq rf _ rst wb.2.2.1.2.2.1 wbStageOut.1 wbStageOut.2.2.2.2.1
               rfl rfl rfl rfl),
        by change vMd = _
           rw [hVMd, hMdRes, ← hMdEq]
           refine (qseq_bind_pairL_eq MulDiv.qMulDiv md _).trans
             (congrArg (fun a => (MulDiv.qMulDiv.stepFn md a).1) ?_)
           rw [← hRstEq, ← hMemEq, ← hExEq, ← hWbEq]; rfl⟩
      hW4PrivMem := ⟨by
          change vCsr = _
          rw [hVCsr, hCsrNext, qcomb_call_eq CsrTrap.csrTrapNextMod]; rfl,
        by rw [hCsrNextIn, hBranchJumpValid, hMemEq, hDbgCtrlTEq,
               ← hRstEq, ← hCsrEq, ← hFtEq, ← hStgEq, ← hDcCpuEq]; rfl,
        by change vMmu = _
           rw [hVMmu, hMmuNext, ← hRstEq, ← hMmuEq]
           exact qMmuNext_bind_eq rst mmu mmuRes _,
        by rw [hMmuFlAll, hCsrWriteSatp, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq]; rfl,
        by rw [hCsrJumpValid, hWt]; rfl,
        by rw [hPipeNoExc, ← hCsrEq]; rfl, rfl,
        by rw [← hExEq]; rfl, by rw [← hMemEq]; rfl, by rw [← hMemEq]; rfl,
        by rw [← hWbEq]; rfl, by rw [← hDcCpuEq]; rfl,
        by rw [← hFtEq]; rfl, by rw [← hFtEq]; rfl,
        fun hW0 => by
          rw [hPtwRspDc]; change (ptwSh.2.1 &&& _) = 0#1; rw [hPtwShEq, hW0]; simp,
        by change vDc = _
           rw [hVDc, hDcNext, qcomb_call_eq DataCache.dcacheNextMod]; rfl,
        by change dcNext.2.1 = _
           exact congrArg (fun p => p.2.1)
             (hDcNext.trans (qcomb_call_eq DataCache.dcacheNextMod _)),
        by rw [hDcNextIn, ← hRstEq]; rfl, by rw [hDcNextIn, ← hDcEq]; rfl,
        by rw [hDcNextIn]; rfl,
        fun hF0 hP0 => by
          have hEa : dcExecAddr = srcOut.2.2.1 := by
            rw [hDcExecAddr]; change (if (forceDp != 0#1) = true then _ else srcOut.2.2.1) = _
            rw [hF0]; simp
          rw [hDcNextIn, hEa, hF0, hP0, ← hStgEq]
          exact mkDcNextIn_exec_of_zero _ _ _ _ _ _ _ _ _ _ _,
        by rw [hDcNextIn, hDtlbOut, ← hStgEq]; rfl,
        by rw [hDcNextIn, ← hStgEq]; rfl,
        by rw [hDcNextIn, ← hStgEq]; rfl,
        by rw [hDcNextIn]; rfl,
        by change axiNext = _
           rw [hAxiNext, ← hRstEq, ← hAxiEq]
           exact qAxiNext_bind_eq rst axi _,
        by rw [← hDcMemEq]; rfl⟩
    }⟩
  exact hMain

/-! ## 3. Live RTL 1-Cycle Data-Independence Lockstep (`coreBusStep_pubStateEq_lockstep`) -/

/-- Helper: `CoreBareMModeInv` implies `mmuComb.2.2.2.1 = 0#1` (no PTW command) and
`itlb.refilling = 0#1 ∧ dtlb.refilling = 0#1`. -/
private theorem bareMMode_mmuLookup_idle
    {s : CoreBridge.CoreWithRams} {inp : CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s)
    (hGod0 : inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (v : CtStepView s.1 inp) :
    v.mmuComb.2.2.2.1 = 0#1 ∧ v.mmuComb.1.2.2.2.1 = 0#1 ∧
    v.mmuComb.2.1.2.2.2.2.2.1 = 0#1 := by
  have hSatp0 : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1 := hBare.satpBare
  have hPtw0 : qget((cpuMmu s.1) .ptw.state) = 0#3 := hBare.ptwIdle
  have hMmu := v.hW1.2.2.2.2.2
  have hCsrE := v.hW1.2.2.2.2.1
  have hSatpE : v.csrEarly.2.1.1.1 = 0#1 := by
    rw [hCsrE]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hSatp0
  rw [hMmu, hSatpE, hGod0]
  rcases hM : cpuMmu s.1 with ⟨it, dt, ⟨ps, po, v1, v0, p1, p0, rsp, ⟨⟩⟩, ⟨⟩⟩
  have hPs0 : ps = 0#3 := by rw [hM] at hPtw0; exact hPtw0
  subst hPs0
  dsimp only [QCombModule.eval, Mmu.mmuLookup, Mmu.mmuLookupBody, mkCombE,
    Mmu.MmuLookupIn.qtype, Mmu.MmuLookupOut.qtype, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.MmuCsrCtrl.qtype, Mmu.itlbRsp, Mmu.ItlbOut.qtype, Mmu.dtlbRsp, Mmu.DtlbOut.qtype,
    Mmu.sv32Translate, Mmu.Sv32TransRes.qtype, PtwState.toQ, PrivMode.toQ, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact ⟨by decide, by simp, by simp⟩

/-- `PipeArb.wbCommitEval` data-independence: when `wbValid && wbMemEn = 0#1`, `dcWbAccErr`,
`dcWbMmuExc`, and `dcWbUnalign` are completely masked out. -/
private theorem wbCommitEval_pubEq
    (wbV wbMen ptwW rfWe : BitVec 1) (envC : BitVec 3) (dcRedo dcHalt : BitVec 1)
    (a1 a2 m1 m2 u1 u2 : BitVec 1)
    (hFault : (wbV &&& wbMen) = 1#1 → a1 = a2 ∧ m1 = m2 ∧ u1 = u2) :
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a1, m1, u1, ()) =
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a2, m2, u2, ()) := by
  dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
    PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit, PipeArb.WbCommitRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  rcases bv1_cases (wbV &&& wbMen) with h0 | h1
  · rcases bv1_cases wbV with rfl | rfl <;> rcases bv1_cases wbMen with rfl | rfl
    · simp; rfl
    · simp; rfl
    · simp; rfl
    · exact absurd h0 (by decide)
  · obtain ⟨h1', h2', h3'⟩ := hFault h1
    subst h1'; subst h2'; subst h3'; rfl

/-- Helper: `v.wbCommit = coreWbCommit st` directly from `v.hW1` and `v.hW3`. -/
private theorem ctView_wbCommit_eq_coreWbCommit
    {st : CpuAclkState.interp} {inp : CpuAclkIn.interp} (v : CtStepView st inp) :
    v.wbCommit = coreWbCommit st := by
  rw [v.hW3.1]
  dsimp only [coreWbCommit, StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    QPath.get, QType.structGetAt]
  have hDc : v.dcComb = DataCache.dcacheWbCombMod.eval
      (cpuDCache st, ((st.2.2.1.2.2.1.1 &&& st.2.2.1.2.2.1.2.2.2.1.2.2.2.1) |||
        st.2.2.1.2.2.2.1.2.1), st.2.2.1.2.2.1.2.2.2.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) := by
    rw [v.hW1.2.2.2.1, v.hW1.2.2.1, v.hW1.1]; rfl
  rw [hDc]; rfl

/-- Helper: `coreTimingObsOfCoreOut` agrees bit-for-bit whenever `icRes`, public `axiOut`,
`wbCommit`, and `wb.pc` agree! -/
private theorem coreTimingObs_eq_of_ctView
    {st₁ st₂ : CpuAclkState.interp} {inp₁ inp₂ : CpuAclkIn.interp}
    (v₁ : CtStepView st₁ inp₁) (v₂ : CtStepView st₂ inp₂)
    (hIb : v₁.icRes = v₂.icRes)
    (hAwV : qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid))
    (hAwP : qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size))
    (hWV : qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid))
    (hWP : qget(v₁.axiOut.axiW.valid) = 1#1 →
      qget(v₁.axiOut.axiW.payload.strb) = qget(v₂.axiOut.axiW.payload.strb) ∧
      qget(v₁.axiOut.axiW.payload.last) = qget(v₂.axiOut.axiW.payload.last))
    (hBr : qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady))
    (hArV : qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid))
    (hArP : qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size))
    (hRr : qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady))
    (hWbCom : v₁.wbCommit = v₂.wbCommit)
    (hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₁)).wb.pc =
             (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₂)).wb.pc) :
    coreTimingObsOfCoreOut st₁ (cpuAclkStepFn st₁ inp₁).2 =
    coreTimingObsOfCoreOut st₂ (cpuAclkStepFn st₂ inp₂).2 := by
  have hIbCmd : qget((cpuAclkStepFn st₁ inp₁).2 .ibusCmd) =
                qget((cpuAclkStepFn st₂ inp₂).2 .ibusCmd) := by
    rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIb]
  have hAxi1 := v₁.hW1.2.1; have hAxi2 := v₂.hW1.2.1
  have hCom1 := ctView_wbCommit_eq_coreWbCommit v₁
  have hCom2 := ctView_wbCommit_eq_coreWbCommit v₂
  have hAwEq :
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.len) else 0#8) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.size) else 0#3) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.size) else 0#3) := by
    rw [← hAwV]
    rcases bv1_cases qget(v₁.axiOut.axiAw.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hAwP h1; simp [h1, hA, hL, hS]
  have hWEq :
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.strb) else 0#4) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.strb) else 0#4) ∧
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.last) else 0#1) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.last) else 0#1) := by
    rw [← hWV]
    rcases bv1_cases qget(v₁.axiOut.axiW.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hSt, hLa⟩ := hWP h1; simp [h1, hSt, hLa]
  have hArEq :
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.len) else 0#8) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.size) else 0#3) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.size) else 0#3) := by
    rw [← hArV]
    rcases bv1_cases qget(v₁.axiOut.axiAr.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hArP h1; simp [h1, hA, hL, hS]
  have hObsEqOf : ∀ (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) (v : CtStepView st inp),
      coreTimingObsOfCoreOut st (cpuAclkStepFn st inp).2 =
        { ibusCmdValid := qget((cpuAclkStepFn st inp).2 .ibusCmd).1
        , ibusCmdAddr  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.1
        , ibusCmdSize  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.2.1
        , dbusAwValid  := qget(v.axiOut.axiAw.valid)
        , dbusAwAddr   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.addr) else 0#32
        , dbusAwLen    :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.len) else 0#8
        , dbusAwSize   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.size) else 0#3
        , dbusWValid   := qget(v.axiOut.axiW.valid)
        , dbusWStrb    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.strb) else 0#4
        , dbusWLast    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.last) else 0#1
        , dbusArValid  := qget(v.axiOut.axiAr.valid)
        , dbusArAddr   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.addr) else 0#32
        , dbusArLen    :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.len) else 0#8
        , dbusArSize   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.size) else 0#3
        , dbusRReady   := qget(v.axiOut.axiRReady)
        , dbusBReady   := qget(v.axiOut.axiBReady)
        , wbFire       := v.wbCommit.1
        , wbPc         := (StageRegs.PipeStagesStateRec.ofQ (cpuStages st)).wb.pc } :=
    fun st inp v => by
    rw [← v.hW1.2.1, ctView_wbCommit_eq_coreWbCommit v]; rfl
  rw [hObsEqOf st₁ inp₁ v₁, hObsEqOf st₂ inp₂ v₂, hIbCmd,
      hAwEq.1, hAwEq.2.1, hAwEq.2.2, hAwV, hWEq.1, hWEq.2, hWV,
      hArEq.1, hArEq.2.1, hArEq.2.2, hArV, hRr, hBr, hWbCom, hWbPc]

private theorem dcacheWbComb_valid_of_cmd (dc : DataCache.DataCacheState.interp)
    (dcWbValid memCmdReady memRspValid memRspError : BitVec 1) (stD rspD : BitVec 32) :
    let o := DataCache.dcacheWbCombMod.eval
      (dc, dcWbValid, stD, memCmdReady, memRspValid, rspD, memRspError, ())
    (o.2.1.1 = 1#1 → dcWbValid = 1#1) ∧ (o.2.2.1.2.2.1 = 1#1 → dcWbValid = 1#1) := by
  rcases bv1_cases dcWbValid with rfl | rfl
  · rcases dc with ⟨sA, sM, ⟨w, rq, te, cl, un, wh, mk, ⟨⟩⟩,
                    ⟨ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [DataCache.dcacheWbCombMod, QCombModule.eval, DataCache.dcacheWbCombFn, QFns.interp]
    generalize (fun y => (Lsu.amoAluBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var y)).interp) = fAmo
    dsimp only [DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheWbCombIn,
      DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
      DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheStageB,
      DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
      DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
      DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
      DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype,
      DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
      Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Lsu.AmoAluIn, Lsu.AmoAluInRec.qtype,
      Mmu.DtlbFaultOut.qtype, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem jumpArb_pubEq
    (j₁ j₂ : PipeArb.JumpArbIn.interp)
    (h1 : j₁.1 = j₂.1) (h2 : j₁.2.1 = j₂.2.1)
    (h3v : j₁.2.2.1.1 = j₂.2.2.1.1)
    (h3p : j₁.2.2.1.1 = 1#1 → j₁.2.2.1.2.1 = j₂.2.2.1.2.1)
    (h4 : j₁.2.2.2.1 = j₂.2.2.2.1) (h5 : j₁.2.2.2.2.1 = j₂.2.2.2.2.1) :
    PipeArb.jumpArb.eval j₁ = PipeArb.jumpArb.eval j₂ := by
  rcases j₁ with ⟨a1, b1, ⟨c1v, c1p, ⟨⟩⟩, d1, e1, ⟨⟩⟩
  rcases j₂ with ⟨a2, b2, ⟨c2v, c2p, ⟨⟩⟩, d2, e2, ⟨⟩⟩
  dsimp only at h1 h2 h3v h3p h4 h5
  subst h1; subst h2; subst h3v; subst h4; subst h5
  rcases bv1_cases c1v with rfl | rfl
  · dsimp only [PipeArb.jumpArb, QCombModule.eval, mkCombE, PipeArb.jumpArbBody,
      PipeArb.qPriorityFlow, PipeArb.JumpArbIn, PipeArb.JumpArbInRec.qtype,
      PipeArb.JumpArbOut, PipeArb.JumpArbOutRec.qtype, PipeArb.JumpSource,
      PipeArb.JumpSourceRec.qtype, QPath.get, QType.structGetAt, QFns.interp,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    rfl
  · rw [h3p rfl]

private theorem stageRegsNext_memEn_origin
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let stN := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let stC := StageRegs.PipeStagesStateRec.ofQ st
    let exV := stC.ex.valid &&& stC.ex.ctrl.mem.wb.memEn
    let memV := stC.mem.valid &&& stC.mem.ctrl.wb.memEn
    let wbV := stC.wb.valid &&& stC.wb.ctrl.memEn
    let memStuck := arb.2.2.2.2.2.1
    let wbStuck := arb.2.2.2.2.2.2.2.2.1
    (stN.mem.valid = 1#1 → stN.mem.ctrl.wb.memEn = 1#1 →
      (memStuck = 0#1 ∧ exV = 1#1) ∨ (memStuck = 1#1 ∧ memV = 1#1)) ∧
    (stN.wb.valid = 1#1 → stN.wb.ctrl.memEn = 1#1 →
      (wbStuck = 0#1 ∧ memV = 1#1) ∨ (wbStuck = 1#1 ∧ wbV = 1#1)) := by
  rcases st with ⟨⟨ev, ep, ei, er,
                     ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩,
                   ers1, ers2, ⟨⟩⟩,
                  ⟨mv, mp, mi, ⟨⟨m1, m2, m3, m4, m5, m6, m7, ⟨⟩⟩, m8, m9, m10, m11, ⟨⟩⟩,
                   mrs1, mbd, mrf, msd, msh, mbh, ⟨⟩⟩,
                  ⟨wv, wp, wi, ⟨w1, w2, w3, w4, w5, w6, w7, ⟨⟩⟩, wrf, wsd, ⟨⟩⟩, psh, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
                  dp13, dp14, dp15, dp16, ⟨⟩⟩
  let ec : StageRegs.ExCtrlRec.qtype.interp :=
    (((e1, e2, e3, e4, e5, e6, e7, ()), e8, e9, e10, e11, ()), erest)
  let mc : StageRegs.MemCtrlRec.qtype.interp :=
    ((m1, m2, m3, m4, m5, m6, m7, ()), m8, m9, m10, m11, ())
  let wc : StageRegs.WbCtrlRec.qtype.interp := (w1, w2, w3, w4, w5, w6, w7, ())
  have hM :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.ctrl.wb.memEn) =
      (if (mS != 0#1) = true then (BitVec.ofBool (mR == 0#1) &&& mv, m4)
       else (ev &&& exM, e4)) := by
    rcases bv1_cases mS with rfl | rfl <;>
    · dsimp only [ec, mc, wc, QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq,
        StageRegs.stageRegsNext, PipeArb.qPipeValid, StageRegs.PipeStagesState,
        StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
        StageRegs.MemStage, StageRegs.MemStageRec.qtype, StageRegs.WbStage,
        StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
        StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
        StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
        StageRegs.StageRegsStepInRec.qtype, StageRegs.PipeStagesStateRec.ofQ,
        StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
        QExpr.interp, QUnop.interp, QBinop.interp, QType.default, QType.defaultStruct]
      rfl
  have hW :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.ctrl.memEn) =
      (if (wS != 0#1) = true then (BitVec.ofBool (wR == 0#1) &&& wv, w4)
       else (mv &&& mM, m4)) := by
    rcases bv1_cases wS with rfl | rfl <;>
    · dsimp only [ec, mc, wc, QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq,
        StageRegs.stageRegsNext, PipeArb.qPipeValid, StageRegs.PipeStagesState,
        StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
        StageRegs.MemStage, StageRegs.MemStageRec.qtype, StageRegs.WbStage,
        StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
        StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
        StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
        StageRegs.StageRegsStepInRec.qtype, StageRegs.PipeStagesStateRec.ofQ,
        StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
        QExpr.interp, QUnop.interp, QBinop.interp, QType.default, QType.defaultStruct]
      rfl
  constructor
  · intro hMv hMm
    have hEq := congrArg Prod.fst hM; have hEq2 := congrArg Prod.snd hM
    dsimp only at hEq hEq2
    rw [hMv] at hEq; rw [hMm] at hEq2
    rcases bv1_cases mS with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      simp only [bne_self_eq_false] at hEq hEq2
      rcases bv1_cases ev with rfl | rfl
      · simp at hEq
      · exact (bv1_and_eq_one_iff _ _).mpr ⟨rfl, hEq2.symm⟩
    · right; refine ⟨rfl, ?_⟩
      simp only [show (1#1 != 0#1) = true from rfl, ↓reduceIte] at hEq hEq2
      rcases bv1_cases mv with rfl | rfl
      · simp at hEq
      · exact (bv1_and_eq_one_iff _ _).mpr ⟨rfl, hEq2.symm⟩
  · intro hWv hWm
    have hEq := congrArg Prod.fst hW; have hEq2 := congrArg Prod.snd hW
    dsimp only at hEq hEq2
    rw [hWv] at hEq; rw [hWm] at hEq2
    rcases bv1_cases wS with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      simp only [bne_self_eq_false] at hEq hEq2
      rcases bv1_cases mv with rfl | rfl
      · simp at hEq
      · exact (bv1_and_eq_one_iff _ _).mpr ⟨rfl, hEq2.symm⟩
    · right; refine ⟨rfl, ?_⟩
      simp only [show (1#1 != 0#1) = true from rfl, ↓reduceIte] at hEq hEq2
      rcases bv1_cases wv with rfl | rfl
      · simp at hEq
      · exact (bv1_and_eq_one_iff _ _).mpr ⟨rfl, hEq2.symm⟩

private theorem busCmdOfCoreOut_axi_eq {o : VexCoreOut.interp} {ax : DbusAxi.DbusAxiOut.interp}
    (h : qget(o.dbusAxi) = ax) :
    let c := busCmdOfCoreOut o
    c.awValid = qget(ax.axiAw.valid) ∧ c.awAddr = qget(ax.axiAw.addr) ∧
    c.awId = qget(ax.axiAw.id) ∧ c.wValid = qget(ax.axiW.valid) ∧
    c.bReady = qget(ax.axiBReady) ∧ c.arValid = qget(ax.axiAr.valid) ∧
    c.arAddr = qget(ax.axiAr.addr) ∧ c.arLen = qget(ax.axiAr.len) ∧
    c.arId = qget(ax.axiAr.id) ∧ c.rReady = qget(ax.axiRReady) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dcacheNext_pubEq_transport {in₁ in₂ in₁' in₂' : DataCache.DCacheNextIn.interp}
    (h1 : in₁ = in₁') (h2 : in₂ = in₂')
    {P : DataCache.DCacheNextOut.interp → DataCache.DCacheNextOut.interp → Prop}
    (h : P (DataCache.dcacheNextMod.eval in₁) (DataCache.dcacheNextMod.eval in₂)) :
    P (DataCache.dcacheNextMod.eval in₁') (DataCache.dcacheNextMod.eval in₂') := by
  subst h1; subst h2; exact h

private theorem coreBusStep_mmuNext_pubEq
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1) (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hEffRst : eff₁.1 = eff₂.1)
    (hMmuEq : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1))
    (hFetchEq : cpuFetch s₁.1 = cpuFetch s₂.1)
    (hCsrTrapEq : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1)
    (hPtwIdle : qget((cpuMmu s₁.1) .ptw.state) = 0#3)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1)
    (hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1)
    (hMmuIdle₁ : v₁.mmuComb.2.2.2.1 = 0#1 ∧ v₁.mmuComb.1.2.2.2.1 = 0#1 ∧
                 v₁.mmuComb.2.1.2.2.2.2.2.1 = 0#1)
    (hMmuIdle₂ : v₂.mmuComb.2.2.2.1 = 0#1 ∧ v₂.mmuComb.1.2.2.2.1 = 0#1 ∧
                 v₂.mmuComb.2.1.2.2.2.2.2.1 = 0#1)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1)
    (hCsrE : v₁.csrEarly = v₂.csrEarly) (hArbOut : v₁.arbOut = v₂.arbOut)
    (hDcExRef : v₁.dcComb.1.2.1 = v₂.dcComb.1.2.1) :
    MmuPubEq (cpuMmu s₁'.1) (cpuMmu s₂'.1) := by
  rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.1, v₂.hW4PrivMem.2.2.1]
  rcases hL1 : v₁.mmuLateIn with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12,
    ⟨lr1, lr2, lr3, lr4, ⟨⟩⟩, ⟨⟩⟩
  rcases hL2 : v₂.mmuLateIn with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
    ⟨rr1, rr2, rr3, rr4, ⟨⟩⟩, ⟨⟩⟩
  have hEq1 : l1 = r1 := by
    have a := v₁.hW4PrivMem.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b
    rw [a, b, hExCtrlQ, hExV, hArbOut, hCsrTrapEq, hCsrE, hExInst]
  have hEq2 : l2 = r2 := by
    have a := v₁.hW4PrivMem.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hCsrE]
  have hEq3 : l3 = r3 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hCsrTrapEq]
  have hEq4 : l4 = r4 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hArbOut]
  have hEq5 : l5 = r5 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hExV]
  have hEq6 : l6 = r6 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hMemV]
  have hEq7 : l7 = r7 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hMemCtrlQ]
  have hEq8 : l8 = r8 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.1; have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hWbV]
  have hEq9 : l9 = r9 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.1
    have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hDcExRef]
  have hEq10 : l10 = r10 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.1
    have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hFetchEq]
  have hEq11 : l11 = r11 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hL1] at a; rw [hL2] at b; dsimp only at a b; rw [a, b, hFetchEq]
  have hLr0 : lr1 = 0#1 := by
    have a := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0
    rw [hL1] at a; exact a
  have hRr0 : rr1 = 0#1 := by
    have b := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0₂
    rw [hL2] at b; exact b
  subst hEq1; subst hEq2; subst hEq3; subst hEq4; subst hEq5; subst hEq6
  subst hEq7; subst hEq8; subst hEq9; subst hEq10; subst hEq11; subst hLr0; subst hRr0
  rw [hEffRst]
  exact mmuNext_pubEq hMmuEq hPtwIdle hPtwRsp0 eff₂.1 v₁.mmuComb v₂.mmuComb
    ⟨hMmuIdle₁.2.1, hMmuIdle₁.2.2, hMmuIdle₂.2.1, hMmuIdle₂.2.2⟩
    l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 r12 lr2 rr2 lr3 rr3 lr4 rr4

private theorem coreBusStep_dcacheNext_pubEq
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1) (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hEffRst₁ : eff₁.1 = 0#1) (hEffRst₂ : eff₂.1 = 0#1)
    (hEffSramDt : eff₁.2.2.2.2.2.1.2.2.1.2.1 = eff₂.2.2.2.2.2.1.2.2.1.2.1)
    (hSramDc₁ : eff₁.2.2.2.2.2.1.2.2.1 =
      (qvec4OfFn fun w => (s₁.2.dcacheData w).rdReg,
       qvec4OfFn fun w => (s₁.2.dcacheTags w).rdReg, ()))
    (hSramDc₂ : eff₂.2.2.2.2.2.1.2.2.1 =
      (qvec4OfFn fun w => (s₂.2.dcacheData w).rdReg,
       qvec4OfFn fun w => (s₂.2.dcacheTags w).rdReg, ()))
    (hDcEq : DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1))
    (hFlDone :
      (DataCache.DataCacheStateRec.ofQ (cpuDCache s₁.1)).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1)
    (hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1)
    (hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1)
    (hAxiRdy : v₁.axiOut.1 = v₂.axiOut.1) (hAxiRspV : v₁.axiOut.2.1.1 = v₂.axiOut.2.1.1)
    (hAxiRspE : v₁.axiOut.2.1.2.1 = v₂.axiOut.2.1.2.1)
    (hDcWbV : v₁.dcWbValid = v₂.dcWbValid)
    (hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&& (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1))
    (hDcSlv : v₁.dcComb.2.2.1.2.2.1 = v₂.dcComb.2.2.1.2.2.1)
    (hDcMcv : v₁.dcComb.2.2.1.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.1)
    (hDcCrd : v₁.dcComb.2.2.1.2.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.2.1)
    (hDcWbP : v₁.dcWbValid = 1#1 →
      v₁.dcComb.2.2.1.2.1 = v₂.dcComb.2.2.1.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.1)
    (hDtlb : ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20) =
             ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20) →
             v₁.mmuComb.2.1 = v₂.mmuComb.2.1)
    (hWbCom : v₁.wbCommit = v₂.wbCommit) (hArbOut : v₁.arbOut = v₂.arbOut)
    (hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1)
    (hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1)
    (hExMm0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.ctrl.memMgmt = 0#1)
    (hExSrc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.ctrl.mem.wb.memEn = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) :
    DataCachePubEq (cpuStages s₁'.1) (cpuStages s₂'.1) (cpuDCache s₁'.1) (cpuDCache s₂'.1) ∧
    (∀ w : Fin 4, RamCmdPubEq
      (qvec4Get (DataCache.dcacheNextMod.eval v₁.dcIn).2.1.2.1 w)
      (qvec4Get (DataCache.dcacheNextMod.eval v₂.dcIn).2.1.2.1 w)) := by
  have hDcFlAll0 : ((cpuStages s₁.1).1.1 &&&
      (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = 0#1 := by
    rcases bv1_cases (cpuStages s₁.1).1.1 with h0 | h1
    · rw [h0]; simp
    · have hMm0 := hExMm0 h1
      change (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 at hMm0
      rw [hMm0]; simp
  have hDcRes := dcacheNext_pubEq hDcEq.1 hFlDone 0#1
    ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1)
    (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
      (cpuStages s₁.1).2.2.2.1.1)
    v₁.arbOut.2.2.1.2.2.2.1 v₁.dcWbValid v₁.arbOut.2.2.2.1.2.2.2.1 v₁.wbCommit.1
    v₁.axiOut.1 v₁.axiOut.2.1.1 v₁.axiOut.2.1.2.1
    ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
     (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
     ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ())
    (v₁.srcOut.2.2.1.extractLsb' 0 12) (v₂.srcOut.2.2.1.extractLsb' 0 12)
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    (BitVec.cast (by decide : 20 + 12 = 32) (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++
       (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1,
     v₁.mmuComb.2.1.2.2.1, v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ())
    (BitVec.cast (by decide : 20 + 12 = 32) (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++
       (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1,
     v₂.mmuComb.2.1.2.2.1, v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ())
    (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1 v₁.dcComb.2.2.1 v₂.dcComb.2.2.1
    (qvec4OfFn fun w => (s₁.2.dcacheData w).rdReg)
    (qvec4OfFn fun w => (s₂.2.dcacheData w).rdReg)
    (qvec4OfFn fun w => (s₁.2.dcacheTags w).rdReg)
    ⟨hDcSlv, hDcMcv, hDcCrd,
     fun hSlv => by
       rw [v₁.hW1.2.2.2.1] at hSlv
       exact (dcacheWbComb_valid_of_cmd _ _ _ _ _ _ _).2 hSlv,
     hDcWbP⟩
    (fun hExV1 => by
      obtain ⟨hV, hM⟩ := (bv1_and_eq_one_iff _ _).mp hExV1
      rw [hExSrc hV hM])
    (fun hMemV1 => by
      rw [hPtwShM0, bv1_or_zero] at hMemV1
      obtain ⟨hV, hM⟩ := (bv1_and_eq_one_iff _ _).mp hMemV1
      have hRf := hMemRf hV hM
      have hDt := hDtlb (by rw [hRf])
      refine ⟨hDcEq.2.1 hV hM, by rw [hRf], ?_⟩
      rcases h1 : v₁.mmuComb.2.1 with ⟨a1, b1, c1, d1, e1, f1, g1, ⟨⟩⟩
      rcases h2 : v₂.mmuComb.2.1 with ⟨a2, b2, c2, d2, e2, f2, g2, ⟨⟩⟩
      rw [h1, h2] at hDt
      cases hDt; rw [hRf])
    (fun hOr => by
      rcases hOr with hW | hL
      · rw [hDcWbEq] at hW; exact hDcEq.2.2.1 (Or.inl ((bv1_and_eq_one_iff _ _).mp hW))
      · exact hDcEq.2.2.1 (Or.inr hL))
    (fun hW => by
      rw [hDcWbEq] at hW
      obtain ⟨hV, hM⟩ := (bv1_and_eq_one_iff _ _).mp hW
      exact hDcEq.2.2.2 hV hM)
    ((cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    ((cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    (bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5)
  have hDcIn1 : v₁.dcIn = (0#1, cpuDCache s₁.1, v₁.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
       v₁.srcOut.2.2.1.extractLsb' 0 12,
       ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
        (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
        (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
        ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
         (cpuStages s₁.1).2.2.2.1.1),
       v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
       (BitVec.cast (by decide : 20 + 12 = 32) (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++
          (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
        v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1,
        v₁.mmuComb.2.1.2.2.1, v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
       (cpuStages s₁.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
       (cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
       v₁.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (qvec4OfFn fun w => (s₁.2.dcacheData w).rdReg,
       qvec4OfFn fun w => (s₁.2.dcacheTags w).rdReg, ()), ()) := by
    rcases h1 : v₁.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    have hP := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [h1] at hP; dsimp only at hP
    refine Prod.ext (hP.1.trans hEffRst₁) (Prod.ext hP.2.1 (Prod.ext hP.2.2.1
      (Prod.ext (hP.2.2.2.1 hForceDp₁.1 hForceDp₁.2)
      (Prod.ext hP.2.2.2.2.1 (Prod.ext hP.2.2.2.2.2.1
      (Prod.ext (by rw [hP.2.2.2.2.2.2.1, hDcFlAll0])
      (Prod.ext (hP.2.2.2.2.2.2.2.1.trans hSramDc₁) rfl)))))))
  have hDcIn2 : v₂.dcIn = (0#1, cpuDCache s₂.1, v₂.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
       v₂.srcOut.2.2.1.extractLsb' 0 12,
       ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
        (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
        (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
        ((cpuStages s₁.1).1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
         (cpuStages s₁.1).2.2.2.1.1),
       v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
       (BitVec.cast (by decide : 20 + 12 = 32) (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++
          (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
        v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1,
        v₂.mmuComb.2.1.2.2.1, v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
       (cpuStages s₂.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
       (cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
       v₂.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (qvec4OfFn fun w => (s₂.2.dcacheData w).rdReg,
       qvec4OfFn fun w => (s₁.2.dcacheTags w).rdReg, ()), ()) := by
    rcases h2 : v₂.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    have hP := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [h2] at hP; dsimp only at hP
    refine Prod.ext (hP.1.trans hEffRst₂) (Prod.ext hP.2.1 (Prod.ext hP.2.2.1
      (Prod.ext (by rw [hP.2.2.2.1 hForceDp₂.1 hForceDp₂.2, ← hExV, ← hExCtrlQ, ← hExInst])
      (Prod.ext (by rw [hP.2.2.2.2.1, ← hMemV, ← hMemCtrlQ, ← hPtwShQ, ← hArbOut])
      (Prod.ext (by rw [hP.2.2.2.2.2.1, ← hDcWbV, ← hArbOut, ← hWbCom])
      (Prod.ext (by
        rw [hP.2.2.2.2.2.2.1, ← hExV, ← hExCtrlQ, hDcFlAll0, ← hExInst,
            ← hAxiRdy, ← hAxiRspV, ← hAxiRspE])
      (Prod.ext (by
        have hS1 := congrArg (fun x => x.2.1) hSramDc₁
        have hS2 := congrArg (fun x => x.2.1) hSramDc₂
        rw [hP.2.2.2.2.2.2.2.1, hSramDc₂]
        exact Prod.ext rfl (Prod.ext (hS2.symm.trans (hEffSramDt.symm.trans hS1)) rfl)) rfl)))))))
  have hDcRes' := dcacheNext_pubEq_transport
    (P := fun r₁ r₂ =>
      DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                      (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
      (∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
      (((v₁.arbOut.2.2.1.2.2.2.1 = 0#1 ∧
         ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1) ∨
        (v₁.arbOut.2.2.1.2.2.2.1 = 1#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1)) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1) ∨
        (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1)) →
        DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                          (DataCache.DataCacheStateRec.ofQ r₂.1).stageB))
    hDcIn1.symm hDcIn2.symm hDcRes
  have hDcSt1 : cpuDCache s₁'.1 = (DataCache.dcacheNextMod.eval v₁.dcIn).1 := by
    rw [hCpu₁, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hDcSt2 : cpuDCache s₂'.1 = (DataCache.dcacheNextMod.eval v₂.dcIn).1 := by
    rw [hCpu₂, v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hOrig := stageRegsNext_memEn_origin (cpuStages s₁.1) v₁.stgArb v₁.stgDp
  have hStgN1 : cpuStages s₁'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s₁.1)
      (0#1, v₁.stgArb, v₁.stgDp, ())).1 := by rw [hCpu₁, v₁.hW4Pipe.1, hEffRst₁]
  refine ⟨?_, hDcRes'.2.1⟩
  rw [hDcSt1, hDcSt2]
  refine ⟨hDcRes'.1, ?_, ?_, ?_⟩
  · intro hMv hMm
    rw [hStgN1] at hMv hMm
    have hO := hOrig.1 hMv hMm
    rw [v₁.hW4Pipe.2.1] at hO
    apply hDcRes'.2.2.1
    rcases hO with ⟨hS, hE⟩ | ⟨hS, hM⟩
    · exact Or.inl ⟨hS, hE⟩
    · exact Or.inr ⟨hS, by rw [hPtwShM0, bv1_or_zero]; exact hM⟩
  · intro hOr
    apply hDcRes'.2.2.2.1
    rcases hOr with ⟨hWv, hWm⟩ | hL
    · rw [hStgN1] at hWv hWm
      have hO := hOrig.2 hWv hWm
      rw [v₁.hW4Pipe.2.1] at hO
      rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
      · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero]; exact hM⟩
      · exact Or.inr (Or.inl ⟨hS, by rw [hDcWbEq]; exact hW⟩)
    · exact Or.inr (Or.inr hL)
  · intro hWv hWm
    rw [hStgN1] at hWv hWm
    have hO := hOrig.2 hWv hWm
    rw [v₁.hW4Pipe.2.1] at hO
    apply hDcRes'.2.2.2.2
    rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
    · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero]; exact hM⟩
    · exact Or.inr ⟨hS, by rw [hDcWbEq]; exact hW⟩

private theorem coreBusStep_sramsAndEnv_pubEq
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {o₁ o₂ : VexCoreOut.interp} {ax₁ ax₂ : DbusAxi.DbusAxiOut.interp}
    (hIcBanksEq : s₁.2.icacheBanks = s₂.2.icacheBanks)
    (hIcTagsEq : s₁.2.icacheTags = s₂.2.icacheTags)
    (hDcTagsEq : s₁.2.dcacheTags = s₂.2.dcacheTags)
    (hBusEnvEq : BusEnvPubEq env₁ env₂)
    (hRams₁ : CacheRams16Step (CoreBridge.projCmdsFromCoreOut o₁) s₁.2 s₁'.2)
    (hRams₂ : CacheRams16Step (CoreBridge.projCmdsFromCoreOut o₂) s₂.2 s₂'.2)
    (hRdw : PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut o₁))
    (hEnv₁ : env₁' = Bao1xBusEnvState.step (busCmdOfCoreOut o₁) env₁)
    (hEnv₂ : env₂' = Bao1xBusEnvState.step (busCmdOfCoreOut o₂) env₂)
    (hIbCmd : qget(o₁.ibusCmd) = qget(o₂.ibusCmd))
    (hD1 : qget(o₁.dbusAxi) = ax₁) (hD2 : qget(o₂.dbusAxi) = ax₂)
    (hIcBankCmd : qget(o₁.sramCmd.icacheBanks) = qget(o₂.sramCmd.icacheBanks))
    (hIcTagCmd : qget(o₁.sramCmd.icacheTags) = qget(o₂.sramCmd.icacheTags))
    (hDcTagCmd : ∀ w : Fin 4,
      RamCmdPubEq (qvec4Get qget(o₁.sramCmd.dcache).2.1 w)
                  (qvec4Get qget(o₂.sramCmd.dcache).2.1 w))
    (hAwV : qget(ax₁.axiAw.valid) = qget(ax₂.axiAw.valid))
    (hAwP : qget(ax₁.axiAw.valid) = 1#1 →
      qget(ax₁.axiAw.addr) = qget(ax₂.axiAw.addr) ∧
      qget(ax₁.axiAw.len) = qget(ax₂.axiAw.len) ∧
      qget(ax₁.axiAw.size) = qget(ax₂.axiAw.size) ∧
      qget(ax₁.axiAw.id) = qget(ax₂.axiAw.id))
    (hWV : qget(ax₁.axiW.valid) = qget(ax₂.axiW.valid))
    (hBr : qget(ax₁.axiBReady) = qget(ax₂.axiBReady))
    (hArV : qget(ax₁.axiAr.valid) = qget(ax₂.axiAr.valid))
    (hArP : qget(ax₁.axiAr.valid) = 1#1 →
      qget(ax₁.axiAr.addr) = qget(ax₂.axiAr.addr) ∧
      qget(ax₁.axiAr.len) = qget(ax₂.axiAr.len) ∧
      qget(ax₁.axiAr.size) = qget(ax₂.axiAr.size) ∧
      qget(ax₁.axiAr.id) = qget(ax₂.axiAr.id))
    (hRr : qget(ax₁.axiRReady) = qget(ax₂.axiRReady)) :
    s₁'.2.icacheBanks = s₂'.2.icacheBanks ∧ s₁'.2.icacheTags = s₂'.2.icacheTags ∧
    s₁'.2.dcacheTags = s₂'.2.dcacheTags ∧ BusEnvPubEq env₁' env₂' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext w
    have hEqC : qvec4Get qget(o₁.sramCmd.icacheBanks) w =
                qvec4Get qget(o₂.sramCmd.icacheBanks) w := by rw [hIcBankCmd]
    have hR2 := hRams₂.1 w; rw [← hIcBanksEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq
      (by
        change RamCmdPubEq (qvec4Get qget(o₁.sramCmd.icacheBanks) w)
                           (qvec4Get qget(o₂.sramCmd.icacheBanks) w)
        rw [hEqC]; exact ramCmdPubEq_refl _) (hRams₁.1 w) hR2 (hRdw.1 w)
  · funext w
    have hEqC : qvec4Get qget(o₁.sramCmd.icacheTags) w =
                qvec4Get qget(o₂.sramCmd.icacheTags) w := by rw [hIcTagCmd]
    have hR2 := hRams₂.2.1 w; rw [← hIcTagsEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq
      (by
        change RamCmdPubEq (qvec4Get qget(o₁.sramCmd.icacheTags) w)
                           (qvec4Get qget(o₂.sramCmd.icacheTags) w)
        rw [hEqC]; exact ramCmdPubEq_refl _) (hRams₁.2.1 w) hR2 (hRdw.2.1 w)
  · funext w
    have hR2 := hRams₂.2.2.1 w; rw [← hDcTagsEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq
      (by
        change RamCmdPubEq (qvec4Get qget(o₁.sramCmd.dcache).2.1 w)
                           (qvec4Get qget(o₂.sramCmd.dcache).2.1 w)
        exact hDcTagCmd w) (hRams₁.2.2.1 w) hR2 (hRdw.2.2 w)
  · rw [hEnv₁, hEnv₂]
    have hB1 := busCmdOfCoreOut_axi_eq hD1
    have hB2 := busCmdOfCoreOut_axi_eq hD2
    refine busEnvStep_pubEq hBusEnvEq ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨congrArg Prod.fst hIbCmd, fun _ => congrArg (fun x => x.2.1) hIbCmd⟩
    · refine ⟨hB1.1.trans (hAwV.trans hB2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, _, _, hI⟩ := hAwP (hB1.1.symm.trans hV)
      exact ⟨hB1.2.1.trans (hA.trans hB2.2.1.symm), hB1.2.2.1.trans (hI.trans hB2.2.2.1.symm)⟩
    · exact hB1.2.2.2.1.trans (hWV.trans hB2.2.2.2.1.symm)
    · exact hB1.2.2.2.2.1.trans (hBr.trans hB2.2.2.2.2.1.symm)
    · refine ⟨hB1.2.2.2.2.2.1.trans (hArV.trans hB2.2.2.2.2.2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, hL, _, hI⟩ := hArP (hB1.2.2.2.2.2.1.symm.trans hV)
      exact ⟨hB1.2.2.2.2.2.2.1.trans (hA.trans hB2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.1.trans (hL.trans hB2.2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.2.1.trans (hI.trans hB2.2.2.2.2.2.2.2.2.1.symm)⟩
    · exact hB1.2.2.2.2.2.2.2.2.2.trans (hRr.trans hB2.2.2.2.2.2.2.2.2.2.symm)

set_option maxHeartbeats 800000 in
/-- **Live Bao1x RTL 1-Cycle Data-Independence & Bit-Exact Timing-Observation Lockstep Theorem
(`coreBusStep_pubStateEq_lockstep`):**

Given two live `CoreBusStep` transitions `(s₁, env₁) → (s₁', env₁')` and `(s₂, env₂) → (s₂', env₂')`
from `CorePubStateEq`-equivalent bare-M-mode states with:
- Matching public inputs (`rst = 0#1`, `resetVec`, `extIrq`, quiescent `dbgMoore`),
- Deterministic RDW resolution on the 12 public cache SRAMs (`PublicSramRdwAgree`),
- Bare-M-mode decoded control on in-flight `ex`/`mem` stages (no CSR/cache-mgmt in `ex`,
  standard `addSub` ALU address generation on memory ops),
- **Single-cycle ISA leakage agreement on the live in-flight `ex` stage:**
  - If `ex` is a valid memory op (`memEn = 1`), its effective memory address agrees;
  - If `ex` is a valid branch/jump (`branchCtrl ≠ .inc`), its branch decision & target agree.

Then:
1. **`CorePubStateEq s₁' env₁' s₂' env₂'`** (next-cycle public microarchitectural state across ALL
   11 hardware units, 12 public cache SRAMs, and the AXI4 bus environment agrees BIT-FOR-BIT —
   independent of secret registers, secret `dcacheData`, and secret `extMem`!)
2. **`coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂`** (BIT-FOR-BIT
   identical external IBus/DBus AXI4 address/control timing & architectural retirement timing!). -/
theorem coreBusStep_pubStateEq_lockstep
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEq s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hRv : inp₁.2.1 = inp₂.2.1)
    (hIrq : inp₁.2.2.1 = inp₂.2.2.1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hRdw :
      let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeak :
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
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
    let out₂ := (cpuAclkStepFn s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))).2
    CorePubStateEq s₁' env₁' s₂' env₂' ∧
    coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂ := by
  rcases hStep₁ with ⟨⟨hCpu₁, hRams₁⟩, hEnv₁⟩
  rcases hStep₂ with ⟨⟨hCpu₂, hRams₂⟩, hEnv₂⟩
  let eff₁ := feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁)
  let eff₂ := feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂)
  obtain ⟨v₁⟩ := stepCpuAclk_ctView s₁.1 eff₁
  obtain ⟨v₂⟩ := stepCpuAclk_ctView s₂.1 eff₂
  -- Public input equalities
  have hEffRst₁ : eff₁.1 = 0#1 := hRst₁
  have hEffRst₂ : eff₂.1 = 0#1 := hRst₂
  have hEffRst : eff₁.1 = eff₂.1 := hEffRst₁.trans hEffRst₂.symm
  have hEffRv : eff₁.2.1 = eff₂.2.1 := hRv
  have hEffIrq : eff₁.2.2.1 = eff₂.2.2.1 := hIrq
  have hEffIbRsp : eff₁.2.2.2.1 = eff₂.2.2.2.1 := busEnv_ibusRsp_eq hPub.busEnvEq
  have hEffDbg : eff₁.2.2.2.2.2.2.1 = eff₂.2.2.2.2.2.2.1 := hDbg
  have hEffGod0₁ : eff₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := hGod0
  have hEffGod0₂ : eff₂.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by rw [← hEffDbg]; exact hGod0
  have hEffSramIb : eff₁.2.2.2.2.2.1.1 = eff₂.2.2.2.2.2.1.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheBanks w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheBanks w).rdReg)
    rw [hPub.icacheBanksEq]
  have hEffSramIt : eff₁.2.2.2.2.2.1.2.1 = eff₂.2.2.2.2.2.1.2.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheTags w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheTags w).rdReg)
    rw [hPub.icacheTagsEq]
  have hEffSramDt : eff₁.2.2.2.2.2.1.2.2.1.2.1 = eff₂.2.2.2.2.2.1.2.2.1.2.1 := by
    change qvec4OfFn (fun w => (s₁.2.dcacheTags w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.dcacheTags w).rdReg)
    rw [hPub.dcacheTagsEq]
  have hEffAxi1 : eff₁.2.2.2.2.1.1 = 1#1 ∧ eff₁.2.2.2.2.1.2.1 = 1#1 ∧
      eff₁.2.2.2.2.1.2.2.2.1 = 1#1 ∧ eff₁.2.2.2.2.1.2.2.2.2.1.2.2.1 = AxiResp.okay.toQ ∧
      eff₁.2.2.2.2.1.2.2.1.2.2.2.1 = env₁.bValid ∧
      eff₁.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = env₁.rValid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEffAxi2 : eff₂.2.2.2.2.1.1 = 1#1 ∧ eff₂.2.2.2.2.1.2.1 = 1#1 ∧
      eff₂.2.2.2.2.1.2.2.2.1 = 1#1 ∧ eff₂.2.2.2.2.1.2.2.2.2.1.2.2.1 = AxiResp.okay.toQ ∧
      eff₂.2.2.2.2.1.2.2.1.2.2.2.1 = env₂.bValid ∧
      eff₂.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = env₂.rValid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEffBV : eff₁.2.2.2.2.1.2.2.1.2.2.2.1 = eff₂.2.2.2.2.1.2.2.1.2.2.2.1 :=
    hEffAxi1.2.2.2.2.1.trans (hPub.busEnvEq.2.2.2.2.2.2.2.1.trans hEffAxi2.2.2.2.2.1.symm)
  have hEffRV : eff₁.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = eff₂.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 :=
    hEffAxi1.2.2.2.2.2.trans (hPub.busEnvEq.2.2.2.2.2.1.trans hEffAxi2.2.2.2.2.2.symm)
  -- Unpack StageRegsPubEq fields (both tuple `.1/.2` and `*StageRec.ofQ` forms)
  have hStg := hPub.stagesEq
  have hExVR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).valid =
               (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).valid := hStg.1.1
  have hExPcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).pc =
                (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).pc := hStg.1.2.1
  have hExInstR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).inst =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).inst := hStg.1.2.2.1
  have hExRvcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).isRvc =
                 (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).isRvc := hStg.1.2.2.2.1
  have hExCtrlR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).ctrl := hStg.1.2.2.2.2
  have hMemVR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).valid =
                (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).valid := hStg.2.1.1
  have hMemInstR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).inst =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).inst := hStg.2.1.2.2.1
  have hMemCtrlR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).ctrl =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).ctrl := hStg.2.1.2.2.2.1
  have hWbVR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).valid =
               (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).valid := hStg.2.2.1.1
  have hWbInstR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).inst =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).inst := hStg.2.2.1.2.2.1
  have hWbCtrlR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).ctrl =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl := hStg.2.2.1.2.2.2.1
  have hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1 := hStg.1.1
  have hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1 := hStg.1.2.2.1
  have hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1 := by
    have := congrArg StageRegs.ExCtrlRec.toQ hExCtrlR
    simpa [StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.toQ_ofQ] using this
  have hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1 := hStg.2.1.1
  have hMemInstQ : (cpuStages s₁.1).2.1.2.2.1 = (cpuStages s₂.1).2.1.2.2.1 := by
    have := congrArg StageRegs.MemInstFieldsRec.toQ hMemInstR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemInstFieldsRec.toQ_ofQ] using this
  have hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1 := by
    have := congrArg StageRegs.MemCtrlRec.toQ hMemCtrlR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.toQ_ofQ] using this
  have hMemBr : (cpuStages s₁.1).2.1.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.1 ∧
      ((cpuStages s₁.1).2.1.2.2.2.2.2.1 = 1#1 →
        (cpuStages s₁.1).2.1.2.2.2.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.2.2.2.1) :=
    hStg.2.1.2.2.2.2.1
  have hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1 :=
    hStg.2.1.2.2.2.2.2
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hStg.2.2.1.1
  have hWbPc : (cpuStages s₁.1).2.2.1.2.1 = (cpuStages s₂.1).2.2.1.2.1 := hStg.2.2.1.2.1
  have hWbInstQ : (cpuStages s₁.1).2.2.1.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.1 := by
    have := congrArg StageRegs.WbInstFieldsRec.toQ hWbInstR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbInstFieldsRec.toQ_ofQ] using this
  have hWbCtrlQ : (cpuStages s₁.1).2.2.1.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.1 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWbCtrlR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hWbRf : (cpuStages s₁.1).2.2.1.1 = 1#1 → (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.2.1.2.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.2.1 := hStg.2.2.1.2.2.2.2
  have hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1 := by
    have hPtwSh := hStg.2.2.2
    have h1 : (cpuStages s₁.1).2.2.2.1.1 = (cpuStages s₂.1).2.2.2.1.1 :=
      congrArg StageRegs.PtwDbusShareRec.mem hPtwSh
    have h2 : (cpuStages s₁.1).2.2.2.1.2.1 = (cpuStages s₂.1).2.2.2.1.2.1 :=
      congrArg StageRegs.PtwDbusShareRec.wb hPtwSh
    exact Prod.ext h1 (Prod.ext h2 rfl)
  have hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1 := hBare₁.ptwShareZero.1
  have hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1 := hBare₁.ptwShareZero.2
  have hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1 := hBare₂.ptwShareZero.2
  -- Wave 1: DbusAxi output
  have hAxiO := dbusAxiFullOut_pubEq hPub.dbusAxiEq
  rw [← v₁.hW1.1, ← v₂.hW1.1] at hAxiO
  obtain ⟨hAxiRdy, hAxiRspV, hAxiRspE, hAwV, hAwP, hWV, hWP, hBr, hArV, hArP, hRr⟩ := hAxiO
  -- Wave 1: DataCache WB comb
  have hDcWbV : v₁.dcWbValid = v₂.dcWbValid := by
    rw [v₁.hW1.2.2.1, v₂.hW1.2.2.1, hWbV, hWbCtrlQ, hPtwShQ]
  have hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&&
      (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1) := by
    rw [v₁.hW1.2.2.1, hPtwShW0, bv1_or_zero]
  have hDcC := dcacheWbComb_pubEq hPub.dcacheEq.1 v₁.dcWbValid v₁.axiOut.1 v₁.axiOut.2.1.1
    v₁.axiOut.2.1.2.1
    (fun hV => by
      have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
        rw [hDcWbEq] at hV; exact (bv1_and_eq_one_iff _ _).mp hV
      exact ⟨hPub.dcacheEq.2.2.1 (Or.inl hWb1), hPub.dcacheEq.2.2.2 hWb1.1 hWb1.2⟩)
    (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1
  rw [← v₁.hW1.2.2.2.1, hDcWbV, hAxiRdy, hAxiRspV, hAxiRspE, ← v₂.hW1.2.2.2.1] at hDcC
  obtain ⟨hDcExHalt, hDcExRef, hDcWbHalt, hDcWbExcl, hDcRedo, hDcFlRdy,
    hDcMemV, hDcSlv, hDcMcv, hDcCrd, hDcWbP⟩ := hDcC
  rw [← hDcWbV] at hDcWbP
  -- Wave 1: CsrTrap early
  have hCsrE : v₁.csrEarly = v₂.csrEarly := by
    rw [v₁.hW1.2.2.2.2.1, v₂.hW1.2.2.2.2.1, hPub.csrTrapEq, hEffDbg, hExV, hExCtrlQ,
        hWbV, hWbCtrlQ, hDcRedo, hWbInstQ]
    exact csrTrapEarly_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.1, hP.2.2.2.1, hP.2.2.1⟩)
  -- Wave 1: MMU lookup
  have hSatp0 : v₁.csrEarly.2.1.1.1 = 0#1 := by
    rw [v₁.hW1.2.2.2.2.1]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hBare₁.satpBare
  have hMmuL := mmuLookup_pubEq hPub.mmuEq (v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20)
    v₁.csrEarly.2.1.2.1 v₁.csrEarly.2.1.2.2.1 v₁.csrEarly.2.1.2.2.2.1
    (cpuCsrTrap s₁.1).1.1 (cpuCsrTrap s₁.1).1.2.1.1
    ((cpuFetch s₁.1).2.2.1.extractLsb' 12 20) (cpuStages s₁.1).2.2.2.1.1
    (cpuDCache s₁.1).1.1.1 (cpuDCache s₂.1).1.1.1
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
  have hMmuL1 : v₁.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₁.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₁.1).1.1.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₁.hW1.2.2.2.2.2, hSatp0, hEffGod0₁]
  have hMmuL2 : v₂.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₂.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₂.1).1.1.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₂.hW1.2.2.2.2.2, ← hCsrE, hSatp0, hEffGod0₂, hPub.csrTrapEq, hPub.fetchEq, hPtwShQ]
  rw [← hMmuL1, ← hMmuL2] at hMmuL
  obtain ⟨hItlb, hPtwAddr, hPtwV, hDtlb⟩ := hMmuL
  have hMmuIdle₁ := bareMMode_mmuLookup_idle hBare₁ hEffGod0₁ v₁
  have hMmuIdle₂ := bareMMode_mmuLookup_idle hBare₂ hEffGod0₂ v₂
  -- Wave 2: ICache, Fetch/Decomp, Decode
  have hIcMmu : v₁.icMmu = v₂.icMmu := by
    rw [v₁.hW2.1, v₂.hW2.1, hItlb, hPub.fetchEq]
  have hIcRes : v₁.icRes = v₂.icRes := by
    rw [v₁.hW2.2.1, v₂.hW2.2.1, hPub.icacheEq, hPub.fetchEq, hIcMmu, hEffSramIb, hEffSramIt]
  have hIbCls : v₁.ibusCls = v₂.ibusCls := by
    rw [v₁.hW2.2.2.2.1, v₂.hW2.2.2.2.1, hPub.fetchEq, hIcRes]
  have hStitch : v₁.stitch = v₂.stitch := by
    rw [v₁.hW2.2.2.2.2.1, v₂.hW2.2.2.2.2.1, hPub.decompEq, hPub.fetchEq, hIbCls, hIcRes, hEffDbg]
  have hDec : v₁.dec = v₂.dec := by rw [v₁.hW2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.1, hStitch]
  have hIcFl : v₁.icFlush = v₂.icFlush := by
    rw [v₁.hW2.2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.2.1, hStitch]
  -- Wave 2: WB stage control (`wbFire`)
  have hWbFire : v₁.wbOut.2.2.2.2.1 = v₂.wbOut.2.2.2.2.1 := by
    rw [v₁.hW2.2.2.2.2.2.2.2, v₂.hW2.2.2.2.2.2.2.2, hWbV, hWbInstQ, hWbCtrlQ,
        hDcWbExcl, hDcRedo, hPtwShQ, hDcWbHalt]
    exact (wbStageComb_ctrl_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun h1 => by
        have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
        have hP := hDcWbP hV
        exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)).2.2.2
  -- Wave 2: Ex datapath conditional agreement (effective memory address + branch decision/target)
  have hExAluEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.ctrl.mem.wb.memEn = 1#1 →
      v₁.exAluOut = v₂.exAluOut := fun hV hM => by
    have hAdd : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.aluCtrl =
        AluCtrl.addSub.toQ := (hExBare hV).2.2 hM
    have hSrc : v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1 := by
      rw [v₁.hDp2.1, v₂.hDp2.1]; exact hExLeak.1 hV hM
    rw [v₁.hDp2.2.1, v₂.hDp2.2.1, ← hExCtrlR, hAdd, intAluFn_addSub_eq, intAluFn_addSub_eq]
    exact hSrc
  have hExBrEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      v₁.exBrOut.1 = v₂.exBrOut.1 ∧ (v₁.exBrOut.1 = 1#1 → v₁.exBrOut.2.1 = v₂.exBrOut.2.1) := by
    intro hV
    by_cases hInc : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.branchCtrl =
        BranchCtrl.inc.toQ
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, ← hExCtrlR, ← hExRvcR, ← hExPcR, ← hExInstR, hInc]
      rw [branchUnitFn_inc_indep _ _ _ _ _ _ v₁.srcOut v₂.srcOut]
      exact ⟨rfl, fun _ => rfl⟩
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, v₁.hDp2.1, v₂.hDp2.1]
      exact hExLeak.2 hV hInc
  have hMemRfEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      v₁.memRfComb = v₂.memRfComb := fun hV hM => by
    obtain ⟨hC0, hD0, hS0⟩ := hMemBare hV hM
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hC0 hD0 hS0
    have hRf := hMemRf hV hM
    rw [v₁.hDp2.2.2.2.2.2, v₂.hDp2.2.2.2.2.2, ← hMemVR, ← hMemCtrlR, hS0, hD0, hC0,
        memResultMuxFn_memEn_eq, memResultMuxFn_memEn_eq]
    exact hRf
  -- Wave 3: WbCommit, ResolveOperand hazards, FourStageArb, JumpArb, NextPc
  have hWbCom : v₁.wbCommit = v₂.wbCommit := by
    rw [v₁.hW3.1, v₂.hW3.1, hWbVR, hWbCtrlR, hPtwShQ, hDcRedo, hDcWbHalt]
    exact wbCommitEval_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)
  have hRs1Hz : v₁.rs1Res.1 = v₂.rs1Res.1 := by
    rw [v₁.hW3.2.1, v₂.hW3.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hRs2Hz : v₁.rs2Res.1 = v₂.rs2Res.1 := by
    rw [v₁.hW3.2.2.1, v₂.hW3.2.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hMmuPs : (cpuMmu s₁.1).2.2.1.1 = (cpuMmu s₂.1).2.2.1.1 := hPub.mmuEq.2.2.1
  have hMmuPo : (cpuMmu s₁.1).2.2.1.2.1 = (cpuMmu s₂.1).2.2.1.2.1 := hPub.mmuEq.2.2.2.1
  have hDivDone : (cpuMulDiv s₁.1).1.2.2.2.2.1 = (cpuMulDiv s₂.1).1.2.2.2.2.1 := hPub.mulDivEq.1
  have hMemBrDo : ((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.2.2.1) =
                  ((cpuStages s₂.1).2.1.1 &&& (cpuStages s₂.1).2.1.2.2.2.2.2.1) := by
    rcases bv1_cases (cpuStages s₁.1).2.1.1 with h0 | h1
    · have h0' : (cpuStages s₂.1).2.1.1 = 0#1 := hMemV.symm.trans h0
      rw [h0, h0']; simp
    · have h1' : (cpuStages s₂.1).2.1.1 = 1#1 := hMemV.symm.trans h1
      rw [h1, h1', (hMemBr h1).1]
  have hArbIn : v₁.arbIn = v₂.arbIn := by
    rw [v₁.hArbDet, v₂.hArbDet, hEffRst, hStitch, hMmuPs, hMmuPo, hDec, hEffDbg, hPtwV,
        hRs1Hz, hRs2Hz, hExV, hExCtrlQ, hPub.csrTrapEq, hCsrE, hExInst, hWbCom, hMemBrDo, hMemV,
        hMemCtrlQ, hDcExHalt, hDcExRef, hDcFlRdy, hWbV, hIbCls, hDivDone]
  have hArbOut : v₁.arbOut = v₂.arbOut := by rw [v₁.hW3.2.2.2.1, v₂.hW3.2.2.2.1, hArbIn]
  have hJmpOut : v₁.jumpOut = v₂.jumpOut := by
    rw [v₁.hW3.2.2.2.2.1, v₂.hW3.2.2.2.2.1]
    refine jumpArb_pubEq v₁.jumpIn v₂.jumpIn ?_ ?_ ?_ ?_ ?_ ?_
    · rw [v₁.hJmpDet.1, v₂.hJmpDet.1, hWbCom, hWbPc]
    · rcases h1 : v₁.jumpIn.2.1 with ⟨a1, b1, ⟨⟩⟩
      rcases h2 : v₂.jumpIn.2.1 with ⟨a2, b2, ⟨⟩⟩
      have hA1 := v₁.hJmpDet.2.1; have hA2 := v₂.hJmpDet.2.1
      have hB1 := v₁.hJmpDet.2.2.1; have hB2 := v₂.hJmpDet.2.2.1
      rw [h1] at hA1 hB1; rw [h2] at hA2 hB2; dsimp only at hA1 hA2 hB1 hB2
      rw [hA1, hA2, hB1, hB2, hCsrE, hPub.csrTrapEq]
    · rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]; exact hMemBrDo
    · intro hBrV
      rw [v₁.hJmpDet.2.2.2.1] at hBrV
      obtain ⟨hMv1, hBd1⟩ := (bv1_and_eq_one_iff _ _).mp hBrV
      rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]
      dsimp only; rw [(hMemBr hMv1).2 hBd1]
    · rw [v₁.hJmpDet.2.2.2.2.1, v₂.hJmpDet.2.2.2.2.1, hExV, hExCtrlQ, hPub.csrTrapEq,
          hCsrE, hExInst, hPub.decompEq]
    · rw [v₁.hJmpDet.2.2.2.2.2, v₂.hJmpDet.2.2.2.2.2, hStitch, hDec, hPub.decompEq]
  have hPcSel : v₁.pcSel = v₂.pcSel := by
    rw [v₁.hW3.2.2.2.2.2, v₂.hW3.2.2.2.2.2, hPub.fetchEq, hPub.decompEq, hIbCls, hJmpOut]
  -- Wave 4: Frontend (`Fetch`, `Decomp`, `ICache` + `icacheBanks` + `icacheTags`)
  have hFetchN : cpuFetch s₁'.1 = cpuFetch s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.1, v₂.hW4Front.1, v₁.hW4Front.2.2.2.2.2.1,
        v₂.hW4Front.2.2.2.2.2.1, hPub.fetchEq, hEffRst, hEffRv, hIcRes, hIcFl, hPub.decompEq,
        hArbOut, hStitch, hIbCls, hMmuPs, hMmuPo, hWbCom, hPub.csrTrapEq, hCsrE,
        hArbIn, hEffDbg, hJmpOut]
  have hDecompN : cpuDecomp s₁'.1 = cpuDecomp s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.1, v₂.hW4Front.2.1, hPub.decompEq, hEffRst, hEffRv,
        v₁.hW4Front.2.2.2.2.2.2.1, v₂.hW4Front.2.2.2.2.2.2.1, hIcRes, hArbOut, hArbIn,
        hJmpOut, hIbCls, hStitch]
  have hIcNextIn : v₁.icNextIn = v₂.icNextIn := by
    rw [v₁.hW4Front.2.2.2.2.2.2.2, v₂.hW4Front.2.2.2.2.2.2.2, hEffRst, hPub.icacheEq,
        hIcRes, hIcMmu, hIcFl, hPcSel, hPub.fetchEq, hArbOut, hArbIn, hStitch, hIbCls,
        hMmuPs, hMmuPo, hEffIbRsp]
  have hICacheN : cpuICache s₁'.1 = cpuICache s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.2.1, v₂.hW4Front.2.2.1, hIcNextIn]
  have hIcBankCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) =
                    qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks) := by
    rw [v₁.hW4Front.2.2.2.1, v₂.hW4Front.2.2.2.1, hIcNextIn]
  have hIcTagCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) =
                   qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags) := by
    rw [v₁.hW4Front.2.2.2.2.1, v₂.hW4Front.2.2.2.2.1, hIcNextIn]
  -- Wave 4: Pipeline (`StageRegs`, `RegFile`, `MulDiv`)
  have hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1 := v₁.hW4Pipe.2.2.2.1 hMmuIdle₁.1
  have hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1 := v₂.hW4Pipe.2.2.2.1 hMmuIdle₂.1
  have hMmuClr₁ : v₁.mmuClr = 0#1 := v₁.hW4Pipe.2.2.2.2.1 hPtwShW0
  have hMmuClr₂ : v₂.mmuClr = 0#1 := v₂.hW4Pipe.2.2.2.2.1 hPtwShW0₂
  have hStgArb : v₁.stgArb = v₂.stgArb := by
    rw [v₁.hW4Pipe.2.1, v₂.hW4Pipe.2.1, hStitch, hArbOut, hWbCom, hPub.csrTrapEq]
  have hStagesN : StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.1, v₂.hW4Pipe.1, hEffRst, hStgArb,
        v₁.hW4Pipe.2.2.1, v₂.hW4Pipe.2.2.1, hPub.decompEq, hStitch, hDec, hEffDbg,
        hForceDp₁.1, hForceDp₂.1, hPtwAddr, hDcExRef, hMmuClr₁, hMmuClr₂]
    exact stageRegsNext_pubEq hPub.stagesEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hExBrEq hExAluEq hMemRfEq
  have hRegFileN : RegFilePubEq (cpuRegFile s₁'.1) (cpuRegFile s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.1, v₂.hW4Pipe.2.2.2.2.2.1,
        hEffRst, hWbInstQ, hWbFire]
    exact regFileNext_pubEq hPub.regFileEq _ _ _ _ _
  have hMulDivN : MulDivPubEq (cpuMulDiv s₁'.1) (cpuMulDiv s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.2, v₂.hW4Pipe.2.2.2.2.2.2,
        hEffRst, hArbOut, hMemV, hMemCtrlQ, hMemInstQ, hExCtrlQ, hExInst, hWbInstQ]
    exact mulDiv_pubEq hPub.mulDivEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Wave 4: `CsrTrap` & `Mmu`
  have hCsrNextN : cpuCsrTrap s₁'.1 = cpuCsrTrap s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.1, v₂.hW4PrivMem.1,
        v₁.hW4PrivMem.2.1, v₂.hW4PrivMem.2.1, hEffRst, hPub.csrTrapEq, hCsrE,
        hArbOut, hMemBrDo, hArbIn, hEffIrq, hStitch, hDec, hIcRes,
        hPub.fetchEq, hExV, hExCtrlQ, hExInst, hWbV, hWbCtrlQ, hWbPc, hEffDbg]
    exact csrTrapNext_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun hV => by rw [← hExCtrlQ]; exact (hExBare (hExV.trans hV)).1)
      (fun hWbDcExc => by
        -- `early.wbDcExc = 1#1` implies `wb.valid = 1#1 ∧ wb.ctrl.memEn = 1#1`
        have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
          rw [← hCsrE, v₁.hW1.2.2.2.2.1] at hWbDcExc
          dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
            QFns.interp, CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn,
            CsrTrap.CsrTrapEarlyInRec.qtype, CsrTrap.CsrTrapEarlyOut,
            CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
            CsrTrap.CsrTrapStateRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
            QBinop.interp, QPath.get, QType.structGetAt] at hWbDcExc
          have hA := (bv1_and_eq_one_iff _ _).mp hWbDcExc
          exact ⟨hA.1, ((bv1_and_eq_one_iff _ _).mp hA.2).1⟩
        have hV : v₁.dcWbValid = 1#1 := by
          rw [hDcWbEq]; exact (bv1_and_eq_one_iff _ _).mpr hWb1
        have hP := hDcWbP hV
        exact ⟨hWbRf hWb1.1 hWb1.2, hP.2.1, hP.2.2.1⟩)
  have hMmuN : MmuPubEq (cpuMmu s₁'.1) (cpuMmu s₂'.1) :=
    coreBusStep_mmuNext_pubEq v₁ v₂ hCpu₁ hCpu₂ hEffRst hPub.mmuEq hPub.fetchEq hPub.csrTrapEq
      hBare₁.ptwIdle hPtwRsp0 hPtwShW0 hPtwShW0₂ hMmuIdle₁ hMmuIdle₂ hExV hExInst hExCtrlQ
      hMemV hMemCtrlQ hWbV hCsrE hArbOut hDcExRef
  -- Wave 4: `DataCache` + `dcacheTags`
  obtain ⟨hDCacheN, hDcTagCmd⟩ :=
    coreBusStep_dcacheNext_pubEq v₁ v₂ hCpu₁ hCpu₂ hEffRst₁ hEffRst₂ hEffSramDt rfl rfl
      hPub.dcacheEq hBare₁.dcFlushDone hExV hExInst hExCtrlQ hMemV hMemCtrlQ hMemRf hPtwShQ
      hPtwShM0 hAxiRdy hAxiRspV hAxiRspE hDcWbV hDcWbEq hDcSlv hDcMcv hDcCrd
      (fun hV => let hP := hDcWbP hV; ⟨hP.2.2.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      hDtlb hWbCom hArbOut hForceDp₁ hForceDp₂ (fun hV => (hExBare hV).2.1)
      (fun hV hM => by rw [v₁.hDp2.1, v₂.hDp2.1]; exact hExLeak.1 hV hM)
  -- Wave 4: `DbusAxi`
  have hDbusAxiN : DbusAxiPubEq (cpuDbusAxi s₁'.1) (cpuDbusAxi s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hEffRst, hDcMemV, hEffAxi1.1, hEffAxi2.1, hEffAxi1.2.1, hEffAxi2.2.1,
        hEffAxi1.2.2.1, hEffAxi2.2.2.1, hEffAxi1.2.2.2.1, hEffAxi2.2.2.2.1, hEffBV, hEffRV]
    exact dbusAxiNext_pubEq hPub.dbusAxiEq _ _ _ _ _ _ _
      (fun hV => by
        rw [← hDcMemV, v₁.hW1.2.2.2.1] at hV
        have hW1 := (dcacheWbComb_valid_of_cmd _ _ _ _ _ _ _).1 hV
        have hP := hDcWbP hW1
        exact ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
               hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1⟩) _ _
  -- Wave 4: 12 Public SRAMs + `Bao1xBusEnvState`
  obtain ⟨hIcBanksN, hIcTagsN, hDcTagsN, hBusEnvN⟩ :=
    coreBusStep_sramsAndEnv_pubEq hPub.icacheBanksEq hPub.icacheTagsEq hPub.dcacheTagsEq
      hPub.busEnvEq hRams₁ hRams₂ hRdw hEnv₁ hEnv₂
      (by rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIcRes]) v₁.hW1.2.1 v₂.hW1.2.1 hIcBankCmd hIcTagCmd
      (fun w => by
        rw [v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hDcTagCmd w)
      hAwV hAwP hWV hBr hArV hArP hRr
  -- Wave 4: Bit-exact `CoreTimingObs`
  have hObsEq : coreTimingObsOfCoreOut s₁.1 (cpuAclkStepFn s₁.1 eff₁).2 =
                coreTimingObsOfCoreOut s₂.1 (cpuAclkStepFn s₂.1 eff₂).2 :=
    coreTimingObs_eq_of_ctView v₁ v₂ hIcRes hAwV
      (fun h => let p := hAwP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hWV hWP hBr hArV (fun h => let p := hArP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hRr hWbCom hWbPc
  exact ⟨⟨hFetchN, hDecompN, hStagesN, hRegFileN, hMulDivN, hCsrNextN, hMmuN,
          hICacheN, hDCacheN, hDbusAxiN, hIcBanksN, hIcTagsN, hDcTagsN, hBusEnvN⟩, hObsEq⟩

/-- **3-Clock-Domain `VexCoreBusStep` 1-Cycle Data-Independence & Bit-Exact Timing-Observation
Lockstep Theorem (`vexCoreBusStep_pubStateEq_lockstep`):**
Lifts `coreBusStep_pubStateEq_lockstep` to `Core.qVexRiscvCore ⊗ CacheRams16` under `DebugAclkIdle`,
preserving `CorePubStateEq` and bit-exact `coreTimingObsOfCoreOut` across secret registers,
`dcacheData`, and `extMem` data bytes. -/
theorem vexCoreBusStep_pubStateEq_lockstep
    {s₁ s₁' s₂ s₂' : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEq s₁ env₁ s₂ env₂)
    (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(s₁.1 .cpuAclk), s₁.2))
    (hBare₂ : CoreBareMModeInv (qget(s₂.1 .cpuAclk), s₂.2))
    (hPtwRsp0 : qget((cpuMmu qget(s₁.1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1)
    (hFcc₁ :
      qget(s₁.1 .jtagTckPos.flowCcSrc.target) = qget(s₁.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEb₁ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)
      let effIn := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₁.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₁.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hNoEb₂ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk)
      let effIn := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₂.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₂.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq))
    (hRdw :
      let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeak :
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₂.1 .cpuAclk))).ex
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
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : VexCoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : VexCoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))).2
    CorePubStateEq (qget(s₁'.1 .cpuAclk), s₁'.2) env₁' (qget(s₂'.1 .cpuAclk), s₂'.2) env₂' ∧
    DebugAclkIdle qget(s₁'.1 .debugAclk) ∧ DebugAclkIdle qget(s₂'.1 .debugAclk) ∧
    coreTimingObsOfCoreOut qget(s₁.1 .cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(s₂.1 .cpuAclk) out₂ := by
  have hIdle₂ : DebugAclkIdle qget(s₂.1 .debugAclk) := hPub.debugAclkEq ▸ hIdle₁
  have hFcc₂ :
      qget(s₂.1 .jtagTckPos.flowCcSrc.target) = qget(s₂.1 .debugAclk.jtagAclk.flowCcDst.buf0) := by
    have hT := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq
    have hD := congrArg (fun x : Debug.DebugAclkState.interp => x.2.2.1.1.1) hPub.debugAclkEq
    exact hT.symm.trans (hFcc₁.trans hD)
  have hDec₁ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₁ s₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hNoEb₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₂ s₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hNoEb₂ hStep₂
  rcases inp₁ with ⟨t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  have hOutEq₁ :
      (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
          (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))).2 =
      (cpuAclkStepFn qget(s₁.1 .cpuAclk)
        (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁
          (r1, rv1, irq1, ib1, db1, sr1,
           Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk),
           qget(s₁.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
        (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))
      hIdle₁ hTick₁ hFcc₁ hNoEb₁).2.2.1
  have hOutEq₂ :
      (Core.qVexRiscvCore.stepFn s₂.1
        (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
          (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))).2 =
      (cpuAclkStepFn qget(s₂.1 .cpuAclk)
        (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂
          (r2, rv2, irq2, ib2, db2, sr2,
           Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk),
           qget(s₂.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
        (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))
      hIdle₂ hTick₂ hFcc₂ hNoEb₂).2.2.1
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) := by
    rw [hPub.debugAclkEq]
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ
    rw [hZ]
  have hCore := coreBusStep_pubStateEq_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbgEq hGod0
    (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeak hDec₁.2.2 hDec₂.2.2
  refine ⟨hCore.1, hDec₁.1, hDec₂.1, ?_⟩
  rw [hOutEq₁, hOutEq₂]
  exact hCore.2

/-! ## Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`, ZERO `sorry`, ZERO `native_decide`) -/

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.chipTimingObsOfSiliconOut_projSiliconOut'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chipTimingObsOfSiliconOut_projSiliconOut

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChipTimingTrace_eq_quartz'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconChipTimingTrace_eq_quartz

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChipTimingTrace_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconChipTimingTrace_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.corePubStateEq_of_cleanEntry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corePubStateEq_of_cleanEntry

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.stepCpuAclk_ctView'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCpuAclk_ctView

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_pubStateEq_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreBusStep_pubStateEq_lockstep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.vexCoreBusStep_pubStateEq_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vexCoreBusStep_pubStateEq_lockstep

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

