/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Canonical Shared O(N) DAG-Preserving `Core.stepCpuAclk` Step View
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) single canonical peeling of `Core.stepCpuAclk`:

- `CoreCanonViewAt st inp cpuN coreO`: O(N) DAG-preserving Wave 1–4 witness covering the exact
  union of all 11 microarchitectural units' combinational inputs/outputs, next-state updates,
  cache SRAM commands, and taped-out `VexCoreOut` pins (`Fetch`, `Decomp`, `StageRegs`, `RegFile`,
  `MulDiv`, `AesZkn`, `CsrTrap`, `Mmu`, `ICache`, `DataCache`, `DbusAxi`).
- `CoreCanonView st inp`: abbreviation instantiating `CoreCanonViewAt` at `cpuAclkStepFn st inp`.
- `stepCpuAclk_canonView`: single canonical theorem peeling `Core.stepCpuAclk` once for all
  downstream pipeline, cache-coherence, fetch-lockstep, and constant-time proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants CoreBridge

/-! ## 1. Private Congruence & Evaluation Helpers -/

private theorem eq_binop {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by rw [h1, h2]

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

private theorem mkDcNextIn_projs
    {rst : BitVec 1} {dc : DataCache.DataCacheState.interp}
    {dcComb : DataCache.DCacheWbCombOut.interp} {stages : StageRegs.PipeStagesState.interp}
    {arbOut : PipeArb.FourStageArbOut.interp} {wbCommit : PipeArb.WbCommit.interp}
    {axiOut : DbusAxi.DbusAxiOut.interp} {dtlbOut : Mmu.DtlbOut.qtype.interp}
    {sramRd : QExpr QType.interp QType.interpFn DataCache.DCacheSramRdIn}
    {dcExecAddr : BitVec 32} {forceDp ptwDbusShare dcWbValid : BitVec 1}
    {d : DataCache.DCacheNextIn.interp}
    (hd : d = (Core.mkDcNextIn (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var dc)
      (.var dcComb) (.var stages) (.var arbOut) (.var wbCommit) (.var axiOut) (.var dtlbOut)
      sramRd (.var dcExecAddr) (.var forceDp) (.var ptwDbusShare) (.var dcWbValid)).interp) :
    d.1 = rst ∧ d.2.1 = dc ∧ d.2.2.1 = dcComb.2.2.1 ∧
    d.2.2.2.1.1 = ((stages.1.1 &&& stages.1.2.2.2.2.1.1.1.2.2.2.1) ||| ptwDbusShare) ∧
    d.2.2.2.1.2.1 = dcExecAddr.extractLsb' 0 12 ∧
    d.2.2.2.2.1 =
      (((stages.2.1.1 &&& stages.2.1.2.2.2.1.1.2.2.2.1) ||| stages.2.2.2.1.1),
       arbOut.2.2.1.2.2.2.1, stages.2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
       (BitVec.cast (by decide : 20 + 12 = 32)
          (dtlbOut.2.2.2.2.2.2.1 ++ stages.2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
        dtlbOut.1, dtlbOut.2.1, dtlbOut.2.2.2.1, dtlbOut.2.2.1,
        dtlbOut.2.2.2.2.1, dtlbOut.2.2.2.2.2.1, ()), ()) ∧
    d.2.2.2.2.2.1 = (dcWbValid, arbOut.2.2.2.1.2.2.2.1, wbCommit.1, stages.2.2.1.2.2.2.2.2.1, ()) ∧
    d.2.2.2.2.2.2.1 =
      ((stages.1.1 &&& stages.1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       BitVec.ofBool (BitVec.ofBool (stages.1.2.2.1.extractLsb' 15 5 == 0#5) == 0#1),
       stages.1.2.2.2.2.2.1.extractLsb' 5 7, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
       axiOut.2.1.2.1, ()) ∧
    d.2.2.2.2.2.2.2.1 = sramRd.interp := by
  subst hd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkCsrNextIn_interp
    {rst : BitVec 1} {csr : CsrTrap.CsrTrapState.interp}
    {csrEarly : CsrTrap.CsrTrapEarlyOut.interp} {csrRmw : CsrTrap.CsrRmwOut.interp}
    {ft : Fetch.FetchState.interp} {stages : StageRegs.PipeStagesState.interp}
    {arbOut : PipeArb.FourStageArbOut.interp} {stitch : Fetch.RvcStitchOut.interp}
    {dec : Decode.Rv32Decoded.interp} {icRes : ICache.ICacheLookupOut.interp}
    {dcCpu : DataCache.DCacheCpuOut.interp} {dbgCtrl : DebugCoreCtrl.interp}
    {extIrq : QExpr QType.interp QType.interpFn (.bits 32)}
    {brJump exDbgBrk : BitVec 1} {c : CsrTrap.CsrTrapNextIn.interp}
    (hc : c = (Core.mkCsrNextIn (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var csr)
      (.var csrEarly) (.var csrRmw) (.var ft) (.var stages) (.var arbOut) (.var stitch)
      (.var dec) (.var icRes) (.var dcCpu) (.var dbgCtrl) extIrq
      (.var brJump) (.var exDbgBrk)).interp) :
    c =
    (rst, csr, csrEarly, csrRmw,
      (arbOut.1.2.2.2.1, arbOut.1.1, arbOut.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.1,
       arbOut.2.2.2.1.2.2.2.1, brJump, exDbgBrk, ()),
      extIrq.interp,
      (stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.1,
       (BitVec.ofBool (stitch.2.2.2.2.2.1 == 0#1) ||| dec.1),
       ft.2.2.2.2.1, icRes.2.2.2.1, icRes.2.2.2.2.2.1, icRes.2.2.2.2.2.2.1,
       icRes.2.2.2.2.1, ft.2.2.2.2.2.1.extractLsb' 2 30, ()),
      (stages.1.1, stages.1.2.2.2.2.1.1.2.2.1,
       stages.1.2.2.2.2.1.2.2.2.2.2.1, stages.1.2.2.2.2.1.2.2.2.2.2.2.1,
       stages.1.2.2.2.2.1.1.1.1, stages.1.2.2.1, ()),
      (stages.2.2.1.1, stages.2.2.1.2.2.2.1.2.2.2.2.2.1,
       stages.2.2.1.2.1, stages.2.2.1.2.2.2.2.1,
       dcCpu.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.1, ()),
      dbgCtrl, ()) := hc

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
    Bool.false_eq_true, ↓reduceIte, bv1_or_zero, bv1_and_one]

/-! ## 2. Canonical Shared O(N) DAG-Preserving View (`CoreCanonViewAt`) -/

public section

abbrev bvEq {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a == b)
abbrev bvNe {n : Nat} (a b : BitVec n) : BitVec 1 :=
  BitVec.ofBool (BitVec.ofBool (a == b) == 0#1)
abbrev bvLt {n : Nat} (a b : BitVec n) : BitVec 1 := BitVec.ofBool (a.ult b)

/-- Wave-3 `csrWriteSatp` combinational expression (shared by `arbIn`, `jumpIn`, `mmuLateIn`). -/
abbrev canonCsrWriteSatp (st : CpuAclkState.interp) (effPriv : BitVec 2) : BitVec 1 :=
  (CsrTrap.csel (var := QType.interp) (fn := QType.interpFn)
     (.var qget(st.csrTrap).2.1.2.2.2.1) CsrTrap.CsrId.satp).interp &&&
  (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.1.2.2.1 &&&
   (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.1 &&&
    BitVec.ofBool (bvLt effPriv (qget(st.stages).1.2.2.1.extractLsb' 28 2) == 0#1))))

/-- Wave-3 `reschedNxt` combinational expression (shared by `arbIn` and `jumpIn`). -/
abbrev canonReschedNxt (st : CpuAclkState.interp) (effPriv : BitVec 2) : BitVec 1 :=
  (qget(st.stages).1.1 &&& qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) |||
  canonCsrWriteSatp st effPriv

/-- Wave-3 `csrSelfExc` combinational expression (shared by `arbIn.ex.{flushNext,selfRemove}`). -/
abbrev canonCsrSelfExc (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (effPriv : BitVec 2) : BitVec 1 :=
  qget(st.stages).1.1 &&&
  ((qget(st.stages).1.2.2.2.2.1.1.2.2.1 &&&
    (bvLt effPriv (qget(st.stages).1.2.2.1.extractLsb' 28 2) |||
     BitVec.ofBool (((CsrTrap.csrAnyRwHit (var := QType.interp) (fn := QType.interpFn)
       (.var qget(st.csrTrap).2.1.2.2.2.1)).interp |||
       ((CsrTrap.csrAnyRoHit (var := QType.interp) (fn := QType.interpFn)
         (.var qget(st.csrTrap).2.1.2.2.2.1)).interp &&&
        qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.1)) == 0#1))) |||
   ((BitVec.ofBool (qget(st.stages).1.2.2.2.2.1.1.1.1 == EnvCtrl.xret.toQ) &&&
     bvLt effPriv (qget(st.stages).1.2.2.1.extractLsb' 28 2)) |||
    (BitVec.ofBool (qget(st.stages).1.2.2.2.2.1.1.1.1 == EnvCtrl.ecall.toQ) |||
     (BitVec.ofBool (qget(st.stages).1.2.2.2.2.1.1.1.1 == EnvCtrl.ebreak.toQ) &&&
      BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.1 &&&
        BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)) == 0#1)))))

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Canonical shared O(N) DAG-preserving Wave 1–4 witness on live `Core.stepCpuAclk (st, inp)`
covering the exact union of all 11 microarchitectural units' combinational inputs/outputs,
next-state updates, cache SRAM commands, and taped-out `VexCoreOut` pins. -/
structure CoreCanonViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  -- Wave 1
  axiOut       : DbusAxi.DbusAxiOut.interp
  dcWbValid    : BitVec 1
  dcComb       : DataCache.DCacheWbCombOut.interp
  csrEIn       : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly     : CsrTrap.CsrTrapEarlyOut.interp
  mmuLIn       : Mmu.MmuLookupIn.qtype.interp
  mmuComb      : Mmu.MmuLookupOut.qtype.interp
  -- Wave 2
  icMmu        : ICache.ICacheMmuLatch.interp
  icRes        : ICache.ICacheLookupOut.interp
  ibusCls      : Fetch.IbusRspOut.interp
  stitch       : Fetch.RvcStitchOut.interp
  dec          : Decode.Rv32Decoded.interp
  icFlush      : BitVec 1
  srcOut       : AluBranchShift.SrcOut.qtype.interp
  exAluOut     : BitVec 32
  exBrOut      : AluBranchShift.BranchOut.qtype.interp
  exShift1     : BitVec 32
  exStoreData  : BitVec 32
  csrRmw       : CsrTrap.CsrRmwOut.interp
  memRfComb    : BitVec 32
  wbOut        : RegFile.WbStageOut.interp
  -- Wave 3
  wbCommit     : PipeArb.WbCommit.interp
  rs1Res       : RegFile.ResolveOperandOut.interp
  rs2Res       : RegFile.ResolveOperandOut.interp
  decFlushNext : BitVec 1
  arbIn        : PipeArb.FourStageArbIn.interp
  arbOut       : PipeArb.FourStageArbOut.interp
  jumpIn       : PipeArb.JumpArbIn.interp
  jumpOut      : PipeArb.JumpArbOut.interp
  pcSel        : BitVec 32
  ibusFlush    : BitVec 1
  s1OutRdy     : BitVec 1
  s1InRdy      : BitVec 1
  forceDp      : BitVec 1
  ptwShare     : BitVec 1
  mmuClr       : BitVec 1
  -- Wave 4 per-unit inputs
  fIn          : Fetch.FetchStepIn.interp
  dIn          : Fetch.DecompStepIn.interp
  stgArb       : StageRegs.StageArbCtrl.interp
  stgDp        : StageRegs.StageDatapathIn.interp
  csrNextIn    : CsrTrap.CsrTrapNextIn.interp
  mmuLateIn    : Mmu.MmuLateIn.qtype.interp
  icNextIn     : ICache.ICacheNextModIn.interp
  dcIn         : DataCache.DCacheNextIn.interp
  axiNextIn    : DbusAxi.DbusAxiIn.interp
  -- Wave 1 equations
  hW1          :
    axiOut = DbusAxi.dbusAxiFullOut.eval qget(st.dbusAxi) ∧
    dcWbValid = ((qget(st.stages).2.2.1.1 &&& qget(st.stages).2.2.1.2.2.2.1.2.2.2.1) |||
      qget(st.stages).2.2.2.1.2.1) ∧
    dcComb = DataCache.dcacheWbCombMod.eval (qget(st.dcache), dcWbValid,
      qget(st.stages).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
      axiOut.2.1.2.1, ()) ∧
    csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
    csrEIn = (qget(st.csrTrap),
      (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
       inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()),
      qget(st.stages).1.1, qget(st.stages).1.2.2.2.2.1.1.1.1,
      (qget(st.stages).2.2.1.1, qget(st.stages).2.2.1.2.2.2.1.2.2.2.1,
       dcComb.1.2.2.2.2.2.2.2.2.2.2.1, qget(st.stages).2.2.1.2.2.2.1.1,
       qget(st.stages).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
       dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()), ()) ∧
    mmuComb = Mmu.mmuLookup.eval mmuLIn ∧
    mmuLIn = (qget(st.mmu),
      (csrEarly.2.1.1.1, csrEarly.2.1.1.2.2.1.extractLsb' 0 20, csrEarly.2.1.2.1,
       csrEarly.2.1.2.2.1, csrEarly.2.1.2.2.2.1, ()),
      qget(st.csrTrap).1.1, qget(st.csrTrap).1.2.1.1, inp.2.2.2.2.2.2.1.1.2.2.1,
      qget(st.fetch).2.2.1.extractLsb' 12 20, qget(st.stages).2.2.2.1.1,
      qget(st.dcache).1.1.1, qget(st.stages).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ())
  -- Wave 2 equations (front-end + WB comb)
  hW2          :
    icMmu = ((mmuComb.1.2.2.2.2.1, mmuComb.1.2.1, mmuComb.1.1, mmuComb.1.2.2.1,
              mmuComb.1.2.2.2.1, ()), qget(st.fetch).2.2.1.extractLsb' 0 12, ()) ∧
    icRes = evalQFns ICache.icacheLookupFn (qget(st.icache), 0#1, qget(st.fetch).2.2.1, icMmu,
      inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
    ibusCls = (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.fetch).2.2.2.2.1) (.var icRes.2.2.2.2.2.1)
      (.var icRes.2.2.2.2.2.2.1) (.var icRes.2.2.2.1)
      (.var icRes.2.2.2.2.1)).interp ∧
    stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var qget(st.decomp))
      (.var (qget(st.fetch).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusCls.2.2.2.1)
      (.var icRes.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.1)
      (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.2.1)).interp ∧
    dec = Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1 ∧
    icFlush = (stitch.2.2.2.2.2.1 &&&
      (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 14 1 == 0#1) &&&
       (stitch.2.2.2.2.2.2.2.1.extractLsb' 12 1 &&&
        (BitVec.ofBool (stitch.2.2.2.2.2.2.2.1.extractLsb' 6 1 == 0#1) &&&
         stitch.2.2.2.2.2.2.2.1.extractLsb' 3 1)))) ∧
    wbOut = evalQFns RegFile.wbStageCombFn (qget(st.stages).2.2.1.1,
      qget(st.stages).2.2.1.2.2.1.2.1, qget(st.stages).2.2.1.2.2.2.2.1,
      qget(st.stages).2.2.1.2.2.2.1.2.1, qget(st.aesZkn).2.1,
      qget(st.stages).2.2.1.2.2.2.1.2.2.1, qget(st.mulDiv).2.2.1.1,
      qget(st.mulDiv).2.2.1.2.1, qget(st.stages).2.2.1.2.2.2.1.2.2.2.1,
      qget(st.stages).2.2.1.2.2.2.1.2.2.2.2.1, qget(st.stages).2.2.1.2.2.2.1.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, qget(st.stages).2.2.2.1.2.1,
      dcComb.1.2.2.2.1, qget(st.stages).2.2.1.2.2.2.1.2.2.2.2.2.2.1, ())
  -- Wave 2 equations (Ex/Mem datapath + CsrRmw)
  hDp2         :
    let ex := StageRegs.ExStageRec.ofQ qget(st.stages).1
    let mem := StageRegs.MemStageRec.ofQ qget(st.stages).2.1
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
    csrRmw = CsrTrap.csrRmwMod.eval (qget(st.csrTrap).2.1.2.2.2.1,
      qget(st.csrTrap).1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1.extractLsb' 2 1, csrEarly.2.2.2.1,
      srcOut.1, ex.inst.extractLsb' 12 2, ()) ∧
    memRfComb = evalQFns AluBranchShift.memResultMuxFn (mem.valid, mem.ctrl.shiftCtrl,
      mem.ctrl.isDiv, mem.ctrl.isCsr, mem.shiftRight, mem.rfData,
      qget(st.mulDiv).1.2.2.1, csrEarly.2.2.2.2.1, ())
  -- Wave 3 equations (commit, operand bypass, arbitration, jump, handshakes)
  hW3          :
    let ex := StageRegs.ExStageRec.ofQ qget(st.stages).1
    let mem := StageRegs.MemStageRec.ofQ qget(st.stages).2.1
    let wb := StageRegs.WbStageRec.ofQ qget(st.stages).2.2.1
    wbCommit = PipeArb.wbCommitEval.eval (wb.valid, wb.ctrl.memEn, qget(st.stages).2.2.2.1.2.1,
      wb.ctrl.rfWe, wb.ctrl.envCtrl, dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
    rs1Res = RegFile.resolveOperand.eval (qget(st.regFile), dec.2.1,
      stitch.2.2.2.2.2.2.2.1.extractLsb' 15 5,
      (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
      (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
      (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
    rs2Res = RegFile.resolveOperand.eval (qget(st.regFile), dec.2.2.1,
      stitch.2.2.2.2.2.2.2.1.extractLsb' 20 5,
      (ex.valid, ex.ctrl.mem.wb.rfWe, ex.ctrl.bypEx, ex.inst.extractLsb' 7 5, exAluOut, ()),
      (mem.valid, mem.ctrl.wb.rfWe, mem.ctrl.bypMem, mem.inst.rd, memRfComb, ()),
      (wb.valid, wb.ctrl.rfWe, wb.inst.rd, wbOut.1, ()), ()) ∧
    decFlushNext = ((stitch.2.2.2.2.2.1 &&&
      dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) |||
      ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1)) ∧
    arbOut = PipeArb.fourStageArb.eval arbIn ∧
    jumpOut = PipeArb.jumpArb.eval jumpIn ∧
    pcSel = evalQFns Fetch.nextPcFn (qget(st.fetch).2.2.1, qget(st.fetch).2.1,
      qget(st.fetch).2.2.2.2.2.1, qget(st.decomp).2.2.2.2.2.1, ibusCls.2.1,
      jumpOut.1, jumpOut.2.1, ()) ∧
    ibusFlush = (arbOut.1.2.1 |||
      ((decFlushNext &&& BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1)) ||| ibusCls.2.1)) ∧
    s1OutRdy = (BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1) &&&
      ((BitVec.ofBool (qget(st.fetch).2.2.2.2.1 == 0#1) |||
        (decFlushNext ||| BitVec.ofBool (stitch.2.2.2.1 == 0#1))) &&&
       BitVec.ofBool (ibusCls.1 == 0#1))) ∧
    s1InRdy = (s1OutRdy &&&
      BitVec.ofBool ((bvNe qget(st.mmu).2.2.1.1 0#3 &&&
        qget(st.mmu).2.2.1.2.1.extractLsb' 0 1) == 0#1)) ∧
    forceDp = (mmuComb.2.2.2.1 &&& (BitVec.ofBool (qget(st.stages).1.1 == 0#1) &&&
      (BitVec.ofBool (qget(st.stages).2.1.1 == 0#1) &&&
       (BitVec.ofBool (qget(st.stages).2.2.1.1 == 0#1) &&&
        BitVec.ofBool ((qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 |||
          (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 2 1 |||
           qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 1 1)) == 0#1))))) ∧
    ptwShare = (BitVec.ofBool (dcComb.1.2.1 == 0#1) &&& forceDp) ∧
    mmuClr = (qget(st.stages).2.2.2.1.2.1 &&& (BitVec.ofBool (dcComb.1.2.2.2.2.1 == 0#1) &&&
      (dcComb.1.2.2.2.2.2.2.2.2.2.2.1 ||| BitVec.ofBool (dcComb.1.2.2.2.1 == 0#1))))
  -- Exact `FourStageArbIn` determination
  hArbDet      :
    arbIn = (inp.1,
      (stitch.2.2.2.2.2.1,
       ((bvNe qget(st.mmu).2.2.1.1 0#3 &&&
         (qget(st.mmu).2.2.1.2.1.extractLsb' 1 1 &&& (stitch.2.2.2.2.2.1 &&&
           dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) |||
        (bvEq inp.2.2.2.2.2.2.1.2.2.1.1 2#3 |||
         (mmuComb.2.2.2.1 |||
          ((stitch.2.2.2.2.2.1 &&& (rs1Res.1 ||| rs2Res.1)) |||
           (canonReschedNxt st csrEarly.1 |||
            ((qget(st.csrTrap).2.1.1.1 &&&
              (BitVec.ofBool ((inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
                inp.2.2.2.2.2.2.1.1.2.2.2.2.1) == 0#1) &&& stitch.2.2.2.2.2.1)) |||
             (wbCommit.2.2.2.2.1 |||
              ((qget(st.stages).2.1.1 &&&
                bvEq qget(st.stages).2.1.2.2.2.1.1.1 EnvCtrl.xret.toQ) |||
               (qget(st.stages).1.1 &&&
                bvEq qget(st.stages).1.2.2.2.2.1.1.1.1 EnvCtrl.xret.toQ))))))))),
       0#1, inp.2.2.2.2.2.2.1.2.2.1.2.1,
       decFlushNext,
       ((stitch.2.2.2.2.2.1 &&& BitVec.ofBool (dec.1 == 0#1)) ||| ibusCls.2.2.1), ()),
      (qget(st.stages).1.1,
       (dcComb.1.1 ||| (qget(st.stages).1.1 &&&
         (dcComb.1.2.1 ||| (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 |||
          ((qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 &&&
            BitVec.ofBool (dcComb.1.2.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) |||
           ((BitVec.ofBool (qget(st.stages).1.2.2.2.2.1.1.1.1 == EnvCtrl.wfi.toQ) &&&
             BitVec.ofBool (qget(st.csrTrap).2.1.2.1 == 0#1)) |||
            ((qget(st.stages).1.2.2.2.2.1.1.2.2.1 |||
              qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1) &&&
             (qget(st.stages).2.1.1 ||| qget(st.stages).2.2.1.1)))))))),
       0#1,
       (qget(st.stages).1.1 &&& (qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.1 &&&
         (BitVec.ofBool (qget(st.stages).2.1.1 == 0#1) &&&
          BitVec.ofBool (qget(st.stages).2.2.1.1 == 0#1)))),
       (canonReschedNxt st csrEarly.1 ||| canonCsrSelfExc st inp csrEarly.1),
       canonCsrSelfExc st inp csrEarly.1, ()),
      (qget(st.stages).2.1.1,
       (qget(st.stages).2.1.1 &&& (qget(st.stages).2.1.2.2.2.1.2.2.2.1 &&&
         BitVec.ofBool (qget(st.mulDiv).1.2.2.2.2.1 == 0#1))),
       0#1, 0#1, (qget(st.stages).2.1.1 &&& qget(st.stages).2.1.2.2.2.2.2.1), 0#1, ()),
      (qget(st.stages).2.2.1.1, wbCommit.2.2.2.1, 0#1, 0#1,
       (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
         (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))),
       (wbCommit.2.1 ||| wbCommit.2.2.1), ()), ())
  -- Exact `JumpArbIn` determination
  hJmpDet      :
    jumpIn.1 = (wbCommit.2.1, qget(st.stages).2.2.1.2.1, ()) ∧
    jumpIn.2.1.1 =
      (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
    jumpIn.2.1.2.1 = (if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 != 0#1) = true then
        qget(st.csrTrap).1.2.2.2.2.1.2.2.1
      else if (csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 != 0#1) = true then
        qget(st.csrTrap).1.2.2.2.2.2.1.2.2.1
      else BitVec.cast (by decide : 30 + 2 = 32)
        ((if ((if (qget(st.csrTrap).2.1.2.2.1.2.2.2.1 != 0#1) = true then
            (BitVec.ofBool ((csrEarly.1 : BitVec 2).extractLsb' 1 1 == 0#1) &&&
             (CsrTrap.medelegHit (var := QType.interp) (fn := QType.interpFn)
               (.var qget(st.csrTrap).1.2.2.2.1)
               (.var qget(st.csrTrap).2.1.2.2.1.2.1)).interp)
          else BitVec.ofBool (qget(st.csrTrap).2.1.1.2.1 == 0#1)) != 0#1) = true
         then qget(st.csrTrap).1.2.2.2.2.2.1.1 else qget(st.csrTrap).1.2.2.2.2.1.1) ++ 0#2)) ∧
    jumpIn.2.2.1 = ((qget(st.stages).2.1.1 &&& qget(st.stages).2.1.2.2.2.2.2.1),
      BitVec.cast (by decide : 31 + 1 = 32)
        (qget(st.stages).2.1.2.2.2.2.2.2.2.2.2.1 ++ 0#1), ()) ∧
    jumpIn.2.2.2.1 = (canonReschedNxt st csrEarly.1, qget(st.decomp).1, ()) ∧
    jumpIn.2.2.2.2.1 =
      ((stitch.2.2.2.2.2.1 &&&
        dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       qget(st.decomp).1 +
         (if (bvEq dec.2.2.2.1.2.2.1 BranchCtrl.jal.toQ != 0#1) = true
          then (AluBranchShift.immJ (var := QType.interp) (fn := QType.interpFn)
                  (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp
          else (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
                  (.var (stitch.2.2.2.2.2.2.2.1.extractLsb' 7 25))).interp), ())
  -- Wave 4 front-end: Fetch, Decomp, ICache
  hW4Front     :
    qget(cpuN.fetch) = (Fetch.qFetchStep.stepFn qget(st.fetch) (inp.1, inp.2.1, fIn, ())).1 ∧
    qget(cpuN.decomp) = (Fetch.qDecompStep.stepFn qget(st.decomp) (inp.1, inp.2.1, dIn, ())).1 ∧
    qget(cpuN.icache) = (evalQFns ICache.icacheNextFn icNextIn).1 ∧
    fIn = ((icRes.1 ||| icFlush), qget(st.decomp).2.2.2.2.2.1, arbOut.1.2.2.2.1,
      decFlushNext, stitch.2.2.2.1, ibusCls.1,
      (bvNe qget(st.mmu).2.2.1.1 0#3 &&&
        qget(st.mmu).2.2.1.2.1.extractLsb' 0 1),
      ((((BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
           (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)) |||
         ((BitVec.ofBool ((wbCommit.2.1 ||| (wbCommit.2.2.1 |||
             (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) == 0#1) &&&
           qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 2 1) |||
          ((BitVec.ofBool (arbOut.2.1.1 == 0#1) &&&
            (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 1 1 ||| arbIn.2.2.1.2.2.2.2.2.1)) |||
           (BitVec.ofBool (arbOut.1.1 == 0#1) &&&
            (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 0 1 ||| arbIn.2.1.2.2.2.2.2.1))))) |||
        ((csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) |||
         (arbIn.2.2.1.2.2.2.1 ||| (inp.2.2.2.2.2.2.1.1.2.2.2.1 |||
          (inp.2.2.2.2.2.2.1.1.2.2.2.2.1 &&&
           (qget(st.fetch).2.2.2.1 ||| qget(st.fetch).2.2.2.2.1))))))),
      ibusFlush, ibusCls.2.1, jumpOut.1, jumpOut.2.1, ()) ∧
    dIn = (icRes.2.2.1, arbOut.1.2.2.2.1, arbOut.1.2.1, decFlushNext,
      arbOut.1.2.2.2.2.2.1, jumpOut.1, jumpOut.2.1, ibusCls.2.2.2.1, stitch.1,
      stitch.2.1, stitch.2.2.1, stitch.2.2.2.1, stitch.2.2.2.2.1,
      stitch.2.2.2.2.2.2.1, ()) ∧
    icNextIn = (inp.1, qget(st.icache), icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
      (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
       qget(st.fetch).2.2.2.1, BitVec.ofBool (s1InRdy == 0#1), BitVec.ofBool (s1OutRdy == 0#1),
       (qget(st.fetch).2.2.2.2.1 &&& (icRes.2.2.2.1 &&&
         (BitVec.ofBool (icRes.2.2.2.2.2.1 == 0#1) &&&
          BitVec.ofBool (icRes.2.2.2.2.2.2.1 == 0#1)))),
       inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
       bvNe inp.2.2.2.1.2.2.2.1 AxiResp.okay.toQ, ()), ())
  -- Wave 4 pipeline: StageRegs, RegFile, MulDiv, AesZkn
  hW4Pipe      :
    qget(cpuN.stages) =
      (StageRegs.qStageRegsStep.stepFn qget(st.stages) (inp.1, stgArb, stgDp, ())).1 ∧
    stgArb = (stitch.2.2.2.2.2.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1, arbOut.2.1.2.2.2.2.1,
      arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1,
      arbOut.2.2.2.1.2.2.2.1, arbOut.2.2.2.1.2.1,
      (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
        (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()) ∧
    stgDp = (qget(st.decomp).1, stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.2.1,
      (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn) (.const dec.2.2.2.1)
        (.const (BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.2.2.1 == 0#1) &&&
          ((bvEq qget(dec.ctrl.envCtrl) EnvCtrl.ebreak.toQ |||
            (Debug.anyBpHit (var := QType.interp) (fn := QType.interpFn)
              (.var inp.2.2.2.2.2.2.1.2.1) (.var qget(st.decomp).1)).interp) &&&
           (inp.2.2.2.2.2.2.1.1.1 &&& BitVec.ofBool (inp.2.2.2.2.2.2.1.1.2.1 == 0#1)))))).interp,
      rs1Res.2.1, rs2Res.2.1, exAluOut, exBrOut.1, exBrOut.2.1, exShift1, exStoreData,
      memRfComb, forceDp, BitVec.cast (by decide : 30 + 2 = 32) (mmuComb.2.2.1 ++ 0#2),
      dcComb.1.2.1, mmuClr, ()) ∧
    qget(cpuN.regFile) = (RegFile.qRegFileNext.stepFn qget(st.regFile)
      (inp.1, qget(st.stages).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1 ∧
    qget(cpuN.mulDiv) = (MulDiv.qMulDiv.stepFn qget(st.mulDiv)
      ((inp.1, arbOut.2.2.2.1.2.2.2.1, qget(st.stages).2.1.1,
        qget(st.stages).2.1.2.2.2.1.2.2.2.1, qget(st.stages).2.1.2.2.1.2.2.2.1.extractLsb' 1 1,
        qget(st.stages).1.2.2.2.2.1.1.2.2.2.1, qget(st.stages).1.2.2.1.extractLsb' 13 1,
        qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
        qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
        qget(st.stages).1.2.2.2.2.2.1, qget(st.stages).1.2.2.2.2.2.2.1, ()),
       arbOut.2.2.1.2.2.2.1, qget(st.stages).1.2.2.1.extractLsb' 12 2,
       qget(st.stages).2.2.1.2.2.1.2.1.extractLsb' 0 2, ())).1 ∧
    qget(cpuN.aesZkn) = (AesZkn.qAesZkn.stepFn qget(st.aesZkn)
      ((AesZkn.aesOpOfEx (var := QType.interp) (fn := QType.interpFn)
          (.var qget(st.stages).1.2.2.1)).interp,
       (AesZkn.aesBsOfEx (var := QType.interp) (fn := QType.interpFn)
          (.var qget(st.stages).1.2.2.1)).interp,
       qget(st.stages).1.2.2.2.2.2.2.1,
       (AesZkn.aesOpOfMem (var := QType.interp) (fn := QType.interpFn)
          (.var qget(st.stages).2.1.2.2.1.2.2.1)).interp,
       qget(st.stages).2.1.2.2.1.1,
       qget(st.stages).2.1.2.2.2.2.1,
       arbOut.2.2.2.1.2.2.2.1, ())).1
  -- Wave 4 privileged & memory: CsrTrap, Mmu, DataCache, DbusAxi
  hW4PrivMem   :
    qget(cpuN.csrTrap) = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
    csrNextIn = (inp.1, qget(st.csrTrap), csrEarly, csrRmw,
      (arbOut.1.2.2.2.1, arbOut.1.1, arbOut.2.1.2.2.2.1, arbOut.2.2.1.2.2.2.1,
       arbOut.2.2.2.1.2.2.2.1, (qget(st.stages).2.1.1 &&& qget(st.stages).2.1.2.2.2.2.2.1),
       arbIn.2.2.1.2.2.2.1, ()),
      inp.2.2.1,
      (stitch.2.2.2.2.2.2.2.1, stitch.2.2.2.2.2.1,
       (BitVec.ofBool (stitch.2.2.2.2.2.1 == 0#1) ||| dec.1),
       qget(st.fetch).2.2.2.2.1, icRes.2.2.2.1, icRes.2.2.2.2.2.1, icRes.2.2.2.2.2.2.1,
       icRes.2.2.2.2.1, qget(st.fetch).2.2.2.2.2.1.extractLsb' 2 30, ()),
      (qget(st.stages).1.1, qget(st.stages).1.2.2.2.2.1.1.2.2.1,
       qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.1,
       qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.1,
       qget(st.stages).1.2.2.2.2.1.1.1.1, qget(st.stages).1.2.2.1, ()),
      (qget(st.stages).2.2.1.1, qget(st.stages).2.2.1.2.2.2.1.2.2.2.2.2.1,
       qget(st.stages).2.2.1.2.1, qget(st.stages).2.2.1.2.2.2.2.1,
       dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()),
      (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1, inp.2.2.2.2.2.2.1.1.2.2.1,
       inp.2.2.2.2.2.2.1.1.2.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()), ()) ∧
    qget(cpuN.mmu) = Mmu.mmuNext.eval (inp.1, (qget(st.mmu), (mmuComb, mmuLateIn))) ∧
    mmuLateIn.1 = ((qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 &&&
      (qget(st.stages).1.1 &&& (BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) &&&
       BitVec.ofBool (arbOut.2.1.2.1 == 0#1)))) |||
      (canonCsrWriteSatp st csrEarly.1 &&& BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1))) ∧
    mmuLateIn.2.1 =
      (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) ∧
    mmuLateIn.2.2.1 = BitVec.ofBool ((qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 |||
      (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 2 1 |||
       qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 1 1)) == 0#1) ∧
    mmuLateIn.2.2.2.1 = BitVec.ofBool (arbOut.2.1.2.2.2.1 == 0#1) ∧
    mmuLateIn.2.2.2.2.1 = qget(st.stages).1.1 ∧
    mmuLateIn.2.2.2.2.2.1 = qget(st.stages).2.1.1 ∧
    mmuLateIn.2.2.2.2.2.2.1 = qget(st.stages).2.1.2.2.2.1.1.2.2.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.1 = qget(st.stages).2.2.1.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.1 = dcComb.1.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.1 = qget(st.fetch).2.2.2.1 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.2.1 = qget(st.fetch).2.2.1.extractLsb' 12 20 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.2.2.1 = qget(st.stages).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 ∧
    mmuLateIn.2.2.2.2.2.2.2.2.2.2.2.2.1.1 =
      (qget(st.stages).2.2.2.1.2.1 &&& (BitVec.ofBool (dcComb.1.2.2.2.2.1 == 0#1) &&&
        BitVec.ofBool ((dcComb.1.2.2.2.1 &&&
          BitVec.ofBool (dcComb.1.2.2.2.2.2.2.2.2.2.2.1 == 0#1)) == 0#1))) ∧
    qget(cpuN.dcache) = (DataCache.dcacheNextMod.eval dcIn).1 ∧
    dcIn.1 = inp.1 ∧ dcIn.2.1 = qget(st.dcache) ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
    dcIn.2.2.2.1.1 =
      ((qget(st.stages).1.1 &&& qget(st.stages).1.2.2.2.2.1.1.1.2.2.2.1) ||| ptwShare) ∧
    dcIn.2.2.2.1.2.1 = (if (forceDp != 0#1) = true
      then BitVec.cast (by decide : 30 + 2 = 32) (mmuComb.2.2.1 ++ 0#2)
      else srcOut.2.2.1).extractLsb' 0 12 ∧
    (forceDp = 0#1 → ptwShare = 0#1 →
      dcIn.2.2.2.1 = ((qget(st.stages).1.1 &&& qget(st.stages).1.2.2.2.2.1.1.1.2.2.2.1),
        srcOut.2.2.1.extractLsb' 0 12,
        (qget(st.stages).1.2.2.2.2.1.1.1.2.2.2.2.2.1, qget(st.stages).1.2.2.1.extractLsb' 12 2,
         qget(st.stages).1.2.2.2.2.1.1.1.2.2.2.2.1,
         qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         qget(st.stages).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         qget(st.stages).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ())) ∧
    dcIn.2.2.2.2.1 =
      (((qget(st.stages).2.1.1 &&& qget(st.stages).2.1.2.2.2.1.1.2.2.2.1) |||
        qget(st.stages).2.2.2.1.1),
       arbOut.2.2.1.2.2.2.1, qget(st.stages).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
       (BitVec.cast (by decide : 20 + 12 = 32) (mmuComb.2.1.2.2.2.2.2.2.1 ++
          qget(st.stages).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
        mmuComb.2.1.1, mmuComb.2.1.2.1, mmuComb.2.1.2.2.2.1,
        mmuComb.2.1.2.2.1, mmuComb.2.1.2.2.2.2.1,
        mmuComb.2.1.2.2.2.2.2.1, ()), ()) ∧
    dcIn.2.2.2.2.2.1 = (dcWbValid, arbOut.2.2.2.1.2.2.2.1, wbCommit.1,
      qget(st.stages).2.2.1.2.2.2.2.2.1, ()) ∧
    dcIn.2.2.2.2.2.2.1 =
      ((qget(st.stages).1.1 &&& qget(st.stages).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       BitVec.ofBool (BitVec.ofBool (qget(st.stages).1.2.2.1.extractLsb' 15 5 == 0#5) == 0#1),
       qget(st.stages).1.2.2.2.2.2.1.extractLsb' 5 7, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
       axiOut.2.1.2.1, ()) ∧
    dcIn.2.2.2.2.2.2.2.1 = inp.2.2.2.2.2.1.2.2.1 ∧
    qget(cpuN.dbusAxi) = DbusAxi.dbusAxiNext.eval (inp.1, (qget(st.dbusAxi), axiNextIn)) ∧
    axiNextIn = (dcComb.2.1.1,
      (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.1,
       dcComb.2.1.2.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.2.1, ()),
      inp.2.2.2.2.1.1, inp.2.2.2.2.1.2.1, inp.2.2.2.2.1.2.2.1.2.2.2.1, inp.2.2.2.2.1.2.2.2.1,
      inp.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1, inp.2.2.2.2.1.2.2.2.2.1.2.2.1,
      inp.2.2.2.2.1.2.2.2.2.1.2.1, ())
  -- Taped-out `VexCoreOut` pin equations
  hCoreOut     :
    qget(coreO.satpAsid) = qget(st.csrTrap).1.2.2.1.2.1 ∧
    qget(coreO.privilege) = csrEarly.1 ∧
    qget(coreO.inWfi) = csrEarly.2.2.1 ∧
    qget(coreO.dbgResetOut) = qget(inp.dbgMoore.debugResetOut) ∧
    qget(coreO.jtagTdo) = inp.2.2.2.2.2.2.2.1 ∧
    qget(coreO.ibusCmd) = (qget(icRes.memCmdValid), qget(icRes.memCmdAddr),
      qget(icRes.memCmdSize), ()) ∧
    qget(coreO.dbusAxi) = axiOut ∧
    qget(coreO.sramCmd.icacheBanks) = (evalQFns ICache.icacheNextFn icNextIn).2.1 ∧
    qget(coreO.sramCmd.icacheTags) = (evalQFns ICache.icacheNextFn icNextIn).2.2 ∧
    qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1

/-- Canonical `CoreCanonViewAt` instantiated at `CoreBridge.cpuAclkStepFn st inp`. -/
abbrev CoreCanonView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  CoreCanonViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

end

/-! ## 3. Canonical `Core.stepCpuAclk` Peeling Theorem (`stepCpuAclk_canonView`) -/

private def CanonGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop := Nonempty (CoreCanonViewAt st inp out.1 out.2.1)
private def CanonBody (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (cpuN : CpuAclkState.interp) : Prop :=
  Nonempty (CoreCanonViewAt st inp cpuN coreO)
private def CanonBody2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) : Prop :=
  Nonempty (CoreCanonViewAt st inp cpuN coreO)

public section

/-- **Canonical O(N) DAG-Preserving `Core.stepCpuAclk` Peeling (`stepCpuAclk_canonView`):**
Peels all 4 waves of `Core.stepCpuAclk` once, exposing all 11 microarchitectural unit transitions,
intermediate combinational wires, cache SRAM commands, and taped-out `VexCoreOut` pins. -/
theorem stepCpuAclk_canonView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (CoreCanonView st inp) := by
  have hMain : CanonGoal st inp (Core.combEval Core.stepCpuAclk (st, inp)) := by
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
      qBind fun rfRes hRfRes => qBind fun mdRes hMdRes => qBind fun aesRes hAesRes =>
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
    have hRstEq : rst = inp.1 := hRst; have hFtEq : ft = qget(st.fetch) := hFt
    have hDecEq : decSt = qget(st.decomp) := hDecSt
    have hStgEq : stages = qget(st.stages) := hStages
    have hExEq : ex = qget(st.stages).1 := by rw [hEx, hStgEq]; rfl
    have hMemEq : mem = qget(st.stages).2.1 := by rw [hMem, hStgEq]; rfl
    have hWbEq : wb = qget(st.stages).2.2.1 := by rw [hWb, hStgEq]; rfl
    have hPtwShEq : ptwSh = qget(st.stages).2.2.2.1 := by rw [hPtwSh, hStgEq]; rfl
    have hRfEq : rf = qget(st.regFile) := hRf; have hMdEq : md = qget(st.mulDiv) := hMd
    have hAesEq : aes = qget(st.aesZkn) := hAes; have hCsrEq : csr = qget(st.csrTrap) := hCsr
    have hMmuEq : mmu = qget(st.mmu) := hMmu; have hIcEq : ic = qget(st.icache) := hIc
    have hDcEq : dc = qget(st.dcache) := hDc; have hAxiEq : axi = qget(st.dbusAxi) := hAxi
    have hDbgCtrlEq : dbgCtrl = inp.2.2.2.2.2.2.1.1 := by rw [hDbgCtrl, hDbgM]; rfl
    have hDbgInjEq : dbgInj = inp.2.2.2.2.2.2.1.2.2.1 := by rw [hDbgInj, hDbgM]; rfl
    have hDbgCtrlTEq : dbgCtrlT = (inp.2.2.2.2.2.2.1.1.1, inp.2.2.2.2.2.2.1.1.2.1,
        inp.2.2.2.2.2.2.1.1.2.2.1, inp.2.2.2.2.2.2.1.1.2.2.2.1,
        inp.2.2.2.2.2.2.1.1.2.2.2.2.1, ()) := by rw [hDbgCtrlT, hDbgCtrlEq]; rfl
    have hAxiOutEq : axiOut = DbusAxi.dbusAxiFullOut.eval qget(st.dbusAxi) := by
      rw [hAxiOut, ← hAxiEq]; rfl
    have hDcWbValidEq : dcWbValid = ((qget(st.stages).2.2.1.1 &&&
        qget(st.stages).2.2.1.2.2.2.1.2.2.2.1) ||| qget(st.stages).2.2.2.1.2.1) := by
      rw [hDcWbValid, ← hWbEq, ← hPtwShEq]; rfl
    have hDcCombEq : dcComb = DataCache.dcacheWbCombMod.eval (qget(st.dcache), dcWbValid,
        qget(st.stages).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
        axiOut.2.1.2.1, ()) := by
      rw [hDcComb, qcomb_bind_eq DataCache.dcacheWbCombMod, ← hDcEq, ← hWbEq]; rfl
    have hDcCpuEq : dcCpu = dcComb.1 := hDcCpu; have hDcMemEq : dcMem = dcComb.2.1 := hDcMem
    have hCsrEarlyEv := hCsrEarly.trans (qcomb_bind_eq CsrTrap.csrTrapEarlyMod _)
    have hMmuCombEv := hMmuRes.trans (qcomb_bind_eq Mmu.mmuLookup _)
    have hIcMmuEq : icMmu = ((mmuRes.1.2.2.2.2.1, mmuRes.1.2.1, mmuRes.1.1, mmuRes.1.2.2.1,
        mmuRes.1.2.2.2.1, ()), qget(st.fetch).2.2.1.extractLsb' 0 12, ()) := by
      rw [hIcMmu, hItlbOut, hFtEq]; rfl
    have hIcResEq : icRes = evalQFns ICache.icacheLookupFn (qget(st.icache), 0#1,
        qget(st.fetch).2.2.1, icMmu, inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) := by
      rw [hIcRes, qfns_bind_eq ICache.icacheLookupFn, hIcEq, hFtEq]; congr 1
    have hWbComEv : wbCommit = PipeArb.wbCommitEval.eval (qget(st.stages).2.2.1.1,
        qget(st.stages).2.2.1.2.2.2.1.2.2.2.1, qget(st.stages).2.2.2.1.2.1,
        qget(st.stages).2.2.1.2.2.2.1.2.2.2.2.2.2.1, qget(st.stages).2.2.1.2.2.2.1.1,
        dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
        dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) := by
      rw [hWbCommit, qcomb_bind_eq PipeArb.wbCommitEval, ← hWbEq, ← hPtwShEq, ← hDcCpuEq]; rfl
    dsimp only [CanonGoal]; change CanonBody st inp u1.2.1 u1.1
    have hU1_1 : u1.1 = cpuNext := by
      rw [hU1]; change u3.1 = cpuNext; rw [hU3]; change u5.1 = cpuNext
      rw [hU5]; change u7.1 = cpuNext; rw [hU7]; rfl
    have hU1_2 : u1.2.1 = coreOut := by
      rw [hU1]; change u3.2.1 = coreOut; rw [hU3]; change u5.2.1 = coreOut; rw [hU5]; rfl
    rw [hU1_1, hU1_2, hCpuNext]
    refine qUpd fun vFt hVFt cf0 hCf0 => qUpd fun vDec hVDec cf1 hCf1 =>
      qUpd fun vStg hVStg cf2 hCf2 => qUpd fun vRf hVRf cf3 hCf3 =>
      qUpd fun vMd hVMd cf4 hCf4 => qUpd fun vAes hVAes cf5 hCf5 =>
      qUpd fun vCsr hVCsr cf6 hCf6 => qUpd fun vMmu hVMmu cf7 hCf7 =>
      qUpd fun vIc hVIc cf8 hCf8 => qUpd fun vDc hVDc cf9 hCf9 => ?_
    subst hCf0; subst hCf1; subst hCf2; subst hCf3; subst hCf4
    subst hCf5; subst hCf6; subst hCf7; subst hCf8; subst hCf9
    change CanonBody2 st inp _ coreOut; rw [hCoreOut]
    refine qUpd fun vAsid hVAsid co0 hCo0 => qUpd fun vPriv hVPriv co1 hCo1 =>
      qUpd fun vWfi hVWfi co2 hCo2 => qUpd fun vDbgRst hVDbgRst co3 hCo3 =>
      qUpd fun vTdo hVTdo co4 hCo4 => qUpd fun vIbCmd hVIbCmd co5 hCo5 =>
      qUpd fun vCoreAxi hVCoreAxi co6 hCo6 => ?_
    subst hCo0; subst hCo1; subst hCo2; subst hCo3; subst hCo4; subst hCo5; subst hCo6
    have hIcNextEv := hIcNext.trans (qfns_bind_eq ICache.icacheNextFn _)
    have hDcNextEv := hDcNext.trans (qcomb_call_eq DataCache.dcacheNextMod _)
    have hCsrWrSatpEq : csrWriteSatp = canonCsrWriteSatp st csrEarly.1 := by
      dsimp only [canonCsrWriteSatp, bvLt]
      rw [hCsrWriteSatp, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq]; rfl
    have hReschEq : reschedNxt = canonReschedNxt st csrEarly.1 := by
      dsimp only [canonReschedNxt]
      rw [hReschedNxt, hCsrWrSatpEq, ← hExEq]; rfl
    have hCsrSelfEq : csrSelfExc = canonCsrSelfExc st inp csrEarly.1 := by
      dsimp only [canonCsrSelfExc, bvLt]
      rw [hCsrSelfExc, hOh, hPrivTooLow, hEffPriv, ← hCsrEq, ← hExEq, ← hDbgCtrlEq]
      dsimp only [QExpr.interp, QBinop.interp]
      exact eq_binop (· &&& ·) rfl (eq_binop (· ||| ·) rfl (eq_binop (· ||| ·) rfl
        (eq_binop (· ||| ·) rfl rfl)))
    have hCsrJumpVEq : csrJumpValid =
        (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1) := by
      rw [hCsrJumpValid, hWt]; rfl
    have hBrJumpVEq : branchJumpValid =
        (qget(st.stages).2.1.1 &&& qget(st.stages).2.1.2.2.2.2.2.1) := by
      rw [hBranchJumpValid, ← hMemEq]; rfl
    have hPipeNoExcEq : pipeNoExcPending =
        BitVec.ofBool ((qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 |||
          (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 2 1 |||
           qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 1 1)) == 0#1) := by
      rw [hPipeNoExc, ← hCsrEq]; rfl
    have hWbExcVEq : wbExcValid =
        (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
          (qget(st.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)) := by
      rw [hWbExcValid, ← hCsrEq]; rfl
    have hMmuBusyEq : mmuBusy = bvNe qget(st.mmu).2.2.1.1 0#3 := by
      rw [hMmuBusy, ← hMmuEq]; rfl
    have hMmuIbusBusyEq : mmuIbusBusy =
        (bvNe qget(st.mmu).2.2.1.1 0#3 &&& qget(st.mmu).2.2.1.2.1.extractLsb' 0 1) := by
      rw [hMmuIbusBusy, hMmuBusyEq, ← hMmuEq]; rfl
    have hDcP := mkDcNextIn_projs hDcNextIn
    clear hU1 hU3 hU5 hU7 hU1_1 hU1_2 hCpuNext hCoreOut
      hCsrWriteSatp hReschedNxt hCsrSelfExc hOh hPrivTooLow
      hCsrJumpValid hBranchJumpValid hPipeNoExc hWbExcValid hMmuBusy hMmuIbusBusy
    dsimp only [CanonBody2]
    refine ⟨{
      axiOut := axiOut, dcWbValid := dcWbValid, dcComb := dcComb, csrEIn := _, csrEarly := csrEarly
      mmuLIn := _, mmuComb := mmuRes, icMmu := icMmu, icRes := icRes, ibusCls := ibusCls
      stitch := stitch, dec := dec, icFlush := icFlush, srcOut := srcOut, exAluOut := exAluOut
      exBrOut := exBrOut, exShift1 := exShift1, exStoreData := exStoreData, csrRmw := csrRmw
      memRfComb := memRfComb, wbOut := wbStageOut, wbCommit := wbCommit, rs1Res := rs1Res
      rs2Res := rs2Res, decFlushNext := decFlushNext, arbIn := _, arbOut := arbOut
      jumpIn := _, jumpOut := jumpOut, pcSel := pcSel, ibusFlush := ibusFlush
      s1OutRdy := s1OutRdy, s1InRdy := s1InRdy, forceDp := forceDp, ptwShare := ptwDbusShare
      mmuClr := mmuClr, fIn := _, dIn := _, stgArb := _, stgDp := _, csrNextIn := csrNextIn
      mmuLateIn := _, icNextIn := _, dcIn := dcNextIn, axiNextIn := _
      hW1 := ⟨hAxiOutEq, hDcWbValidEq, hDcCombEq, hCsrEarlyEv,
        by rw [← hCsrEq, ← hDbgCtrlTEq, ← hExEq, ← hWbEq, ← hDcCpuEq]; rfl,
        hMmuCombEv,
        by rw [← hMmuEq, hMmuView, ← hCsrEq, ← hDbgCtrlEq, ← hFtEq, ← hPtwShEq, ← hDcEq,
               ← hMemEq]; rfl⟩
      hW2 := ⟨hIcMmuEq, hIcResEq,
        by rw [hIbusCls, ← hFtEq]; rfl,
        by rw [hStitch, ← hDecEq, ← hFtEq, ← hDbgInjEq]; rfl,
        by rw [hDec]; rfl, hIcFlush,
        by rw [hWbStageOut, qfns_bind_eq RegFile.wbStageCombFn,
               ← hWbEq, ← hAesEq, ← hMdEq, ← hDcCpuEq, ← hPtwShEq]; rfl⟩
      hDp2 := ⟨by rw [hSrcOut, qfns_bind_eq AluBranchShift.srcPluginFn, ← hExEq]; rfl,
        by rw [hExAluOut, qfns_bind_eq AluBranchShift.intAluFn, ← hExEq]; rfl,
        by rw [hExBrOut, qfns_bind_eq AluBranchShift.branchUnitFn, ← hExEq]; rfl,
        by rw [hExShift1, qfns_bind_eq AluBranchShift.shiftStage1Fn, ← hExEq]; rfl,
        by rw [hExStoreData, qcomb_bind_eq Lsu.lsuStoreAlignMod, ← hExEq]; rfl,
        by rw [hCsrRmw, qcomb_bind_eq CsrTrap.csrRmwMod, ← hCsrEq, ← hExEq]; congr 1,
        by rw [hMemRfComb, qfns_bind_eq AluBranchShift.memResultMuxFn, ← hMemEq, ← hMdEq]; rfl⟩
      hW3 := ⟨hWbComEv,
        by rw [hRs1Res, qcomb_bind_eq RegFile.resolveOperand, hExTap, hMemTap, hWbTap,
               ← hRfEq, ← hExEq, ← hMemEq, ← hWbEq]; rfl,
        by rw [hRs2Res, qcomb_bind_eq RegFile.resolveOperand, hExTap, hMemTap, hWbTap,
               ← hRfEq, ← hExEq, ← hMemEq, ← hWbEq]; rfl,
        by rw [hDecFlushNext, hPredJumpVal, hAnyDecExc]; rfl,
        hArbOut.trans (qcomb_bind_eq PipeArb.fourStageArb _),
        hJumpOut.trans (qcomb_bind_eq PipeArb.jumpArb _),
        by rw [hPcSel, qfns_bind_eq Fetch.nextPcFn, hFtEq, hDecEq]; congr 1,
        by rw [hIbusFlush]; rfl,
        by rw [hS1OutRdy, ← hFtEq]; rfl,
        by rw [hS1InRdy, hMmuIbusBusyEq]; rfl,
        by rw [hForceDp, hPipeNoExcEq, ← hExEq, ← hMemEq, ← hWbEq]; rfl,
        by rw [hPtwDbusShare, ← hDcCpuEq]; rfl,
        by rw [hMmuClr, ← hPtwShEq, ← hDcCpuEq]; rfl⟩
      hArbDet := by
        refine Eq.trans (b := (rst,
          (stitch.2.2.2.2.2.1, decSelfStuck, 0#1, dbgInj.2.1, decFlushNext, anyDecExc, ()),
          (ex.1, exSelfStuck, 0#1, exDbgBreakFire, (reschedNxt ||| csrSelfExc), csrSelfExc, ()),
          (mem.1, (mem.1 &&& (mem.2.2.2.1.2.2.2.1 &&& BitVec.ofBool (md.1.2.2.2.2.1 == 0#1))),
           0#1, 0#1, branchJumpValid, 0#1, ()),
          (wb.1, wbCommit.2.2.2.1, 0#1, 0#1,
           (wbCommit.2.1 ||| (wbCommit.2.2.1 ||| csrJumpValid)),
           (wbCommit.2.1 ||| wbCommit.2.2.1), ()), ())) rfl ?_
        refine Prod.ext (by rw [hRstEq])
          (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))))
        · refine Prod.ext rfl
            (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))))
          · rw [hDecSelfStuck]; dsimp only [QExpr.interp, QBinop.interp]
            refine eq_binop (· ||| ·)
              (by rw [hMmuBusyEq, ← hMmuEq]; rfl) (eq_binop (· ||| ·)
              (by rw [← hDbgInjEq]; rfl) (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              hReschEq (eq_binop (· ||| ·)
              (by rw [hAllowIrq, ← hCsrEq, ← hDbgCtrlEq]; rfl) (eq_binop (· ||| ·)
              rfl (eq_binop (· ||| ·)
              (by rw [← hMemEq]; rfl) (by rw [← hExEq]; rfl))))))))
          · rw [← hDbgInjEq]
          · rw [hAnyDecExc]; rfl
        · refine Prod.ext (by rw [← hExEq])
            (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))))
          · rw [hExSelfStuck, ← hDcCpuEq, ← hExEq, ← hCsrEq, ← hMemEq, ← hWbEq]; rfl
          · rw [hExDbgBreakFire, ← hExEq, ← hMemEq, ← hWbEq]; rfl
          · rw [hReschEq, hCsrSelfEq]
          · exact hCsrSelfEq
        · rw [hBrJumpVEq, ← hMemEq, ← hMdEq]
        · rw [hCsrJumpVEq, ← hWbEq]
      hJmpDet := ⟨by rw [← hWbEq]; rfl, hCsrJumpVEq,
        by rw [hCsrJumpPc, hWt, hTgtPrivIsS, hMedHitJump, hEffPriv, ← hCsrEq]; rfl,
        by rw [hBrJumpVEq, ← hMemEq]; rfl,
        by rw [hReschEq, hDecEq]; rfl,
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
           rw [hVIc]; exact congrArg Prod.fst hIcNextEv,
        by rw [hIcPrefHalt, hMmuIbusBusyEq, hFetcherHalt, hAnyExcVal,
               hWbExcVEq, hWbFlushNext, hCsrJumpVEq,
               ← hDecEq, ← hCsrEq, ← hDbgCtrlEq, ← hFtEq]; rfl,
        rfl,
        by refine Eq.trans (b := (rst, ic, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
             (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
              ft.2.2.2.1, BitVec.ofBool (s1InRdy == 0#1), BitVec.ofBool (s1OutRdy == 0#1),
              icFillV, inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
              bvNe inp.2.2.2.1.2.2.2.1 AxiResp.okay.toQ,
              ()), ())) rfl ?_
           rw [hIcFillV, ← hRstEq, ← hIcEq, ← hFtEq]; rfl⟩
      hW4Pipe := ⟨by
          change vStg = _
          rw [hVStg, hStagesRes, ← hStgEq, ← hRstEq]
          exact (qseq_bind_pairL_eq StageRegs.qStageRegsStep stages _).trans
            (qStageRegsStep_in_eq stages _ rst rfl),
        by rw [hWbExcVEq]; rfl,
        by rw [hDecExCtrl, hDecDoEbreak, hBpHit, hDbgM, ← hDbgCtrlEq, ← hDecEq, ← hDcCpuEq]; rfl,
        by change vRf = _
           rw [hVRf, hRfRes, ← hRfEq, ← hRstEq, ← hWbEq]
           exact (qseq_bind_pairL_eq RegFile.qRegFileNext rf _).trans
             (qRegFileNext_in_eq rf _ rst wb.2.2.1.2.2.1 wbStageOut.1 wbStageOut.2.2.2.2.1
               rfl rfl rfl rfl),
        by change vMd = _
           rw [hVMd, hMdRes, ← hMdEq]
           refine (qseq_bind_pairL_eq MulDiv.qMulDiv md _).trans
             (congrArg (fun a => (MulDiv.qMulDiv.stepFn md a).1) ?_)
           rw [← hRstEq, ← hMemEq, ← hExEq, ← hWbEq]; rfl,
        by change vAes = _
           rw [hVAes, hAesRes, ← hAesEq]
           refine (qseq_bind_pairL_eq AesZkn.qAesZkn aes _).trans
             (congrArg (fun a => (AesZkn.qAesZkn.stepFn aes a).1) ?_)
           rw [← hExEq, ← hMemEq]; rfl⟩
      hW4PrivMem := ⟨by
          change vCsr = _
          rw [hVCsr, hCsrNext, qcomb_call_eq CsrTrap.csrTrapNextMod]; rfl,
        by rw [mkCsrNextIn_interp hCsrNextIn, hBrJumpVEq, hDbgCtrlTEq,
               ← hRstEq, ← hCsrEq, ← hFtEq, ← hStgEq, ← hDcCpuEq]; rfl,
        by change vMmu = _
           rw [hVMmu, hMmuNext, ← hRstEq, ← hMmuEq]
           exact qMmuNext_bind_eq rst mmu mmuRes _,
        by rw [hMmuFlAll, hCsrWrSatpEq, hExEq]; rfl,
        hCsrJumpVEq,
        hPipeNoExcEq, rfl,
        by rw [← hExEq]; rfl, by rw [← hMemEq]; rfl, by rw [← hMemEq]; rfl,
        by rw [← hWbEq]; rfl, by rw [← hDcCpuEq]; rfl,
        by rw [← hFtEq]; rfl, by rw [← hFtEq]; rfl, by rw [← hMemEq]; rfl,
        by rw [hPtwRspDc, ← hPtwShEq, ← hDcCpuEq]; rfl,
        by change vDc = _
           rw [hVDc]; exact congrArg Prod.fst hDcNextEv,
        hDcP.1.trans hRstEq, hDcP.2.1.trans hDcEq, hDcP.2.2.1,
        by rw [hDcP.2.2.2.1, hStgEq],
        by rw [hDcP.2.2.2.2.1, hDcExecAddr]; rfl,
        fun hF0 hP0 => by
          have hEa : dcExecAddr = srcOut.2.2.1 := by
            rw [hDcExecAddr]; change (if (forceDp != 0#1) = true then _ else srcOut.2.2.1) = _
            rw [hF0]; simp
          rw [hDcNextIn, hEa, hF0, hP0, ← hStgEq]
          exact mkDcNextIn_exec_of_zero _ _ _ _ _ _ _ _ _ _ _,
        by rw [hDcP.2.2.2.2.2.1, hDtlbOut, hStgEq]; rfl,
        by rw [hDcP.2.2.2.2.2.2.1, hStgEq],
        by rw [hDcP.2.2.2.2.2.2.2.1, hStgEq],
        hDcP.2.2.2.2.2.2.2.2,
        by change axiNext = _
           rw [hAxiNext, ← hRstEq, ← hAxiEq]
           exact qAxiNext_bind_eq rst axi _,
        by rw [← hDcMemEq]; rfl⟩
      hCoreOut := ⟨by change vAsid = _; rw [hVAsid, ← hCsrEq]; rfl,
        by change vPriv = _; exact hVPriv,
        by change vWfi = _; exact hVWfi,
        by change vDbgRst = _; rw [hVDbgRst, hDbgM]; rfl,
        by change vTdo = _; exact hVTdo,
        by change vIbCmd = _; rw [hVIbCmd]; rfl,
        by change vCoreAxi = _; exact hVCoreAxi,
        by change icNext.2.1 = _; exact congrArg (fun p => p.2.1) hIcNextEv,
        by change icNext.2.2 = _; exact congrArg (fun p => p.2.2) hIcNextEv,
        by change dcNext.2.1 = _; exact congrArg (fun p => p.2.1) hDcNextEv⟩
    }⟩
  exact hMain

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
