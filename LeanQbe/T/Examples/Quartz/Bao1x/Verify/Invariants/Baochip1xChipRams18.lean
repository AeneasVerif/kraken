/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_not_not)
@[expose] public section

/-!
# Whole-Chip `11,548`-FF `Netlist ⊗ ChipRams18` ↔ `qBaochip1x ⊗ ChipRams18` Bisimulation & RV32
  Refinement (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18`)

Broad, auditor-friendly closed-loop whole-chip correctness bridge coupling the entire taped-out
`11,548`-FF Baochip-1x (`VexRiscvAxi4` + `16` cache SRAM wrappers + `cram_axi` SoC + `2` mailbox
SRAM wrappers) with **all `18` behavioral cut SRAM macros** (`ChipRams18` = `16` cache SRAMs +
`2 × 1024×32` mailbox SRAMs) across all `5` clock domains (`<= std3`, `0` `sorry`, `0`
`native_decide`, `0` `bv_decide`, `0` warnings):

1. **Closed-Loop `18`-SRAM Wiring (`feedChipRams18`, `projChipRams18Cmd`):**
   - Feeds all `16` cache SRAM `rdReg`s (`wInp.func.cacheSramExt.*Qa`) AND both `1024×32` mailbox
     SRAM `rdReg`s (`wInp.func.mboxSramExt.{bbOutQa0, bbOutQa1}`) from `rams : ChipRams18` into
     `Baochip1xSiliconWrapIn.interp`.
   - Recovers all `18` `Ram1w1rsCmd`s (`CacheRams16Cmd` + `mbox 0` + `mbox 1`) from
     `out : Baochip1xOut.interp` (`out.cacheSramsOut`, `out.mboxRam0`, `out.mboxRam1`).
2. **All-18-Wrapper Functional Transparency (`qCramAxiSoc_projMboxCmds_transparent`,
   `projChipRams18Cmd_transparent`, `projChipRams18Cmd_transparent_functional`):**
   - When `cmBist = 0#1 ∧ cmAtpg = 0#1` on both cache and mailbox SRAM extensions, projecting from
     `qBaochip1xSiliconWrap` / `qBaochip1x` outputs recovers the exact internal commands sent to
     all `18` SRAM wrappers (`16` cache + `2` mailbox) and forwards all `18` read-data buses
     transparently (erasing all `1,248` `aclk↓` ATPG flops).
3. **Closed-Loop Multi-Clock Bisimulation (`netlistWithChipRams18_bisim_siliconWrap`,
   `netlistWithChipRams18_bisim_functional`):**
   - Given `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit` and
     `BijectiveRMap 11548 rmap`, for EVERY arbitrary power-on flop vector `a0 : BitVec 11548`,
     EVERY initial `18`-SRAM state `rams0 : ChipRams18`, and EVERY `k`-cycle 5-clock input schedule
     `inputs`, there exists an `RMap`-related Quartz state `q0` such that ANY `k`-cycle hardware
     execution `NetlistWithChipRams18Run netStep a0 inputs ramTrace k` is simultaneously a valid
     `QuartzWithChipRams18Run q0 inputs ramTrace k` (exact `↔` bisimulation) with cycle-for-cycle
     related `11,548`-FF states AND bit-identical external chip outputs (`ibusCmd`, `jtagTdo`,
     `pAxiReq`, `m2*`, `coreuserVex`, `vexMm`, `sleepReq`, `mbox*`, etc.) at every cycle `t`.
   - Specializes directly at `testSe = 0#1 ∧ ClockTicks5.allActive` to clean `qBaochip1x`.
4. **RV32 ISA Projection (`netlistWithChipRams18_refines_rv32`):**
   - Projects the exact same `18`-SRAM closed-loop hardware execution directly into
     `Baochip1xRefinesRv32.baochip1x_netlistTrace_refines_rv32_of_dispatch`, proving `Rv32Trace`
     refinement simultaneously with whole-chip SoC / peripheral / mailbox / IRQ / sleep equivalence.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

/-! ## 1. Closed-Loop `18`-SRAM Wiring (`feedChipRams18`, `projChipRams18Cmd`) -/

/-- Wrap a functional-mode `Baochip1xIn` with all 5 clocks active and scan disabled
(`testSe = 0#1`). -/
abbrev functionalWrapIn (inp : Baochip1xIn.interp) : Baochip1xSiliconWrapIn.interp :=
  (ClockTicks5.allActive, 0#1, inp, ())

/-- Inject both `1024×32` behavioral mailbox SRAM `rdReg` values into `MboxSramExtIn`. -/
def feedMboxRamsToExt (mbox : Fin 2 → SyncRamState 10 32)
    (mExt : MboxSramExtIn.qtype.interp) : MboxSramExtIn.qtype.interp :=
  qupd(mExt with bbOutQa0 := (mbox 0).rdReg, bbOutQa1 := (mbox 1).rdReg)

/-- Inject ONLY the `2` behavioral mailbox SRAM `rdReg` values into `Baochip1xIn`. -/
def feedMboxToBaochip1xIn (mbox : Fin 2 → SyncRamState 10 32) (inp : Baochip1xIn.interp) :
    Baochip1xIn.interp :=
  qupd(inp with mboxSramExt := feedMboxRamsToExt mbox qget(inp.mboxSramExt))

/-- Inject ONLY the `2` behavioral mailbox SRAM `rdReg` values into `Baochip1xSiliconWrapIn`. -/
def feedMboxToBaochip1x (mbox : Fin 2 → SyncRamState 10 32)
    (wInp : Baochip1xSiliconWrapIn.interp) : Baochip1xSiliconWrapIn.interp :=
  qupd(wInp with func := feedMboxToBaochip1xIn mbox qget(wInp.func))

/-- Inject ALL `18` behavioral SRAM `rdReg` values (`16` cache + `2` mailbox) into
`Baochip1xIn`. -/
def feedChipRams18In (rams : ChipRams18) (inp : Baochip1xIn.interp) : Baochip1xIn.interp :=
  qupd(inp with
    cacheSramExt := feedRamsToCacheSramExt rams.cache qget(inp.cacheSramExt),
    mboxSramExt  := feedMboxRamsToExt rams.mbox qget(inp.mboxSramExt))

/-- Inject ALL `18` behavioral SRAM `rdReg` values (`16` cache + `2` mailbox) into
`Baochip1xSiliconWrapIn`. -/
def feedChipRams18 (rams : ChipRams18) (wInp : Baochip1xSiliconWrapIn.interp) :
    Baochip1xSiliconWrapIn.interp :=
  qupd(wInp with func := feedChipRams18In rams qget(wInp.func))

/-- `feedChipRams18` factors cleanly into independent cache (`16` SRAM) and mailbox (`2` SRAM)
feeds. -/
theorem feedChipRams18_eq_feedCache_feedMbox (rams : ChipRams18)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    feedChipRams18 rams wInp =
      feedRamsToBaochip1x rams.cache (feedMboxToBaochip1x rams.mbox wInp) := by
  rcases wInp with ⟨ticks, testSe, ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
    m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset,
    cacheSramExt, mboxSramExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [feedChipRams18, feedChipRams18In, feedRamsToBaochip1x, feedRamsToBaochip1xIn,
    feedMboxToBaochip1x, feedMboxToBaochip1xIn, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt]

/-- `feedChipRams18` commutes with `functionalWrapIn` (`testSe = 0#1 ∧ allActive`). -/
theorem feedChipRams18_wrapFunctional (rams : ChipRams18) (inp : Baochip1xIn.interp) :
    feedChipRams18 rams (functionalWrapIn inp) = functionalWrapIn (feedChipRams18In rams inp) :=
  rfl

/-- Project the TX Mailbox SRAM (`Ram_1w_1rs`, `1024×32`) wrapper output from `Baochip1xOut`. -/
abbrev baochip1xOutMboxRam0 (out : Baochip1xOut.interp) : (RamOut geom1024x32).interp :=
  qget(out.mboxRam0)

/-- Project the RX Mailbox SRAM (`Ram_1w_1rs_1`, `1024×32`) wrapper output from `Baochip1xOut`. -/
abbrev baochip1xOutMboxRam1 (out : Baochip1xOut.interp) : (RamOut geom1024x32).interp :=
  qget(out.mboxRam1)

/-- Project both `1024×32` unmasked mailbox SRAM commands from `(mboxRam0, mboxRam1)`. -/
def projMboxRamsCmd (r0 r1 : (RamOut geom1024x32).interp) : Fin 2 → MboxRamCmd.interp :=
  fun c =>
    match c with
    | ⟨0, _⟩ => projRamCmdUnmasked r0
    | ⟨1, _⟩ => projRamCmdUnmasked r1

/-- Project all `18` behavioral SRAM commands (`16` cache + `2` mailbox) from whole-chip
`Baochip1xOut`. -/
def projChipRams18Cmd (out : Baochip1xOut.interp) : ChipRams18Cmd :=
  { cache := projCmdsFromBaochip1xOut out
  , mbox  := projMboxRamsCmd (baochip1xOutMboxRam0 out) (baochip1xOutMboxRam1 out) }

private theorem bv1_not_eq_isZero (b : BitVec 1) : ~~~b = BitVec.ofBool (b == 0#1) := by
  revert b; decide

private theorem bv1_ne_11 (a b : BitVec 11) :
    BitVec.ofBool (BitVec.ofBool (a == b) == 0#1) = BitVec.ofBool (a != b) := by
  cases h : (a == b) <;> simp [bne, h]

private theorem bv1_and_assoc (a b c : BitVec 1) :
    a &&& (b &&& c) = (a &&& b) &&& c := by
  revert a b c; decide

/-- `projRamCmdUnmasked` on `RamOut geom1024x32` agrees identically with
`SocBridge.mboxCmdFromRamOut`. -/
theorem projRamCmdUnmasked_eq_mboxCmdFromRamOut (rOut : (RamOut geom1024x32).interp) :
    projRamCmdUnmasked rOut = mboxCmdFromRamOut rOut := by
  dsimp only [projRamCmdUnmasked, mboxCmdFromRamOut, ramOutMacA, ramOutMacB,
    ramMacACena, ramMacAAa, ramMacBCenb, ramMacBAb, ramMacBDb, QPath.get, QType.structGetAt]
  rw [bv1_not_eq_isZero, bv1_not_eq_isZero]
  rfl

/-! ## 2. All-18-Wrapper Functional Transparency (`projChipRams18Cmd_transparent`) -/

private theorem projRamCmdUnmasked_qRam1024x32Unmasked
    (obs : (RamObsState geom1024x32.dataW).interp) (inp : (RamIn geom1024x32).interp)
    (hBist : ramInCmBist inp = 0#1) (hAtpg : ramInCmAtpg inp = 0#1) :
    let out := ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp (obs, inp)).2
    projRamCmdUnmasked out = ramInCmd inp ∧
    ramOutRdData out = ramInBbOutQa inp := by
  have hT := qRam1w1rs_functional_transparent geom1024x32 geom1024x32.name obs inp hBist hAtpg
  change projRamCmdUnmasked ((qRam1w1rs geom1024x32 geom1024x32.name).stepFn obs inp).2 =
    ramInCmd inp ∧ ramOutRdData ((qRam1w1rs geom1024x32 geom1024x32.name).stepFn obs inp).2 =
    ramInBbOutQa inp
  generalize ((qRam1w1rs geom1024x32 geom1024x32.name).stepFn obs inp).2 = out at hT ⊢
  obtain ⟨hRd, hCena, hAa, hCenb, hAb, hDb, _⟩ := hT
  have hCmdEta : ∀ c : (Ram1w1rsCmd geom1024x32.addrW geom1024x32.dataW 0).interp,
      ((c.1.1, 0#0, c.1.2.2.1, c.1.2.2.2.1, ()), (c.2.1.1, c.2.1.2.1, ()), ()) = c := by
    intro ⟨⟨_, wm, _, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩; rw [Subsingleton.elim 0#0 wm]
  refine ⟨?_, hRd⟩
  dsimp only [projRamCmdUnmasked]
  rw [hCena, hAa, hCenb, hAb, hDb, bv1_not_not, bv1_not_not]
  exact hCmdEta (ramInCmd inp)

/-- Helper computing `(txCmd, rxCmd)` from `csrTxn` and mailbox/client states. -/
def mboxInternalCmdsFrom
    (csrTxn : CsrTxn.qtype.interp)
    (mbSt : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.MailboxState.interp)
    (mcSt : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.MbClientState.interp)
    (txFifo rxFifo : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.SyncFifoState.qtype.interp)
    (extMbox : SocExtMboxIn.qtype.interp) :
    Fin 2 → MboxRamCmd.interp :=
  let lb := qget(mbSt.loopback)
  let mAbInProg := qget(mbSt.endpoint.fsm.abortInProgress)
  let mWdataRe  := qget(mbSt.endpoint.csr.wdata.re)
  let mcWdataRe := qget(mcSt.endpoint.csr.wdata.re)
  let txWritable := BitVec.ofBool (qget(txFifo.level) != 1024#11)
  let rxWritable := BitVec.ofBool (qget(rxFifo.level) != 1024#11)
  let mbRValid :=
    if (lb != 0#1) = true then (mcWdataRe ||| qget(mcSt.wPending)) else qget(extMbox.wValid)
  let mbRReady := rxWritable &&& mbRValid
  let mcRdataWe :=
    (csrHitRe (var := QType.interp) (fn := QType.interpFn) (.var csrTxn) bankMbClient
      LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.offRdata).interp
  let mRdataWe :=
    (csrHitRe (var := QType.interp) (fn := QType.interpFn) (.var csrTxn) bankMailbox
      LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.offRdata).interp
  let mbWReady := if (lb != 0#1) = true then mcRdataWe else qget(extMbox.rReady)
  let txDoWr := (mWdataRe &&& txWritable) &&& BitVec.ofBool (mAbInProg == 0#1)
  let txDoRd :=
    BitVec.ofBool (qget(txFifo.level) != 0#11) &&&
      (BitVec.ofBool (qget(txFifo.readable) == 0#1) ||| mbWReady)
  let rxDoWr := mbRReady &&& BitVec.ofBool (mAbInProg == 0#1)
  let rxDoRd :=
    BitVec.ofBool (qget(rxFifo.level) != 0#11) &&&
      (BitVec.ofBool (qget(rxFifo.readable) == 0#1) ||| mRdataWe)
  let rxWData :=
    if (lb != 0#1) = true then qget(mcSt.endpoint.csr.wdata.storage) else qget(extMbox.wDat)
  let txCmd : MboxRamCmd.interp :=
    ((txDoWr, 0#0, qget(txFifo.produce), qget(mbSt.endpoint.csr.wdata.storage), ()),
     (txDoRd, qget(txFifo.consume), ()), ())
  let rxCmd : MboxRamCmd.interp :=
    ((rxDoWr, 0#0, qget(rxFifo.produce), rxWData, ()),
     (rxDoRd, qget(rxFifo.consume), ()), ())
  fun c =>
    match c with
    | ⟨0, _⟩ => txCmd
    | ⟨1, _⟩ => rxCmd

/-- Build `CsrBusCore` from `ad1Out` (matching Phase 3A of `cramAxiSocStepFn`). -/
def csrBusCoreFromAd1Out (ad1Out : AxiAxilAdapterOut.qtype.interp) : CsrBusCore.qtype.interp :=
  (qget(ad1Out.mAw.valid), qget(ad1Out.mW.valid), qget(ad1Out.mBready),
   qget(ad1Out.mAr.valid), qget(ad1Out.mRready),
   BitVec.extractLsb' 2 30 qget(ad1Out.mAw.addr),
   BitVec.extractLsb' 2 30 qget(ad1Out.mAr.addr),
   qget(ad1Out.mW.strb), qget(ad1Out.mW.data), ())

/-- Exact internal `(txCmd, rxCmd)` commands computed in Phase 3A of `cramAxiSocStepFn` and fed to
the `2 × qRam1024x32Unmasked` Mailbox SRAM wrappers (`0` = TX `Ram_1w_1rs`, `1` = RX
`Ram_1w_1rs_1`). -/
def mboxInternalCmds (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp) :
    Fin 2 → MboxRamCmd.interp :=
  let csrBusIn := csrBusCoreFromAd1Out (adapterCombOut (.var qget(socSt.adapter1))).interp
  mboxInternalCmdsFrom
    qget(((csrBridgeFn QType.interp QType.interpFn).interp
      (qget(socIn.rst), qget(socSt.csrSubsys.bridge), csrBusIn, 0#32, ())) .txn)
    qget(socSt.csrSubsys.mailbox.mailbox)
    qget(socSt.csrSubsys.mailbox.mbClient)
    qget(socSt.csrSubsys.mailbox.mailbox.txFifo)
    qget(socSt.csrSubsys.mailbox.mailbox.rxFifo)
    qget(socIn.extMbox)

/-- Project `mboxRam0`, `mboxRam1`, and `mboxRDat` from `CramAxiSocOut`. -/
abbrev socOutMboxRam0 (out : CramAxiSocOut.interp) : (RamOut geom1024x32).interp :=
  qget(out.mboxRam0)
abbrev socOutMboxRam1 (out : CramAxiSocOut.interp) : (RamOut geom1024x32).interp :=
  qget(out.mboxRam1)
abbrev socOutMboxRDat (out : CramAxiSocOut.interp) : BitVec 32 :=
  qget(out.mboxRDat)

private theorem qvec4_forall {α : Type} {P : QVec α 4 → Prop}
    (h : ∀ a0 a1 a2 a3, P (.cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))))) :
    ∀ v, P v
  | .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) => h a0 a1 a2 a3

private theorem bindQFns5_elim {a b t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : QType}
    (f1 : QFns QType.interp QType.interpFn t1 t2) (f2 : QFns QType.interp QType.interpFn t3 t4)
    (f3 : QFns QType.interp QType.interpFn t5 t6) (f4 : QFns QType.interp QType.interpFn t7 t8)
    (f5 : QFns QType.interp QType.interpFn t9 t10)
    (body : (t1.interp → t2.interp) → (t3.interp → t4.interp) → (t5.interp → t6.interp) →
      (t7.interp → t8.interp) → (t9.interp → t10.interp) →
      QFns QType.interp QType.interpFn a b)
    (x : a.interp)
    (P : (t1.interp → t2.interp) → (t3.interp → t4.interp) → (t5.interp → t6.interp) →
         (t7.interp → t8.interp) → (t9.interp → t10.interp) → b.interp → Prop)
    (h : ∀ g1 g2 g3 g4 g5, P g1 g2 g3 g4 g5 ((body g1 g2 g3 g4 g5).interp x)) :
    P f1.interp f2.interp f3.interp f4.interp f5.interp
      ((bindQFns f1 fun g1 => bindQFns f2 fun g2 => bindQFns f3 fun g3 =>
        bindQFns f4 fun g4 => bindQFns f5 fun g5 => body g1 g2 g3 g4 g5).interp x) := by
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  exact h _ _ _ _ _

private theorem bindQFns7_elim {a b t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 : QType}
    (f1 : QFns QType.interp QType.interpFn t1 t2) (f2 : QFns QType.interp QType.interpFn t3 t4)
    (f3 : QFns QType.interp QType.interpFn t5 t6) (f4 : QFns QType.interp QType.interpFn t7 t8)
    (f5 : QFns QType.interp QType.interpFn t9 t10)
    (f6 : QFns QType.interp QType.interpFn t11 t12)
    (f7 : QFns QType.interp QType.interpFn t13 t14)
    (body : (t1.interp → t2.interp) → (t3.interp → t4.interp) → (t5.interp → t6.interp) →
      (t7.interp → t8.interp) → (t9.interp → t10.interp) → (t11.interp → t12.interp) →
      (t13.interp → t14.interp) → QFns QType.interp QType.interpFn a b)
    (x : a.interp)
    (P : (t9.interp → t10.interp) → (t11.interp → t12.interp) → b.interp → Prop)
    (h : ∀ g1 g2 g3 g4 g5 g6 g7, P g5 g6 ((body g1 g2 g3 g4 g5 g6 g7).interp x)) :
    P f5.interp f6.interp
      ((bindQFns f1 fun g1 => bindQFns f2 fun g2 => bindQFns f3 fun g3 =>
        bindQFns f4 fun g4 => bindQFns f5 fun g5 => bindQFns f6 fun g6 =>
        bindQFns f7 fun g7 => body g1 g2 g3 g4 g5 g6 g7).interp x) := by
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact h _ _ _ _ _ _ _

/-- **2-Macro Mailbox SRAM Wrapper Transparency (`qCramAxiSoc_projMboxCmds_transparent`):**
Whenever `socIn.mboxSram.cmBist = 0#1 ∧ socIn.mboxSram.cmAtpg = 0#1`, projecting `mbox` commands
from `(qCramAxiSoc.stepFn socSt socIn).2.{mboxRam0, mboxRam1}` recovers `mboxInternalCmds`
identically, and both `rdData` buses (plus external `mboxRDat`) transparently return
`bbOutQa0`/`bbOutQa1`. -/
theorem qCramAxiSoc_projMboxCmds_transparent
    (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp)
    (hBist : qget(socIn.mboxSram.cmBist) = 0#1)
    (hAtpg : qget(socIn.mboxSram.cmAtpg) = 0#1) :
    let socOut := (qCramAxiSoc.stepFn socSt socIn).2
    projMboxRamsCmd (socOutMboxRam0 socOut) (socOutMboxRam1 socOut) =
      mboxInternalCmds socSt socIn ∧
    ramOutRdData (socOutMboxRam0 socOut) = qget(socIn.mboxSram.bbOutQa0) ∧
    ramOutRdData (socOutMboxRam1 socOut) = qget(socIn.mboxSram.bbOutQa1) ∧
    socOutMboxRDat socOut = qget(socIn.mboxSram.bbOutQa0) := by
  rcases socIn with ⟨ticks, rst, jtag, aw, w, br, ar, rr, pRsp, m2w, m2r, irqs, extMb, cuExt,
    trim, dbgOut, idleExt, ⟨aclk, trm, cmBist, cmAtpg, rc, rcb, rb0, rb1, qa0, qa1, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBist hAtpg
  subst hBist; subst hAtpg
  let socIn0 : CramAxiSocIn.interp :=
    (ticks, rst, jtag, aw, w, br, ar, rr, pRsp, m2w, m2r, irqs, extMb, cuExt,
     trim, dbgOut, idleExt, (aclk, trm, 0#1, 0#1, rc, rcb, rb0, rb1, qa0, qa1, ()), ())
  let mkMboxRamIn (cmd : MboxRamCmd.interp) (rb : MboxRbifIn.qtype.interp) (qa : BitVec 32) :
      (RamIn geom1024x32).interp :=
    (qget(ticks.tickAclkNeg), 0#1, aclk, cmd, trm,
     (rc, qget(rb.ramcen), qget(rb.ramaddr), 0#32, 0#1, 0#32, ()),
     (rcb, qget(rb.ramcenb), qget(rb.ramaddrb), qget(rb.ramwenb), 0#1, qget(rb.ramwdatab), ()),
     qget(rb.ramtrm), 0#1, 0#1, qa, ())
  let ram0In := mkMboxRamIn (mboxInternalCmds socSt socIn0 ⟨0, by decide⟩) rb0 qa0
  let ram1In := mkMboxRamIn (mboxInternalCmds socSt socIn0 ⟨1, by decide⟩) rb1 qa1
  have hOutEq :
      let socOut := (qCramAxiSoc.stepFn socSt socIn0).2
      socOutMboxRam0 socOut =
        ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp
          (qget(socSt.mboxSram0), ram0In)).2 ∧
      socOutMboxRam1 socOut =
        ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp
          (qget(socSt.mboxSram1), ram1In)).2 ∧
      socOutMboxRDat socOut =
        ramOutRdData ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp
          (qget(socSt.mboxSram0), ram0In)).2 := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn, socIn0, ram0In, ram1In,
      mkMboxRamIn, mboxInternalCmds, csrBusCoreFromAd1Out,
      socOutMboxRam0, socOutMboxRam1, socOutMboxRDat]
    refine bindQFns7_elim _ _ _ _ _ _ _ _ _
      (fun (ramFn : (QType.pair (RamObsState geom1024x32.dataW) (RamIn geom1024x32)).interp →
              (QType.pair (RamObsState geom1024x32.dataW) (RamOut geom1024x32)).interp)
           (brFn : CsrBridgeStepIn.qtype.interp → CsrBridgeStepOut.qtype.interp)
           (r : (QType.pair CramAxiSocState CramAxiSocOut).interp) =>
      let csrTxn := qget((brFn (rst, qget(socSt.csrSubsys.bridge),
        csrBusCoreFromAd1Out (adapterCombOut (.var qget(socSt.adapter1))).interp, 0#32, ())) .txn)
      let cmds := mboxInternalCmdsFrom csrTxn qget(socSt.csrSubsys.mailbox.mailbox)
        qget(socSt.csrSubsys.mailbox.mbClient) qget(socSt.csrSubsys.mailbox.mailbox.txFifo)
        qget(socSt.csrSubsys.mailbox.mailbox.rxFifo) extMb
      let r0In := mkMboxRamIn (cmds ⟨0, by decide⟩) rb0 qa0
      let r1In := mkMboxRamIn (cmds ⟨1, by decide⟩) rb1 qa1
      qget(r.2 .mboxRam0) = (ramFn (qget(socSt.mboxSram0), r0In)).2 ∧
      qget(r.2 .mboxRam1) = (ramFn (qget(socSt.mboxSram1), r1In)).2 ∧
      qget(r.2 .mboxRDat) = ramOutRdData (ramFn (qget(socSt.mboxSram0), r0In)).2) ?_
    intro cbFn cbAsyncFn adFn fdFn ramFn brFn csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      mkMboxRamIn, mboxInternalCmdsFrom, csrBusCoreFromAd1Out,
      mkMboxRamCmd, ramOutRdData, QExpr.bfalse, QExpr.btrue]
    simp only [bv1_ne_11, bv1_and_assoc]
    exact ⟨rfl, rfl, rfl⟩
  have h0 := projRamCmdUnmasked_qRam1024x32Unmasked qget(socSt.mboxSram0) ram0In rfl rfl
  have h1 := projRamCmdUnmasked_qRam1024x32Unmasked qget(socSt.mboxSram1) ram1In rfl rfl
  obtain ⟨hRam0Eq, hRam1Eq, hRDatEq⟩ := hOutEq
  let socOut0 := (qCramAxiSoc.stepFn socSt socIn0).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext c
    rcases c with ⟨i, hi⟩
    match i, hi with
    | 0, _ => change projRamCmdUnmasked (socOutMboxRam0 socOut0) = _; rw [hRam0Eq]; exact h0.1
    | 1, _ => change projRamCmdUnmasked (socOutMboxRam1 socOut0) = _; rw [hRam1Eq]; exact h1.1
  · change ramOutRdData (socOutMboxRam0 socOut0) = qa0; rw [hRam0Eq]; exact h0.2
  · change ramOutRdData (socOutMboxRam1 socOut0) = qa1; rw [hRam1Eq]; exact h1.2
  · change socOutMboxRDat socOut0 = qa0; rw [hRDatEq]; exact h0.2

/-- `testSe` only gates state updates in `qBaochip1xSiliconWrap`, so the combinational output
bundle always equals `(baochip1xCoreStepFn ...).2` for arbitrary `ticks` and `testSe`. -/
theorem qBaochip1xSiliconWrap_out_eq
    (st : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp) :
    (qBaochip1xSiliconWrap.stepFn st wInp).2 =
      ((baochip1xCoreStepFn QType.interp QType.interpFn).interp
        (st, (qget(wInp.ticks), qget(wInp.func)))).2 := by
  have hB : ∀ {a b t1 t2 : QType} (f : QFns QType.interp QType.interpFn t1 t2)
      (body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b)
      (x : a.interp) (P : (t1.interp → t2.interp) → b.interp → Prop),
      (∀ g, P g ((body g).interp x)) → P f.interp ((bindQFns f body).interp x) := by
    intro _ _ _ _ f body x P h; rw [FastWf.bindQFns_interp]; exact h _
  dsimp only [QSeqModule.stepFn, qBaochip1xSiliconWrap, mkSeq]
  refine hB _ _ _ (fun (f : (QType.pair Baochip1xState
      (QType.pair ClockTicks5.qtype Baochip1xIn)).interp →
      (QType.pair Baochip1xState Baochip1xOut).interp)
    (r : (QType.pair Baochip1xState Baochip1xOut).interp) =>
    r.2 = (f (st, (qget(wInp.ticks), qget(wInp.func)))).2) fun f => rfl

/-- **All-18-Wrapper Whole-Chip Command Transparency (`projChipRams18Cmd_transparent`):**
For ANY clock-tick vector `wInp.ticks` and ANY `wInp.testSe`, whenever `cmBist = 0#1 ∧
cmAtpg = 0#1` on BOTH `cacheSramExt` and `mboxSramExt`, projecting all `18` commands from
`(qBaochip1xSiliconWrap.stepFn st wInp).2` recovers:
- all `16` cache SRAM commands (`CoreBridge.projCmdsFromCoreOut vexOut`), AND
- both `1024×32` mailbox SRAM commands (`mboxInternalCmds st.soc socIn`),
and transparently forwards `bbOutQa0`/`bbOutQa1` on `mboxRam0.rdData`, `mboxRam1.rdData`, and
`mboxRDat`. -/
theorem projChipRams18Cmd_transparent
    (st : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hCacheBist : qget(wInp.func.cacheSramExt.cmBist) = 0#1)
    (hCacheAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1)
    (hMboxBist  : qget(wInp.func.mboxSramExt.cmBist) = 0#1)
    (hMboxAtpg  : qget(wInp.func.mboxSramExt.cmAtpg) = 0#1) :
    let out := (qBaochip1xSiliconWrap.stepFn st wInp).2
    let socIn := socInOfBaochip1x st qget(wInp.ticks) qget(wInp.func)
    let vexOut := (Core.qVexRiscvCore.stepFn qget(st.vexCore) (vexInOfBaochip1x st wInp)).2
    projChipRams18Cmd out =
      { cache := CoreBridge.projCmdsFromCoreOut vexOut
      , mbox  := mboxInternalCmds qget(st.soc) socIn } ∧
    ramOutRdData (baochip1xOutMboxRam0 out) = qget(wInp.func.mboxSramExt.bbOutQa0) ∧
    ramOutRdData (baochip1xOutMboxRam1 out) = qget(wInp.func.mboxSramExt.bbOutQa1) ∧
    qget(out.mboxRDat) = qget(wInp.func.mboxSramExt.bbOutQa0) := by
  rcases wInp with ⟨tks, testSe, inp, ⟨⟩⟩
  rcases st with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases inp with ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp, m2WrIn, m2RdIn, irqBanks,
    extMbox, defaultUser, defaultMm, trimmingReset,
    ⟨aclk, sramTrm, cBist, cAtpg, icBankRbif, icTagRbif, dcTagRbif, dcDataRbif,
     icBankQa, icTagQa, dcTagQa, dcDataQa, ⟨⟩⟩,
    ⟨mAclk, mTrm, mBist, mAtpg, rb0Clk, rb0Clkb, rb0, rb1, qa0, qa1, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hCacheBist hCacheAtpg hMboxBist hMboxAtpg
  subst hCacheBist; subst hCacheAtpg; subst hMboxBist; subst hMboxAtpg
  let sExt0 : VexCacheSramExtIn.qtype.interp :=
    (aclk, sramTrm, 0#1, 0#1, icBankRbif, icTagRbif, dcTagRbif, dcDataRbif,
     icBankQa, icTagQa, dcTagQa, dcDataQa, ())
  let mExt0 : MboxSramExtIn.qtype.interp :=
    (mAclk, mTrm, 0#1, 0#1, rb0Clk, rb0Clkb, rb0, rb1, qa0, qa1, ())
  let inp0 : Baochip1xIn.interp :=
    (rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp, m2WrIn, m2RdIn, irqBanks,
     extMbox, defaultUser, defaultMm, trimmingReset, sExt0, mExt0, ())
  let st0 : Baochip1xState.interp := (vexSt, sramSt, socSt, ())
  let wInp0 : Baochip1xSiliconWrapIn.interp := (tks, testSe, inp0, ())
  let socIn0 := socInOfBaochip1x st0 tks inp0
  let socOut0 := (qCramAxiSoc.stepFn socSt socIn0).2
  let vexOut0 := (Core.qVexRiscvCore.stepFn vexSt (vexInOfBaochip1x st0 wInp0)).2
  have hWire :
      let out := (qBaochip1xSiliconWrap.stepFn st0 wInp0).2
      baochip1xOutCacheSrams out =
        qget((evalQFns stepVexCacheSramsFn (qget(tks.aclkNeg), sramSt, vexOutSramCmd vexOut0,
          sExt0, ())) .out) ∧
      baochip1xOutMboxRam0 out = socOutMboxRam0 socOut0 ∧
      baochip1xOutMboxRam1 out = socOutMboxRam1 socOut0 ∧
      qget(out.mboxRDat) = socOutMboxRDat socOut0 := by
    rw [qBaochip1xSiliconWrap_out_eq]
    dsimp only [baochip1xCoreStepFn, baochip1xOutCacheSrams, baochip1xOutMboxRam0,
      baochip1xOutMboxRam1, socOutMboxRam0, socOutMboxRam1, socOutMboxRDat,
      vexOutSramCmd, vexOut0, socOut0, vexInOfBaochip1x, socIn0, socInOfBaochip1x,
      combEval, evalQFns, QSeqModule.stepFn, st0, wInp0]
    refine bindQFns5_elim _ _ _ _ _ _ _
      (fun (gAxi : DbusAxi.DbusAxiState.interp → DbusAxi.DbusAxiOut.interp)
           (gDbg : Debug.DebugAclkState.interp → Debug.DebugAclkMooreOut.interp)
           (gSoc : (QType.pair CramAxiSocState CramAxiSocIn).interp →
             (QType.pair CramAxiSocState CramAxiSocOut).interp)
           (gVex : (QType.pair Core.VexCoreState Core.VexCoreIn).interp →
             (QType.pair Core.VexCoreState Core.VexCoreOut).interp)
           (gSram : VexCacheSramsStepIn.interp → VexCacheSramsStepOut.interp)
           (r : (QType.pair Baochip1xState Baochip1xOut).interp) =>
      let socIn := mkSocInFromMoore qget(vexSt.cpuAclk) (gAxi qget(vexSt.cpuAclk.dbusAxi))
        (gDbg qget(vexSt.debugAclk)) tks inp0
      let socO := (gSoc (socSt, socIn)).2
      let vexO := (gVex (vexSt, mkVexInFromSocOut tks inp0 sExt0 socO)).2
      baochip1xOutCacheSrams r.2 =
        qget((gSram (qget(tks.aclkNeg), sramSt, vexOutSramCmd vexO, sExt0, ())) .out) ∧
      qget(r.2 .mboxRam0) = qget(socO.mboxRam0) ∧
      qget(r.2 .mboxRam1) = qget(socO.mboxRam1) ∧
      qget(r.2 .mboxRDat) = qget(socO.mboxRDat)) ?_
    intro gAxi gDbg gSoc gVex gSram
    revert icBankQa icTagQa dcTagQa dcDataQa
    refine qvec4_forall fun _ _ _ _ => qvec4_forall fun _ _ _ _ =>
      qvec4_forall fun _ _ _ _ => qvec4_forall fun _ _ _ _ => ?_
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, mkSocInFromMoore, mkVexInFromSocOut, vexOutSramCmd,
      baochip1xOutCacheSrams, QVec.getD, QVec.replicate, QVec.modify]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hCache := qStepVexCacheSrams_projCmds_transparent qget(tks.aclkNeg) sramSt vexOut0 sExt0
    rfl rfl
  have hMbox := qCramAxiSoc_projMboxCmds_transparent socSt socIn0 rfl rfl
  obtain ⟨hWCache, hWRam0, hWRam1, hWRDat⟩ := hWire
  obtain ⟨hMCmd, hMRd0, hMRd1, hMRDat⟩ := hMbox
  let out0 := (qBaochip1xSiliconWrap.stepFn st0 wInp0).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ChipRams18Cmd.mk (projCmdsFromVexCacheSramsOut (baochip1xOutCacheSrams out0))
      (projMboxRamsCmd (baochip1xOutMboxRam0 out0) (baochip1xOutMboxRam1 out0)) =
      ChipRams18Cmd.mk (CoreBridge.projCmdsFromCoreOut vexOut0) (mboxInternalCmds socSt socIn0)
    rw [hWCache, hWRam0, hWRam1, hCache, hMCmd]
  · change ramOutRdData (baochip1xOutMboxRam0 out0) = qa0; rw [hWRam0]; exact hMRd0
  · change ramOutRdData (baochip1xOutMboxRam1 out0) = qa1; rw [hWRam1]; exact hMRd1
  · change qget(out0.mboxRDat) = qa0; rw [hWRDat]; exact hMRDat

/-- Functional specialization of `projChipRams18Cmd_transparent` directly on `qBaochip1x.stepFn`
(`testSe = 0#1 ∧ ClockTicks5.allActive`). -/
theorem projChipRams18Cmd_transparent_functional
    (st : Baochip1xState.interp) (inp : Baochip1xIn.interp)
    (hCacheBist : qget(inp.cacheSramExt.cmBist) = 0#1)
    (hCacheAtpg : qget(inp.cacheSramExt.cmAtpg) = 0#1)
    (hMboxBist  : qget(inp.mboxSramExt.cmBist) = 0#1)
    (hMboxAtpg  : qget(inp.mboxSramExt.cmAtpg) = 0#1) :
    let out := (qBaochip1x.stepFn st inp).2
    let wInp := functionalWrapIn inp
    let socIn := socInOfBaochip1x st ClockTicks5.allActive inp
    let vexOut := (Core.qVexRiscvCore.stepFn qget(st.vexCore) (vexInOfBaochip1x st wInp)).2
    projChipRams18Cmd out =
      { cache := CoreBridge.projCmdsFromCoreOut vexOut
      , mbox  := mboxInternalCmds qget(st.soc) socIn } ∧
    ramOutRdData (baochip1xOutMboxRam0 out) = qget(inp.mboxSramExt.bbOutQa0) ∧
    ramOutRdData (baochip1xOutMboxRam1 out) = qget(inp.mboxSramExt.bbOutQa1) ∧
    qget(out.mboxRDat) = qget(inp.mboxSramExt.bbOutQa0) := by
  have hT := projChipRams18Cmd_transparent st (functionalWrapIn inp)
    hCacheBist hCacheAtpg hMboxBist hMboxAtpg
  rw [qBaochip1xSiliconWrap_functional_transparent] at hT
  exact hT

/-! ## 3. Closed-Loop Multi-Clock `Netlist ⊗ ChipRams18` ↔ `qBaochip1x ⊗ ChipRams18` Bisimulation -/

/-- A `k`-cycle closed-loop execution of the bit-level `11,548`-FF netlist `netStep` coupled with
ALL `18` behavioral cut SRAM macros `ramTrace : Nat → ChipRams18` (`16` cache + `2` mailbox)
along a 5-clock-domain input schedule `inputs` (allowing nondeterministic RDW `rdReg'` in
`ChipRams18Step`). -/
def NetlistWithChipRams18Run
    (netStep : BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
               BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) : Prop :=
  let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
    fun t => Baochip1xSiliconWrapIn.pack (feedChipRams18 (ramTrace t) (inputs t))
  ∀ t : Nat, t < k →
    let aOut := netOutAt netStep a0 effPi t
    ChipRams18Step (projChipRams18Cmd (Baochip1xOut.unpack aOut)) (ramTrace t) (ramTrace (t + 1))

/-- A `k`-cycle closed-loop execution of `qBaochip1xSiliconWrap` coupled with ALL `18` behavioral
cut SRAM macros `ramTrace : Nat → ChipRams18` along a 5-clock-domain input schedule `inputs`. -/
def QuartzWithChipRams18Run
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) : Prop :=
  let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
    fun t => feedChipRams18 (ramTrace t) (inputs t)
  ∀ t : Nat, t < k →
    let qOut := qBaochip1xSiliconWrap.outAt q0 effIn t
    ChipRams18Step (projChipRams18Cmd qOut) (ramTrace t) (ramTrace (t + 1))

/-- A `k`-cycle closed-loop execution of clean functional `qBaochip1x` coupled with ALL `18`
behavioral cut SRAM macros `ramTrace : Nat → ChipRams18`. -/
def FunctionalWithChipRams18Run
    (q0 : Baochip1xState.interp)
    (funcInputs : Nat → Baochip1xIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) : Prop :=
  let effIn : Nat → Baochip1xIn.interp :=
    fun t => feedChipRams18In (ramTrace t) (funcInputs t)
  ∀ t : Nat, t < k →
    let qOut := qBaochip1x.outAt q0 effIn t
    ChipRams18Step (projChipRams18Cmd qOut) (ramTrace t) (ramTrace (t + 1))

/-- Non-vacuity / totality of `NetlistWithChipRams18Run`: from ANY arbitrary power-on flop vector
`a0 : BitVec 11548`, ANY initial `18`-SRAM array `rams0 : ChipRams18`, and ANY 5-clock input
schedule `inputs`, there exists an infinite valid closed-loop hardware execution `ramTrace`
satisfying `NetlistWithChipRams18Run` for every horizon `k`. -/
theorem NetlistWithChipRams18Run.exists_run
    (netStep : BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
               BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    (a0 : BitVec Baochip1xState.size)
    (rams0 : ChipRams18)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ ramTrace : Nat → ChipRams18,
      ramTrace 0 = rams0 ∧
      ∀ k : Nat, NetlistWithChipRams18Run netStep a0 inputs ramTrace k := by
  classical
  let build : Nat → BitVec Baochip1xState.size × ChipRams18 :=
    Nat.rec (a0, rams0) fun t prev =>
      let piT := Baochip1xSiliconWrapIn.pack (feedChipRams18 prev.2 (inputs t))
      let res := netStep prev.1 piT
      let rNext := (ChipRams18Step.exists_next
        (projChipRams18Cmd (Baochip1xOut.unpack res.2)) prev.2).choose
      (res.1, rNext)
  let ramTrace : Nat → ChipRams18 := fun t => (build t).2
  let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
    fun t => Baochip1xSiliconWrapIn.pack (feedChipRams18 (ramTrace t) (inputs t))
  have hSt : ∀ t : Nat, (build t).1 = netStateAt netStep a0 effPi t := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      change (netStep (build n).1 (effPi n)).1 =
        (netStep (netStateAt netStep a0 effPi n) (effPi n)).1
      rw [ih]
  refine ⟨ramTrace, rfl, fun k t _ => ?_⟩
  have hSpec := (ChipRams18Step.exists_next
    (projChipRams18Cmd (Baochip1xOut.unpack (netStep (build t).1 (effPi t)).2)) (build t).2)
    |>.choose_spec
  have hOutEq : netOutAt netStep a0 effPi t = (netStep (build t).1 (effPi t)).2 := by
    simp only [netOutAt, hSt t]
  rw [hOutEq]
  exact hSpec

/-- **Closed-Loop Multi-Clock `11,548`-FF `Netlist ⊗ ChipRams18` ↔ `qBaochip1xSiliconWrap ⊗
ChipRams18` Bisimulation (`netlistWithChipRams18_bisim_siliconWrap`):**
Given `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit` and `BijectiveRMap 11548 rmap`:
for EVERY arbitrary power-on flop vector `a0 : BitVec 11548`, there exists an `RMap`-related
initial Quartz state `q0` such that for EVERY `k`-cycle 5-clock input schedule `inputs` and EVERY
`18`-SRAM trajectory `ramTrace` (from any initial `rams0 = ramTrace 0`, including nondeterministic
RDW):
1. `NetlistWithChipRams18Run netStep a0 inputs ramTrace k ↔
    QuartzWithChipRams18Run q0 inputs ramTrace k` (exact closed-loop trace bisimulation), AND
2. At every cycle `t`, the `11,548`-FF states remain `RMap`-related AND EVERY external chip output
   pin (`ibusCmd`, `jtagTdo`, `pAxiReq`, `m2*`, `coreuserVex`, `vexMm`, `sleepReq`, `mbox*`,
   `cacheSramsOut`, `mboxRam0`, `mboxRam1`) is bit-for-bit identical! -/
theorem netlistWithChipRams18_bisim_siliconWrap
    (netStep : BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
               BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (bij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hSingle : SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) :
    ∃ q0 : Baochip1xState.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp)
        (ramTrace : Nat → ChipRams18) (k : Nat),
        let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
          fun t => feedChipRams18 (ramTrace t) (inputs t)
        let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
          fun t => Baochip1xSiliconWrapIn.pack (effIn t)
        (NetlistWithChipRams18Run netStep a0 inputs ramTrace k ↔
          QuartzWithChipRams18Run q0 inputs ramTrace k) ∧
        (∀ t : Nat,
          StatesRelated rmap invBit
            (qBaochip1xSiliconWrap.stateAt q0 effIn t)
            (netStateAt netStep a0 effPi t) ∧
          Baochip1xOut.unpack (netOutAt netStep a0 effPi t) =
            qBaochip1xSiliconWrap.outAt q0 effIn t ∧
          Baochip1xOut.pack (qBaochip1xSiliconWrap.outAt q0 effIn t) =
            netOutAt netStep a0 effPi t) := by
  obtain ⟨_, hAny⟩ := qBaochip1xSiliconWrap_traceEquiv_of_singleStep netStep bij invBit hSingle
  obtain ⟨q0, hInit, hTr⟩ := hAny a0
  refine ⟨q0, hInit, fun inputs ramTrace k => ?_⟩
  let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
    fun t => feedChipRams18 (ramTrace t) (inputs t)
  let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
    fun t => Baochip1xSiliconWrapIn.pack (effIn t)
  have hAll : ∀ t : Nat,
      StatesRelated rmap invBit
        (qBaochip1xSiliconWrap.stateAt q0 effIn t)
        (netStateAt netStep a0 effPi t) ∧
      Baochip1xOut.unpack (netOutAt netStep a0 effPi t) =
        qBaochip1xSiliconWrap.outAt q0 effIn t ∧
      Baochip1xOut.pack (qBaochip1xSiliconWrap.outAt q0 effIn t) =
        netOutAt netStep a0 effPi t := by
    intro t
    have hAt := hTr effIn t
    refine ⟨hAt.1, ?_, hAt.2⟩
    rw [← hAt.2, QType.unpack_pack]
  refine ⟨?_, hAll⟩
  constructor
  · intro hNet t ht
    have hStep := hNet t ht
    obtain ⟨_, hUnp, _⟩ := hAll t
    dsimp only [effIn, effPi] at hStep hUnp ⊢
    rw [hUnp] at hStep
    exact hStep
  · intro hQ t ht
    have hStep := hQ t ht
    obtain ⟨_, hUnp, _⟩ := hAll t
    dsimp only [effIn, effPi] at hStep hUnp ⊢
    rw [hUnp]
    exact hStep

/-- **Functional-Mode Whole-Chip `11,548`-FF `Netlist ⊗ ChipRams18` ↔ `qBaochip1x ⊗ ChipRams18`
Bisimulation (`netlistWithChipRams18_bisim_functional`):**
Direct specialization of `netlistWithChipRams18_bisim_siliconWrap` at `testSe = 0#1 ∧
ClockTicks5.allActive` (`wrapFunctionalInputs`), transferring every closed-loop `18`-SRAM hardware
run and every external chip output pin directly to clean `qBaochip1x`. -/
theorem netlistWithChipRams18_bisim_functional
    (netStep : BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
               BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (bij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hSingle : SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) :
    ∃ q0 : Baochip1xState.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (funcInputs : Nat → Baochip1xIn.interp)
        (ramTrace : Nat → ChipRams18) (k : Nat),
        let effFunc : Nat → Baochip1xIn.interp :=
          fun t => feedChipRams18In (ramTrace t) (funcInputs t)
        let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
          fun t => Baochip1xSiliconWrapIn.pack (wrapFunctionalInputs effFunc t)
        (NetlistWithChipRams18Run netStep a0 (wrapFunctionalInputs funcInputs) ramTrace k ↔
          FunctionalWithChipRams18Run q0 funcInputs ramTrace k) ∧
        (∀ t : Nat,
          StatesRelated rmap invBit
            (qBaochip1x.stateAt q0 effFunc t)
            (netStateAt netStep a0 effPi t) ∧
          Baochip1xOut.unpack (netOutAt netStep a0 effPi t) =
            qBaochip1x.outAt q0 effFunc t ∧
          Baochip1xOut.pack (qBaochip1x.outAt q0 effFunc t) =
            netOutAt netStep a0 effPi t) := by
  obtain ⟨q0, hInit, hBisim⟩ :=
    netlistWithChipRams18_bisim_siliconWrap netStep bij invBit hSingle a0
  refine ⟨q0, hInit, fun funcInputs ramTrace k => ?_⟩
  let effFunc : Nat → Baochip1xIn.interp :=
    fun t => feedChipRams18In (ramTrace t) (funcInputs t)
  have hWrapEq : (fun t => feedChipRams18 (ramTrace t) (wrapFunctionalInputs funcInputs t)) =
      wrapFunctionalInputs effFunc := by
    funext t; rfl
  obtain ⟨hIff, hAll⟩ := hBisim (wrapFunctionalInputs funcInputs) ramTrace k
  have hStEq : ∀ t : Nat,
      qBaochip1xSiliconWrap.stateAt q0 (wrapFunctionalInputs effFunc) t =
        qBaochip1x.stateAt q0 effFunc t :=
    fun t => qBaochip1xSiliconWrap_stateAt_eq_functional q0 effFunc t
  have hOutEq : ∀ t : Nat,
      qBaochip1xSiliconWrap.outAt q0 (wrapFunctionalInputs effFunc) t =
        qBaochip1x.outAt q0 effFunc t := by
    intro t
    simp only [QSeqModule.outAt, hStEq t, wrapFunctionalInputs]
    rw [qBaochip1xSiliconWrap_functional_transparent]
  refine ⟨?_, fun t => ?_⟩
  · refine hIff.trans ?_
    constructor
    · intro hQ t ht
      have hStep := hQ t ht
      dsimp only [QuartzWithChipRams18Run, FunctionalWithChipRams18Run] at hStep ⊢
      rw [hWrapEq, hOutEq t] at hStep
      exact hStep
    · intro hF t ht
      have hStep := hF t ht
      dsimp only [QuartzWithChipRams18Run, FunctionalWithChipRams18Run] at hStep ⊢
      rw [hWrapEq, hOutEq t]
      exact hStep
  · have hAt := hAll t
    dsimp only at hAt
    rw [hWrapEq, hStEq t, hOutEq t] at hAt
    exact hAt

/-! ## 4. Direct RV32 ISA Projection (`netlistWithChipRams18_refines_rv32`) -/

/-- **Whole-Chip `18`-SRAM Closed-Loop Hardware → `Rv32Trace` Refinement
(`netlistWithChipRams18_refines_rv32`):**
Projects the exact same closed-loop `18`-SRAM hardware execution `NetlistWithChipRams18Run`
directly onto `Baochip1xRefinesRv32.baochip1x_netlistTrace_refines_rv32_of_dispatch`, proving
that every `k`-cycle `Netlist ⊗ ChipRams18` run (under `Baochip1xCommitEnv` on the mailbox-closed
inputs) preserves `baochip1xInvBundle` & `Baochip1xAuxInv` and refines a `k`-event `Rv32Trace`! -/
theorem netlistWithChipRams18_refines_rv32
    (netStep : BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
               BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (bij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hSingle : SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit)
    (caveats : AuditCaveats) (mem : PhysMem)
    (q0 : Baochip1xState.interp) (a0 : BitVec Baochip1xState.size)
    (hInitRel : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18)
    (hInitInv : baochip1xInvBundle.holds (q0, (ramTrace 0).cache))
    (hInitAux : Baochip1xAuxInv (q0, (ramTrace 0).cache))
    (hCav : caveats.holds)
    (k : Nat)
    (hNetRun : NetlistWithChipRams18Run netStep a0 inputs ramTrace k)
    (hBus : ∀ t : Nat, t < k →
      let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
        fun j => feedChipRams18 (ramTrace j) (inputs j)
      Baochip1xCommitEnv (qBaochip1xSiliconWrap.stateAt q0 effIn t, (ramTrace t).cache)
        (feedMboxToBaochip1x (ramTrace t).mbox (inputs t))) :
    let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
      fun j => feedChipRams18 (ramTrace j) (inputs j)
    let effPi : Nat → BitVec Baochip1xSiliconWrapIn.size :=
      fun j => Baochip1xSiliconWrapIn.pack (effIn j)
    let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
    let aK := netStateAt netStep a0 effPi k
    StatesRelated rmap invBit qK aK ∧
    baochip1xInvBundle.holds (qK, (ramTrace k).cache) ∧
    Baochip1xAuxInv (qK, (ramTrace k).cache) ∧
    ∃ evs : List Rv32Event,
      evs.length = k ∧
      Rv32Trace caveats evs
        (CoreBridge.absIsa qget(q0.vexCore.cpuAclk) mem)
        (CoreBridge.absIsa qget(qK.vexCore.cpuAclk) mem) := by
  let inputsMbox : Nat → Baochip1xSiliconWrapIn.interp :=
    fun j => feedMboxToBaochip1x (ramTrace j).mbox (inputs j)
  let cacheTrace : Nat → CacheRams16 := fun j => (ramTrace j).cache
  have hEffEq : (fun j => feedRamsToBaochip1x (cacheTrace j) (inputsMbox j)) =
      (fun j => feedChipRams18 (ramTrace j) (inputs j)) := by
    funext j
    exact (feedChipRams18_eq_feedCache_feedMbox (ramTrace j) (inputs j)).symm
  have hNetCache :
      NetlistWithRamsRun netStep feedRamsToBaochip1x projCmdsFromBaochip1xOut
        a0 inputsMbox cacheTrace k := by
    intro t ht
    have h18 := hNetRun t ht
    dsimp only [NetlistWithChipRams18Run, NetlistWithRamsRun] at h18 ⊢
    have hPiEq : (fun j => Baochip1xSiliconWrapIn.pack
        (feedRamsToBaochip1x (cacheTrace j) (inputsMbox j))) =
        (fun j => Baochip1xSiliconWrapIn.pack (feedChipRams18 (ramTrace j) (inputs j))) :=
      funext fun j => congrArg Baochip1xSiliconWrapIn.pack (congrFun hEffEq j)
    rw [hPiEq]
    exact h18.1
  have hBusCache : ∀ t : Nat, t < k →
      let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
        fun j => feedRamsToBaochip1x (cacheTrace j) (inputsMbox j)
      Baochip1xCommitEnv (qBaochip1xSiliconWrap.stateAt q0 effIn t, cacheTrace t)
        (inputsMbox t) := by
    intro t ht
    dsimp only
    rw [hEffEq]
    exact hBus t ht
  have hRef := baochip1x_netlistTrace_refines_rv32_of_dispatch
    netStep bij invBit hSingle caveats mem q0 a0 hInitRel
    inputsMbox cacheTrace hInitInv hInitAux hCav k hNetCache hBusCache
  dsimp only at hRef ⊢
  rw [hEffEq] at hRef
  exact hRef

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18

end
