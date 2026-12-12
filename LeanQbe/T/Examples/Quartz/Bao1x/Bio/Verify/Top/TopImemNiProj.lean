/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopBdmaProj
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiLeaf
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Top-Level `qBioBdma` Enabled-Core IMEM Host-APB Non-Interference Projections
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiProj`)

O(N) DAG-preserving single-step non-interference and `en_sync` preservation theorems for the full
`11,849`-FF `qBioBdmaOf` composition (`TopImemNiLeaf` supplies all leaf O(N) lemmas):
1. `stepBioBdmaOf_imem_enabled_noninterference_step`: while `en_sync[j] = 1#1`, arbitrary host
   APB activity on `apbs_imem[j]` preserves all `11,849` FFs outside core `j`'s host-APB sync
   flops and shared `hostRdata`, and leaves `imem_cmd[0..3]` and all non-`apbx_imem` outputs
   bit-for-bit identical.
2. `stepBioBdmaOf_enSync_preserved`: sufficient condition keeping `en_sync[j] = 1#1`.

Uses the single-side `qPeel` specification `bioBdmaCoreSpec` (zero double-`qPeelAny`, zero
`subst` chains over `QEExpr` contexts) so elaboration and kernel checking stay strictly O(N).
Strictly Tier-0 (`<= std3`, zero `sorry`, zero `@[simp]` on step functions).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

/-! ## 1. Top-Level Chip Non-Interference Equivalence Relations -/

/-- Agreement of two `11,849`-FF `BioBdmaState` values everywhere except core `j`'s host-APB IMEM
synchronizer flops and the shared `hostRdata` readback mux. -/
@[expose] def BioBdmaChipEqExceptHostImemApb (j : Fin 4)
    (s1 s2 : BioBdmaState.qtype.interp) : Prop :=
  qget(s1.cores) = qget(s2.cores) ∧
  qget(s1.fifos) = qget(s2.fifos) ∧
  qget(s1.dividers) = qget(s2.dividers) ∧
  qget(s1.ctlActionAckCdc) = qget(s2.ctlActionAckCdc) ∧
  qget(s1.imemWrappers) = qget(s2.imemWrappers) ∧
  qget(s1.sfrBank) = qget(s2.sfrBank) ∧
  qget(s1.prvAxil) = qget(s2.prvAxil) ∧
  qget(s1.axilDemux) = qget(s2.axilDemux) ∧
  qget(s1.memCdc) = qget(s2.memCdc) ∧
  qget(s1.periCdc) = qget(s2.periCdc) ∧
  (∀ k : Fin 4, k ≠ j →
    qget(s1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val =
      qget(s2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val) ∧
  PerCoreGlueCoreEq
    (qget(s1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)
    (qget(s2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) ∧
  SharedAclkGlueEqExceptHostRdata qget(s1.sharedAclkGlue) qget(s2.sharedAclkGlue) ∧
  qget(s1.pclkGlue) = qget(s2.pclkGlue) ∧
  qget(s1.cdcL2pBank) = qget(s2.cdcL2pBank)

/-- Agreement of two `BioBdmaIn` bundles everywhere except host APB port `apbs_imem[j]`. -/
@[expose] def BioBdmaInEqExceptImemApb (j : Fin 4) (i1 i2 : BioBdmaIn.qtype.interp) : Prop :=
  qget(i1.ticks) = qget(i2.ticks) ∧
  qget(i1.func.reset_n) = qget(i2.func.reset_n) ∧
  qget(i1.func.cmatpg) = qget(i2.func.cmatpg) ∧
  qget(i1.func.cmbist) = qget(i2.func.cmbist) ∧
  qget(i1.func.sramtrm) = qget(i2.func.sramtrm) ∧
  qget(i1.func.rbif_ramtrm) = qget(i2.func.rbif_ramtrm) ∧
  qget(i1.func.bio_gpio_pi) = qget(i2.func.bio_gpio_pi) ∧
  qget(i1.func.dmareq) = qget(i2.func.dmareq) ∧
  qget(i1.func.apbs) = qget(i2.func.apbs) ∧
  (∀ k : Fin 4, k ≠ j →
    qget(i1.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val =
      qget(i2.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val) ∧
  qget(i1.func.apbs_fifo) = qget(i2.func.apbs_fifo) ∧
  qget(i1.func.axim_rsp) = qget(i2.func.axim_rsp) ∧
  qget(i1.func.ahbm) = qget(i2.func.ahbm) ∧
  qget(i1.func.imem_rb_q) = qget(i2.func.imem_rb_q) ∧
  qget(i1.func.bridge_cut) = qget(i2.func.bridge_cut)

/-- Agreement of two `BioBdmaOut` bundles on EVERY functional output bit except
`apbx_imem[*].prdata` (including `apbx_imem[0..3].pready` and `apbx_imem[0..3].pslverr`). -/
@[expose] def BioBdmaOutEqExceptImemPrdata (o1 o2 : BioBdmaOut.qtype.interp) : Prop :=
  bioOutGpioPo o1 = bioOutGpioPo o2 ∧
  bioOutGpioOe o1 = bioOutGpioOe o2 ∧
  bioOutIrq o1 = bioOutIrq o2 ∧
  bioOutApbx o1 = bioOutApbx o2 ∧
  (∀ k : Fin 4,
    let p1 := ApbSlaveOut.ofQ (qget(o1.apbx_imem).getD (QType.default ApbSlaveOut.qtype) k.val)
    let p2 := ApbSlaveOut.ofQ (qget(o2.apbx_imem).getD (QType.default ApbSlaveOut.qtype) k.val)
    p1.pready = p2.pready ∧ p1.pslverr = p2.pslverr) ∧
  qget(o1.apbx_fifo) = qget(o2.apbx_fifo) ∧
  bioOutAxim o1 = bioOutAxim o2 ∧
  bioOutAhbm o1 = bioOutAhbm o2 ∧
  qget(o1.rbif_ramrdata) = qget(o2.rbif_ramrdata) ∧
  bioOutImemCmd o1 = bioOutImemCmd o2 ∧
  qget(o1.imem_trim) = qget(o2.imem_trim) ∧
  bioOutBridgeCut o1 = bioOutBridgeCut o2

theorem bioBdmaChipEqExceptHostImemApb_refl (j : Fin 4) (s : BioBdmaState.qtype.interp) :
    BioBdmaChipEqExceptHostImemApb j s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-! ## 2. Single-Side O(N) Structural Spec for `qBioBdmaOf` -/

private abbrev bioCoreOutTuple (o : BioBdmaOut.qtype.interp) :=
  (bioOutGpioPo o, bioOutGpioOe o, bioOutIrq o, bioOutApbx o, qget(o.apbx_fifo),
   bioOutAxim o, bioOutAhbm o, qget(o.rbif_ramrdata), bioOutImemCmd o,
   qget(o.imem_trim), bioOutBridgeCut o)

private def bioTrap4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array PicoRv32State.qtype 4) (.bits 4) :=
  (quartz|
    fn bio_trap4_ni (cs : .array PicoRv32State.qtype 4) : .bits 4 :=
      cs[3].core.exec.trap ++ cs[2].core.exec.trap ++
      cs[1].core.exec.trap ++ cs[0].core.exec.trap)

private def bioDbgPc4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array PicoRv32State.qtype 4) (.array (.bits 12) 4) :=
  (quartz|
    fn bio_dbgpc4_ni (cs : .array PicoRv32State.qtype 4) : .array (.bits 12) 4 :=
      #[cs[0].core.exec.dbg_pc_hi ++ 0#1, cs[1].core.exec.dbg_pc_hi ++ 0#1,
        cs[2].core.exec.dbg_pc_hi ++ 0#1, cs[3].core.exec.dbg_pc_hi ++ 0#1])

private def bioFifoRdata4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array RegFifoState.qtype 4) (.array (.bits 32) 4) :=
  (quartz|
    fn bio_frd4_ni (fs : .array RegFifoState.qtype 4) : .array (.bits 32) 4 :=
      #[fs[0].storage_dat1, fs[1].storage_dat1, fs[2].storage_dat1, fs[3].storage_dat1])

private def bioFifoLevel4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array RegFifoState.qtype 4) (.array (.bits 4) 4) :=
  (quartz|
    fn bio_flv4_ni (fs : .array RegFifoState.qtype 4) : .array (.bits 4) 4 :=
      #[fs[0].level0 + zext(4, fs[0].readable_1), fs[1].level0 + zext(4, fs[1].readable_1),
        fs[2].level0 + zext(4, fs[2].readable_1), fs[3].level0 + zext(4, fs[3].readable_1)])

private def bioFifoReadable4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array RegFifoState.qtype 4) (.bits 4) :=
  (quartz|
    fn bio_frdb4_ni (fs : .array RegFifoState.qtype 4) : .bits 4 :=
      fs[3].readable_1 ++ fs[2].readable_1 ++ fs[1].readable_1 ++ fs[0].readable_1)

private def bioFifoWritable4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.array RegFifoState.qtype 4) (.bits 4) :=
  (quartz|
    fn bio_fwrb4_ni (fs : .array RegFifoState.qtype 4) : .bits 4 :=
      (fs[3].level0 != 8#4) ++ (fs[2].level0 != 8#4) ++
      (fs[1].level0 != 8#4) ++ (fs[0].level0 != 8#4))

private def qLetVal {α β : Type} (a : α) (f : α → β) : β := f a

private def bioBdmaCoreSpec
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :=
  qLetVal qget(inp.ticks) fun _tks =>
  qLetVal qget(inp.func) fun _f =>
  qLetVal qget(_tks.tick_aclk) fun tkA =>
  qLetVal qget(_tks.tick_pclk) fun tkP =>
  qLetVal qget(_tks.tick_hclk) fun tkH =>
  qLetVal qget(_tks.tick_aclk_neg) fun tkAN =>
  qLetVal qget(_f.reset_n) fun rstN =>
  qLetVal (BitVec.ofBool (rstN == 0#1)) fun rst =>
  qLetVal (evalQFns bioDmareqStatFn
    (qget(_f.dmareq), qget(st.sfrBank.main.dmaFilter.dmareqMap))) fun srEvstat =>
  qLetVal (qget(st.ctlActionAckCdc.multiregimpl01) ^^^
    qget(st.ctlActionAckCdc.ps_toggle_o_r)) fun ctlAck =>
  qLetVal qget(st.cores) fun cs =>
  qLetVal qget(st.fifos) fun fs =>
  qLetVal (evalQFns bioTrap4Fn cs) fun trap4 =>
  qLetVal (evalQFns bioDbgPc4Fn cs) fun dbgPc4 =>
  qLetVal (evalQFns bioFifoRdata4Fn fs) fun fifoRdata4 =>
  qLetVal (evalQFns bioFifoLevel4Fn fs) fun fifoLevel4 =>
  qLetVal (evalQFns bioFifoReadable4Fn fs) fun fifoReadable4 =>
  qLetVal (evalQFns bioFifoWritable4Fn fs) fun fifoWritable4 =>
  qLetVal (qCat qget(st.sharedAclkGlue.event.aggregated_events_hi)
    qget(st.sharedAclkGlue.event.event_aggregator.q)) fun aggEvents =>
  qLetVal (evalQFns crossbarMooreOutFn qget(st.axilDemux)) fun _cbMoore =>
  qLetVal qget(st.prvAxil.mem_ready_reg) fun dmaReady =>
  qLetVal qget(_cbMoore.s.r.data) fun dmaRdata =>
  qLetVal qget(st.sharedAclkGlue.dmaArb.dma_owner) fun dmaOwner =>
  qLetVal ((rstN, qget(_f.apbs), qget(_f.apbs_fifo), ctlAck,
     qget(st.pclkGlue.readback.pclk_regfifo_level), qget(st.pclkGlue.readback.fdout),
     qget(st.pclkGlue.readback.pclk_event_status), qget(st.sharedAclkGlue.gpio.gpio_out),
     qget(st.sharedAclkGlue.gpio.gpio_dir), trap4, dbgPc4, srEvstat, ()) :
    BioSfrBankIn.qtype.interp) fun sfrIn =>
  qLetVal (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn) fun sfrTup =>
  qLetVal (if rst != 0#1 then QType.default BioSfrBankState.qtype
           else if tkP != 0#1 then sfrTup.1 else qget(st.sfrBank)) fun sfrNext =>
  qLetVal (sfrTup.2.1 : MainSfrOut.qtype.interp) fun _sm =>
  qLetVal (sfrTup.2.2.1 : (QType.array AliasSfrOut.qtype 4).interp) fun sp =>
  qLetVal (QType.default AliasSfrOut.qtype) fun spD =>
  qLetVal ((rst, tkP, tkA, qget(_sm.ctlAction), qget(_sm.push), qget(_sm.pull),
     qget(_sm.pclkEventSetValid), qget(_sm.pclkEventClrValid), qget(_sm.doFifoClr),
     qCat (sp.getD spD 3).2.2.2.2.2.1 (qCat (sp.getD spD 2).2.2.2.2.2.1
       (qCat (sp.getD spD 1).2.2.2.2.2.1 (sp.getD spD 0).2.2.2.2.2.1)),
     qCat (sp.getD spD 3).2.2.2.2.2.2.2.1 (qCat (sp.getD spD 2).2.2.2.2.2.2.2.1
       (qCat (sp.getD spD 1).2.2.2.2.2.2.2.1 (sp.getD spD 0).2.2.2.2.2.2.2.1)),
     qCat (sp.getD spD 3).2.2.1 (qCat (sp.getD spD 2).2.2.1
       (qCat (sp.getD spD 1).2.2.1 (sp.getD spD 0).2.2.1)),
     qCat (sp.getD spD 3).2.2.2.1 (qCat (sp.getD spD 2).2.2.2.1
       (qCat (sp.getD spD 1).2.2.2.1 (sp.getD spD 0).2.2.2.1)), ()) :
    CdcL2pBankIn.qtype.interp) fun cdcL2pIn =>
  qLetVal (qCdcL2pBank.stepFn qget(st.cdcL2pBank) cdcL2pIn) fun cdcL2pTup =>
  qLetVal cdcL2pTup.2 fun _cdcL2pOut =>
  qLetVal ((rst, tkA, tkP, qget(_cdcL2pOut.ctl_action_sync), ()) :
    CdcBlindedIn.qtype.interp) fun cdcBldIn =>
  qLetVal (qCdcBlinded.stepFn qget(st.ctlActionAckCdc) cdcBldIn).1 fun cdcBldNext =>
  qLetVal ((rstN, fifoLevel4, fifoRdata4, aggEvents,
     qget(_sm.irqmask).getD 0#32 0, qget(_sm.irqmask).getD 0#32 1,
     qget(_sm.irqmask).getD 0#32 2, qget(_sm.irqmask).getD 0#32 3,
     qget(_sm.irqEdge), qget(st.sharedAclkGlue.hostRdata.host_mem_rdata), ()) :
    PclkGlueIn.qtype.interp) fun pclkIn =>
  qLetVal (qPclkGlue.stepFn qget(st.pclkGlue) pclkIn) fun pclkTup =>
  qLetVal (if tkP != 0#1 then pclkTup.1
           else if rst != 0#1 then evalQFns pclkGlueAsyncRstFn qget(st.pclkGlue)
           else qget(st.pclkGlue)) fun pclkNext =>
  qLetVal ((tkA, rstN, qget(_f.cmatpg), qget(_sm.clkdivRestart), qget(_sm.divInt),
     qget(_sm.divFrac), qget(st.dividers), ()) : Dividers4In.qtype.interp) fun divsIn =>
  qLetVal (evalQFns stepDividers4Fn divsIn) fun _divsOut =>
  qLetVal qget(st.sharedAclkGlue.gpio) fun _gpSt =>
  qLetVal ((qget(_sm.syncBypass) &&& qget(_gpSt.gpio_in_sync0)) |||
    (~~~qget(_sm.syncBypass) &&& qget(_gpSt.gpio_in_sync1))) fun gpioInCleaned =>
  qLetVal (if qget(_sm.snapInputToQuantum) != 0#1 then qget(_gpSt.gpio_in_snapped)
           else gpioInCleaned) fun gpioInSnapped =>
  qLetVal qget(st.sharedAclkGlue.hostSync) fun _hsSt =>
  qLetVal ((tkA, tkAN, rstN, qget(_f.cmatpg), qget(_cdcL2pOut.ctl_action_sync), qget(_sm.en),
     qget(_sm.clkdivRestart), qget(_hsSt.a_restart), qget(_hsSt.use_extclk_aclk),
     qget(_hsSt.extclk_gpio_aclk), qget(_gpSt.gpio_in_sync1), gpioInSnapped, aggEvents,
     qget(_divsOut.penable), fifoRdata4, fifoReadable4, fifoWritable4,
     qget(_f.apbs_imem), qget(_f.rbif_ramtrm), qget(_f.imem_rb_q),
     dmaReady, dmaOwner, dmaRdata, cs, qget(st.perCoreGlue), qget(st.imemWrappers), ()) :
    CoresAndGlue4In.qtype.interp) fun coresIn =>
  qLetVal (evalQFns stepCoresAndGlue4Fn coresIn) fun _coresOut =>
  qLetVal ((qget(_sm.fdin),
     QVec.cons (sp.getD spD 0).2.1 (QVec.cons (sp.getD spD 1).2.1
       (QVec.cons (sp.getD spD 2).2.1 (QVec.cons (sp.getD spD 3).2.1 .nil))),
     qget(_sm.fifoEventLevel), qget(_sm.fifoEventEqMask), qget(_sm.fifoEventLtMask),
     qget(_sm.fifoEventGtMask), qget(_sm.pclkEventSet), qget(_sm.pclkEventClr),
     QVec.cons (sp.getD spD 0).2.2.2.2.1 (QVec.cons (sp.getD spD 1).2.2.2.2.1
       (QVec.cons (sp.getD spD 2).2.2.2.2.1 (QVec.cons (sp.getD spD 3).2.2.2.2.1 .nil))),
     QVec.cons (sp.getD spD 0).2.2.2.2.2.2.1 (QVec.cons (sp.getD spD 1).2.2.2.2.2.2.1
       (QVec.cons (sp.getD spD 2).2.2.2.2.2.2.1 (QVec.cons (sp.getD spD 3).2.2.2.2.2.2.1 .nil))),
     qget(_sm.restart), qget(_sm.extclkGpio).getD 0#5 0, qget(_sm.extclkGpio).getD 0#5 1,
     qget(_sm.extclkGpio).getD 0#5 2, qget(_sm.extclkGpio).getD 0#5 3,
     qget(_sm.useExtclk), qget(_sm.fifoToReset), ()) : HostAclkSyncIn.qtype.interp)
      fun hostSyncIn =>
  qLetVal ((rstN, qget(_f.cmatpg), hostSyncIn, qget(_f.dmareq), qget(_sm.crEvmap),
     qget(_cdcL2pOut.push_sync), qget(_cdcL2pOut.push_alias_sync), qget(_cdcL2pOut.pull_sync),
     qget(_cdcL2pOut.pull_alias_sync), qget(_cdcL2pOut.host_event_set_valid),
     qget(_cdcL2pOut.host_event_clr_valid), qget(_cdcL2pOut.do_fifo_clr_aclk),
     qget(_cdcL2pOut.host_event_set_valid_alias), qget(_cdcL2pOut.host_event_clr_valid_alias),
     qget(_coresOut.en_sync), qget(_divsOut.penable), qget(_coresOut.mach_regfifo_wr),
     qget(_coresOut.mach_regfifo_rd), qget(_coresOut.mach_regfifo_wdata), fifoLevel4,
     qget(_coresOut.event_set), qget(_coresOut.event_set_valid), qget(_coresOut.event_clr),
     qget(_coresOut.event_clr_valid), qget(_f.bio_gpio_pi), qget(_sm.outInvert),
     qget(_sm.oeInvert), qget(_sm.inInvert), qget(_sm.syncBypass),
     qget(_sm.snapOutputToQuantum), qget(_sm.snapOutputToWhich),
     qget(_sm.snapInputToQuantum), qget(_sm.snapInputToWhich),
     qget(_coresOut.gpio_set), qget(_coresOut.gpio_clr), qget(_coresOut.gpdir_set),
     qget(_coresOut.gpdir_clr), qget(_coresOut.gpio_set_valid), qget(_coresOut.gpio_clr_valid),
     qget(_coresOut.gpdir_set_valid), qget(_coresOut.gpdir_clr_valid),
     qget(_coresOut.mem_valid), qget(_coresOut.mem_ready), qget(_coresOut.ext_addr),
     qget(_coresOut.mem_instr), qget(_coresOut.mem_addr), qget(_coresOut.mem_wdata),
     qget(_coresOut.mem_wstrb), dmaReady, qget(_coresOut.host_mem_rd),
     qget(_coresOut.host_mem_rdata_capture), ()) : SharedAclkGlueIn.qtype.interp) fun sharedIn =>
  qLetVal (qSharedAclkGlue.stepFn qget(st.sharedAclkGlue) sharedIn) fun sharedTup =>
  qLetVal sharedTup.2 fun _sharedOut =>
  qLetVal (if tkA != 0#1 then sharedTup.1
           else if rst != 0#1 then evalQFns sharedAclkAsyncRstFn qget(st.sharedAclkGlue)
           else qget(st.sharedAclkGlue)) fun sharedNext =>
  qLetVal ((tkA, qget(_sharedOut.fifo_reset), qget(_sharedOut.regfifo_wdata),
     qget(_sharedOut.regfifo_we), qget(_sharedOut.regfifo_re), fs, ()) :
    Fifos4In.qtype.interp) fun fifosIn =>
  qLetVal (evalQFns stepFifos4Fn fifosIn) fun fifosNext =>
  qLetVal ((rstN, qget(_cbMoore.s.awready), qget(_cbMoore.s.wready), qget(_cbMoore.s.b.valid),
     qget(_cbMoore.s.arready), qget(_cbMoore.s.r.valid), qget(_cbMoore.s.r.data),
     (qget(_sharedOut.adapter_mem_valid), qget(_sharedOut.adapter_mem_instr),
      qget(_sharedOut.adapter_mem_addr), qget(_sharedOut.adapter_mem_wdata),
      qget(_sharedOut.adapter_mem_wstrb), ()), ()) :
    PicoAxilAdapterIn.qtype.interp) fun prvIn =>
  qLetVal (adapterMod.stepFn qget(st.prvAxil) prvIn) fun prvTup =>
  qLetVal (if tkA != 0#1 then prvTup.1 else qget(st.prvAxil)) fun prvNext =>
  qLetVal (AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(st.memCdc)))) fun _memCdcM =>
  qLetVal (AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(st.periCdc)))) fun _periCdcM =>
  qLetVal ((rst, prvTup.2.1, qget(_periCdcM.s), qget(_memCdcM.s), ()) :
    CrossbarIn.qtype.interp) fun cbIn =>
  qLetVal (crossbarMod.stepFn qget(st.axilDemux) cbIn) fun cbTup =>
  qLetVal (if tkA != 0#1 then cbTup.1
           else if rst != 0#1 then evalQFns crossbarAsyncRstFn qget(st.axilDemux)
           else qget(st.axilDemux)) fun cbNext =>
  qLetVal ((tkA, tkH, rstN, qget(_sm.clockingMode), qget(_sm.filterBase), qget(_sm.filterBounds),
     qget(_sm.memGutter), qget(_sm.periGutter), qget(_sm.disableFilterMem),
     cbTup.2.2.2.1, cbTup.2.2.1, qget(_f.axim_rsp), qget(_f.ahbm), qget(_f.bridge_cut),
     qget(st.memCdc), qget(st.periCdc), ()) : HostAxilTailIn.qtype.interp) fun tailIn =>
  qLetVal (evalQFns stepHostAxilTailFn tailIn) fun _tailOut =>
  (((qget(_coresOut.cores), fifosNext, qget(_divsOut.states), cdcBldNext,
     qget(_coresOut.imemWrappers), sfrNext, prvNext, cbNext,
     qget(_tailOut.memCdcSt), qget(_tailOut.periCdcSt), qget(_coresOut.perCoreGlue),
     sharedNext, pclkNext, cdcL2pTup.1, ()) : BioBdmaState.qtype.interp),
   (qget(_sharedOut.bio_gpio_po), qget(_sharedOut.bio_gpio_oe), pclkTup.2.2.2.2.1,
    qget(_sm.apbx),
    (QVec.cons (sp.getD spD 0).1 (QVec.cons (sp.getD spD 1).1
      (QVec.cons (sp.getD spD 2).1 (QVec.cons (sp.getD spD 3).1 .nil))) :
      (QType.array ApbSlaveOut.qtype 4).interp),
    qget(_tailOut.axim), qget(_tailOut.ahbm),
    qget(_coresOut.rbif_ramrdata), qget(_coresOut.imem_cmd), qget(_coresOut.imem_trim),
    qget(_tailOut.bridge_cut_out)))

private theorem eq_of_let {α β : Type} {x a : α} {y : β} {k : α → β}
    (h : x = a) (hk : y = k x) : y = qLetVal a k := by
  dsimp only [qLetVal]; rw [← h]; exact hk

private theorem rel_of_let2_same {α β : Type} {a1 a2 : α} {k1 k2 : α → β} {R : β → β → Prop}
    (ha : a1 = a2) (h : ∀ x : α, R (k1 x) (k2 x)) :
    R (qLetVal a1 k1) (qLetVal a2 k2) := by
  dsimp only [qLetVal]; rw [← ha]; exact h a1

private theorem rel_of_let2_diff {α β : Type} {a1 a2 : α} {k1 k2 : α → β} {R : β → β → Prop}
    (h : ∀ x1 x2 : α, x1 = a1 → x2 = a2 → R (k1 x1) (k2 x2)) :
    R (qLetVal a1 k1) (qLetVal a2 k2) :=
  h a1 a2 rfl rfl

private theorem stepBioBdmaOf_core_spec
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    let res := (qBioBdmaOf adapterMod crossbarMod).stepFn st inp
    (res.1, bioCoreOutTuple res.2) = bioBdmaCoreSpec adapterMod crossbarMod st inp := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    (res.1, bioCoreOutTuple res.2) = bioBdmaCoreSpec adapterMod crossbarMod st inp)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA => qLet fun tkP hTkP => qLet fun tkH hTkH => qLet fun tkAN hTkAN =>
    qLet fun rstN hRstN => qLet fun rst hRst =>
    qLet fun srEv hSrEv => qLet fun ctlAck hCtlAck => qLet fun trap hTrap =>
    qBind fun dbgPc hDbgPc => qBind fun fRd hFRd => qBind fun fLv hFLv =>
    qLet fun fRdb hFRdb => qLet fun fWrb hFWrb =>
    qLet fun agg hAgg => qLet fun cbM hCbM =>
    qLet fun dRdy hDRdy => qLet fun dRd hDRd => qLet fun dOwn hDOwn =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qFst fun sfrRun hSfrRun => qSnd fun sfrOut hSfrOut =>
    qLet fun sfrN hSfrN => qLet fun sm hSm => qLet fun sp hSp =>
    qBind fun l2pIn hL2pIn => qLet fun l2pTup hL2pTup =>
    qFst fun l2pN hL2pN => qSnd fun l2pOut hL2pOut =>
    qBind fun bldIn hBldIn => qLet fun bldTup hBldTup => qFst fun bldN hBldN =>
    qBind fun pkIn hPkIn => qLet fun pkTup hPkTup =>
    qFst fun pkRun hPkRun => qSnd fun pkOut hPkOut => qLet fun pkN hPkN =>
    qBind fun divsO hDivsO =>
    qLet fun gpSt hGpSt => qLet fun gpCl hGpCl =>
    qLet fun gpSn hGpSn => qLet fun hsSt hHsSt =>
    qBind fun coresO hCoresO =>
    qBind fun hsIn hHsIn => qBind fun shIn hShIn =>
    qLet fun shTup hShTup => qFst fun shRun hShRun => qSnd fun shOut hShOut =>
    qLet fun shN hShN => qBind fun fifN hFifN =>
    qBind fun prvIn hPrvIn => qLet fun prvTup hPrvTup =>
    qFst fun prvRun hPrvRun => qSnd fun prvOut hPrvOut => qLet fun prvN hPrvN =>
    qBind fun mCdcM hMCdcM => qBind fun pCdcM hPCdcM =>
    qBind fun cbIn hCbIn => qLet fun cbTup hCbTup =>
    qFst fun cbRun hCbRun => qSnd fun cbOut hCbOut => qLet fun cbN hCbN =>
    qBind fun tailO hTailO =>
    qBind fun stN hStN => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt
  have eInp : inp_ = inp := hInp; clear hInp
  have eTks : tks = qget(inp.ticks) := by rw [hTks, eInp]; rfl
  clear hTks
  have eF : f = qget(inp.func) := by rw [hF, eInp]; rfl
  clear hF eInp
  have eTkA : tkA = qget(tks.tick_aclk) := hTkA; clear hTkA
  have eTkP : tkP = qget(tks.tick_pclk) := hTkP; clear hTkP
  have eTkH : tkH = qget(tks.tick_hclk) := hTkH; clear hTkH
  have eTkAN : tkAN = qget(tks.tick_aclk_neg) := hTkAN; clear hTkAN
  have eRstN : rstN = qget(f.reset_n) := hRstN; clear hRstN
  have eRst : rst = BitVec.ofBool (rstN == 0#1) := hRst; clear hRst
  have eSrEv : srEv = evalQFns bioDmareqStatFn
      (qget(f.dmareq), qget(st.sfrBank.main.dmaFilter.dmareqMap)) := by
    rw [hSrEv, eSt]; dsimp only [evalQFns, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hSrEv
  have eCtlAck : ctlAck =
      qget(st.ctlActionAckCdc.multiregimpl01) ^^^ qget(st.ctlActionAckCdc.ps_toggle_o_r) := by
    rw [hCtlAck, eSt]; dsimp only [QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hCtlAck
  have eTrap : trap = evalQFns bioTrap4Fn qget(st.cores) := by
    rw [hTrap, eSt]
    dsimp only [evalQFns, bioTrap4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QBinop.interp, QPath.get, QType.structGetAt]; try rfl
  clear hTrap
  have eDbgPc : dbgPc = evalQFns bioDbgPc4Fn qget(st.cores) := by
    rw [hDbgPc, eSt]
    dsimp only [evalQFns, bioDbgPc4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QBinop.interp, QPath.get, QType.structGetAt]; try rfl
  clear hDbgPc
  have eFRd : fRd = evalQFns bioFifoRdata4Fn qget(st.fifos) := by
    rw [hFRd, eSt]
    dsimp only [evalQFns, bioFifoRdata4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QPath.get, QType.structGetAt]; try rfl
  clear hFRd
  have eFLv : fLv = evalQFns bioFifoLevel4Fn qget(st.fifos) := by
    rw [hFLv, eSt]
    dsimp only [evalQFns, bioFifoLevel4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QBinop.interp, QUnop.interp, QPath.get, QType.structGetAt]; try rfl
  clear hFLv
  have eFRdb : fRdb = evalQFns bioFifoReadable4Fn qget(st.fifos) := by
    rw [hFRdb, eSt]
    dsimp only [evalQFns, bioFifoReadable4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QBinop.interp, QPath.get, QType.structGetAt]; try rfl
  clear hFRdb
  have eFWrb : fWrb = evalQFns bioFifoWritable4Fn qget(st.fifos) := by
    rw [hFWrb, eSt]
    dsimp only [evalQFns, bioFifoWritable4Fn, QFns.interp, QEExpr.interp, QExpr.tt, QExpr.interp,
      QBinop.interp, QUnop.interp, QPath.get, QType.structGetAt]; try rfl
  clear hFWrb
  have eAgg : agg = qCat qget(st.sharedAclkGlue.event.aggregated_events_hi)
      qget(st.sharedAclkGlue.event.event_aggregator.q) := by
    rw [hAgg, eSt]; dsimp only [qCat, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hAgg
  have eCbM : cbM = evalQFns crossbarMooreOutFn qget(st.axilDemux) := by
    rw [hCbM, eSt]; dsimp only [evalQFns, QExpr.tt, QExpr.interp]; try rfl
  clear hCbM
  have eDRdy : dRdy = qget(st.prvAxil.mem_ready_reg) := by
    rw [hDRdy, eSt]; dsimp only [QExpr.tt, QExpr.interp]; try rfl
  clear hDRdy
  have eDRd : dRd = qget(cbM.s.r.data) := hDRd; clear hDRd
  have eDOwn : dOwn = qget(st.sharedAclkGlue.dmaArb.dma_owner) := by
    rw [hDOwn, eSt]; dsimp only [QExpr.tt, QExpr.interp]; try rfl
  clear hDOwn
  have eSfrIn : sfrIn = (rstN, qget(f.apbs), qget(f.apbs_fifo), ctlAck,
      qget(st.pclkGlue.readback.pclk_regfifo_level), qget(st.pclkGlue.readback.fdout),
      qget(st.pclkGlue.readback.pclk_event_status), qget(st.sharedAclkGlue.gpio.gpio_out),
      qget(st.sharedAclkGlue.gpio.gpio_dir), trap, dbgPc, srEv, ()) := by
    rw [hSfrIn, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize BioSfrBankIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hSfrIn
  have eSfrTup : sfrTup = qBioSfrBank.stepFn qget(st.sfrBank) sfrIn := by
    rw [hSfrTup, eSt]
    dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hSfrTup
  have eSfrRun : sfrRun = sfrTup.1 := hSfrRun; clear hSfrRun
  have eSfrOut : sfrOut = sfrTup.2 := hSfrOut; clear hSfrOut
  have eSfrN : sfrN = (if rst != 0#1 then QType.default BioSfrBankState.qtype
      else if tkP != 0#1 then sfrRun else qget(st.sfrBank)) := by
    rw [hSfrN, eSt]; dsimp only [QExpr.tt, QExpr.interp, QUnop.interp]
    exact congrArg (fun b : BitVec 1 => if b != 0#1 then QType.default BioSfrBankState.qtype
      else if tkP != 0#1 then sfrRun else qget(st.sfrBank)) eRst.symm
  clear hSfrN
  have eSm : sm = sfrOut.1 := hSm; clear hSm
  have eSp : sp = sfrOut.2.1 := hSp; clear hSp
  let spD := QType.default AliasSfrOut.qtype
  have eL2pIn : l2pIn = (rst, tkP, tkA, qget(sm.ctlAction), qget(sm.push), qget(sm.pull),
      qget(sm.pclkEventSetValid), qget(sm.pclkEventClrValid), qget(sm.doFifoClr),
      qCat (sp.getD spD 3).2.2.2.2.2.1 (qCat (sp.getD spD 2).2.2.2.2.2.1
        (qCat (sp.getD spD 1).2.2.2.2.2.1 (sp.getD spD 0).2.2.2.2.2.1)),
      qCat (sp.getD spD 3).2.2.2.2.2.2.2.1 (qCat (sp.getD spD 2).2.2.2.2.2.2.2.1
        (qCat (sp.getD spD 1).2.2.2.2.2.2.2.1 (sp.getD spD 0).2.2.2.2.2.2.2.1)),
      qCat (sp.getD spD 3).2.2.1 (qCat (sp.getD spD 2).2.2.1
        (qCat (sp.getD spD 1).2.2.1 (sp.getD spD 0).2.2.1)),
      qCat (sp.getD spD 3).2.2.2.1 (qCat (sp.getD spD 2).2.2.2.1
        (qCat (sp.getD spD 1).2.2.2.1 (sp.getD spD 0).2.2.2.1)), ()) := by
    rw [hL2pIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize CdcL2pBankIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hL2pIn
  have eL2pTup : l2pTup = qCdcL2pBank.stepFn qget(st.cdcL2pBank) l2pIn := by
    rw [hL2pTup, eSt]
    dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hL2pTup
  have eL2pN : l2pN = l2pTup.1 := hL2pN; clear hL2pN
  have eL2pOut : l2pOut = l2pTup.2 := hL2pOut; clear hL2pOut
  have eBldIn : bldIn = (rst, tkA, tkP, qget(l2pOut.ctl_action_sync), ()) := by
    rw [hBldIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize CdcBlindedIn.qtype.default = d; rcases d with ⟨_, _, _, _, ⟨⟩⟩; rfl
  clear hBldIn
  have eBldTup : bldTup = qCdcBlinded.stepFn qget(st.ctlActionAckCdc) bldIn := by
    rw [hBldTup, eSt]
    dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hBldTup
  have eBldN : bldN = bldTup.1 := hBldN; clear hBldN
  have ePkIn : pkIn = (rstN, fLv, fRd, agg,
      qget(sm.irqmask).getD 0#32 0, qget(sm.irqmask).getD 0#32 1,
      qget(sm.irqmask).getD 0#32 2, qget(sm.irqmask).getD 0#32 3,
      qget(sm.irqEdge), qget(st.sharedAclkGlue.hostRdata.host_mem_rdata), ()) := by
    rw [hPkIn, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize PclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hPkIn
  have ePkTup : pkTup = qPclkGlue.stepFn qget(st.pclkGlue) pkIn := by
    rw [hPkTup, eSt]; dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hPkTup
  have ePkRun : pkRun = pkTup.1 := hPkRun; clear hPkRun
  have ePkOut : pkOut = pkTup.2 := hPkOut; clear hPkOut
  have ePkN : pkN = (if tkP != 0#1 then pkRun
      else if rst != 0#1 then evalQFns pclkGlueAsyncRstFn qget(st.pclkGlue)
      else qget(st.pclkGlue)) := by
    rw [hPkN, eSt]; dsimp only [evalQFns, QExpr.tt, QExpr.interp, QUnop.interp]
    exact congrArg (fun b : BitVec 1 => if tkP != 0#1 then pkRun
      else if b != 0#1 then evalQFns pclkGlueAsyncRstFn qget(st.pclkGlue)
      else qget(st.pclkGlue)) eRst.symm
  clear hPkN
  have eDivsO : divsO = evalQFns stepDividers4Fn
      (tkA, rstN, qget(f.cmatpg), qget(sm.clkdivRestart), qget(sm.divInt), qget(sm.divFrac),
       qget(st.dividers), ()) := by
    rw [hDivsO, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    refine congrArg (stepDividers4Fn QType.interp QType.interpFn).interp ?_
    generalize Dividers4In.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hDivsO
  have eGpSt : gpSt = qget(st.sharedAclkGlue.gpio) := by rw [hGpSt, eSt]; rfl
  clear hGpSt
  have eGpCl : gpCl = ((qget(sm.syncBypass) &&& qget(gpSt.gpio_in_sync0)) |||
      (~~~qget(sm.syncBypass) &&& qget(gpSt.gpio_in_sync1))) := hGpCl
  clear hGpCl
  have eGpSn : gpSn = (if qget(sm.snapInputToQuantum) != 0#1 then qget(gpSt.gpio_in_snapped)
      else gpCl) := hGpSn
  clear hGpSn
  have eHsSt : hsSt = qget(st.sharedAclkGlue.hostSync) := by rw [hHsSt, eSt]; rfl
  clear hHsSt
  have eCoresO : coresO = evalQFns stepCoresAndGlue4Fn
      (tkA, tkAN, rstN, qget(f.cmatpg), qget(l2pOut.ctl_action_sync), qget(sm.en),
       qget(sm.clkdivRestart), qget(hsSt.a_restart), qget(hsSt.use_extclk_aclk),
       qget(hsSt.extclk_gpio_aclk), qget(gpSt.gpio_in_sync1), gpSn, agg,
       qget(divsO.penable), fRd, fRdb, fWrb,
       qget(f.apbs_imem), qget(f.rbif_ramtrm), qget(f.imem_rb_q),
       dRdy, dOwn, dRd, qget(st.cores), qget(st.perCoreGlue), qget(st.imemWrappers), ()) := by
    rw [hCoresO, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    refine congrArg (stepCoresAndGlue4Fn QType.interp QType.interpFn).interp ?_
    generalize CoresAndGlue4In.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hCoresO
  have eHsIn : hsIn = (qget(sm.fdin),
      QVec.cons (sp.getD spD 0).2.1 (QVec.cons (sp.getD spD 1).2.1
        (QVec.cons (sp.getD spD 2).2.1 (QVec.cons (sp.getD spD 3).2.1 .nil))),
      qget(sm.fifoEventLevel), qget(sm.fifoEventEqMask), qget(sm.fifoEventLtMask),
      qget(sm.fifoEventGtMask), qget(sm.pclkEventSet), qget(sm.pclkEventClr),
      QVec.cons (sp.getD spD 0).2.2.2.2.1 (QVec.cons (sp.getD spD 1).2.2.2.2.1
        (QVec.cons (sp.getD spD 2).2.2.2.2.1 (QVec.cons (sp.getD spD 3).2.2.2.2.1 .nil))),
      QVec.cons (sp.getD spD 0).2.2.2.2.2.2.1 (QVec.cons (sp.getD spD 1).2.2.2.2.2.2.1
        (QVec.cons (sp.getD spD 2).2.2.2.2.2.2.1 (QVec.cons (sp.getD spD 3).2.2.2.2.2.2.1 .nil))),
      qget(sm.restart), qget(sm.extclkGpio).getD 0#5 0, qget(sm.extclkGpio).getD 0#5 1,
      qget(sm.extclkGpio).getD 0#5 2, qget(sm.extclkGpio).getD 0#5 3,
      qget(sm.useExtclk), qget(sm.fifoToReset), ()) := by
    rw [hHsIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize HostAclkSyncIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hHsIn
  have eShIn : shIn = (rstN, qget(f.cmatpg), hsIn, qget(f.dmareq), qget(sm.crEvmap),
      qget(l2pOut.push_sync), qget(l2pOut.push_alias_sync), qget(l2pOut.pull_sync),
      qget(l2pOut.pull_alias_sync), qget(l2pOut.host_event_set_valid),
      qget(l2pOut.host_event_clr_valid), qget(l2pOut.do_fifo_clr_aclk),
      qget(l2pOut.host_event_set_valid_alias), qget(l2pOut.host_event_clr_valid_alias),
      qget(coresO.en_sync), qget(divsO.penable), qget(coresO.mach_regfifo_wr),
      qget(coresO.mach_regfifo_rd), qget(coresO.mach_regfifo_wdata), fLv,
      qget(coresO.event_set), qget(coresO.event_set_valid), qget(coresO.event_clr),
      qget(coresO.event_clr_valid), qget(f.bio_gpio_pi), qget(sm.outInvert),
      qget(sm.oeInvert), qget(sm.inInvert), qget(sm.syncBypass),
      qget(sm.snapOutputToQuantum), qget(sm.snapOutputToWhich),
      qget(sm.snapInputToQuantum), qget(sm.snapInputToWhich),
      qget(coresO.gpio_set), qget(coresO.gpio_clr), qget(coresO.gpdir_set),
      qget(coresO.gpdir_clr), qget(coresO.gpio_set_valid), qget(coresO.gpio_clr_valid),
      qget(coresO.gpdir_set_valid), qget(coresO.gpdir_clr_valid),
      qget(coresO.mem_valid), qget(coresO.mem_ready), qget(coresO.ext_addr),
      qget(coresO.mem_instr), qget(coresO.mem_addr), qget(coresO.mem_wdata),
      qget(coresO.mem_wstrb), dRdy, qget(coresO.host_mem_rd),
      qget(coresO.host_mem_rdata_capture), ()) := by
    rw [hShIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize SharedAclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟩⟩; rfl
  clear hShIn
  have eShTup : shTup = qSharedAclkGlue.stepFn qget(st.sharedAclkGlue) shIn := by
    rw [hShTup, eSt]; dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hShTup
  have eShRun : shRun = shTup.1 := hShRun; clear hShRun
  have eShOut : shOut = shTup.2 := hShOut; clear hShOut
  have eShN : shN = (if tkA != 0#1 then shRun
      else if rst != 0#1 then evalQFns sharedAclkAsyncRstFn qget(st.sharedAclkGlue)
      else qget(st.sharedAclkGlue)) := by
    rw [hShN, eSt]; dsimp only [evalQFns, QExpr.tt, QExpr.interp, QUnop.interp]
    exact congrArg (fun b : BitVec 1 => if tkA != 0#1 then shRun
      else if b != 0#1 then evalQFns sharedAclkAsyncRstFn qget(st.sharedAclkGlue)
      else qget(st.sharedAclkGlue)) eRst.symm
  clear hShN
  have eFifN : fifN = evalQFns stepFifos4Fn
      (tkA, qget(shOut.fifo_reset), qget(shOut.regfifo_wdata),
       qget(shOut.regfifo_we), qget(shOut.regfifo_re), qget(st.fifos), ()) := by
    rw [hFifN, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    refine congrArg (stepFifos4Fn QType.interp QType.interpFn).interp ?_
    generalize Fifos4In.qtype.default = d; rcases d with ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hFifN
  have ePrvIn : prvIn = (rstN, qget(cbM.s.awready), qget(cbM.s.wready), qget(cbM.s.b.valid),
      qget(cbM.s.arready), qget(cbM.s.r.valid), qget(cbM.s.r.data),
      (qget(shOut.adapter_mem_valid), qget(shOut.adapter_mem_instr),
       qget(shOut.adapter_mem_addr), qget(shOut.adapter_mem_wdata),
       qget(shOut.adapter_mem_wstrb), ()), ()) := by
    rw [hPrvIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize PicoAxilAdapterIn.qtype.default = dP
    rcases dP with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
    generalize PicoMemReq.qtype.default = dM; rcases dM with ⟨_, _, _, _, _, ⟨⟩⟩; rfl
  clear hPrvIn
  have ePrvTup : prvTup = adapterMod.stepFn qget(st.prvAxil) prvIn := by
    rw [hPrvTup, eSt]
    dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hPrvTup
  have ePrvRun : prvRun = prvTup.1 := hPrvRun; clear hPrvRun
  have ePrvOut : prvOut = prvTup.2 := hPrvOut; clear hPrvOut
  have ePrvN : prvN = (if tkA != 0#1 then prvRun else qget(st.prvAxil)) := by
    rw [hPrvN, eSt]; dsimp only [QExpr.tt, QExpr.interp]; try rfl
  clear hPrvN
  have eMCdcM : mCdcM = AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(st.memCdc))) := by
    rw [hMCdcM, eSt]; exact axilCdcMooreOut_eq_cdcOut _
  clear hMCdcM
  have ePCdcM : pCdcM = AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(st.periCdc))) := by
    rw [hPCdcM, eSt]; exact axilCdcMooreOut_eq_cdcOut _
  clear hPCdcM
  have eCbIn : cbIn = (rst, prvOut.1, qget(pCdcM.s), qget(mCdcM.s), ()) := by
    rw [hCbIn]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize CrossbarIn.qtype.default = d; rcases d with ⟨_, _, _, _, ⟨⟩⟩; rfl
  clear hCbIn
  have eCbTup : cbTup = crossbarMod.stepFn qget(st.axilDemux) cbIn := by
    rw [hCbTup, eSt]; dsimp only [QSeqModule.stepFn, QExpr.tt, QExpr.interp, QBinop.interp]; try rfl
  clear hCbTup
  have eCbRun : cbRun = cbTup.1 := hCbRun; clear hCbRun
  have eCbOut : cbOut = cbTup.2 := hCbOut; clear hCbOut
  have eCbN : cbN = (if tkA != 0#1 then cbRun
      else if rst != 0#1 then evalQFns crossbarAsyncRstFn qget(st.axilDemux)
      else qget(st.axilDemux)) := by
    rw [hCbN, eSt]; dsimp only [evalQFns, QExpr.tt, QExpr.interp, QUnop.interp]
    exact congrArg (fun b : BitVec 1 => if tkA != 0#1 then cbRun
      else if b != 0#1 then evalQFns crossbarAsyncRstFn qget(st.axilDemux)
      else qget(st.axilDemux)) eRst.symm
  clear hCbN
  have eTailO : tailO = evalQFns stepHostAxilTailFn
      (tkA, tkH, rstN, qget(sm.clockingMode), qget(sm.filterBase), qget(sm.filterBounds),
       qget(sm.memGutter), qget(sm.periGutter), qget(sm.disableFilterMem),
       cbOut.2.2.1, cbOut.2.1, qget(f.axim_rsp), qget(f.ahbm), qget(f.bridge_cut),
       qget(st.memCdc), qget(st.periCdc), ()) := by
    rw [hTailO, eSt]; dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    refine congrArg (stepHostAxilTailFn QType.interp QType.interpFn).interp ?_
    generalize HostAxilTailIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  clear hTailO eSt
  dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp, QBinop.interp]
  rw [hStN, hOut]
  clear hStN hOut
  dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change ((qget(coresO.cores), fifN, qget(divsO.states), bldN, qget(coresO.imemWrappers), sfrN,
    prvN, cbN, qget(tailO.memCdcSt), qget(tailO.periCdcSt), qget(coresO.perCoreGlue), shN, pkN,
    l2pN, ()),
    (qget(shOut.bio_gpio_po), qget(shOut.bio_gpio_oe), pkOut.2.2.2.1, qget(sm.apbx),
     QVec.cons (sp.getD spD 0).1 (QVec.cons (sp.getD spD 1).1
       (QVec.cons (sp.getD spD 2).1 (QVec.cons (sp.getD spD 3).1 .nil))),
     qget(tailO.axim), qget(tailO.ahbm), qget(coresO.rbif_ramrdata), qget(coresO.imem_cmd),
     qget(coresO.imem_trim), qget(tailO.bridge_cut_out))) =
    bioBdmaCoreSpec adapterMod crossbarMod st inp
  dsimp only [bioBdmaCoreSpec]
  refine eq_of_let eTks ?_; refine eq_of_let eF ?_
  refine eq_of_let eTkA ?_; refine eq_of_let eTkP ?_
  refine eq_of_let eTkH ?_; refine eq_of_let eTkAN ?_
  refine eq_of_let eRstN ?_; refine eq_of_let eRst ?_
  refine eq_of_let eSrEv ?_; refine eq_of_let eCtlAck ?_
  refine eq_of_let (x := qget(st.cores)) rfl ?_
  refine eq_of_let (x := qget(st.fifos)) rfl ?_
  refine eq_of_let eTrap ?_; refine eq_of_let eDbgPc ?_
  refine eq_of_let eFRd ?_; refine eq_of_let eFLv ?_
  refine eq_of_let eFRdb ?_; refine eq_of_let eFWrb ?_
  refine eq_of_let eAgg ?_; refine eq_of_let eCbM ?_
  refine eq_of_let eDRdy ?_; refine eq_of_let eDRd ?_; refine eq_of_let eDOwn ?_
  refine eq_of_let eSfrIn ?_; refine eq_of_let eSfrTup ?_
  refine eq_of_let (eSfrN.trans (by rw [eSfrRun])) ?_
  refine eq_of_let (eSm.trans (by rw [eSfrOut])) ?_
  refine eq_of_let (eSp.trans (by rw [eSfrOut])) ?_
  refine eq_of_let (x := spD) rfl ?_
  refine eq_of_let eL2pIn ?_; refine eq_of_let eL2pTup ?_
  refine eq_of_let eL2pOut ?_
  refine eq_of_let eBldIn ?_
  refine eq_of_let (eBldN.trans (by rw [eBldTup])) ?_
  refine eq_of_let ePkIn ?_; refine eq_of_let ePkTup ?_
  refine eq_of_let (ePkN.trans (by rw [ePkRun])) ?_
  refine eq_of_let (x := (tkA, rstN, qget(f.cmatpg), qget(sm.clkdivRestart), qget(sm.divInt),
    qget(sm.divFrac), qget(st.dividers), ())) rfl ?_
  refine eq_of_let eDivsO ?_
  refine eq_of_let eGpSt ?_; refine eq_of_let eGpCl ?_; refine eq_of_let eGpSn ?_
  refine eq_of_let eHsSt ?_
  refine eq_of_let (x := (tkA, tkAN, rstN, qget(f.cmatpg), qget(l2pOut.ctl_action_sync),
    qget(sm.en), qget(sm.clkdivRestart), qget(hsSt.a_restart), qget(hsSt.use_extclk_aclk),
    qget(hsSt.extclk_gpio_aclk), qget(gpSt.gpio_in_sync1), gpSn, agg, qget(divsO.penable),
    fRd, fRdb, fWrb, qget(f.apbs_imem), qget(f.rbif_ramtrm), qget(f.imem_rb_q),
    dRdy, dOwn, dRd, qget(st.cores), qget(st.perCoreGlue), qget(st.imemWrappers), ())) rfl ?_
  refine eq_of_let eCoresO ?_
  refine eq_of_let eHsIn ?_; refine eq_of_let eShIn ?_; refine eq_of_let eShTup ?_
  refine eq_of_let eShOut ?_
  refine eq_of_let (eShN.trans (by rw [eShRun])) ?_
  refine eq_of_let (x := (tkA, qget(shOut.fifo_reset), qget(shOut.regfifo_wdata),
    qget(shOut.regfifo_we), qget(shOut.regfifo_re), qget(st.fifos), ())) rfl ?_
  refine eq_of_let eFifN ?_
  refine eq_of_let ePrvIn ?_; refine eq_of_let ePrvTup ?_
  refine eq_of_let (ePrvN.trans (by rw [ePrvRun])) ?_
  refine eq_of_let eMCdcM ?_; refine eq_of_let ePCdcM ?_
  refine eq_of_let (eCbIn.trans (by rw [ePrvOut])) ?_
  refine eq_of_let eCbTup ?_
  refine eq_of_let (eCbN.trans (by rw [eCbRun])) ?_
  refine eq_of_let (x := (tkA, tkH, rstN, qget(sm.clockingMode), qget(sm.filterBase),
    qget(sm.filterBounds), qget(sm.memGutter), qget(sm.periGutter), qget(sm.disableFilterMem),
    cbTup.2.2.2.1, cbTup.2.2.1, qget(f.axim_rsp), qget(f.ahbm), qget(f.bridge_cut),
    qget(st.memCdc), qget(st.periCdc), ())) rfl ?_
  refine eq_of_let (eTailO.trans (by rw [eCbOut])) ?_
  rw [eL2pN, ePkOut]

/-! ## 3. Single-Step Top-Level Non-Interference on `qBioBdmaOf` -/

private theorem sharedAclkAsyncRst_indep_hostRdata
    (s1 s2 : SharedAclkGlueState.qtype.interp)
    (h : SharedAclkGlueEqExceptHostRdata s1 s2) :
    SharedAclkGlueEqExceptHostRdata
      (evalQFns sharedAclkAsyncRstFn s1) (evalQFns sharedAclkAsyncRstFn s2) := by
  rcases s1 with ⟨a0, a1, _, a3, a4, a5, ⟨⟩⟩
  rcases s2 with ⟨b0, b1, _, b3, b4, b5, ⟨⟩⟩
  dsimp only [SharedAclkGlueEqExceptHostRdata, QPath.get, QType.structGetAt] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def bioCoreStepRel (j : Fin 4)
    (m1 m2 : BioBdmaState.qtype.interp ×
      (BitVec 32 × BitVec 32 × BitVec 4 × ApbSlaveOut.qtype.interp ×
       (QType.array ApbSlaveOut.qtype 4).interp × AximMasterOut.qtype.interp ×
       AhbmMasterOut.qtype.interp × (QType.array (.bits 32) 4).interp ×
       (QType.array Bioram1kx32Cmd.qtype 4).interp ×
       (QType.array Bioram1kx32Trim.qtype 4).interp × BridgeCutOut.qtype.interp)) : Prop :=
  BioBdmaChipEqExceptHostImemApb j m1.1 m2.1 ∧ m1.2 = m2.2

private theorem bioBdmaCoreSpec_enabled_ni
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (j : Fin 4) (s1 s2 : BioBdmaState.qtype.interp) (i1 i2 : BioBdmaIn.qtype.interp)
    (hEn : (bioStatePerCoreGlue s1 j).en_sync = 1#1)
    (hSt : BioBdmaChipEqExceptHostImemApb j s1 s2)
    (hIn : BioBdmaInEqExceptImemApb j i1 i2) :
    bioCoreStepRel j
      (bioBdmaCoreSpec adapterMod crossbarMod s1 i1)
      (bioBdmaCoreSpec adapterMod crossbarMod s2 i2) := by
  rcases hSt with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ePcOth, ePcJ, eSh, e13, e14⟩
  rcases eSh with ⟨eShHs, eShDr, eShEv, eShGp, eShAr⟩
  rcases hIn with ⟨f0, f1, f2, _f3, _f4, f5, f6, f7, f8, eApbOth, f10, f11, f12, f13, f14⟩
  have hEn' : pcEnSync (qget(s1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) =
      1#1 := by
    dsimp only [bioStatePerCoreGlue] at hEn
    generalize qget(s1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val = p at hEn ⊢
    exact hEn
  have eMap : qget(s1.sfrBank.main.dmaFilter.dmareqMap) =
      qget(s2.sfrBank.main.dmaFilter.dmareqMap) :=
    congrArg (fun (x : BioSfrBankState.qtype.interp) => qget(x.main.dmaFilter.dmareqMap)) e5
  have eAck0 : qget(s1.ctlActionAckCdc.multiregimpl01) =
      qget(s2.ctlActionAckCdc.multiregimpl01) :=
    congrArg (fun (x : CdcBlindedState.qtype.interp) => qget(x.multiregimpl01)) e3
  have eAck1 : qget(s1.ctlActionAckCdc.ps_toggle_o_r) =
      qget(s2.ctlActionAckCdc.ps_toggle_o_r) :=
    congrArg (fun (x : CdcBlindedState.qtype.interp) => qget(x.ps_toggle_o_r)) e3
  have eEvHi : qget(s1.sharedAclkGlue.event.aggregated_events_hi) =
      qget(s2.sharedAclkGlue.event.aggregated_events_hi) :=
    congrArg (fun (x : Arch.Glue.FifoEventGlue.EventGlueState.qtype.interp) =>
      qget(x.aggregated_events_hi)) eShEv
  have eEvQ : qget(s1.sharedAclkGlue.event.event_aggregator.q) =
      qget(s2.sharedAclkGlue.event.event_aggregator.q) :=
    congrArg (fun (x : Arch.Glue.FifoEventGlue.EventGlueState.qtype.interp) =>
      qget(x.event_aggregator.q)) eShEv
  have eDRdy : qget(s1.prvAxil.mem_ready_reg) = qget(s2.prvAxil.mem_ready_reg) :=
    congrArg (fun (x : PicoAxilAdapterState.qtype.interp) => qget(x.mem_ready_reg)) e6
  have eDOwn : qget(s1.sharedAclkGlue.dmaArb.dma_owner) =
      qget(s2.sharedAclkGlue.dmaArb.dma_owner) :=
    congrArg (fun (x : Arch.Glue.DmaArbGlue.DmaArbState.qtype.interp) => qget(x.dma_owner)) eShAr
  have eRbLv : qget(s1.pclkGlue.readback.pclk_regfifo_level) =
      qget(s2.pclkGlue.readback.pclk_regfifo_level) :=
    congrArg (fun (x : PclkGlueState.qtype.interp) => qget(x.readback.pclk_regfifo_level)) e13
  have eRbFd : qget(s1.pclkGlue.readback.fdout) = qget(s2.pclkGlue.readback.fdout) :=
    congrArg (fun (x : PclkGlueState.qtype.interp) => qget(x.readback.fdout)) e13
  have eRbEv : qget(s1.pclkGlue.readback.pclk_event_status) =
      qget(s2.pclkGlue.readback.pclk_event_status) :=
    congrArg (fun (x : PclkGlueState.qtype.interp) => qget(x.readback.pclk_event_status)) e13
  have eGpOut : qget(s1.sharedAclkGlue.gpio.gpio_out) = qget(s2.sharedAclkGlue.gpio.gpio_out) :=
    congrArg (fun (x : Arch.Glue.GpioGlue.GpioGlueState.qtype.interp) => qget(x.gpio_out)) eShGp
  have eGpDir : qget(s1.sharedAclkGlue.gpio.gpio_dir) = qget(s2.sharedAclkGlue.gpio.gpio_dir) :=
    congrArg (fun (x : Arch.Glue.GpioGlue.GpioGlueState.qtype.interp) => qget(x.gpio_dir)) eShGp
  have eShEq : SharedAclkGlueEqExceptHostRdata qget(s1.sharedAclkGlue) qget(s2.sharedAclkGlue) :=
    ⟨eShHs, eShDr, eShEv, eShGp, eShAr⟩
  dsimp only [bioBdmaCoreSpec]
  refine rel_of_let2_same f0 fun _tks => ?_
  refine rel_of_let2_diff fun _f1 _f2 hf1 hf2 => ?_
  have hfR : qget(_f1.reset_n) = qget(_f2.reset_n) := by rw [hf1, hf2]; exact f1
  have hfCm : qget(_f1.cmatpg) = qget(_f2.cmatpg) := by rw [hf1, hf2]; exact f2
  have hfGpi : qget(_f1.bio_gpio_pi) = qget(_f2.bio_gpio_pi) := by rw [hf1, hf2]; exact f6
  have hfDrq : qget(_f1.dmareq) = qget(_f2.dmareq) := by rw [hf1, hf2]; exact f7
  have hfApbs : qget(_f1.apbs) = qget(_f2.apbs) := by rw [hf1, hf2]; exact f8
  have hfApbf : qget(_f1.apbs_fifo) = qget(_f2.apbs_fifo) := by rw [hf1, hf2]; exact f10
  have hfRtrm : qget(_f1.rbif_ramtrm) = qget(_f2.rbif_ramtrm) := by rw [hf1, hf2]; exact f5
  have hfRbq : qget(_f1.imem_rb_q) = qget(_f2.imem_rb_q) := by rw [hf1, hf2]; exact f13
  have hfAxr : qget(_f1.axim_rsp) = qget(_f2.axim_rsp) := by rw [hf1, hf2]; exact f11
  have hfAhb : qget(_f1.ahbm) = qget(_f2.ahbm) := by rw [hf1, hf2]; exact f12
  have hfBr : qget(_f1.bridge_cut) = qget(_f2.bridge_cut) := by rw [hf1, hf2]; exact f14
  have hfApbOth : ∀ k : Fin 4, k ≠ j →
      qget(_f1.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val =
        qget(_f2.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val := by
    intro k hkj; rw [hf1, hf2]; exact eApbOth k hkj
  clear hf1 hf2 f0 f1 f2 f5 f6 f7 f8 f10 f11 f12 f13 f14 eApbOth
  refine rel_of_let2_same rfl fun tkA => ?_
  refine rel_of_let2_same rfl fun tkP => ?_
  refine rel_of_let2_same rfl fun tkH => ?_
  refine rel_of_let2_same rfl fun tkAN => ?_
  refine rel_of_let2_same hfR fun rstN => ?_
  refine rel_of_let2_same rfl fun rst => ?_
  refine rel_of_let2_same (by rw [hfDrq, eMap]) fun srEv => ?_
  refine rel_of_let2_same (by rw [eAck0, eAck1]) fun ctlAck => ?_
  refine rel_of_let2_same e0 fun cs => ?_
  refine rel_of_let2_same e1 fun fs => ?_
  refine rel_of_let2_same rfl fun trap4 => ?_
  refine rel_of_let2_same rfl fun dbgPc4 => ?_
  refine rel_of_let2_same rfl fun fRd => ?_
  refine rel_of_let2_same rfl fun fLv => ?_
  refine rel_of_let2_same rfl fun fRdb => ?_
  refine rel_of_let2_same rfl fun fWrb => ?_
  refine rel_of_let2_same (by rw [eEvHi, eEvQ]) fun agg => ?_
  refine rel_of_let2_same (by rw [e7]) fun cbM => ?_
  refine rel_of_let2_same eDRdy fun dRdy => ?_
  refine rel_of_let2_same rfl fun dRd => ?_
  refine rel_of_let2_same eDOwn fun dOwn => ?_
  refine rel_of_let2_same
    (by rw [hfApbs, hfApbf, eRbLv, eRbFd, eRbEv, eGpOut, eGpDir]) fun sfrIn => ?_
  refine rel_of_let2_same (by rw [e5]) fun sfrTup => ?_
  refine rel_of_let2_same (by rw [e5]) fun sfrN => ?_
  refine rel_of_let2_same rfl fun sm => ?_
  refine rel_of_let2_same rfl fun sp => ?_
  refine rel_of_let2_same rfl fun spD => ?_
  refine rel_of_let2_same rfl fun l2pIn => ?_
  refine rel_of_let2_same (by rw [e14]) fun l2pTup => ?_
  refine rel_of_let2_same rfl fun l2pOut => ?_
  refine rel_of_let2_same rfl fun bldIn => ?_
  refine rel_of_let2_same (by rw [e3]) fun bldN => ?_
  refine rel_of_let2_diff fun pkIn1 pkIn2 hpk1 hpk2 => ?_
  refine rel_of_let2_diff fun pkT1 pkT2 hpkt1 hpkt2 => ?_
  have hPkNI : pkT1.1 = pkT2.1 ∧ pkT1.2.2.2.2.1 = pkT2.2.2.2.2.1 := by
    rw [hpkt1, hpkt2, hpk1, hpk2, e13]
    exact pclkGlue_indep_hostMemRdata qget(s2.pclkGlue) rstN fLv fRd agg
      (qget(sm.irqmask).getD 0#32 0) (qget(sm.irqmask).getD 0#32 1)
      (qget(sm.irqmask).getD 0#32 2) (qget(sm.irqmask).getD 0#32 3)
      qget(sm.irqEdge)
      qget(s1.sharedAclkGlue.hostRdata.host_mem_rdata)
      qget(s2.sharedAclkGlue.hostRdata.host_mem_rdata)
  clear hpk1 hpk2 hpkt1 hpkt2
  refine rel_of_let2_same (by rw [hPkNI.1, e13]) fun pkN => ?_
  refine rel_of_let2_same (by rw [hfCm, e2]) fun divsIn => ?_
  refine rel_of_let2_same rfl fun divsO => ?_
  refine rel_of_let2_same eShGp fun gpSt => ?_
  refine rel_of_let2_same rfl fun gpCl => ?_
  refine rel_of_let2_same rfl fun gpSn => ?_
  refine rel_of_let2_same eShHs fun hsSt => ?_
  refine rel_of_let2_diff fun cIn1 cIn2 hci1 hci2 => ?_
  refine rel_of_let2_diff fun co1 co2 hco1 hco2 => ?_
  have hCoresNI :
      (∀ k : Fin 4, k ≠ j →
        (cagPerCoreGlue co1).getD (QType.default PerCoreGlueState.qtype) k.val =
          (cagPerCoreGlue co2).getD (QType.default PerCoreGlueState.qtype) k.val) ∧
      PerCoreGlueCoreEq
        ((cagPerCoreGlue co1).getD (QType.default PerCoreGlueState.qtype) j.val)
        ((cagPerCoreGlue co2).getD (QType.default PerCoreGlueState.qtype) j.val) ∧
      Cores4OutEqExceptPcHmr co1 co2 := by
    rw [hco1, hco2, hci1, hci2]
    exact stepCoresAndGlue4Fn_enabled_ni j _ _ hEn' ePcOth ePcJ hfApbOth
      ⟨rfl, rfl, rfl, hfCm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hfRtrm, hfRbq, rfl, rfl, rfl, rfl, e4⟩
  clear hci1 hci2 hco1 hco2
  rcases hCoresNI with ⟨hPcOthN, hPcJN, ⟨eC_co, eC_im, eC_en, eC_fwr, eC_frd, eC_fwd, eC_es,
    eC_esv, eC_ec, eC_ecv, eC_gs, eC_gc, eC_ds, eC_dc, eC_gsv, eC_gcv, eC_dsv, eC_dcv,
    eC_mv, eC_mr, eC_ea, eC_mi, eC_ma, eC_mwd, eC_mws, _eC_hrc, eC_rr, eC_ic, eC_it⟩⟩
  refine rel_of_let2_same rfl fun hsIn => ?_
  refine rel_of_let2_diff fun shIn1 shIn2 hsi1 hsi2 => ?_
  refine rel_of_let2_diff fun shT1 shT2 hsht1 hsht2 => ?_
  have hShNI :
      SharedAclkGlueEqExceptHostRdata shT1.1 shT2.1 ∧ SharedAclkOutEqCore shT1.2 shT2.2 := by
    rw [hsht1, hsht2, hsi1, hsi2]
    exact sharedAclkGlue_indep_hostMemRd qget(s1.sharedAclkGlue) qget(s2.sharedAclkGlue) _ _ eShEq
      ⟨rfl, hfCm, rfl, hfDrq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       eC_en, rfl, eC_fwr, eC_frd, eC_fwd, rfl, eC_es, eC_esv, eC_ec, eC_ecv,
       hfGpi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       eC_gs, eC_gc, eC_ds, eC_dc, eC_gsv, eC_gcv, eC_dsv, eC_dcv,
       eC_mv, eC_mr, eC_ea, eC_mi, eC_ma, eC_mwd, eC_mws, rfl⟩
  clear hsi1 hsi2 hsht1 hsht2
  rcases hShNI with ⟨hShStN, ⟨eS_fr, eS_wd, eS_we, eS_re, eS_po, eS_oe,
    eS_av, eS_ai, eS_aa, eS_awd, eS_aws⟩⟩
  refine rel_of_let2_diff fun shO1 shO2 hsho1 hsho2 => ?_
  refine rel_of_let2_diff fun shN1 shN2 hshn1 hshn2 => ?_
  have eShN : SharedAclkGlueEqExceptHostRdata shN1 shN2 := by
    rw [hshn1, hshn2]
    cases (tkA != 0#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (rst != 0#1)
      · exact eShEq
      · exact sharedAclkAsyncRst_indep_hostRdata _ _ eShEq
    · simp only [↓reduceIte]; exact hShStN
  clear hshn1 hshn2
  refine rel_of_let2_same (by rw [hsho1, hsho2, eS_fr, eS_wd, eS_we, eS_re]) fun fifIn => ?_
  refine rel_of_let2_same rfl fun fifN => ?_
  refine rel_of_let2_same
    (by rw [hsho1, hsho2, eS_av, eS_ai, eS_aa, eS_awd, eS_aws]) fun prvIn => ?_
  refine rel_of_let2_same (by rw [e6]) fun prvTup => ?_
  refine rel_of_let2_same (by rw [e6]) fun prvN => ?_
  refine rel_of_let2_same (by rw [e8]) fun memCdcM => ?_
  refine rel_of_let2_same (by rw [e9]) fun periCdcM => ?_
  refine rel_of_let2_same rfl fun cbIn => ?_
  refine rel_of_let2_same (by rw [e7]) fun cbTup => ?_
  refine rel_of_let2_same (by rw [e7]) fun cbN => ?_
  refine rel_of_let2_same (by rw [hfAxr, hfAhb, hfBr, e8, e9]) fun tailIn => ?_
  refine rel_of_let2_same rfl fun tailO => ?_
  refine ⟨?_, ?_⟩
  · dsimp only [BioBdmaChipEqExceptHostImemApb, QPath.get, QType.structGetAt]
    exact ⟨eC_co, rfl, rfl, rfl, eC_im, rfl, rfl, rfl, rfl, rfl, hPcOthN, hPcJN, eShN, rfl, rfl⟩
  · dsimp only
    rw [hsho1, hsho2, eS_po, eS_oe, hPkNI.2, eC_rr, eC_ic, eC_it]

private theorem pclkGlue_apbx_imem_ctrl (st : PclkGlueState.qtype.interp)
    (inp : PclkGlueIn.qtype.interp) :
    let _o := (qPclkGlue.stepFn st inp).2
    qget(_o.apbx_imem_pready) = 0xf#4 ∧ qget(_o.apbx_imem_pslverr) = 0x0#4 := by
  rcases st with ⟨⟨_, _, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨rfl, rfl⟩

/-- Every `apbx_imem[k]` port (`k : Fin 4`) on `qBioBdmaOf` hardwires `pready = 1#1` and
`pslverr = 0#1` unconditionally (`PclkGlue.lean:225-226`). -/
private theorem stepBioBdmaOf_apbx_imem_ctrl
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (k : Fin 4) :
    let _o := ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2
    let p := ApbSlaveOut.ofQ (qget(_o.apbx_imem).getD (QType.default ApbSlaveOut.qtype) k.val)
    p.pready = 1#1 ∧ p.pslverr = 0#1 := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let p := ApbSlaveOut.ofQ (qget(res.2 .apbx_imem).getD (QType.default ApbSlaveOut.qtype) k.val)
    p.pready = 1#1 ∧ p.pslverr = 0#1)
  intro Q hQ
  refine
    qFst fun st_ _ => qSnd fun _ _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pkIn _ => qLet fun pkTup hPkTup =>
    qSL fun _ => qSnd fun pkOut hPkOut => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qBind fun apbxImem hApbxImem => qBind fun out hOut => ?_
  apply hQ
  have hCtrl := pclkGlue_apbx_imem_ctrl qget(st_.pclkGlue) pkIn
  have hPkO : pkOut = (qPclkGlue.stepFn qget(st_.pclkGlue) pkIn).2 := by rw [hPkOut, hPkTup]; rfl
  have hPr : qget(pkOut.apbx_imem_pready) = 0xf#4 := by rw [hPkO]; exact hCtrl.1
  have hPs : qget(pkOut.apbx_imem_pslverr) = 0x0#4 := by rw [hPkO]; exact hCtrl.2
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change let p := ApbSlaveOut.ofQ (apbxImem.getD (QType.default ApbSlaveOut.qtype) k.val)
    p.pready = 1#1 ∧ p.pslverr = 0#1
  rw [hApbxImem]
  dsimp only [QEExpr.interp, QExpr.interp]
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    change qget(pkOut.apbx_imem_pready).extractLsb' _ 1 = 1#1 ∧
      qget(pkOut.apbx_imem_pslverr).extractLsb' _ 1 = 0#1
    rw [hPr, hPs]; exact ⟨rfl, rfl⟩

/-- **Single-Step Top-Level IMEM Enabled-Core Non-Interference on `qBioBdmaOf` (`<= std3`):**
While core `j` is enabled (`en_sync[j] = 1#1`), arbitrary host APB activity on `apbs_imem[j]`
preserves `BioBdmaChipEqExceptHostImemApb j` across all `11,849` FFs and produces bit-identical
`imem_cmd[0..3]` and EVERY output bit except `apbx_imem[*].prdata` (including
`apbx_imem[0..3].pready` and `apbx_imem[0..3].pslverr`)! -/
theorem stepBioBdmaOf_imem_enabled_noninterference_step
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (j : Fin 4) (s1 s2 : BioBdmaState.qtype.interp) (i1 i2 : BioBdmaIn.qtype.interp)
    (hEn : (bioStatePerCoreGlue s1 j).en_sync = 1#1)
    (hSt : BioBdmaChipEqExceptHostImemApb j s1 s2)
    (hIn : BioBdmaInEqExceptImemApb j i1 i2) :
    let r1 := (qBioBdmaOf adapterMod crossbarMod).stepFn s1 i1
    let r2 := (qBioBdmaOf adapterMod crossbarMod).stepFn s2 i2
    BioBdmaChipEqExceptHostImemApb j r1.1 r2.1 ∧
    BioBdmaOutEqExceptImemPrdata r1.2 r2.2 := by
  have hSpec1 := stepBioBdmaOf_core_spec adapterMod crossbarMod s1 i1
  have hSpec2 := stepBioBdmaOf_core_spec adapterMod crossbarMod s2 i2
  have hSt1Eq := congrArg Prod.fst hSpec1
  have hSt2Eq := congrArg Prod.fst hSpec2
  have hOut1Eq := congrArg Prod.snd hSpec1
  have hOut2Eq := congrArg Prod.snd hSpec2
  have hMain := bioBdmaCoreSpec_enabled_ni adapterMod crossbarMod j s1 s2 i1 i2 hEn hSt hIn
  dsimp only [bioCoreStepRel] at hMain
  dsimp only at hSt1Eq hSt2Eq hOut1Eq hOut2Eq ⊢
  rw [← hSt1Eq, ← hSt2Eq, ← hOut1Eq, ← hOut2Eq] at hMain
  rcases hMain with ⟨hChip, hOut⟩
  rcases Prod.mk.inj hOut with ⟨o0, o1⟩; rcases Prod.mk.inj o1 with ⟨o1, o2⟩
  rcases Prod.mk.inj o2 with ⟨o2, o3⟩; rcases Prod.mk.inj o3 with ⟨o3, o4⟩
  rcases Prod.mk.inj o4 with ⟨o4, o5⟩; rcases Prod.mk.inj o5 with ⟨o5, o6⟩
  rcases Prod.mk.inj o6 with ⟨o6, o7⟩; rcases Prod.mk.inj o7 with ⟨o7, o8⟩
  rcases Prod.mk.inj o8 with ⟨o8, o9⟩; rcases Prod.mk.inj o9 with ⟨o9, o10⟩
  refine ⟨hChip, o0, o1, o2, o3, fun k => ?_, o4, o5, o6, o7, o8, o9, o10⟩
  have h1 := stepBioBdmaOf_apbx_imem_ctrl adapterMod crossbarMod s1 i1 k
  have h2 := stepBioBdmaOf_apbx_imem_ctrl adapterMod crossbarMod s2 i2 k
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-! ## 4. Top-Level `en_sync` Preservation on `qBioBdmaOf` -/

/-- Sufficient condition preserving `en_sync[j] = 1#1` across a cycle of `qBioBdmaOf`:
`reset_n = 1#1` and either `tick_aclk = 0#1` or `sfr_ctrl.en[j] = 1#1`. -/
theorem stepBioBdmaOf_enSync_preserved
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (j : Fin 4)
    (hEn : (bioStatePerCoreGlue st j).en_sync = 1#1)
    (hRstN : qget(inp.func.reset_n) = 1#1)
    (hKeep : qget(inp.ticks.tick_aclk) = 0#1 ∨
      (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 1#1) :
    (bioStatePerCoreGlue
      ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).1 j).en_sync = 1#1 := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    (bioStatePerCoreGlue res.1 j).en_sync = 1#1)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN' => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hTks' : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hTkA' : tkA = qget(inp.ticks.tick_aclk) := hTkA; clear hTkA; subst tkA
  have hRstN1 : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  have hSmEn : qget(sm.en) = (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' 0 4 := by
    have hM := (bioSfrBank_moore_fields qget(st.sfrBank) sfrIn).2.2.2.2.2.2.2
    have hEq : MainSfrOut.ofQ sm = MainSfrOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.1 :=
      by rw [hSm, hSfrOut, hSfrTup]; rfl
    have h1 : qget(sm.en) = (MainSfrOut.ofQ sm).en := rfl
    rw [h1, hEq]; exact hM
  have hGoalEq : (bioStatePerCoreGlue stNext j).en_sync =
      pcEnSync (qget(stNext.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) := by
    dsimp only [bioStatePerCoreGlue]
    generalize qget(stNext.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val = p
    rfl
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hGoalEq, hStNext]
  dsimp only [QEExpr.interp, QExpr.interp]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  dsimp only [QPath.upd, QPath.get, QType.structUpdAt, QType.structGetAt]
  change pcEnSync
    (qget(coresOut.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1
  rw [hCoresOut]
  apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
    pcEnSync (qget(r.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1)
  intro Q' hQ'
  refine qBind fun cIn hCIn => ?_
  apply hQ'
  have hCInF : qget(cIn.tick_aclk) = qget(inp.ticks.tick_aclk) ∧ qget(cIn.reset_n) = 1#1 ∧
      qget(cIn.en) = qget(sm.en) ∧ qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCIn]
    dsimp only [QEExpr.interp, QExpr.interp]
    generalize CoresAndGlue4In.qtype.default = dC
    rcases dC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hKeepBit : qget(inp.ticks.tick_aclk) = 0#1 ∨ qget(sm.en).extractLsb' j.val 1 = 1#1 := by
    rcases hKeep with h0 | h1
    · exact Or.inl h0
    · right; rw [hSmEn]
      have hEx : ∀ (x : BitVec 12) (k : Fin 4),
          (x.extractLsb' 0 4).extractLsb' k.val 1 = x.extractLsb' k.val 1 := by
        intro x k; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; simp [k.isLt]
      rw [hEx]; exact h1
  have hEn' : pcEnSync (qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) =
      1#1 := by
    dsimp only [bioStatePerCoreGlue] at hEn
    generalize qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val = p at hEn ⊢
    exact hEn
  have hFinish : ∀ (k : Fin 4), k = j →
      pcEnSync (evalQFns stepCoreSliceFn (mkCoreSliceIn k.val (.var cIn)).interp).2.1 = 1#1 := by
    intro k hkj; subst hkj
    have hMod : (BitVec.ofNat 2 k.val).toNat = k.val := by simp
    refine stepCoreSliceFn_enSync_keep_one _ ?_ ?_ ?_
    · rw [mkCoreSliceIn_eq_ni]
      change pcEnSync (qget(cIn.perCoreGlue).getD (QType.default PerCoreGlueState.qtype)
        (BitVec.ofNat 2 k.val).toNat) = 1#1
      rw [hMod, hCInF.2.2.2]; exact hEn'
    · rw [mkCoreSliceIn_eq_ni]; exact hCInF.2.1
    · rw [mkCoreSliceIn_eq_ni]
      change qget(cIn.tick_aclk) = 0#1 ∨ qget(cIn.en).extractLsb' k.val 1 = 1#1
      rw [hCInF.1, hCInF.2.2.1]; exact hKeepBit
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [show (stepCoresAndGlue4Fn QType.interp QType.interpFn).interp cIn =
        evalQFns stepCoresAndGlue4Fn cIn from rfl,
      stepCoresAndGlue4Fn_eq_slices cIn]
  have hF0 : 0 = j.val →
      pcEnSync (evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp).2.1 = 1#1 :=
    fun h => hFinish 0 (Fin.ext h)
  have hF1' : 1 = j.val →
      pcEnSync (evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp).2.1 = 1#1 :=
    fun h => hFinish 1 (Fin.ext h)
  have hF2' : 2 = j.val →
      pcEnSync (evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp).2.1 = 1#1 :=
    fun h => hFinish 2 (Fin.ext h)
  have hF3' : 3 = j.val →
      pcEnSync (evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp).2.1 = 1#1 :=
    fun h => hFinish 3 (Fin.ext h)
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp = s0 at hF0 ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp = s1 at hF1' ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp = s2 at hF2' ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp = s3 at hF3' ⊢
  rcases s0 with ⟨_, p0, _⟩; rcases s1 with ⟨_, p1, _⟩
  rcases s2 with ⟨_, p2, _⟩; rcases s3 with ⟨_, p3, _⟩
  dsimp only [cores4OfSlices, QPath.get, QType.structGetAt, QVec.getD]
  rcases j with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hF0 rfl
  | 1, _ => exact hF1' rfl
  | 2, _ => exact hF2' rfl
  | 3, _ => exact hF3' rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
