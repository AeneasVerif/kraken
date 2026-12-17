/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# O(N) DAG-Preserving Structural Projections on `qBioBdma` (`11,849` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopBdmaProj`)

Provides O(N) DAG-preserving `qPeel` projection lemmas from the real `11,849`-FF top-level
`qBioBdmaOf` / `qBioBdma` step function onto its verified subsystems without ever unfolding
child module bodies (`qPicoRv32`, `qCrossbar`, `qAxilCdc`, `qRegFifo`, `qPioDivider`, etc.):
1. BDMA filter & `HclkGlue` outputs (`stepBioBdmaOf_bdma_filter_outs`).
2. Host main & alias-page APB outputs (`stepBioBdmaOf_apb_outs`).
3. Silicon `PclkGlue.irq` next-state & output (`stepBioBdmaOf_irq_proj`).
4. Disabled-core FIFO isolation projection (`stepBioBdmaOf_disabled_fifo_proj`).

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_ofBool_eq0)

public section

/-! ## 1. Typed State & Output Projections on `BioBdmaState` / `BioBdmaOut` -/

/-- Decoded `MainSfrState` inside `BioBdmaState`. -/
@[expose] def bioStateMainSfr (st : BioBdmaState.qtype.interp) : MainSfrState :=
  MainSfrState.ofQ qget(st.sfrBank.main)

/-- Decoded `AxilCdcState` of `mem_cdc` inside `BioBdmaState`. -/
@[expose] def bioStateMemCdc (st : BioBdmaState.qtype.interp) : AxilCdcState :=
  AxilCdcState.ofQ qget(st.memCdc)

/-- Decoded `AxilCdcState` of `peri_cdc` inside `BioBdmaState`. -/
@[expose] def bioStatePeriCdc (st : BioBdmaState.qtype.interp) : AxilCdcState :=
  AxilCdcState.ofQ qget(st.periCdc)

/-- Decoded `PerCoreGlueState` of core `j` inside `BioBdmaState`. -/
@[expose] def bioStatePerCoreGlue (st : BioBdmaState.qtype.interp) (j : Fin 4) :
    PerCoreGlueState :=
  PerCoreGlueState.ofQ (qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)

/-- Decoded `RegFifoState` of FIFO `k` inside `BioBdmaState`. -/
@[expose] def bioStateFifo (st : BioBdmaState.qtype.interp) (k : Fin 4) : RegFifoState :=
  RegFifoState.ofQ (qget(st.fifos).getD (QType.default RegFifoState.qtype) k.val)

/-- Decoded `IrqGlueState` inside `BioBdmaState`. -/
@[expose] def bioStateIrqGlue (st : BioBdmaState.qtype.interp) : IrqGlueState :=
  IrqGlueState.ofQ qget(st.pclkGlue.irq)

/-- 32-bit `aggregated_events = aggregated_events_hi ++ event_aggregator.q` inside `BioBdmaState`.
-/
@[expose] def bioStateAggEvents (st : BioBdmaState.qtype.interp) : BitVec 32 :=
  qCat qget(st.sharedAclkGlue.event.aggregated_events_hi)
       qget(st.sharedAclkGlue.event.event_aggregator.q)

/-- Decoded `AxilReq` on top-level `axim` output. -/
@[expose] def bioOutAximAxil (o : BioBdmaOut.qtype.interp) : AxilReq :=
  AxilReq.ofQ qget(o.axim.axil)

/-- Decoded `BridgeCutOut` on top-level `bridge_cut` output. -/
@[expose] def bioOutBridgeCutRec (o : BioBdmaOut.qtype.interp) : BridgeCutOut :=
  BridgeCutOut.ofQ qget(o.bridge_cut)

/-- Decoded `ApbSlaveOut` on alias page `p` (`apbx_fifo[p]`). -/
@[expose] def bioOutApbxFifo (o : BioBdmaOut.qtype.interp) (p : Fin 4) : ApbSlaveOut :=
  ApbSlaveOut.ofQ (qget(o.apbx_fifo).getD (QType.default ApbSlaveOut.qtype) p.val)

/-- Raw `QType.interp` bridge for `qBioSfrBank.stepFn` via `qBioSfrBank_stepFn_eq`. -/
theorem bioSfrBank_stepFn_raw (st : BioSfrBankState.qtype.interp)
    (inp : BioSfrBankIn.qtype.interp) :
    qBioSfrBank.stepFn st inp =
      (BioSfrBankState.toQ (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).1,
       BioSfrBankOut.toQ
         (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).2) := by
  have h := qBioSfrBank_stepFn_eq (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)
  rwa [BioSfrBankState.toQ_ofQ, BioSfrBankIn.toQ_ofQ] at h

/-- Pure Moore output fields of `qBioSfrBank.stepFn` directly in terms of `MainSfrState`. -/
theorem bioSfrBank_moore_fields (st : BioSfrBankState.qtype.interp)
    (inp : BioSfrBankIn.qtype.interp) :
    let sm := MainSfrOut.ofQ (qBioSfrBank.stepFn st inp).2.1
    let ms := MainSfrState.ofQ st.1
    sm.filterBase = ms.dmaFilter.filterBase ∧
    sm.filterBounds = ms.dmaFilter.filterBounds ∧
    sm.memGutter = ms.dmaFilter.memGutter ∧
    sm.periGutter = ms.dmaFilter.periGutter ∧
    sm.disableFilterMem = ms.coreFifo.config.extractLsb' 7 1 ∧
    sm.irqmask = ms.qdivIoIrq.irqmask ∧
    sm.irqEdge = ms.qdivIoIrq.irqEdge ∧
    sm.en = ms.coreFifo.ctrl.regularBits.extractLsb' 0 4 := by
  dsimp only
  rw [bioSfrBank_stepFn_raw]
  have hSm : MainSfrOut.ofQ
      (BioSfrBankOut.toQ (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).2).1 =
      (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).2.main :=
    MainSfrOut.ofQ_toQ _
  rw [hSm]
  dsimp only [pureBioSfrBankStep, pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep,
    pureMainDmaFilterStep]
  have hMain : (BioSfrBankState.ofQ st).main = MainSfrState.ofQ st.1 := rfl
  rw [hMain]
  have hEnApp : ∀ (hi : BitVec 8) (lo : BitVec 4),
      (hi ++ lo).extractLsb' 0 4 = lo := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  exact ⟨qvec4_eta _ _, qvec4_eta _ _, rfl, rfl, rfl, qvec4_eta _ _, rfl, hEnApp _ _⟩

/-! ## 2. BDMA Filter & `HclkGlue` Output Projection on `qBioBdmaOf` -/

theorem axilCdcMooreOut_eq_cdcOut (stE : QExpr QType.interp QType.interpFn AxilCdcState.qtype) :
    (axilCdcMooreOut (var := QType.interp) (fn := QType.interpFn) stE).interp =
      AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ stE.interp)) := by
  change (axilCdcMooreOut (var := QType.interp) (fn := QType.interpFn) (.var stE.interp)).interp = _
  generalize stE.interp = s
  have hS : (AxilCdcState.ofQ s).toQ = s := AxilCdcState.toQ_ofQ s
  rw [← hS]
  generalize AxilCdcState.ofQ s = st
  rw [AxilCdcState.ofQ_toQ]
  rcases st with ⟨⟨⟨_, _, _, _, awv, _, _, wv, _, bv, _, _, _, _⟩,
                   ⟨_, _, _, _, _, _, _, _, _, mbv, _, _, _, _⟩⟩,
                  ⟨⟨_, _, _, _, arv, _, _, rv, _, _, _, _⟩,
                   ⟨_, _, _, _, _, _, _, mrv, _, _, _, _⟩⟩⟩
  change
    ((BitVec.ofBool (awv == 0#1) &&& BitVec.ofBool (bv == 0#1),
      BitVec.ofBool (wv == 0#1) &&& BitVec.ofBool (bv == 0#1),
      (_, bv, ()),
      BitVec.ofBool (arv == 0#1) &&& BitVec.ofBool (rv == 0#1),
      (_, _, rv, ()), ()),
     ((_, _, _, ()), (_, _, _, ()), BitVec.ofBool (mbv == 0#1),
      (_, _, _, ()), BitVec.ofBool (mrv == 0#1), ()), ()) =
    AxilCdcOut.toQ (cdcOut _)
  dsimp only [cdcOut, cdcOutOf, CdcWr.wrOut, CdcRd.rdOut,
    AxilCdcOut.toQ, AxilRsp.toQ, AxilReq.toQ, AxilAddr.toQ, AxilW.toQ, AxilB.toQ, AxilR.toQ]
  simp only [bv1_ofBool_eq0]
  rfl

private theorem axilFilter_call_eq_evalFilter
    (inp : AxilFilterIn.qtype.interp) :
    AxilFilterOut.ofQ ((qAxilFilter.body QType.interp QType.interpFn).interp inp) =
      evalFilter (AxilFilterIn.ofQ inp) := by
  have h : (AxilFilterIn.ofQ inp).toQ = inp := AxilFilterIn.toQ_ofQ inp
  dsimp only [evalFilter, QCombModule.eval]
  rw [h]

private theorem hclkGlue_call_eq
    (aw : BitVec 32) (stb : BitVec 4) (hr : BitVec 1) :
    ((qHclkGlue.body QType.interp QType.interpFn).interp (aw, stb, hr, ())).2.2.1 =
      (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
        { peri_cdc_axil_aw_addr := aw, peri_cdc_axil_w_strb := stb,
          ahbm_hready := hr }))).axi_aw_bodge := rfl

private theorem stepHostAxilTailFn_filter_outs (inp : HostAxilTailIn.qtype.interp) :
    let mReq := (cdcOut (AxilCdcState.ofQ qget(inp.memCdcSt))).m
    let pReq := (cdcOut (AxilCdcState.ofQ qget(inp.periCdcSt))).m
    let mCfg : AxilFilterCfg :=
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.mem_gutter), disable_filter := qget(inp.disable_filter_mem) }
    let pCfg : AxilFilterCfg :=
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.peri_gutter), disable_filter := qget(inp.disable_filter_mem) }
    let mFilt := evalFilter { s := mReq, m := AxilRsp.ofQ qget(inp.axim_rsp), cfg := mCfg }
    let pFilt :=
      evalFilter { s := pReq, m := AxilRsp.ofQ qget(inp.bridge_cut_in.axiRsp), cfg := pCfg }
    let hclkO := HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
      { peri_cdc_axil_aw_addr := pFilt.m.aw.addr
      , peri_cdc_axil_w_strb  := pFilt.m.w.strb
      , ahbm_hready           := qget(inp.ahbm_in.hready) }))
    AxilReq.ofQ (evalQFns stepHostAxilTailFn inp).2.2.1.1 = mFilt.m ∧
    (evalQFns stepHostAxilTailFn inp).2.2.2.2.1.2.1 = hclkO.axi_aw_bodge ∧
    (evalQFns stepHostAxilTailFn inp).2.2.2.2.1.2.2.2.2.2.2.2.2.1 = pFilt.m.ar.addr ∧
    (evalQFns stepHostAxilTailFn inp).2.2.2.2.1.2.2.2.2.2.1 = pFilt.m.w.strb := by
  dsimp only [evalQFns, stepHostAxilTailFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun out : HostAxilTailOut.qtype.interp =>
    let mReq := (cdcOut (AxilCdcState.ofQ qget(inp.memCdcSt))).m
    let pReq := (cdcOut (AxilCdcState.ofQ qget(inp.periCdcSt))).m
    let mCfg : AxilFilterCfg :=
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.mem_gutter), disable_filter := qget(inp.disable_filter_mem) }
    let pCfg : AxilFilterCfg :=
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.peri_gutter), disable_filter := qget(inp.disable_filter_mem) }
    let mFilt := evalFilter { s := mReq, m := AxilRsp.ofQ qget(inp.axim_rsp), cfg := mCfg }
    let pFilt :=
      evalFilter { s := pReq, m := AxilRsp.ofQ qget(inp.bridge_cut_in.axiRsp), cfg := pCfg }
    let hclkO := HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
      { peri_cdc_axil_aw_addr := pFilt.m.aw.addr
      , peri_cdc_axil_w_strb  := pFilt.m.w.strb
      , ahbm_hready           := qget(inp.ahbm_in.hready) }))
    AxilReq.ofQ out.2.2.1.1 = mFilt.m ∧
    out.2.2.2.2.1.2.1 = hclkO.axi_aw_bodge ∧
    out.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = pFilt.m.ar.addr ∧
    out.2.2.2.2.1.2.2.2.2.2.1 = pFilt.m.w.strb)
  intro Q hQ
  refine qSL fun _ => qSB fun _ =>
    qBind fun memCdcM hMC => qBind fun periCdcM hPC =>
    qBind fun memCfg hMCfg => qBind fun memFilt hMFilt =>
    qBind fun periCfg hPCfg => qBind fun periFilt hPFilt =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun hclkO hHclk => qSB fun _ => qBind fun aximO hAximO =>
    qSB fun _ => qSB fun _ => qBind fun brO hBrO => qBind fun out hOut => ?_
  apply hQ
  have hMC' : memCdcM = AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(inp.memCdcSt))) := by
    rw [hMC]; exact axilCdcMooreOut_eq_cdcOut _
  have hPC' : periCdcM = AxilCdcOut.toQ (cdcOut (AxilCdcState.ofQ qget(inp.periCdcSt))) := by
    rw [hPC]; exact axilCdcMooreOut_eq_cdcOut _
  have hMCfg' : memCfg = AxilFilterCfg.toQ
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.mem_gutter), disable_filter := qget(inp.disable_filter_mem) } := by
    rw [hMCfg]; rfl
  have hPCfg' : periCfg = AxilFilterCfg.toQ
      { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
      , gutter := qget(inp.peri_gutter), disable_filter := qget(inp.disable_filter_mem) } := by
    rw [hPCfg]; rfl
  have hMF' : AxilFilterOut.ofQ memFilt = evalFilter
      { s := (cdcOut (AxilCdcState.ofQ qget(inp.memCdcSt))).m
      , m := AxilRsp.ofQ qget(inp.axim_rsp)
      , cfg := { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
               , gutter := qget(inp.mem_gutter)
               , disable_filter := qget(inp.disable_filter_mem) } } := by
    let fIn : AxilFilterIn.qtype.interp := (qget(memCdcM.m), qget(inp.axim_rsp), memCfg, ())
    have hEq : memFilt = (qAxilFilter.body QType.interp QType.interpFn).interp fIn := by
      rw [hMFilt]; rfl
    rw [hEq, axilFilter_call_eq_evalFilter]
    congr 1
    change AxilFilterIn.mk (AxilReq.ofQ qget(memCdcM.m)) (AxilRsp.ofQ qget(inp.axim_rsp))
      (AxilFilterCfg.ofQ memCfg) = _
    rw [hMC', hMCfg', AxilFilterCfg.ofQ_toQ]
    exact congrArg (fun x => AxilFilterIn.mk x _ _) (AxilReq.ofQ_toQ _)
  have hPF' : AxilFilterOut.ofQ periFilt = evalFilter
      { s := (cdcOut (AxilCdcState.ofQ qget(inp.periCdcSt))).m
      , m := AxilRsp.ofQ qget(inp.bridge_cut_in.axiRsp)
      , cfg := { base := qget(inp.filter_base), length := qget(inp.filter_bounds)
               , gutter := qget(inp.peri_gutter)
               , disable_filter := qget(inp.disable_filter_mem) } } := by
    let fIn : AxilFilterIn.qtype.interp :=
      (qget(periCdcM.m), qget(inp.bridge_cut_in.axiRsp), periCfg, ())
    have hEq : periFilt = (qAxilFilter.body QType.interp QType.interpFn).interp fIn := by
      rw [hPFilt]; rfl
    rw [hEq, axilFilter_call_eq_evalFilter]
    congr 1
    change AxilFilterIn.mk (AxilReq.ofQ qget(periCdcM.m))
      (AxilRsp.ofQ qget(inp.bridge_cut_in.axiRsp)) (AxilFilterCfg.ofQ periCfg) = _
    rw [hPC', hPCfg', AxilFilterCfg.ofQ_toQ]
    exact congrArg (fun x => AxilFilterIn.mk x _ _) (AxilReq.ofQ_toQ _)
  have hPF_aw : qget(periFilt.m.aw.addr) = (AxilFilterOut.ofQ periFilt).m.aw.addr := rfl
  have hPF_ar : qget(periFilt.m.ar.addr) = (AxilFilterOut.ofQ periFilt).m.ar.addr := rfl
  have hPF_st : qget(periFilt.m.w.strb) = (AxilFilterOut.ofQ periFilt).m.w.strb := rfl
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change AxilReq.ofQ qget(aximO.axil) = _
    rw [hAximO]; change (AxilFilterOut.ofQ memFilt).m = _; rw [hMF']
  · change qget(brO.awaddr) = _
    rw [hBrO]; change hclkO.2.2.1 = _
    have hH : hclkO = (qHclkGlue.body QType.interp QType.interpFn).interp
        (qget(periFilt.m.aw.addr), qget(periFilt.m.w.strb), qget(inp.ahbm_in.hready), ()) := by
      rw [hHclk]; rfl
    rw [hH, hPF_aw, hPF_st, hPF']
    exact hclkGlue_call_eq _ _ _
  · change qget(brO.araddr) = _
    rw [hBrO]; change qget(periFilt.m.ar.addr) = _; rw [hPF_ar, hPF']
  · change qget(brO.wstrb) = _
    rw [hBrO]; change qget(periFilt.m.w.strb) = _; rw [hPF_st, hPF']

/-- **Exact BDMA Filter & `HclkGlue` Output Projection for `qBioBdmaOf` (`<= std3`):**
Projects top-level `axim.axil` and `bridge_cut.{awaddr, araddr, wstrb}` directly onto `evalFilter`
and `qHclkGlue` configured by `memFilterCfgOfState` / `periFilterCfgOfState`. -/
theorem stepBioBdmaOf_bdma_filter_outs
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    let out := ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2
    let ms := bioStateMainSfr st
    let mReq := (cdcOut (bioStateMemCdc st)).m
    let pReq := (cdcOut (bioStatePeriCdc st)).m
    let mFilt := evalFilter
      { s := mReq, m := AxilRsp.ofQ qget(inp.func.axim_rsp), cfg := memFilterCfgOfState ms }
    let pFilt := evalFilter
      { s := pReq, m := AxilRsp.ofQ qget(inp.func.bridge_cut.axiRsp)
      , cfg := periFilterCfgOfState ms }
    let hclkO := HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
      { peri_cdc_axil_aw_addr := pFilt.m.aw.addr
      , peri_cdc_axil_w_strb  := pFilt.m.w.strb
      , ahbm_hready           := qget(inp.func.ahbm.hready) }))
    bioOutAximAxil out = mFilt.m ∧
    (bioOutBridgeCutRec out).awaddr = hclkO.axi_aw_bodge ∧
    (bioOutBridgeCutRec out).araddr = pFilt.m.ar.addr ∧
    (bioOutBridgeCutRec out).wstrb = pFilt.m.w.strb := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let out := res.2
    let ms := bioStateMainSfr st
    let mReq := (cdcOut (bioStateMemCdc st)).m
    let pReq := (cdcOut (bioStatePeriCdc st)).m
    let mFilt := evalFilter
      { s := mReq, m := AxilRsp.ofQ qget(inp.func.axim_rsp), cfg := memFilterCfgOfState ms }
    let pFilt := evalFilter
      { s := pReq, m := AxilRsp.ofQ qget(inp.func.bridge_cut.axiRsp)
      , cfg := periFilterCfgOfState ms }
    let hclkO := HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
      { peri_cdc_axil_aw_addr := pFilt.m.aw.addr
      , peri_cdc_axil_w_strb  := pFilt.m.w.strb
      , ahbm_hready           := qget(inp.func.ahbm.hready) }))
    bioOutAximAxil out = mFilt.m ∧
    (bioOutBridgeCutRec out).awaddr = hclkO.axi_aw_bodge ∧
    (bioOutBridgeCutRec out).araddr = pFilt.m.ar.addr ∧
    (bioOutBridgeCutRec out).wstrb = pFilt.m.w.strb)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun f hF =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun tailOut hTailOut => qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hSfrM := bioSfrBank_moore_fields qget(st.sfrBank) sfrIn
  have hSmEq : MainSfrOut.ofQ sm = MainSfrOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.1 :=
    by rw [hSm, hSfrOut, hSfrTup]; rfl
  have hFB : qget(sm.filterBase) = (bioStateMainSfr st).dmaFilter.filterBase := by
    have h1 : qget(sm.filterBase) = (MainSfrOut.ofQ sm).filterBase := rfl
    rw [h1, hSmEq]; exact hSfrM.1
  have hFL : qget(sm.filterBounds) = (bioStateMainSfr st).dmaFilter.filterBounds := by
    have h1 : qget(sm.filterBounds) = (MainSfrOut.ofQ sm).filterBounds := rfl
    rw [h1, hSmEq]; exact hSfrM.2.1
  have hMG : qget(sm.memGutter) = (bioStateMainSfr st).dmaFilter.memGutter := by
    have h1 : qget(sm.memGutter) = (MainSfrOut.ofQ sm).memGutter := rfl
    rw [h1, hSmEq]; exact hSfrM.2.2.1
  have hPG : qget(sm.periGutter) = (bioStateMainSfr st).dmaFilter.periGutter := by
    have h1 : qget(sm.periGutter) = (MainSfrOut.ofQ sm).periGutter := rfl
    rw [h1, hSmEq]; exact hSfrM.2.2.2.1
  have hDF : qget(sm.disableFilterMem) = (bioStateMainSfr st).coreFifo.config.extractLsb' 7 1 := by
    have h1 : qget(sm.disableFilterMem) = (MainSfrOut.ofQ sm).disableFilterMem := rfl
    rw [h1, hSmEq]; exact hSfrM.2.2.2.2.1
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change AxilReq.ofQ tailOut.2.2.1.1 = _ ∧
    tailOut.2.2.2.2.1.2.1 = _ ∧
    tailOut.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = _ ∧
    tailOut.2.2.2.2.1.2.2.2.2.2.1 = _
  rw [hTailOut]
  apply qPeel (fun r : HostAxilTailOut.qtype.interp =>
    AxilReq.ofQ r.2.2.1.1 = _ ∧
    r.2.2.2.2.1.2.1 = _ ∧
    r.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = _ ∧
    r.2.2.2.2.1.2.2.2.2.2.1 = _)
  intro Q' hQ'
  refine qBind fun tIn hTIn => ?_
  apply hQ'
  have hT := stepHostAxilTailFn_filter_outs tIn
  have hTF :
      qget(tIn.filter_base) = (bioStateMainSfr st).dmaFilter.filterBase ∧
      qget(tIn.filter_bounds) = (bioStateMainSfr st).dmaFilter.filterBounds ∧
      qget(tIn.mem_gutter) = (bioStateMainSfr st).dmaFilter.memGutter ∧
      qget(tIn.peri_gutter) = (bioStateMainSfr st).dmaFilter.periGutter ∧
      qget(tIn.disable_filter_mem) = (bioStateMainSfr st).coreFifo.config.extractLsb' 7 1 ∧
      qget(tIn.axim_rsp) = qget(inp.func.axim_rsp) ∧
      qget(tIn.ahbm_in.hready) = qget(inp.func.ahbm.hready) ∧
      qget(tIn.bridge_cut_in.axiRsp) = qget(inp.func.bridge_cut.axiRsp) ∧
      qget(tIn.memCdcSt) = qget(st.memCdc) ∧
      qget(tIn.periCdcSt) = qget(st.periCdc) := by
    rw [hTIn]
    generalize HostAxilTailIn.qtype.default = dT
    rcases dT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨hFB, hFL, hMG, hPG, hDF, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [bioStateMemCdc, bioStatePeriCdc, memFilterCfgOfState, periFilterCfgOfState] at hT ⊢
  rw [hTF.1, hTF.2.1, hTF.2.2.1, hTF.2.2.2.1, hTF.2.2.2.2.1, hTF.2.2.2.2.2.1,
      hTF.2.2.2.2.2.2.1, hTF.2.2.2.2.2.2.2.1, hTF.2.2.2.2.2.2.2.2.1,
      hTF.2.2.2.2.2.2.2.2.2] at hT
  exact hT

/-! ## 3. Host Main & Alias-Page APB Output Projection on `qBioBdmaOf` -/

/-- Projects `out.apbx` and `out.apbx_fifo[p]` of `qBioBdmaOf` directly onto `qBioSfrBank`. -/
theorem stepBioBdmaOf_apb_outs
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (p : Fin 4) :
    ∃ sfrIn : BioSfrBankIn,
      sfrIn.resetn = qget(inp.func.reset_n) ∧
      sfrIn.apbs = ApbSlaveIn.ofQ qget(inp.func.apbs) ∧
      sfrIn.apbsFifo =
        QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 0))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 1))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 2))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 3))
          .nil))) ∧
      let bankOut := BioSfrBankOut.ofQ
        (qBioSfrBank.stepFn (BioSfrBankState.toQ (BioSfrBankState.ofQ qget(st.sfrBank)))
          (BioSfrBankIn.toQ sfrIn)).2
      let dOut := AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)
      let out := ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2
      ApbSlaveOut.ofQ (bioOutApbx out) = bankOut.main.apbx ∧
      bioOutApbxFifo out p = (bankOut.pages.getD dOut p.val).apbxFifo := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    ∃ sfrIn : BioSfrBankIn,
      sfrIn.resetn = qget(inp.func.reset_n) ∧
      sfrIn.apbs = ApbSlaveIn.ofQ qget(inp.func.apbs) ∧
      sfrIn.apbsFifo =
        QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 0))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 1))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 2))
        (QVec.cons
          (ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) 3))
          .nil))) ∧
      let bankOut := BioSfrBankOut.ofQ
        (qBioSfrBank.stepFn (BioSfrBankState.toQ (BioSfrBankState.ofQ qget(st.sfrBank)))
          (BioSfrBankIn.toQ sfrIn)).2
      let dOut := AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)
      ApbSlaveOut.ofQ (bioOutApbx res.2) = bankOut.main.apbx ∧
      bioOutApbxFifo res.2 p = (bankOut.pages.getD dOut p.val).apbxFifo)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun f hF =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun rstN hRstN => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qLet fun sp hSp =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hRstN' : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  refine ⟨BioSfrBankIn.ofQ sfrIn, ?_, ?_, ?_, ?_, ?_⟩
  · change sfrIn.1 = qget(inp.func.reset_n); rw [hSfrIn]; rfl
  · change ApbSlaveIn.ofQ sfrIn.2.1 = _; rw [hSfrIn]; rfl
  · have hFifoEq : sfrIn.2.2.1 = qget(inp.func.apbs_fifo) := by rw [hSfrIn]; rfl
    change QVec.qvecMap (fun q => ApbSlaveIn.ofQ q) sfrIn.2.2.1 = _
    rw [hFifoEq]
    generalize qget(inp.func.apbs_fifo) = v
    cases v with
    | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil => rfl
  · dsimp only [QEExpr.interp, QExpr.interp]
    rw [hOut, BioSfrBankState.toQ_ofQ, BioSfrBankIn.toQ_ofQ]
    generalize BioBdmaOut.qtype.default = dOut
    rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    change ApbSlaveOut.ofQ qget(sm.apbx) = _
    rw [hSm, hSfrOut, hSfrTup]; rfl
  · dsimp only [QEExpr.interp, QExpr.interp]
    rw [hOut, BioSfrBankState.toQ_ofQ, BioSfrBankIn.toQ_ofQ]
    generalize BioBdmaOut.qtype.default = dOut
    rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    have hSpEq : sp = (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.2.1 := by
      rw [hSp, hSfrOut, hSfrTup]; rfl
    change ApbSlaveOut.ofQ ((QVec.cons (sp.getD (QType.default AliasSfrOut.qtype) 0).1
      (QVec.cons (sp.getD (QType.default AliasSfrOut.qtype) 1).1
        (QVec.cons (sp.getD (QType.default AliasSfrOut.qtype) 2).1
          (QVec.cons (sp.getD (QType.default AliasSfrOut.qtype) 3).1 .nil)))).getD
      (QType.default ApbSlaveOut.qtype) p.val) =
      ((BioSfrBankOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2).pages.getD
        (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) p.val).apbxFifo
    rw [hSpEq]
    generalize (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2 = bo
    rcases bo with ⟨_, v, ⟨⟩⟩
    cases v with
    | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
        rcases p with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ## 4. Silicon IRQ Projection on `qBioBdmaOf` -/

private theorem pclkGlue_irq_proj (st : PclkGlueState.qtype.interp)
    (inp : PclkGlueIn.qtype.interp) :
    let irqIn : IrqGlueIn :=
      { reset_n           := qget(inp.reset_n)
      , aggregated_events := qget(inp.aggregated_events)
      , irqmask0          := qget(inp.irqmask0)
      , irqmask1          := qget(inp.irqmask1)
      , irqmask2          := qget(inp.irqmask2)
      , irqmask3          := qget(inp.irqmask3)
      , irq_edge          := qget(inp.irq_edge) }
    IrqGlueState.ofQ (qPclkGlue.stepFn st inp).1.2.1 =
      IrqGlueState.ofQ (qIrqGlue.stepFn qget(st.irq) (IrqGlueIn.toQ irqIn)).1 ∧
    (qPclkGlue.stepFn st inp).2.2.2.2.1 = qget(st.irq.irq) := by
  rcases st with ⟨rb, ⟨q0, irq0, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨rn, fl, fr, ev, m0, m1, m2, m3, ed, hm, ⟨⟩⟩
  exact ⟨rfl, rfl⟩

/-- **Exact Silicon IRQ Projection on `qBioBdmaOf` (`<= std3`):**
1. Top-level output `out.irq` is the Moore output `st.pclkGlue.irq.irq`.
2. When `tick_pclk = 1#1`, next `pclkGlue.irq` equals `qIrqGlue.stepFn` driven by
   `bioStateAggEvents st` and `sfr_irqmask_{0..3}`, `sfr_irq_edge` from `st.sfrBank`.
3. When `reset_n = 0#1` (regardless of `tick_pclk`), next `pclkGlue.irq.irq = 0#4`. -/
theorem stepBioBdmaOf_irq_proj
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    let res := (qBioBdmaOf adapterMod crossbarMod).stepFn st inp
    let ms := bioStateMainSfr st
    let irqIn : IrqGlueIn :=
      { reset_n           := qget(inp.func.reset_n)
      , aggregated_events := bioStateAggEvents st
      , irqmask0          := ms.qdivIoIrq.irqmask.getD 0#32 0
      , irqmask1          := ms.qdivIoIrq.irqmask.getD 0#32 1
      , irqmask2          := ms.qdivIoIrq.irqmask.getD 0#32 2
      , irqmask3          := ms.qdivIoIrq.irqmask.getD 0#32 3
      , irq_edge          := ms.qdivIoIrq.irqEdge }
    bioOutIrq res.2 = (bioStateIrqGlue st).irq ∧
    (qget(inp.ticks.tick_pclk) = 1#1 →
      bioStateIrqGlue res.1 =
        IrqGlueState.ofQ
          (qIrqGlue.stepFn (IrqGlueState.toQ (bioStateIrqGlue st)) (IrqGlueIn.toQ irqIn)).1) ∧
    (qget(inp.func.reset_n) = 0#1 → (bioStateIrqGlue res.1).irq = 0#4) := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let ms := bioStateMainSfr st
    let irqIn : IrqGlueIn :=
      { reset_n           := qget(inp.func.reset_n)
      , aggregated_events := bioStateAggEvents st
      , irqmask0          := ms.qdivIoIrq.irqmask.getD 0#32 0
      , irqmask1          := ms.qdivIoIrq.irqmask.getD 0#32 1
      , irqmask2          := ms.qdivIoIrq.irqmask.getD 0#32 2
      , irqmask3          := ms.qdivIoIrq.irqmask.getD 0#32 3
      , irq_edge          := ms.qdivIoIrq.irqEdge }
    bioOutIrq res.2 = (bioStateIrqGlue st).irq ∧
    (qget(inp.ticks.tick_pclk) = 1#1 →
      bioStateIrqGlue res.1 =
        IrqGlueState.ofQ
          (qIrqGlue.stepFn (IrqGlueState.toQ (bioStateIrqGlue st)) (IrqGlueIn.toQ irqIn)).1) ∧
    (qget(inp.func.reset_n) = 0#1 → (bioStateIrqGlue res.1).irq = 0#4))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qSL fun _ => qLet fun tkP hTkP => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qLet fun agg hAgg =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pkIn hPkIn => qLet fun pkTup hPkTup =>
    qFst fun pkRun hPkRun => qSnd fun pkOut hPkOut => qLet fun pkNext hPkNext =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hTks' : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hTkP' : tkP = qget(inp.ticks.tick_pclk) := hTkP; clear hTkP; subst tkP
  have hRstN' : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  have hAgg' : agg = bioStateAggEvents st := hAgg
  have hSfrM := bioSfrBank_moore_fields qget(st.sfrBank) sfrIn
  have hSmEq : MainSfrOut.ofQ sm = MainSfrOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.1 :=
    by rw [hSm, hSfrOut, hSfrTup]; rfl
  have hIm : qget(sm.irqmask) = (bioStateMainSfr st).qdivIoIrq.irqmask := by
    have h1 : qget(sm.irqmask) = (MainSfrOut.ofQ sm).irqmask := rfl
    rw [h1, hSmEq]; exact hSfrM.2.2.2.2.2.1
  have hIe : qget(sm.irqEdge) = (bioStateMainSfr st).qdivIoIrq.irqEdge := by
    have h1 : qget(sm.irqEdge) = (MainSfrOut.ofQ sm).irqEdge := rfl
    rw [h1, hSmEq]; exact hSfrM.2.2.2.2.2.2.1
  have hPkP := pclkGlue_irq_proj qget(st.pclkGlue) pkIn
  have hPkInFields :
      qget(pkIn.reset_n) = qget(inp.func.reset_n) ∧
      qget(pkIn.aggregated_events) = bioStateAggEvents st ∧
      qget(pkIn.irqmask0) = (bioStateMainSfr st).qdivIoIrq.irqmask.getD 0#32 0 ∧
      qget(pkIn.irqmask1) = (bioStateMainSfr st).qdivIoIrq.irqmask.getD 0#32 1 ∧
      qget(pkIn.irqmask2) = (bioStateMainSfr st).qdivIoIrq.irqmask.getD 0#32 2 ∧
      qget(pkIn.irqmask3) = (bioStateMainSfr st).qdivIoIrq.irqmask.getD 0#32 3 ∧
      qget(pkIn.irq_edge) = (bioStateMainSfr st).qdivIoIrq.irqEdge := by
    rw [hPkIn]; refine ⟨rfl, hAgg', ?_, ?_, ?_, ?_, ?_⟩
    · change qget(sm.irqmask).getD 0#32 0 = _; rw [hIm]
    · change qget(sm.irqmask).getD 0#32 1 = _; rw [hIm]
    · change qget(sm.irqmask).getD 0#32 2 = _; rw [hIm]
    · change qget(sm.irqmask).getD 0#32 3 = _; rw [hIm]
    · exact hIe
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext, hOut]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · change qget(pkOut.irq) = (bioStateIrqGlue st).irq
    rw [hPkOut, hPkTup]; exact hPkP.2
  · intro hTk1
    change IrqGlueState.ofQ qget(pkNext.irq) = _
    have hN : pkNext = pkRun := by
      have h : pkNext = (if qget(inp.ticks.tick_pclk) != 0#1 then pkRun else _) := hPkNext
      rw [h, hTk1]; rfl
    rw [hN, hPkRun, hPkTup]
    change IrqGlueState.ofQ (qPclkGlue.stepFn qget(st.pclkGlue) pkIn).1.2.1 = _
    have h1 := hPkP.1
    rw [hPkInFields.1, hPkInFields.2.1, hPkInFields.2.2.1, hPkInFields.2.2.2.1,
        hPkInFields.2.2.2.2.1, hPkInFields.2.2.2.2.2.1, hPkInFields.2.2.2.2.2.2] at h1
    dsimp only [bioStateIrqGlue]
    rw [h1, IrqGlueState.toQ_ofQ]
    rfl
  · intro hRst0
    change (IrqGlueState.ofQ qget(pkNext.irq)).irq = 0#4
    have hN : pkNext = (if qget(inp.ticks.tick_pclk) != 0#1 then pkRun
      else if BitVec.ofBool (qget(inp.func.reset_n) == 0#1) != 0#1 then
        evalQFns pclkGlueAsyncRstFn qget(st.pclkGlue) else qget(st.pclkGlue)) := hPkNext
    rw [hN, hRst0]
    rcases bv1_cases qget(inp.ticks.tick_pclk) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; dsimp only [bne, beq_self_eq_true, Bool.not_true, ↓reduceIte]
      rw [hPkRun, hPkTup]
      have hRes : (IrqGlueState.ofQ (qPclkGlue.stepFn qget(st.pclkGlue) pkIn).1.2.1).irq =
          (IrqGlueState.ofQ (qIrqGlue.stepFn qget(st.pclkGlue.irq) _).1).irq :=
        congrArg IrqGlueState.irq hPkP.1
      change (IrqGlueState.ofQ (qPclkGlue.stepFn qget(st.pclkGlue) pkIn).1.2.1).irq = 0#4
      rw [hRes, ← IrqGlueState.toQ_ofQ qget(st.pclkGlue.irq)]
      exact qIrqGlue_reset _ _ (by dsimp only; rw [hPkInFields.1, hRst0])

/-! ## 5. Disabled-Core FIFO Isolation Projection on `qBioBdmaOf` -/

/-- Predicate asserting all host-to-`aclk` FIFO CDC pulse outputs (`push_sync`, `push_alias_sync`,
`pull_sync`, `pull_alias_sync`, `do_fifo_clr_aclk`) are quiescent (`0`). -/
@[expose] def BioHostFifoCdcQuiescent (cdc : CdcL2pBankState.qtype.interp) : Prop :=
  (qCdcL2pBank.stepFn cdc (QType.default CdcL2pBankIn.qtype)).2.2.1 = 0#4 ∧
  (qCdcL2pBank.stepFn cdc (QType.default CdcL2pBankIn.qtype)).2.2.2.2.2.2.2.2.2.1 = 0#4 ∧
  (qCdcL2pBank.stepFn cdc (QType.default CdcL2pBankIn.qtype)).2.2.2.1 = 0#4 ∧
  (qCdcL2pBank.stepFn cdc (QType.default CdcL2pBankIn.qtype)).2.2.2.2.2.2.2.2.2.2.1 = 0#4 ∧
  (qCdcL2pBank.stepFn cdc (QType.default CdcL2pBankIn.qtype)).2.2.2.2.2.2.1 = 0#1

private theorem stepCdcL2p_out_moore
    (stE : QExpr QType.interp QType.interpFn CdcL2pState.qtype)
    (i1 i2 : QExpr QType.interp QType.interpFn CdcL2pIn.qtype) :
    (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE i1).interp.2 =
      (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE i2).interp.2 := by
  generalize hR2 : (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE i2).interp.2 = r2
  apply qPeelAny (fun r1 : (QType.pair CdcL2pState.qtype CdcL2pOut.qtype).interp => r1.2 = r2)
    (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE i1).interp
  intro Q1 hQ1
  dsimp only [stepCdcL2p]
  refine qLet fun s1 hS1 => qSL fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun o1 hO1 => ?_
  apply hQ1; dsimp only [QEExpr.interp, QExpr.interp]
  rw [← hR2]
  apply qPeelAny (fun r2' : (QType.pair CdcL2pState.qtype CdcL2pOut.qtype).interp => o1 = r2'.2)
    (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE i2).interp
  intro Q2 hQ2
  dsimp only [stepCdcL2p]
  refine qLet fun s2 hS2 => qSL fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun o2 hO2 => ?_
  apply hQ2; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hO1, hO2, hS1, hS2]

private theorem stepCdcL2pVec4_out_moore
    (r1 tP1 tA1 r2 tP2 tA2 : QExpr QType.interp QType.interpFn .bool)
    (stsE : QExpr QType.interp QType.interpFn (.array CdcL2pState.qtype 4))
    (in1 in2 : QExpr QType.interp QType.interpFn (.bits 4)) :
    (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r1 tP1 tA1 stsE in1).interp.2 =
      (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r2 tP2 tA2 stsE in2).interp.2
    := by
  generalize hR2 :
    (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r2 tP2 tA2 stsE in2).interp.2 = v2
  apply qPeelAny (fun res1 : (QType.pair (.array CdcL2pState.qtype 4) (.bits 4)).interp =>
      res1.2 = v2)
    (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r1 tP1 tA1 stsE in1).interp
  intro Q1 hQ1
  dsimp only [stepCdcL2pVec4]
  refine qSL fun _ => qSL fun _ => qSL fun _ => qLet fun ss1 hSS1 => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun a0 hA0 => qBind fun a1 hA1 => qBind fun a2 hA2 => qBind fun a3 hA3 =>
    qSB fun _ => qLet fun ob1 hOb1 => ?_
  apply hQ1; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [← hR2]
  apply qPeelAny (fun res2 : (QType.pair (.array CdcL2pState.qtype 4) (.bits 4)).interp =>
      ob1 = res2.2)
    (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r2 tP2 tA2 stsE in2).interp
  intro Q2 hQ2
  dsimp only [stepCdcL2pVec4]
  refine qSL fun _ => qSL fun _ => qSL fun _ => qLet fun ss2 hSS2 => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun b0 hB0 => qBind fun b1 hB1 => qBind fun b2 hB2 => qBind fun b3 hB3 =>
    qSB fun _ => qLet fun ob2 hOb2 => ?_
  apply hQ2; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  have eSS : ss1 = ss2 := hSS1.trans hSS2.symm; clear hSS1 hSS2; subst ss2
  have e0 : a0.2 = b0.2 := by rw [hA0, hB0]; exact stepCdcL2p_out_moore _ _ _
  have e1 : a1.2 = b1.2 := by rw [hA1, hB1]; exact stepCdcL2p_out_moore _ _ _
  have e2 : a2.2 = b2.2 := by rw [hA2, hB2]; exact stepCdcL2p_out_moore _ _ _
  have e3 : a3.2 = b3.2 := by rw [hA3, hB3]; exact stepCdcL2p_out_moore _ _ _
  rw [hOb1, hOb2]
  change qCat a3.2.1 (qCat a2.2.1 (qCat a1.2.1 a0.2.1)) =
         qCat b3.2.1 (qCat b2.2.1 (qCat b1.2.1 b0.2.1))
  rw [e0, e1, e2, e3]

private theorem cdcL2pBank_out_moore (st : CdcL2pBankState.qtype.interp)
    (i1 i2 : CdcL2pBankIn.qtype.interp) :
    (qCdcL2pBank.stepFn st i1).2 = (qCdcL2pBank.stepFn st i2).2 := by
  generalize hR2 : (qCdcL2pBank.stepFn st i2).2 = r2
  apply qPeelAny (fun r1 : (QType.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype).interp =>
    r1.2 = r2) (qCdcL2pBank.stepFn st i1)
  intro Q1 hQ1
  dsimp only [QSeqModule.stepFn, qCdcL2pBank, mkSeq, cdcL2pBankStepFn, QFns.interp, stepCdcL2pBank]
  refine qFst fun st1 hSt1 => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun inCtl1 _ => qBind fun inEvS1 _ => qBind fun inEvC1 _ => qBind fun inFcl1 _ =>
    qBind fun rCtl1 hRCtl1 => qBind fun rPsh1 hRPsh1 => qBind fun rPul1 hRPul1 =>
    qBind fun rEvS1 hREvS1 => qBind fun rEvC1 hREvC1 => qBind fun rFcl1 hRFcl1 =>
    qBind fun rESA1 hRESA1 => qBind fun rECA1 hRECA1 => qBind fun rPsA1 hRPsA1 =>
    qBind fun rPlA1 hRPlA1 => qSB fun _ => qBind fun out1 hOut1 => ?_
  apply hQ1
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [← hR2]
  apply qPeelAny (fun r2' : (QType.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype).interp =>
    out1 = r2'.2) (qCdcL2pBank.stepFn st i2)
  intro Q2 hQ2
  dsimp only [QSeqModule.stepFn, qCdcL2pBank, mkSeq, cdcL2pBankStepFn, QFns.interp, stepCdcL2pBank]
  refine qFst fun st2 hSt2 => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun inCtl2 _ => qBind fun inEvS2 _ => qBind fun inEvC2 _ => qBind fun inFcl2 _ =>
    qBind fun rCtl2 hRCtl2 => qBind fun rPsh2 hRPsh2 => qBind fun rPul2 hRPul2 =>
    qBind fun rEvS2 hREvS2 => qBind fun rEvC2 hREvC2 => qBind fun rFcl2 hRFcl2 =>
    qBind fun rESA2 hRESA2 => qBind fun rECA2 hRECA2 => qBind fun rPsA2 hRPsA2 =>
    qBind fun rPlA2 hRPlA2 => qSB fun _ => qBind fun out2 hOut2 => ?_
  apply hQ2
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  have eSt : st1 = st2 := hSt1.trans hSt2.symm; clear hSt1 hSt2; subst st2
  have e1 : rCtl1.2 = rCtl2.2 := by rw [hRCtl1, hRCtl2]; exact stepCdcL2p_out_moore _ _ _
  have e2 : rPsh1.2 = rPsh2.2 := by rw [hRPsh1, hRPsh2]; exact stepCdcL2pVec4_out_moore ..
  have e3 : rPul1.2 = rPul2.2 := by rw [hRPul1, hRPul2]; exact stepCdcL2pVec4_out_moore ..
  have e4 : rEvS1.2 = rEvS2.2 := by rw [hREvS1, hREvS2]; exact stepCdcL2p_out_moore _ _ _
  have e5 : rEvC1.2 = rEvC2.2 := by rw [hREvC1, hREvC2]; exact stepCdcL2p_out_moore _ _ _
  have e6 : rFcl1.2 = rFcl2.2 := by rw [hRFcl1, hRFcl2]; exact stepCdcL2p_out_moore _ _ _
  have e7 : rESA1.2 = rESA2.2 := by rw [hRESA1, hRESA2]; exact stepCdcL2pVec4_out_moore ..
  have e8 : rECA1.2 = rECA2.2 := by rw [hRECA1, hRECA2]; exact stepCdcL2pVec4_out_moore ..
  have e9 : rPsA1.2 = rPsA2.2 := by rw [hRPsA1, hRPsA2]; exact stepCdcL2pVec4_out_moore ..
  have e10 : rPlA1.2 = rPlA2.2 := by rw [hRPlA1, hRPlA2]; exact stepCdcL2pVec4_out_moore ..
  rw [hOut1, hOut2]
  change (rCtl1.2.1, rPsh1.2, rPul1.2, rEvS1.2.1, rEvC1.2.1, rFcl1.2.1,
    rESA1.2, rECA1.2, rPsA1.2, rPlA1.2, ()) =
    (rCtl2.2.1, rPsh2.2, rPul2.2, rEvS2.2.1, rEvC2.2.1, rFcl2.2.1,
    rESA2.2, rECA2.2, rPsA2.2, rPlA2.2, ())
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

private theorem stepCoreSliceFn_enSync_moore (inp : CoreSliceIn.qtype.interp) :
    (evalQFns stepCoreSliceFn inp).2.2.2.2.1.2.2.2.2.2.2.1 = qget(inp.pcGlueSt.en_sync) := by
  dsimp only [evalQFns, stepCoreSliceFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoreSliceOut.qtype.interp =>
    res.2.2.2.2.1.2.2.2.2.2.2.1 = qget(inp.pcGlueSt.en_sync))
  intro Q hQ
  refine qLet fun pcSt hPcSt => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pcIn _ => qLet fun pcTup hPcTup => qSL fun _ => qSnd fun pcOut hPcOut =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change qget(pcOut.en_sync) = qget(inp.pcGlueSt.en_sync)
  rw [hPcOut, hPcTup, hPcSt]
  rfl

private theorem stepCoresAndGlue4Fn_enSync_zero (inp : CoresAndGlue4In.qtype.interp)
    (hEn : ∀ j : Fin 4,
      pcEnSync (qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1) :
    (evalQFns stepCoresAndGlue4Fn inp).2.2.2.1 = 0#4 := by
  dsimp only [evalQFns, stepCoresAndGlue4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoresAndGlue4Out.qtype.interp => res.2.2.2.1 = 0#4)
  intro Q hQ
  refine qBind fun s0 hS0 => qBind fun s1 hS1 => qBind fun s2 hS2 => qBind fun s3 hS3 =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun p0 hP0 => qLet fun p1 hP1 => qLet fun p2 hP2 => qLet fun p3 hP3 =>
    qBind fun out hOut => ?_
  apply hQ
  have hEnK : ∀ (k : Fin 4) (s : CoreSliceOut.qtype.interp),
      s = (QEExpr.bind "anf_arg" (mkCoreSliceIn k.val (.var inp)) fun a =>
        .ret (.call (stepCoreSliceFn QType.interp QType.interpFn).interp (.var a))).interp →
      qget(s.pcGlueOut.en_sync) = 0#1 := by
    intro k s hS
    rw [hS]; dsimp only [QEExpr.interp, QExpr.interp]
    have hM := stepCoreSliceFn_enSync_moore
      (mkCoreSliceIn (var := QType.interp) (fn := QType.interpFn) k.val (.var inp)).interp
    refine hM.trans ?_
    dsimp only [mkCoreSliceIn]
    generalize CoreSliceIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    change pcEnSync (qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype)
      (BitVec.ofNat 2 k.val).toNat) = 0#1
    have hMod : (BitVec.ofNat 2 k.val).toNat = k.val := by simp
    rw [hMod]; exact hEn k
  have e0 : qget(p0.en_sync) = 0#1 := by rw [hP0]; exact hEnK 0 s0 hS0
  have e1 : qget(p1.en_sync) = 0#1 := by rw [hP1]; exact hEnK 1 s1 hS1
  have e2 : qget(p2.en_sync) = 0#1 := by rw [hP2]; exact hEnK 2 s2 hS2
  have e3 : qget(p3.en_sync) = 0#1 := by rw [hP3]; exact hEnK 3 s3 hS3
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize CoresAndGlue4Out.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change qCat qget(p3.en_sync) (qCat qget(p2.en_sync) (qCat qget(p1.en_sync) qget(p0.en_sync))) =
    0#4
  rw [e0, e1, e2, e3]; rfl

private theorem sharedAclkGlue_disabled_fifo_outs (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp)
    (hRstN : qget(inp.reset_n) = 1#1)
    (hARst : qget(st.hostSync.a_restart) = 0#4)
    (hEn : qget(inp.en_sync) = 0#4)
    (hPsh : qget(inp.push_sync) = 0#4) (hPshA : qget(inp.push_alias_sync) = 0#4)
    (hPul : qget(inp.pull_sync) = 0#4) (hPulA : qget(inp.pull_alias_sync) = 0#4)
    (hClr : qget(inp.do_fifo_clr_aclk) = 0#1) :
    (qSharedAclkGlue.stepFn st inp).2.2.2.2.1 = 0#4 ∧
    (qSharedAclkGlue.stepFn st inp).2.2.2.2.2.2.2.2.1 = 0#4 ∧
    (qSharedAclkGlue.stepFn st inp).2.2.2.2.2.2.2.2.2.1 = 0#4 := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp =>
    res.2.2.2.2.1 = 0#4 ∧ res.2.2.2.2.2.2.2.2.1 = 0#4 ∧ res.2.2.2.2.2.2.2.2.2.1 = 0#4)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun hsTup hHsTup => qSL fun _ => qSnd fun hs hHs =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun fifoIn hFifoIn => qLet fun rFifo hRFifo =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun fifoRst hFifoRst => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hHub : qget(rFifo.regfifo_we) = 0#4 ∧ qget(rFifo.regfifo_re) = 0#4 := by
    have hF : FifoHubOut.ofQ rFifo =
        FifoHubOut.ofQ (evalQFns qFifoHub.body (FifoHubIn.ofQ fifoIn).toQ) := by
      rw [hRFifo, FifoHubIn.toQ_ofQ]; rfl
    have hDis := fifoHub_disabled_no_ops (FifoHubIn.ofQ fifoIn)
      (by change qget(fifoIn.en_sync) = 0#4; rw [hFifoIn]; exact hEn)
      (by change qget(fifoIn.push_sync) = 0#4; rw [hFifoIn]; exact hPsh)
      (by change qget(fifoIn.push_alias_sync) = 0#4; rw [hFifoIn]; exact hPshA)
      (by change qget(fifoIn.pull_sync) = 0#4; rw [hFifoIn]; exact hPul)
      (by change qget(fifoIn.pull_alias_sync) = 0#4; rw [hFifoIn]; exact hPulA)
    exact ⟨by change (FifoHubOut.ofQ rFifo).regfifo_we = 0#4; rw [hF]; exact hDis.1,
           by change (FifoHubOut.ofQ rFifo).regfifo_re = 0#4; rw [hF]; exact hDis.2⟩
  have hHsARst : qget(hs.a_restart) = 0#4 := by
    rw [hHs, hHsTup]; exact hARst
  have hFRst : fifoRst = 0#4 := by
    have hEq : fifoRst =
        (if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0xf#4
         else if qget(inp.cmatpg) != 0#1 then 0x0#4
         else ((if qget(inp.do_fifo_clr_aclk) != 0#1 then qget(hs.fifo_to_reset_aclk) else 0x0#4)
               ||| qget(hs.a_restart))) := hFifoRst
    rw [hEq, hRstN, hClr, hHsARst]
    rcases bv1_cases qget(inp.cmatpg) with h0 | h1
    · rw [h0]
      simp only [show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
        show ((0#1 : BitVec 1) != 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [h1]
      simp only [show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl,
        show ((1#1 : BitVec 1) != 0#1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize SharedAclkGlueOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨hFRst, hHub.1, hHub.2⟩

private theorem stepFifos4Fn_idle_ops (inp : Fifos4In.qtype.interp)
    (hRst : qget(inp.fifo_reset) = 0#4)
    (hWe : qget(inp.regfifo_we) = 0#4)
    (hRe : qget(inp.regfifo_re) = 0#4)
    (k : Fin 4) :
    let stK := RegFifoState.ofQ (qget(inp.states).getD (QType.default RegFifoState.qtype) k.val)
    let wdK := qget(inp.regfifo_wdata).getD 0#32 k.val
    let nxt := RegFifoState.ofQ
      ((evalQFns stepFifos4Fn inp).getD (QType.default RegFifoState.qtype) k.val)
    nxt = if qget(inp.tick_aclk) != 0#1 then
      RegFifoState.ofQ (qRegFifo.stepFn stK.toQ
        ({ reset := 0#1, wdata := wdK, we := 0#1, re := 0#1 } : RegFifoIn).toQ).1
    else stK := by
  dsimp only [evalQFns, stepFifos4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.array RegFifoState.qtype 4).interp =>
    let stK := RegFifoState.ofQ (qget(inp.states).getD (QType.default RegFifoState.qtype) k.val)
    let wdK := qget(inp.regfifo_wdata).getD 0#32 k.val
    let nxt := RegFifoState.ofQ (res.getD (QType.default RegFifoState.qtype) k.val)
    nxt = if qget(inp.tick_aclk) != 0#1 then
      RegFifoState.ofQ (qRegFifo.stepFn stK.toQ
        ({ reset := 0#1, wdata := wdK, we := 0#1, re := 0#1 } : RegFifoIn).toQ).1
    else stK)
  intro Q hQ
  refine qLet fun tk hTk =>
    qBind fun i0 hI0 => qBind fun i1 hI1 => qBind fun i2 hI2 => qBind fun i3 hI3 =>
    qLet fun t0 hT0 => qFst fun r0 hR0 =>
    qLet fun t1 hT1 => qFst fun r1 hR1 =>
    qLet fun t2 hT2 => qFst fun r2 hR2 =>
    qLet fun t3 hT3 => qFst fun r3 hR3 => ?_
  apply hQ
  have hTk' : tk = qget(inp.tick_aclk) := hTk; clear hTk; subst tk
  have hI0' : i0 = (0#1, qget(inp.regfifo_wdata).getD 0#32 0, 0#1, 0#1, ()) := by
    rw [hI0]; change (qget(inp.fifo_reset).extractLsb' 0 1, _,
      qget(inp.regfifo_we).extractLsb' 0 1, qget(inp.regfifo_re).extractLsb' 0 1, ()) = _
    rw [hRst, hWe, hRe]; rfl
  have hI1' : i1 = (0#1, qget(inp.regfifo_wdata).getD 0#32 1, 0#1, 0#1, ()) := by
    rw [hI1]; change (qget(inp.fifo_reset).extractLsb' 1 1, _,
      qget(inp.regfifo_we).extractLsb' 1 1, qget(inp.regfifo_re).extractLsb' 1 1, ()) = _
    rw [hRst, hWe, hRe]; rfl
  have hI2' : i2 = (0#1, qget(inp.regfifo_wdata).getD 0#32 2, 0#1, 0#1, ()) := by
    rw [hI2]; change (qget(inp.fifo_reset).extractLsb' 2 1, _,
      qget(inp.regfifo_we).extractLsb' 2 1, qget(inp.regfifo_re).extractLsb' 2 1, ()) = _
    rw [hRst, hWe, hRe]; rfl
  have hI3' : i3 = (0#1, qget(inp.regfifo_wdata).getD 0#32 3, 0#1, 0#1, ()) := by
    rw [hI3]; change (qget(inp.fifo_reset).extractLsb' 3 1, _,
      qget(inp.regfifo_we).extractLsb' 3 1, qget(inp.regfifo_re).extractLsb' 3 1, ()) = _
    rw [hRst, hWe, hRe]; rfl
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change RegFifoState.ofQ (if qget(inp.tick_aclk) != 0#1 then r0 else _) = _
    cases (qget(inp.tick_aclk) != 0#1)
    · rfl
    · simp only [↓reduceIte]; rw [hR0, hT0, hI0', RegFifoState.toQ_ofQ]; rfl
  | 1, _ =>
    change RegFifoState.ofQ (if qget(inp.tick_aclk) != 0#1 then r1 else _) = _
    cases (qget(inp.tick_aclk) != 0#1)
    · rfl
    · simp only [↓reduceIte]; rw [hR1, hT1, hI1', RegFifoState.toQ_ofQ]; rfl
  | 2, _ =>
    change RegFifoState.ofQ (if qget(inp.tick_aclk) != 0#1 then r2 else _) = _
    cases (qget(inp.tick_aclk) != 0#1)
    · rfl
    · simp only [↓reduceIte]; rw [hR2, hT2, hI2', RegFifoState.toQ_ofQ]; rfl
  | 3, _ =>
    change RegFifoState.ofQ (if qget(inp.tick_aclk) != 0#1 then r3 else _) = _
    cases (qget(inp.tick_aclk) != 0#1)
    · rfl
    · simp only [↓reduceIte]; rw [hR3, hT3, hI3', RegFifoState.toQ_ofQ]; rfl

/-- **Disabled-Core FIFO Isolation Projection on `qBioBdmaOf` (`<= std3`):**
When all 4 cores are disabled (`en_sync[0..3] = 0#1`), host FIFO CDC pulses are quiescent,
`reset_n = 1#1`, and `a_restart = 0#4`, FIFO `k` steps with `(reset = 0, we = 0, re = 0)`
(or holds when `tick_aclk = 0`) regardless of all 4 cores' `qPicoRv32` states! -/
theorem stepBioBdmaOf_disabled_fifo_proj
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (k : Fin 4)
    (hEn : ∀ j : Fin 4, (bioStatePerCoreGlue st j).en_sync = 0#1)
    (hHostCdc : BioHostFifoCdcQuiescent qget(st.cdcL2pBank))
    (hRstN : qget(inp.func.reset_n) = 1#1)
    (hARst : qget(st.sharedAclkGlue.hostSync.a_restart) = 0#4) :
    let stNext := ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).1
    ∃ wd : BitVec 32,
      bioStateFifo stNext k =
        if qget(inp.ticks.tick_aclk) != 0#1 then
          RegFifoState.ofQ (qRegFifo.stepFn (bioStateFifo st k).toQ
            ({ reset := 0#1, wdata := wd, we := 0#1, re := 0#1 } : RegFifoIn).toQ).1
        else bioStateFifo st k := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    ∃ wd : BitVec 32,
      bioStateFifo res.1 k =
        if qget(inp.ticks.tick_aclk) != 0#1 then
          RegFifoState.ofQ (qRegFifo.stepFn (bioStateFifo st k).toQ
            ({ reset := 0#1, wdata := wd, we := 0#1, re := 0#1 } : RegFifoIn).toQ).1
        else bioStateFifo st k)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN' => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun l2pIn _ => qLet fun l2pTup hL2pTup => qSL fun _ => qSnd fun l2pOut hL2pOut =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qBind fun shIn hShIn => qLet fun shTup hShTup =>
    qSL fun _ => qSnd fun shOut hShOut => qSL fun _ =>
    qBind fun fifosNext hFifosNext =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hTks' : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hTkA' : tkA = qget(inp.ticks.tick_aclk) := hTkA; clear hTkA; subst tkA
  have hRstN1 : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  have hL2pEq : l2pOut = (qCdcL2pBank.stepFn qget(st.cdcL2pBank)
      (QType.default CdcL2pBankIn.qtype)).2 := by
    rw [hL2pOut, hL2pTup]; exact cdcL2pBank_out_moore _ _ _
  have hEnAll : qget(coresOut.en_sync) = 0#4 := by
    rw [hCoresOut]
    apply qPeel (fun r : CoresAndGlue4Out.qtype.interp => qget(r.en_sync) = 0#4)
    intro Q' hQ'
    refine qBind fun cIn hCIn => ?_
    apply hQ'
    refine stepCoresAndGlue4Fn_enSync_zero cIn fun j => ?_
    have hPc : qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
      rw [hCIn]
      generalize CoresAndGlue4In.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, ⟨⟩⟩
      rfl
    rw [hPc]; exact hEn j
  have hShInF :
      qget(shIn.reset_n) = 1#1 ∧ qget(shIn.en_sync) = 0#4 ∧
      qget(shIn.push_sync) = 0#4 ∧ qget(shIn.push_alias_sync) = 0#4 ∧
      qget(shIn.pull_sync) = 0#4 ∧ qget(shIn.pull_alias_sync) = 0#4 ∧
      qget(shIn.do_fifo_clr_aclk) = 0#1 := by
    rw [hShIn]
    generalize SharedAclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, hEnAll,
      by change qget(l2pOut.push_sync) = 0#4; rw [hL2pEq]; exact hHostCdc.1,
      by change qget(l2pOut.push_alias_sync) = 0#4; rw [hL2pEq]; exact hHostCdc.2.1,
      by change qget(l2pOut.pull_sync) = 0#4; rw [hL2pEq]; exact hHostCdc.2.2.1,
      by change qget(l2pOut.pull_alias_sync) = 0#4; rw [hL2pEq]; exact hHostCdc.2.2.2.1,
      by change qget(l2pOut.do_fifo_clr_aclk) = 0#1; rw [hL2pEq]; exact hHostCdc.2.2.2.2⟩
  have hShO := sharedAclkGlue_disabled_fifo_outs qget(st.sharedAclkGlue) shIn
    hShInF.1 hARst hShInF.2.1 hShInF.2.2.1 hShInF.2.2.2.1 hShInF.2.2.2.2.1
    hShInF.2.2.2.2.2.1 hShInF.2.2.2.2.2.2
  have hShOEq : shOut = (qSharedAclkGlue.stepFn qget(st.sharedAclkGlue) shIn).2 := by
    rw [hShOut, hShTup]; rfl
  rw [← hShOEq] at hShO
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  refine ⟨qget(shOut.regfifo_wdata).getD 0#32 k.val, ?_⟩
  change RegFifoState.ofQ (fifosNext.getD (QType.default RegFifoState.qtype) k.val) = _
  rw [hFifosNext]
  apply qPeel (fun r : (QType.array RegFifoState.qtype 4).interp =>
    RegFifoState.ofQ (r.getD (QType.default RegFifoState.qtype) k.val) = _)
  intro Q' hQ'
  refine qBind fun fIn hFIn => ?_
  apply hQ'
  have hFInF : qget(fIn.tick_aclk) = qget(inp.ticks.tick_aclk) ∧
      qget(fIn.fifo_reset) = 0#4 ∧ qget(fIn.regfifo_we) = 0#4 ∧ qget(fIn.regfifo_re) = 0#4 ∧
      qget(fIn.regfifo_wdata) = qget(shOut.regfifo_wdata) ∧
      qget(fIn.states) = qget(st.fifos) := by
    rw [hFIn]; exact ⟨rfl, hShO.1, hShO.2.1, hShO.2.2, rfl, rfl⟩
  have hStep := stepFifos4Fn_idle_ops fIn hFInF.2.1 hFInF.2.2.1 hFInF.2.2.2.1 k
  dsimp only at hStep
  rw [hFInF.1, hFInF.2.2.2.2.1, hFInF.2.2.2.2.2] at hStep
  exact hStep

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
