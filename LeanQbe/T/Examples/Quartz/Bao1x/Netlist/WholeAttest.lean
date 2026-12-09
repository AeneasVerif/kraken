/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CellLibAudit
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

/-!
# Baochip-1x Top-Level Auditor Specification & Silicon Correctness Certificate (`WholeAttest`)

Pure, self-contained auditor-facing specification (`<= std3`, zero wire-format or solver
plumbing; all Layer-4 witness stitching lives in [`Layer4Bridge.lean`](Layer4Bridge.lean)):
1. **`Baochip1xWholeShardPlan` & `CellLibAuditBundle`:** Exact `52`-shard accounting (`11,548`
   physical FFs + `2,319` connected POs) and all `13` kernel-checked `CellLibAudit` TCB theorems
   (`6` pinned SHA-256 artifact digests, `114` `tsmcLib` + `12` wrappers, and `8` truth tables).
2. **`FrontEndLowering`:** Single front-end lowering boundary connecting the taped-out `cram_axi`
   transition function `netStep` (`11,548` FF) and unified miter `fullMiter` to
   `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit`.
3. **`Baochip1xSiliconCert` & `baochip1xSiliconCert_of_singleStep`:** Unites hardware TCB,
   zero-padding `11,548`-FF state schema, kernel-verified `BijectiveRMap`, multi-cycle
   `TraceEquiv` (all `5` clock domains + functional `qBaochip1x`), `1,248`-FF SRAM ATPG erasure,
   `412`-FF `DebugAclk` decoupling, and end-to-end `11,548`-FF Netlist → `Rv32Trace` refinement.
-/

set_option autoImplicit false

namespace WholeAttest

open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open StdCells51 StdCellsSeq CellLibAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

/-! ## 1. Canonical `52`-Shard Plan & `CellLibAudit` `13`-Theorem TCB Bundle -/

@[expose] public section

/-- Exact accounting of the `52` positive zero-CLI shards covering 100% of Baochip-1x
(`11,548` physical FFs + `2,319` connected POs). -/
structure Baochip1xWholeShardPlan where
  nonMul1FfShards   : Nat := 31
  nonMul1FfCount    : Nat := 11416
  connectedPoShards : Nat := 16
  connectedPoCount  : Nat := 2319
  mul1ShellShards   : Nat := 1
  mul1FfCount       : Nat := 132
  mul1AriscaLanes   : Nat := 4
  cecFdTotalShards  : Nat := 48
  totalShards       : Nat := 52
  totalFlops        : Nat := 11548
  deriving DecidableEq, Repr

def canonicalWholeShardPlan : Baochip1xWholeShardPlan := {}

/-- Kernel-checked accounting of the `52`-shard zero-CLI whole-chip plan (`<= std3`). -/
theorem canonicalWholeShardPlan_valid :
    canonicalWholeShardPlan.nonMul1FfShards + canonicalWholeShardPlan.connectedPoShards +
      canonicalWholeShardPlan.mul1ShellShards = canonicalWholeShardPlan.cecFdTotalShards ∧
    canonicalWholeShardPlan.cecFdTotalShards + canonicalWholeShardPlan.mul1AriscaLanes =
      canonicalWholeShardPlan.totalShards ∧
    canonicalWholeShardPlan.nonMul1FfCount + canonicalWholeShardPlan.mul1FfCount =
      canonicalWholeShardPlan.totalFlops ∧
    canonicalWholeShardPlan.totalShards = 52 ∧
    canonicalWholeShardPlan.totalFlops = 11548 ∧
    canonicalWholeShardPlan.connectedPoCount = 2319 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Transparently project the proposition proved by an audited `CellLibAudit` theorem. -/
abbrev PropOf {P : Prop} (_ : P) : Prop := P

/-- All `13` kernel-checked `CellLibAudit` TCB theorems (`6` pinned SHA-256 digests, `114`
`tsmcLib` + `12` wrappers inventory, uniqueness, combinational well-formedness, and all `8`
primitive & wrapper truth tables) bundled for direct auditor inspection. -/
structure CellLibAuditBundle : Prop where
  digests_pinned : PropOf canonicalArtifacts_matches_cellLibAudit ∧
    pinnedArtifactDigests.all (fun p => isHex64 p.2) = true
  inventory_ok   : PropOf cell_inventory_accounting
  names_nodup    : PropOf tsmcEntries_names_nodup
  stdCells51_wf  : PropOf stdCells51_all_wf
  seq_categories : PropOf stdCellsSeqPrim_category_counts
  comb_gates_tt  : PropOf stdCells51_key_gates_truth_table
  cklnqd_tt      : PropOf cklnqd_icg_truth_table
  sdfqd_tt       : PropOf sdfqd_scan_truth_table
  sdfkcsnd_tt    : PropOf sdfkcsnd_wrapper_truth_table
  mb2_daisy_tt   : PropOf mb2_daisy_chain_truth_table
  mb_cdn_tt      : PropOf mb_cdn_async_vs_vendor_sync
  sdfsnq_tt      : PropOf sdfsnqoppsbd_async_set_truth_table
  sdfnd_tt       : PropOf sdfnd_negedge_truth_table

/-! ## 2. Single Front-End Lowering Boundary (`FrontEndLowering`) -/

/-- **Front-End Lowering Boundary (`FrontEndLowering`):**
Single front-end contract connecting the taped-out `cram_axi` gate-level transition function
`netStep` (`11,548` FF) and unified single-step miter `fullMiter` to
`SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit` for a register map `rmap`
(`BijectiveRMap 11548 rmap` is NOT assumed here — it is proved independently in Lean's kernel via
`PackedPerm16k.bijectiveRMap_of_checkedPerm`). -/
structure FrontEndLowering (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size) where
  netStep :
    BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
    BitVec Baochip1xState.size × BitVec Baochip1xOut.size
  invBit    : Fin Baochip1xState.size → Bool
  fullMiter : CecMiter
  miter_implies_step :
    MiterEquiv fullMiter → SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit

/-! ## 3. Single Comprehensive Top-Level Certificate (`Baochip1xSiliconCert`) -/

/-- **Top-Level Baochip-1x Silicon Correctness Certificate (`Baochip1xSiliconCert`):**
Auditor-facing guarantees from taped-out `vex-redacted-clean.v` (`11,548` FF) to RV32IMAC
execution (`Rv32Trace`), organized section-by-section for hardware, DFT/debug, and ISA auditors
(`0` external CLI binaries, `<= std3`). -/
structure Baochip1xSiliconCert
    (netStep :
      BitVec Baochip1xState.size → BitVec Baochip1xSiliconWrapIn.size →
      BitVec Baochip1xState.size × BitVec Baochip1xOut.size)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop where
  -- Hardware TCB, Assumptions & Zero-Padding 11,548-FF State Schema
  cellLibAudit : CellLibAuditBundle
  assumptionsValid : PropOf canonicalAssumptions_and_caveats_valid
  shardPlanValid :
    canonicalWholeShardPlan.cecFdTotalShards = 48 ∧ canonicalWholeShardPlan.mul1AriscaLanes = 4 ∧
    canonicalWholeShardPlan.totalShards = 52 ∧ canonicalWholeShardPlan.totalFlops = 11548 ∧
    canonicalWholeShardPlan.connectedPoCount = 2319
  stateSchemaNoPadding :
    Baochip1xState.size = 11548 ∧ Baochip1xState.hasNoPadding = true ∧
    VexCoreState.size + VexCacheSramsState.size + CramAxiSoc.CramAxiSocState.size = 11548
  bijectiveRMap : Nonempty (BijectiveRMap Baochip1xState.size rmap)
  -- Cycle-Accurate Gate-Level ↔ Quartz Equivalence (All 5 Clock Domains & Functional Mode)
  singleStepEquiv : SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit
  siliconWrapTraceEquiv :
    TraceEquiv qBaochip1xSiliconWrap netStep rmap invBit ∧
    ∀ a0 : BitVec Baochip1xState.size, ∃ q0 : Baochip1xState.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp) (t : Nat),
        StatesRelated rmap invBit (qBaochip1xSiliconWrap.stateAt q0 inputs t)
          (netStateAt netStep a0 (fun k => Baochip1xSiliconWrapIn.pack (inputs k)) t) ∧
        Baochip1xOut.pack (qBaochip1xSiliconWrap.outAt q0 inputs t) =
          netOutAt netStep a0 (fun k => Baochip1xSiliconWrapIn.pack (inputs k)) t
  functionalTraceEquiv :
    ∀ a0 : BitVec Baochip1xState.size, ∃ q0 : Baochip1xState.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (funcInputs : Nat → Baochip1xIn.interp) (t : Nat),
        let wInputs := wrapFunctionalInputs funcInputs
        StatesRelated rmap invBit (qBaochip1x.stateAt q0 funcInputs t)
          (netStateAt netStep a0 (fun k => Baochip1xSiliconWrapIn.pack (wInputs k)) t) ∧
        Baochip1xOut.pack (qBaochip1x.outAt q0 funcInputs t) =
          netOutAt netStep a0 (fun k => Baochip1xSiliconWrapIn.pack (wInputs k)) t
  -- DFT (1,248-FF SRAM ATPG) & Debug (412-FF DebugAclk) Isolation
  atpgObsErasure :
    ∀ (g : Arch.Soc.SramWrappers.SramGeom) (modName : String)
      (obs1 obs2 : (Arch.Soc.SramWrappers.RamObsState g.dataW).interp)
      (tickRdClkNeg wrClk rdClk : BitVec 1) (cmd : (Ram1w1rsCmd g.addrW g.dataW g.maskW).interp)
      (sramTrm : BitVec 3) (rbsA rbsB : (Arch.Soc.SramWrappers.RbsPort g.addrW g.dataW).interp)
      (rbsRamTrm : BitVec 16) (bbOutQa : BitVec g.dataW),
      let inp : (Arch.Soc.SramWrappers.RamIn g).interp :=
        (tickRdClkNeg, wrClk, rdClk, cmd, sramTrm, rbsA, rbsB, rbsRamTrm, 0#1, 0#1, bbOutQa, ())
      ((Arch.Soc.SramWrappers.qRam1w1rs g modName).stepFn obs1 inp).2 =
        ((Arch.Soc.SramWrappers.qRam1w1rs g modName).stepFn obs2 inp).2
  debugDecoupling :
    ∀ (st : VexCoreState.interp) (inp : VexCoreIn.interp)
      (_hIdle : Verify.Specs.DebugSpecs.DebugAclkIdle st.2.1) (_hTickAclk : inp.1.2.2.1 = 1#1)
      (_hFccQuiescent : st.2.2.1.2.1.1 = st.2.1.2.2.1.1.1)
      (_hNoEbreak :
        let dbgMoore := combEval Arch.VexRiscv.Debug.debugAclkMooreOut st.2.1
        let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := inp
        (combEval stepCpuAclk
          (st.1, (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            st.2.2.2.1.1, ()))).2.2.1.2.1.1 = 0#1),
      Verify.Specs.DebugSpecs.DebugAclkIdle (qVexRiscvCore.stepFn st inp).1.2.1
  -- End-to-End Whole-Chip Silicon Netlist → RV32IMAC Architectural Refinement
  wholeChipNetlistRefinesRv32 :
    ∀ (caveats : AuditCaveats) (mem : PhysMem)
      (q0 : Baochip1xState.interp) (a0 : BitVec Baochip1xState.size),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → CacheRams16),
        baochip1xInvBundle.holds (q0, ramTrace 0) → Baochip1xAuxInv (q0, ramTrace 0) →
        caveats.holds → ∀ (k : Nat),
          NetlistWithRamsRun netStep feedRamsToBaochip1x projCmdsFromBaochip1xOut
            a0 inputs ramTrace k →
          (∀ t : Nat, t < k →
            let effIn := fun j => feedRamsToBaochip1x (ramTrace j) (inputs j)
            Baochip1xCommitEnv (qBaochip1xSiliconWrap.stateAt q0 effIn t, ramTrace t) (inputs t)) →
          let effIn := fun j => feedRamsToBaochip1x (ramTrace j) (inputs j)
          let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
          let aK := netStateAt netStep a0 (fun j => Baochip1xSiliconWrapIn.pack (effIn j)) k
          StatesRelated rmap invBit qK aK ∧ baochip1xInvBundle.holds (qK, ramTrace k) ∧
          Baochip1xAuxInv (qK, ramTrace k) ∧
          ∃ evs : List Rv32Event, evs.length = k ∧
            Rv32Trace caveats evs (absIsa q0.1.1 mem) (absIsa qK.1.1 mem)
  rv32RefinementHook :
    ∀ {feedRams : CacheRams16 → Baochip1xSiliconWrapIn.interp → Baochip1xSiliconWrapIn.interp}
      {projCmds : Baochip1xOut.interp → CacheRams16Cmd}
      {coreInv : CoreInvBundle (CoreWithRams Baochip1xState.interp)}
      {debugIdle : CoreWithRams Baochip1xState.interp → Prop}
      {busEnvOk : CoreWithRams Baochip1xState.interp → Baochip1xSiliconWrapIn.interp → Prop}
      {caveats : AuditCaveats} {absIsa : CoreWithRams Baochip1xState.interp → ArchState},
      CoreRefinesRv32 qBaochip1xSiliconWrap.stepFn feedRams projCmds
        coreInv debugIdle busEnvOk caveats absIsa →
      ∀ (q0 : Baochip1xState.interp) (a0 : BitVec Baochip1xState.size),
        StatesRelated rmap invBit q0 a0 →
        ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → CacheRams16),
          coreInv.holds (q0, ramTrace 0) → debugIdle (q0, ramTrace 0) → caveats.holds →
          ∀ (k : Nat), NetlistWithRamsRun netStep feedRams projCmds a0 inputs ramTrace k →
            (∀ t < k,
              let effIn := fun j => feedRams (ramTrace j) (inputs j)
              busEnvOk (qBaochip1xSiliconWrap.stateAt q0 effIn t, ramTrace t) (inputs t)) →
            let effIn := fun j => feedRams (ramTrace j) (inputs j)
            let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
            let aK := netStateAt netStep a0 (fun j => Baochip1xSiliconWrapIn.pack (effIn j)) k
            StatesRelated rmap invBit qK aK ∧ coreInv.holds (qK, ramTrace k) ∧
            debugIdle (qK, ramTrace k) ∧
            ∃ evs : List Rv32Event, evs.length = k ∧
              Rv32Trace caveats evs (absIsa (q0, ramTrace 0)) (absIsa (qK, ramTrace k))

end

/-! ## 4. Main Auditor-Facing Construction Theorems (`<= std3`) -/

public section

theorem canonical_cellLibAuditBundle : CellLibAuditBundle where
  digests_pinned := ⟨canonicalArtifacts_matches_cellLibAudit, pinnedArtifactDigests_wellFormed.2⟩
  inventory_ok   := cell_inventory_accounting
  names_nodup    := tsmcEntries_names_nodup
  stdCells51_wf  := stdCells51_all_wf
  seq_categories := stdCellsSeqPrim_category_counts
  comb_gates_tt  := stdCells51_key_gates_truth_table
  cklnqd_tt      := cklnqd_icg_truth_table
  sdfqd_tt       := sdfqd_scan_truth_table
  sdfkcsnd_tt    := sdfkcsnd_wrapper_truth_table
  mb2_daisy_tt   := mb2_daisy_chain_truth_table
  mb_cdn_tt      := mb_cdn_async_vs_vendor_sync
  sdfsnq_tt      := sdfsnqoppsbd_async_set_truth_table
  sdfnd_tt       := sdfnd_negedge_truth_table

/-- Construct **`Baochip1xSiliconCert`** directly from `FrontEndLowering`, kernel-checked
`BijectiveRMap 11548`, and `SingleStepEquiv` (`<= std3`). -/
theorem baochip1xSiliconCert_of_singleStep
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (hBij : BijectiveRMap Baochip1xState.size rmap) (lo : FrontEndLowering rmap)
    (hStep : SingleStepEquiv qBaochip1xSiliconWrap lo.netStep rmap lo.invBit) :
    Baochip1xSiliconCert lo.netStep rmap lo.invBit := by
  have hWrapTe := qBaochip1xSiliconWrap_traceEquiv_of_singleStep lo.netStep hBij lo.invBit hStep
  refine
    { cellLibAudit := canonical_cellLibAuditBundle
    , assumptionsValid := canonicalAssumptions_and_caveats_valid
    , shardPlanValid := ⟨rfl, rfl, rfl, rfl, rfl⟩
    , stateSchemaNoPadding := ⟨baochip1x_state_hasNoPadding.1, baochip1x_state_hasNoPadding.2,
        by have h := baochip1x_exact_11548_flops; omega⟩
    , bijectiveRMap := ⟨hBij⟩
    , singleStepEquiv := hStep
    , siliconWrapTraceEquiv := hWrapTe
    , functionalTraceEquiv := qBaochip1x_functional_traceEquiv lo.netStep hBij lo.invBit hStep
    , atpgObsErasure := qBaochip1x_sram_wrappers_obs_irrelevant
    , debugDecoupling := fun st inp hIdle hTick hFcc hNoEb =>
        (qVexRiscvCore_debugIdle_decouples_cpu st inp hIdle hTick hFcc hNoEb).1
    , wholeChipNetlistRefinesRv32 :=
        baochip1x_netlistTrace_refines_rv32_of_dispatch lo.netStep hBij lo.invBit hStep
    , rv32RefinementHook := fun hRef q0 a0 hInit inputs ramTrace hInv hDbg hCav k hRun hBus =>
        netlistTrace_refines_rv32_of_traceEquiv qBaochip1xSiliconWrap lo.netStep rmap lo.invBit
          hWrapTe.1 hRef q0 a0 hInit inputs ramTrace hInv hDbg hCav k hRun hBus }

/-- info: 'WholeAttest.canonical_cellLibAuditBundle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms canonical_cellLibAuditBundle

/-- info: 'WholeAttest.baochip1xSiliconCert_of_singleStep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xSiliconCert_of_singleStep

end

end WholeAttest
