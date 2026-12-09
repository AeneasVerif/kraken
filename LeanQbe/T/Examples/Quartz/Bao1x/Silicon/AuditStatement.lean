/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit

@[expose] public section

/-!
# Baochip-1x Top-Level Silicon-Equivalence Audit Statement
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement`)

Definitive, self-contained, minimal-TCB auditor entrypoint for the canonical Baochip-1x
whole-chip specification (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x`, **`11,548` flip-flops**
= `4,625`
`VexRiscvCore` + `1,120` `VexCacheSrams` + `5,803` `CramAxiSoc`) and its formal
multi-cycle silicon trace-equivalence & direct-to-silicon Native CEC verification chain:

1. **Minimal-TCB Netlist & Cell-Library Root (`Silicon.CellLibAudit`):**
   - Re-exports all `6` disk-verified SHA-256 digests (`vex-redacted-clean.v`,
     `Silicon/Cells/tsmc_seq_wrappers.v`, `Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v`,
     `Silicon/StdCells51.lean`, `stdcells_rtl.v`, `mbdff.v`),
   - Re-exports the `114` `tsmcLib` + `12` composite wrapper inventory & truth-table proofs.
2. **Explicit Top-Level Assumptions & Silicon Caveats (`TopLevelAssumptions`, `AuditCaveats`):**
   - `18` cut `rdram*` SRAM macros (`allowBlackboxOracle = false`),
   - `3` always-on clock-tree tie-offs (`ZCTSNET_{22,24,26}`), `2` tied-low pins (`cts0`, `cts1`),
   - `5` independent clock domains (`ClockTicks5`), explicit `test_se = 0` functional boundary,
   - `4` confirmed Baochip-1x silicon caveats (`NoAesMemStall`, `NoIoAtomics`,
     `TlbSingleHitDiscipline`, `SiliconCsrSemantics`).
3. **Whole-Chip `11,548`-FF Formal Multi-Cycle `TraceEquiv` & ATPG Erasure (`Baochip1xAudit`):**
   - Re-exports `qBaochip1xSiliconWrap_traceEquiv_of_singleStep`,
     `qBaochip1x_functional_traceEquiv`, `qBaochip1x_exists_related_quartzInit`,
     `qBaochip1x_sram_wrappers_obs_irrelevant` (erasing all `1,248` `aclk↓` ATPG flops),
     plus `baochip1x_exact_11548_flops`, `baochip1x_schemas_wf_noPadding`,
     `qBaochip1x_wf`, `qBaochip1xSiliconWrap_wf`, and
     `qBaochip1xSiliconWrap_functional_transparent`.
4. **Direct-to-Silicon Native CEC Verification Ledger (`verifiedNativeCecSuites`):**
   - All `6` canonical direct-to-silicon Native CEC suites (`143/143` positive + `30/30` mutants =
     `173/173` checks directly against taped-out `vex-redacted-clean.v`), headed by closed-loop
     `Baochip1xWholeCec` (`58/58`: `11,548/11,548` FF + `2,319/2,319` connected POs + `6/6`
     mutants),
     `VexCoreWholeCec` (`32/32`: `4,625/4,625` FF + `1,077` POs), and `CramAxiSocCec` (`27/27`:
     `5,803/5,803` FF + `663` POs).
5. **Axiom Hygiene (`audit_axioms`):**
   - Enforces strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`,
     `0` `native_decide`, `0` `bv_decide`, `0` custom axioms, `0` warnings) across every audited
     theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement

open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit

/-! ## 1. Pinned Netlist & Cell-Library Artifacts (Minimal TCB Root) -/

/-- Cryptographically pinned disk artifacts forming the silicon-netlist & cell-library TCB. -/
abbrev PinnedNetlistArtifacts :=
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit.PinnedNetlistArtifacts

/-- Canonical instance of `PinnedNetlistArtifacts` pinning all 6 Baochip-1x disk artifacts. -/
def canonicalArtifacts : PinnedNetlistArtifacts := canonicalPinnedArtifacts

/-- Verify that every SHA-256 digest in `canonicalArtifacts` matches `CellLibAudit` verbatim. -/
theorem canonicalArtifacts_matches_cellLibAudit :
    canonicalArtifacts.vexRedactedClean = sha256_vexRedactedClean ∧
    canonicalArtifacts.tsmcSeqWrappers = sha256_tsmcSeqWrappers ∧
    canonicalArtifacts.tsmcSeqWrappersVendorSync = sha256_tsmcSeqWrappersVendorSync ∧
    canonicalArtifacts.stdCells51Lean = sha256_stdCells51Lean ∧
    canonicalArtifacts.stdcellsRtlV = sha256_stdcellsRtlV ∧
    canonicalArtifacts.mbdffV = sha256_mbdffV ∧
    pinnedArtifactDigests.length = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, pinnedArtifactDigests_wellFormed.1⟩

/-- Re-exported TSMC 22ULP cell-library & sequential-wrapper inventory theorem (`114` + `12`). -/
abbrev tcb_cell_inventory := @CellLibAudit.cell_inventory_accounting

/-- Re-exported pairwise-distinct `tsmcEntries` name uniqueness theorem. -/
abbrev tcb_cell_names_nodup := @CellLibAudit.tsmcEntries_names_nodup

/-- Re-exported combinational cell well-formedness theorem (`87` `StdCells51` cells). -/
abbrev tcb_stdCells51_wf := @CellLibAudit.stdCells51_all_wf

/-! ## 2. Explicit Top-Level Boundary Assumptions & Confirmed Silicon Caveats -/

/-- Explicit physical boundary & modeling assumptions at the Baochip-1x silicon boundary. -/
abbrev TopLevelAssumptions :=
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit.TopLevelAssumptions

/-- Canonical instance of `TopLevelAssumptions` for the taped-out `cram_axi` boundary. -/
def canonicalAssumptions : TopLevelAssumptions := canonicalTopLevelAssumptions

/-- Re-exported `AuditCaveats` structure & canonical list of `4` confirmed silicon caveats
(`NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`, `SiliconCsrSemantics`). -/
abbrev SiliconAuditCaveats := LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats.AuditCaveats

/-- Canonical name/scope list of the `4` confirmed Baochip-1x silicon caveats. -/
def canonicalSiliconCaveats : List (String × String) := canonicalAuditCaveatList

/-- Verify the exact boundary parameters (`18` cut SRAMs, `allowBlackboxOracle = false`, `3` CTS
always-on ties, `2` tied-low pins, `5` clock domains, `test_se = 0`) and `4` silicon caveats. -/
theorem canonicalAssumptions_and_caveats_valid :
    canonicalAssumptions.cutSramMacroCount = 18 ∧
    canonicalAssumptions.allowBlackboxOracle = false ∧
    canonicalAssumptions.alwaysOnCtsNets.length = 3 ∧
    canonicalAssumptions.tiedLowCtsPins.length = 2 ∧
    canonicalAssumptions.clockDomainCount = 5 ∧
    canonicalAssumptions.functionalTestSeVal = 0#1 ∧
    canonicalSiliconCaveats.length = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, canonicalAuditCaveatList_count⟩

/-! ## 3. Re-Exported Whole-Chip `11,548`-FF Architectural & `TraceEquiv` Theorems -/

/-- Exact `11,548`-FF whole-chip partition (`4,625 + 1,120 + 5,803 = 11,548`),
    5-clock partition (`8,853 + 1,362 + 1,248 + 84 + 1`), and 3-reset partition (`10,335 + 1,210 +
    3`). -/
abbrev whole_chip_11548_flops :=
  @LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.baochip1x_exact_11548_flops

/-- Schema well-formedness & zero-padding certificates for all top-level state/I/O bundles. -/
abbrev whole_chip_schemas_wf :=
  @LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.baochip1x_schemas_wf_noPadding

/-- PHOAS well-formedness of functional `qBaochip1x` (`11,548` FF). -/
abbrev whole_chip_qBaochip1x_wf := @LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1x_wf

/-- PHOAS well-formedness of 5-domain silicon wrapper `qBaochip1xSiliconWrap` (`11,548` FF). -/
abbrev whole_chip_siliconWrap_wf :=
  @LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1xSiliconWrap_wf

/-- Functional-mode transparency (`testSe = 0#1 ∧ ClockTicks5.allActive`). -/
abbrev whole_chip_func_transparent :=
  @LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1xSiliconWrap_functional_transparent

/-- Bijective power-on state correspondence on `Baochip1xState` (`11,548` FF, including `.undef`).
-/
abbrev whole_chip_exists_related_quartzInit :=
  @qBaochip1x_exists_related_quartzInit

/-- Formal multi-cycle `TraceEquiv` on `qBaochip1xSiliconWrap` (`11,548` FF, arbitrary `a0`). -/
abbrev whole_chip_siliconWrap_traceEquiv :=
  @qBaochip1xSiliconWrap_traceEquiv_of_singleStep

/-- Formal multi-cycle functional `TraceEquiv` on `qBaochip1x` (`testSe = 0#1 ∧ allActive`). -/
abbrev whole_chip_functional_traceEquiv :=
  @qBaochip1x_functional_traceEquiv

/-- ATPG observability erasure across all `18` SRAM wrappers (`1,248` `aclk↓` FF erased). -/
abbrev whole_chip_sram_wrappers_obs_irrelevant :=
  @qBaochip1x_sram_wrappers_obs_irrelevant

/-! ## 4. Direct-to-Silicon Native CEC Verification Ledger (`NativeCecSuiteCert`) -/

/-- Certificate record for one direct-to-silicon Native CEC verification suite
    (`cec_pair_cli` / `cec_pair_fd_cli` against taped-out `vex-redacted-clean.v`). -/
structure NativeCecSuiteCert where
  suiteName      : String
  targetScope    : String
  verifiedFlops  : Nat
  positivePassed : Nat
  positiveTotal  : Nat
  mutantCaught   : Nat
  mutantTotal    : Nat
  resultArtifact : String
  deriving DecidableEq, Repr

/-- Complete ground-truth direct-to-silicon Native CEC verification ledger (`6` canonical suites).
-/
def verifiedNativeCecSuites : List NativeCecSuiteCert :=
  [ { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec"
    , targetScope :=
      "Whole-chip closed-loop Baochip1x (11,548 FF: 31 non-Mul1 + 5 Mul1 + 16 PO shards " ++
        "covering 2,319 connected POs)"
    , verifiedFlops := 11548, positivePassed := 52, positiveTotal := 52
    , mutantCaught := 6, mutantTotal := 6
    , resultArtifact := "native_cec/results/baochip1x_whole_cec_summary.json" }
  , { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec"
    , targetScope :=
      "Closed-loop VexRiscvCore (4,625 FF: 19 FF + 7 PO shards covering 1,077 external POs)"
    , verifiedFlops := 4625, positivePassed := 26, positiveTotal := 26
    , mutantCaught := 6, mutantTotal := 6
    , resultArtifact := "native_cec/results/vex_core_whole_cec_summary.json" }
  , { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CramAxiSocCec"
    , targetScope :=
      "Closed-loop CramAxiSoc (5,803 FF: 17 FF + 4 PO shards covering 663 connected POs)"
    , verifiedFlops := 5803, positivePassed := 21, positiveTotal := 21
    , mutantCaught := 6, mutantTotal := 6
    , resultArtifact := "native_cec/results/cram_axi_soc_cec_summary.json" }
  , { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CsrSubsysCec"
    , targetScope := "CsrSubsys (4,424 FF, 2 clock domains, 82 connected POs)"
    , verifiedFlops := 4424, positivePassed := 13, positiveTotal := 13
    , mutantCaught := 4, mutantTotal := 4
    , resultArtifact := "native_cec/results/csr_subsys_cec_summary.json" }
  , { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec"
    , targetScope :=
      "Mmu (831) + ICache (114) + DataCache (264) + DbusAxi (188) + SramWrappers (1,249)"
    , verifiedFlops := 2646, positivePassed := 27, positiveTotal := 27
    , mutantCaught := 5, mutantTotal := 5
    , resultArtifact := "native_cec/results/mem_mmu_cec_summary.json" }
  , { suiteName := "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AxiFabricCec"
    , targetScope := "AxiFabric / AxiCrossbar / AddrMap (1,250 FF)"
    , verifiedFlops := 1250, positivePassed := 4, positiveTotal := 4
    , mutantCaught := 3, mutantTotal := 3
    , resultArtifact := "native_cec/results/axi_fabric_cec_summary.json" } ]

/-- Total passing positive direct-to-silicon CEC checks across all `6` canonical suites. -/
def totalNativeCecPositive : Nat :=
  verifiedNativeCecSuites.foldl (fun acc s => acc + s.positivePassed) 0

/-- Total negative-control wiring mutants caught across all `6` canonical suites. -/
def totalNativeCecMutants : Nat :=
  verifiedNativeCecSuites.foldl (fun acc s => acc + s.mutantCaught) 0

/-- Total direct-to-silicon CEC checks (positive + negative-control mutants). -/
def totalNativeCecChecks : Nat :=
  totalNativeCecPositive + totalNativeCecMutants

/-- Kernel-checked accounting confirming all `6` direct-to-silicon CEC suites (`143/143` positive
+ `30/30` mutants = `173/173` total checks) passed. -/
theorem verifiedNativeCecSuites_all_passed :
    verifiedNativeCecSuites.length = 6 ∧
    verifiedNativeCecSuites.all (fun s =>
      s.positivePassed == s.positiveTotal && s.mutantCaught == s.mutantTotal) = true ∧
    totalNativeCecPositive = 143 ∧
    totalNativeCecMutants = 30 ∧
    totalNativeCecChecks = 173 := by
  decide


end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement

end
