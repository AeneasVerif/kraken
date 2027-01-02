/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Hardened Dual-PDK Zero-Gap Certificate Bridge for `TV0Bio-Harvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge`)

Pure Tier-0, ISA-free, solver-free, strictly `<= std3` (`0` `sorry`, `0` warnings, `#assert_std3`
on every public theorem) hardening bridge layering Wave-M2 Zero-Gap structural audit & TTIHP27a
`ihp-sg13cmos5l` PDK TCB bundles cleanly atop `SocHarvardTraceBridge`:
1. `Tv0BioHarvardStaticPinCert`: kernel-checked `73` `A_BIST_* = 0` (`List.Nodup`), `A_DLY = 1`,
   `A_CLK = PI[0]`, exhaustive `178/178` PO partition, and `StructuralAuditReportOk`.
2. `IhpCmos5lPdkAuditBundle` & `canonical_ihpCmos5lPdkAuditBundle`: all `10` `StdCellsIhpSg13cmos5l`
   foundry audit theorems + pinned PDK commit `e73adb40...` and `sg13cmos5l_stdcell.v` SHA-256.
3. `icg_ihp_cmos5l_lgcp_matches_pdk` & `icg_ihp_cmos5l_slgcp_matches_pdk`: exact match between
   `IcgPdkTarget.ihpSg13cmos5l*` and `StdCellsIhpSg13cmos5l`.
4. `Tv0BioHarvardHardenedSiliconCert` & turnkey `mkTv0BioHarvardIhpHardenedCert` /
   `mkTv0BioHarvardCmos5lHardenedCert` uniting `Tv0BioHarvardSiliconCert`, mandatory
   `Tv0BioHarvardStaticPinCert`, and dual-PDK `MetaMStructuralAuditAndPinTags` disclosure.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge

@[expose] public section

/-! ## 1. `ihp-sg13cmos5l` ICG Emitter Parity & Foundry PDK TCB Audit Bundle (`<= std3`) -/

/-- Exact match between `IcgPdkTarget.ihpSg13cmos5l` (`sg13cmos5l_lgcp_1`) and
`StdCellsIhpSg13cmos5l`. -/
theorem icg_ihp_cmos5l_lgcp_matches_pdk :
    sg13cmos5lLibPure.lookup "sg13cmos5l_lgcp_1" =
      IcgPdkTarget.ihpSg13cmos5l.icgSpec?.map CellKind.icg := by
  decide

/-- Exact match between `IcgPdkTarget.ihpSg13cmos5lScan` (`sg13cmos5l_slgcp_1`) and
`StdCellsIhpSg13cmos5l`. -/
theorem icg_ihp_cmos5l_slgcp_matches_pdk :
    sg13cmos5lLibPure.lookup "sg13cmos5l_slgcp_1" =
      IcgPdkTarget.ihpSg13cmos5lScan.icgSpec?.map CellKind.icg := by
  decide

/-- All `10` kernel-checked (`<= std3`) `StdCellsIhpSg13cmos5l` (TTIHP27a 4-metal) TCB audit
theorems (`84`-cell foundry inventory + `11` SRAM macros, duplicate-free names, tristate &
async-latch exclusion, combinational & physical WF, exhaustive `54/54` combinational & `12/12`
sequential/ICG/latch truth tables, plus pinned PDK commit and `sg13cmos5l_stdcell.v` SHA-256). -/
structure IhpCmos5lPdkAuditBundle : Prop where
  pdk_commit_pinned  :
    ihpSg13cmos5lPdkCommit = "e73adb4045731ddec21634146d536380057f6a26"
  stdcell_sha_pinned :
    sha256_sg13cmos5lStdcellV =
      "485945f1b167daa68354548f46c95bdbff7d931516fc5b4edd47f2e2cd555735"
  inventory_ok       : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_inventory_accounting
  names_nodup        : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_names_nodup
  tristate_excluded  : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_tristate_excluded
  comb_all_wf        : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_comb_all_wf
  phys_all_wf        : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_phys_all_wf
  key_gates_tt       : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_key_gates_truth_table
  all51_logic_tt     : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_all51_logic_truth_table
  mux_tt             : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_mux_truth_table
  seq_icg_latch_tt   : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_seq_icg_latch_truth_table
  dfrbpq_clear_tt    : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_dfrbpq_async_clear_truth_table

/-- Canonical kernel-verified IHP `ihp-sg13cmos5l` (TTIHP27a) PDK TCB audit bundle (`<= std3`). -/
theorem canonical_ihpCmos5lPdkAuditBundle : IhpCmos5lPdkAuditBundle where
  pdk_commit_pinned  := rfl
  stdcell_sha_pinned := rfl
  inventory_ok       := StdCellsIhpSg13cmos5l.sg13cmos5l_inventory_accounting
  names_nodup        := StdCellsIhpSg13cmos5l.sg13cmos5l_names_nodup
  tristate_excluded  := StdCellsIhpSg13cmos5l.sg13cmos5l_tristate_excluded
  comb_all_wf        := StdCellsIhpSg13cmos5l.sg13cmos5l_comb_all_wf
  phys_all_wf        := StdCellsIhpSg13cmos5l.sg13cmos5l_phys_all_wf
  key_gates_tt       := StdCellsIhpSg13cmos5l.sg13cmos5l_key_gates_truth_table
  all51_logic_tt     := StdCellsIhpSg13cmos5l.sg13cmos5l_all51_logic_truth_table
  mux_tt             := StdCellsIhpSg13cmos5l.sg13cmos5l_mux_truth_table
  seq_icg_latch_tt   := StdCellsIhpSg13cmos5l.sg13cmos5l_seq_icg_latch_truth_table
  dfrbpq_clear_tt    := StdCellsIhpSg13cmos5l.sg13cmos5l_dfrbpq_async_clear_truth_table

/-! ## 2. Kernel-Checked Static Blackbox Pin & Hardened Silicon Certificate (`<= std3`) -/

/-- Dual-PDK & MetaM structural-audit disclosure complementing
`SocHarvardTraceBridge.canonicalTv0BioHarvardAssumptions`. -/
def tv0BioHarvardZeroGapDisclosures : List (String × String) :=
  [ ("DualPdkIcgGateCells",
     "1-level PDK ICGs (sg13g2_lgcp_1 for IHP SG13G2 or sg13cmos5l_lgcp_1 for TTIHP27a CMOS5L) " ++
     "meeting Split-OCV +/-10% setup/hold/CG STA.")
  , ("MetaMStructuralAuditAndPinTags",
     "Pre-cut PostPnrStructuralAudit (A_CLK 0-ICG, RESET_B, 0-latch, 0-SET_B, ICG GATE) and " ++
     "Verilog pin-name-to-poIdx tags run as fail-closed MetaM gates alongside StaticPinCert.") ]

/-- Kernel-checked static blackbox pin & exhaustive `178/178` PO-partition certificate on
`elabWire` + `emap` (`<= std3` + `elabAig`/`emap` `_native_obs`). Note: Verilog port-name strings
attached to numeric PO indices and `structRpt` are produced by the non-skippable fail-closed
`MetaM` `PostPnrStructuralAudit` elaboration gate (`MetaMStructuralAuditAndPinTags`). -/
structure Tv0BioHarvardStaticPinCert (w : ElabAigWire) (emap : ElabToMiterMap)
    (czSpecs coSpecs : List (String × Nat × Nat))
    (clkSpecs : List (String × Nat × Nat × Nat))
    (nonMiterIdxs : List Nat) (structRpt : StructuralAuditReport) (gatedW : Nat) : Prop where
  bist_count : czSpecs.length = 73
  bist_idxs_nodup : (czSpecs.map (·.2.2)).Nodup
  bist_names_nodup : (czSpecs.map fun t => (t.1, t.2.1)).Nodup
  bist_all_covered :
    ∀ p ∈ tv0HarvardExpectedBistConstZeroPins, p ∈ czSpecs.map fun t => (t.1, t.2.1)
  bist_eval_false :
    ∀ t ∈ czSpecs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = false
  a_dly_named : coSpecs.map (fun t => (t.1, t.2.1)) = [("bb_in__u_sram__A_DLY", 0)]
  a_dly_eval_true :
    ∀ t ∈ coSpecs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = true
  a_clk_named : clkSpecs.map (fun t => (t.1, t.2.1)) = [("bb_in__u_sram__A_CLK", 0)]
  a_clk_pos_pi :
    ∀ t ∈ clkSpecs, t.2.2.1 < w.nPo ∧ t.2.2.2 < w.nPi ∧
      w.poLits.getD t.2.2.1 0 = UInt32.ofNat (2 * (t.2.2.2 + 1))
  all_pos_len : (emap.poMap.toList ++ nonMiterIdxs).length = w.nPo
  all_pos_nodup : (emap.poMap.toList ++ nonMiterIdxs).Nodup
  all_pos_lt : ∀ j ∈ emap.poMap.toList ++ nonMiterIdxs, j < w.nPo
  structural_audit_ok : StructuralAuditReportOk tv0HarvardSocStateTy.size gatedW structRpt

/-- Hardened dual-PDK auditor-facing post-P&R silicon certificate uniting
`Tv0BioHarvardSiliconCert` (`1,264` Pure-FFs = `171` AON + `1,093` gated, SHA-256 provenance,
`BijectiveRMap`, `QSeqSiliconStepEquiv`, `ByteSpanNetlistSat`, mutant non-vacuity, multi-cycle
trace equivalence, closed-loop SRAM execution transfer, and Silicon safety theorems) with mandatory
`Tv0BioHarvardStaticPinCert` and explicit `tv0BioHarvardZeroGapDisclosures`. -/
structure Tv0BioHarvardHardenedSiliconCert
    (pdkAudit : Prop)
    (nlBs expectedSha256 vspBs : List UInt8)
    (w : ElabAigWire) (emap : ElabToMiterMap)
    (czSpecs coSpecs : List (String × Nat × Nat))
    (clkSpecs : List (String × Nat × Nat × Nat))
    (nonMiterIdxs : List Nat) (structRpt : StructuralAuditReport) (gatedW : Nat)
    (mutantProb : CecProb)
    (siliconStep : Tv0HarvardSiliconStep)
    (rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size)
    (invBit : Fin tv0HarvardSocStateTy.size → Bool) : Prop where
  baseCert :
    Tv0BioHarvardSiliconCert pdkAudit nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit
  staticPinCert :
    Tv0BioHarvardStaticPinCert w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW
  zeroGapDisclosuresOk : tv0BioHarvardZeroGapDisclosures.length = 2

/-- Master Tier-0 (`<= std3`) constructor lifting any Zero-Gap (`cutBb := true`) witness tuple +
audited PDK bundle + mandatory `Tv0BioHarvardStaticPinCert` into
`Tv0BioHarvardHardenedSiliconCert`. -/
theorem mkTv0BioHarvardHardenedSiliconCert
    {pdkAudit : Prop}
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    {czSpecs coSpecs : List (String × Nat × Nat)}
    {clkSpecs : List (String × Nat × Nat × Nat)}
    {nonMiterIdxs : List Nat} {structRpt : StructuralAuditReport} {gatedW : Nat}
    {mutantProb : CecProb}
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hPdk : pdkAudit)
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter)
    (hStaticPin :
      Tv0BioHarvardStaticPinCert w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW) :
    Tv0BioHarvardHardenedSiliconCert pdkAudit nlBs expectedSha256 vspBs w emap
      czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW mutantProb
      siliconStep rmap invBit :=
  { baseCert := mkTv0BioHarvardSiliconCert hPdk hSha hBij hStep hByteSpan hMut
  , staticPinCert := hStaticPin
  , zeroGapDisclosuresOk := rfl }

/-- Turnkey IHP SG13G2 specialization of `mkTv0BioHarvardHardenedSiliconCert`. -/
theorem mkTv0BioHarvardIhpHardenedCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    {czSpecs coSpecs : List (String × Nat × Nat)}
    {clkSpecs : List (String × Nat × Nat × Nat)}
    {nonMiterIdxs : List Nat} {structRpt : StructuralAuditReport} {gatedW : Nat}
    {mutantProb : CecProb}
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter)
    (hStaticPin :
      Tv0BioHarvardStaticPinCert w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW) :
    Tv0BioHarvardHardenedSiliconCert IhpPdkAuditBundle nlBs expectedSha256 vspBs w emap
      czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW mutantProb
      siliconStep rmap invBit :=
  mkTv0BioHarvardHardenedSiliconCert
    canonical_ihpPdkAuditBundle hSha hBij hStep hByteSpan hMut hStaticPin

/-- Turnkey TTIHP27a (`ihp-sg13cmos5l`) specialization of `mkTv0BioHarvardHardenedSiliconCert`
with strictly isolated `IhpCmos5lPdkAuditBundle` TCB provenance (`<= std3`). -/
theorem mkTv0BioHarvardCmos5lHardenedCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    {czSpecs coSpecs : List (String × Nat × Nat)}
    {clkSpecs : List (String × Nat × Nat × Nat)}
    {nonMiterIdxs : List Nat} {structRpt : StructuralAuditReport} {gatedW : Nat}
    {mutantProb : CecProb}
    {siliconStep : Tv0HarvardSiliconStep}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter)
    (hStaticPin :
      Tv0BioHarvardStaticPinCert w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW) :
    Tv0BioHarvardHardenedSiliconCert IhpCmos5lPdkAuditBundle nlBs expectedSha256 vspBs w emap
      czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW mutantProb
      siliconStep rmap invBit :=
  mkTv0BioHarvardHardenedSiliconCert
    canonical_ihpCmos5lPdkAuditBundle hSha hBij hStep hByteSpan hMut hStaticPin

/-! ## 3. Pulsed-ICG Latch-RF Hardened Certificate (`IhpCmos5lLatchPdkAuditBundle`,
`elabPo_eval_true_of_constOneMiter`, `mkTv0BioHarvardCmos5lLatchHardenedCert`, `<= std3`) -/

/-- Extended `ihp-sg13cmos5l` opt-in latch-RF PDK TCB audit bundle uniting
`IhpCmos5lPdkAuditBundle` (`54/54` comb incl. `sg13cmos5l_dlygate4sd3_1` + `12/12` seq) with all
`5` kernel-checked `sg13cmos5l_dlhrq_1` & `sg13cmos5l_lgcp_1` two-phase audit theorems (`<=
  std3`). -/
structure IhpCmos5lLatchPdkAuditBundle : Prop where
  base               : IhpCmos5lPdkAuditBundle
  latch_inventory_ok : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_latch_inventory_accounting
  latch_names_nodup  : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_latch_names_nodup
  latch_exclusions   : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_latch_exclusions_ok
  dlhrq_tt           : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_dlhrq_truth_table
  lgcp_two_phase_tt  : PropOf StdCellsIhpSg13cmos5l.sg13cmos5l_lgcp_two_phase_truth_table

/-- Canonical kernel-verified `ihp-sg13cmos5l` latch-RF PDK TCB audit bundle (`<= std3`). -/
theorem canonical_ihpCmos5lLatchPdkAuditBundle : IhpCmos5lLatchPdkAuditBundle where
  base               := canonical_ihpCmos5lPdkAuditBundle
  latch_inventory_ok := StdCellsIhpSg13cmos5l.sg13cmos5l_latch_inventory_accounting
  latch_names_nodup  := StdCellsIhpSg13cmos5l.sg13cmos5l_latch_names_nodup
  latch_exclusions   := StdCellsIhpSg13cmos5l.sg13cmos5l_latch_exclusions_ok
  dlhrq_tt           := StdCellsIhpSg13cmos5l.sg13cmos5l_dlhrq_truth_table
  lgcp_two_phase_tt  := StdCellsIhpSg13cmos5l.sg13cmos5l_lgcp_two_phase_truth_table

/-- **Zero-Gap Semantic `constBit true` PO Glue Lemma (`<= std3`):**
Discharges ALL `30` semantic `__latch_en_imp_<k>` (`¬latchEn ∨ stageEn`) proof-obligation POs
directly from a verified `MiterEquiv` problem (solved by x86-64 JIT `cecProc`) pairing each PO
literal against constant-`1` (`Aig.evalLit ρ 1 = true`), closing the gap when `¬latchEn ∨ stageEn`
is a semantic tautology that does not syntactically strash to AIG literal `1`! -/
theorem elabPo_eval_true_of_constOneMiter
    (w : ElabAigWire) (poIdxs : List Nat)
    (hBound : ∀ j ∈ poIdxs, j < w.nPo)
    (hEquiv : MiterEquiv { orig := w.toAig, outs := poIdxs.map fun j => (w.poLits.getD j 0, 1) }) :
    ∀ j ∈ poIdxs, j < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD j 0) = true := by
  intro j hj
  refine ⟨hBound j hj, fun inp st => ?_⟩
  have hEq := hEquiv (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD j 0, 1)
    (List.mem_map_of_mem hj)
  have hOne : w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) 1 = true := by
    simp only [Aig.evalLit, show ((1 : UInt32) >>> 1).toNat = 0 from rfl,
      show (((1 : UInt32) &&& 1) != 0) = true from rfl, Aig.evalNode_zero, Bool.false_xor]
  exact hEq.trans hOne

/-- Named-spec wrapper of `elabPo_eval_true_of_constOneMiter` carrying `(portName, bitIdx, poIdx)`
provenance for all `30` `__latch_en_imp_<k>` obligations (`<= std3`). -/
theorem elabPoSpecs_eval_true_of_constOneMiter
    (w : ElabAigWire) (specs : List (String × Nat × Nat))
    (hBound : ∀ t ∈ specs, t.2.2 < w.nPo)
    (hEquiv : MiterEquiv { orig := w.toAig, outs := specs.map fun t => (w.poLits.getD t.2.2 0,
      1) }) :
    ∀ t ∈ specs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = true := by
  have hB : ∀ j ∈ specs.map (·.2.2), j < w.nPo := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
    exact hBound t ht
  have hMap : (specs.map (·.2.2)).map (fun j => (w.poLits.getD j 0, (1 : UInt32))) =
      specs.map fun t => (w.poLits.getD t.2.2 0, (1 : UInt32)) := by
    rw [List.map_map]; rfl
  have hE : MiterEquiv { orig := w.toAig
                       , outs := (specs.map (·.2.2)).map fun j => (w.poLits.getD j 0, 1) } := by
    rw [hMap]; exact hEquiv
  intro t ht
  exact elabPo_eval_true_of_constOneMiter w (specs.map (·.2.2)) hB hE t.2.2 (List.mem_map_of_mem ht)

/-- Explicit physical side-condition disclosures for the `4×2` `657`-latch (`split657` + `Opt 9`
+ `B2` + `P1-2`) `ihp-sg13cmos5l` tapeout, discharged by `verify_latch_rf_signoff.py
--allow-dlygate4sd3-hold`, 3-corner OpenSTA (`40/60%` & `35/65%` duty), and 3-corner SDF GLS. -/
def tv0BioHarvardLatchZeroGapDisclosures : List (String × String) :=
  [ ("TwoPhaseLatchPhysicalTimingSideConditions",
     "657 sg13cmos5l_dlhrq_1 latches behind 76 posedge staging dfrbpq_1 FFs & 30 1-level " ++
     "sg13cmos5l_lgcp_1 ICGs meeting 3-corner OpenSTA (setup/hold to closing negedge at " ++
     "35/65% duty, dlhrq.Q->FF.D hold, min pulse width, async RESET_B recovery/removal) " ++
     "and 3-corner SDF GLS (0 errors, 0 X-states, 0 timing-check violations).")
  , ("P12ResetGatedLatchIcgsAndHoldPolicy",
     "30/30 latch ICGs unconditionally GATE=0 during reset (rst_n_sync_q=0); hold repair " ++
     "restricted strictly to sg13cmos5l_dlygate4sd3_1 (0 on CLK/RESET_B/ICG.GATE/dlhrq.D, " ++
     "max chain <= 2, 0 nor4_*/dly1/dly2/sdf*/buf_16/inv_16/sg13g2_*/custom cells).") ]

/-- Kernel-checked `657`-latch structural & `30/30` `__latch_en_imp_*` implication certificate
(`<= std3`). -/
structure Tv0BioHarvardLatchEnImpCert (w : ElabAigWire)
    (latchRpt : LatchRfAuditReport)
    (enImpSpecs : List (String × Nat × Nat))
    (expectedLatches expectedStageFfs expectedEnImps : Nat) : Prop where
  latch_report_ok : LatchRfAuditReportOk expectedLatches expectedStageFfs latchRpt
  en_imp_count    : enImpSpecs.length = expectedEnImps
  en_imp_nodup    : (enImpSpecs.map (·.2.2)).Nodup
  en_imp_true     :
    ∀ t ∈ enImpSpecs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = true

/-- Master auditor-facing post-P&R `ihp-sg13cmos5l` pulsed-ICG latch-RF silicon certificate
(`4×2` `split657` + `Opt 9 C1–C4` + `B2` + `P1-2`: `657` `dlhrq_1` + `668` `dfrbp*` = `1,249`
virtual FFs + `76` staging FFs, `30` latch ICGs, `0` custom axioms). -/
structure Tv0BioHarvardLatchHardenedSiliconCert
    (nStage : Nat)
    (nlBs expectedSha256 vspBs : List UInt8)
    (w : ElabAigWire) (emap : ElabToMiterMap)
    (czSpecs coSpecs : List (String × Nat × Nat))
    (clkSpecs : List (String × Nat × Nat × Nat))
    (nonMiterIdxs : List Nat) (structRpt : StructuralAuditReport) (gatedW : Nat)
    (latchRpt : LatchRfAuditReport) (enImpSpecs : List (String × Nat × Nat))
    (expectedLatches expectedEnImps : Nat)
    (mutantProb : CecProb)
    (virtualStep : Tv0HarvardSiliconStep)
    (twoPhaseStep :
      BitVec tv0HarvardSocStateTy.size × BitVec nStage → Tv0HarvardSocIn.qtype.interp →
        (BitVec tv0HarvardSocStateTy.size × BitVec nStage) ×
          BitVec Tv0HarvardBoundaryOut.qtype.size)
    (rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size)
    (invBit : Fin tv0HarvardSocStateTy.size → Bool) : Prop where
  hardenedVirtCert :
    Tv0BioHarvardHardenedSiliconCert IhpCmos5lLatchPdkAuditBundle
      nlBs expectedSha256 vspBs w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW
      mutantProb virtualStep rmap invBit
  latchEnImpCert :
    Tv0BioHarvardLatchEnImpCert w latchRpt enImpSpecs expectedLatches nStage expectedEnImps
  twoPhaseStepEquiv :
    ∀ s0 : BitVec nStage,
      QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
        (fun a inp => let ((a', _), out) := twoPhaseStep (a, s0) inp; (a', out))
        rmap invBit
  latchDisclosuresOk : tv0BioHarvardLatchZeroGapDisclosures.length = 2

/-- **Turnkey `TTIHP27a` (`ihp-sg13cmos5l`) Latch-RF Master Certificate Constructor
(`mkTv0BioHarvardCmos5lLatchHardenedCert`, `<= std3`):**
Unites `IhpCmos5lLatchPdkAuditBundle`, SHA-256 provenance, `BijectiveRMap`, virtual-DFF
`QSeqSiliconStepEquiv`, `ByteSpanNetlistSat`, mutant non-vacuity, `Tv0BioHarvardStaticPinCert`,
`Tv0BioHarvardLatchEnImpCert` (`657` latches, `76` staging FFs, `30/30` `__latch_en_imp_* = true`),
and `LatchPhaseReduction.qSeqSiliconStepEquiv_of_twoPhaseLatch` transfer onto the physical
two-phase `dlhrq_1` latch silicon step function! -/
theorem mkTv0BioHarvardCmos5lLatchHardenedCert
    {nStage : Nat}
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    {czSpecs coSpecs : List (String × Nat × Nat)}
    {clkSpecs : List (String × Nat × Nat × Nat)}
    {nonMiterIdxs : List Nat} {structRpt : StructuralAuditReport} {gatedW : Nat}
    {latchRpt : LatchRfAuditReport} {enImpSpecs : List (String × Nat × Nat)}
    {expectedLatches expectedEnImps : Nat}
    {mutantProb : CecProb}
    {virtualStep : Tv0HarvardSiliconStep}
    {twoPhaseStep :
      BitVec tv0HarvardSocStateTy.size × BitVec nStage → Tv0HarvardSocIn.qtype.interp →
        (BitVec tv0HarvardSocStateTy.size × BitVec nStage) ×
          BitVec Tv0HarvardBoundaryOut.qtype.size}
    {rmap : Fin tv0HarvardSocStateTy.size → Fin tv0HarvardSocStateTy.size}
    {invBit : Fin tv0HarvardSocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0HarvardSocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      virtualStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter)
    (hStaticPin :
      Tv0BioHarvardStaticPinCert w emap czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW)
    (hLatchImp :
      Tv0BioHarvardLatchEnImpCert w latchRpt enImpSpecs expectedLatches nStage expectedEnImps)
    (hTwoPhaseAgree : ∀ a s inp,
      let ((a1, _), out1) := twoPhaseStep (a, s) inp
      let (a2, out2) := virtualStep a inp
      a1 = a2 ∧ out1 = out2) :
    Tv0BioHarvardLatchHardenedSiliconCert nStage nlBs expectedSha256 vspBs w emap
      czSpecs coSpecs clkSpecs nonMiterIdxs structRpt gatedW latchRpt enImpSpecs
      expectedLatches expectedEnImps mutantProb virtualStep twoPhaseStep rmap invBit :=
  { hardenedVirtCert :=
      mkTv0BioHarvardHardenedSiliconCert canonical_ihpCmos5lLatchPdkAuditBundle
        hSha hBij hStep hByteSpan hMut hStaticPin
  , latchEnImpCert := hLatchImp
  , twoPhaseStepEquiv := fun s0 =>
      qSeqSiliconStepEquiv_of_twoPhaseLatch hStep hTwoPhaseAgree s0
  , latchDisclosuresOk := rfl }

/-! ## 4. Strict Tier-0 Axiom Hygiene Gate (`<= std3`) -/

#assert_std3 icg_ihp_cmos5l_lgcp_matches_pdk
#assert_std3 icg_ihp_cmos5l_slgcp_matches_pdk
#assert_std3 canonical_ihpCmos5lPdkAuditBundle
#assert_std3 canonical_ihpCmos5lLatchPdkAuditBundle
#assert_std3 elabPo_eval_true_of_constOneMiter
#assert_std3 elabPoSpecs_eval_true_of_constOneMiter
#assert_std3 mkTv0BioHarvardHardenedSiliconCert
#assert_std3 mkTv0BioHarvardIhpHardenedCert
#assert_std3 mkTv0BioHarvardCmos5lHardenedCert
#assert_std3 mkTv0BioHarvardCmos5lLatchHardenedCert

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge
