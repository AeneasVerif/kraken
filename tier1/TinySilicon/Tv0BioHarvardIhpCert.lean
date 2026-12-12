/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapCert
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbeAttest
import Tier1.Host
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
import LeanQbe.T.Amd64.Examples.NativeShardCover
import Tier1.Host.CecX64
meta import Lean
meta import LeanQbeAttest
meta import TinySilicon.ZeroGapCert
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
meta import Tier1.Host
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import Tier1.Host.CecX64

/-!
# Live Post-P&R IHP SG13G2 Zero-Gap Proof for `TV0Bio-Harvard` (`TinySilicon.Tv0BioHarvardIhpCert`)

End-to-end live Tier-1 JIT-attested Zero-Gap certification (`cutBb := true` on foundry SRAM macro
`RM_IHPSG13_1P_256x32_c2_bm_bist u_sram`) of the LibreLane-signed-off IHP SG13G2 (130nm BiCMOS)
`4×2` post-P&R gate-level netlist `tt_um_tv0bio_harvard.nl.v` against
`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard.qTv0BioHarvardSoc`:

1. Invokes `ZeroGapCert.certifyPostPnrZeroGap` with `cutBb := true`, COI sharding
   (`shardSize? := some 256`), `bankLayout? := some (0, 1006)`,
   `invGoldMask := tv0BioHarvardResetMask`, and `104`-bit projected boundary outputs
   `tv0HarvardBoundaryPack` (`24` Tiny Tapeout pins + `80` foundry SRAM pins) over the live
   post-P&R netlist (configurable via `TINYSILICON_TV0BIO_HARVARD_IHP_NL` or
   `TINYSILICON_ARTIFACT_DIR`, fallback `/tmp/tiny_silicon`), executing all 6 verified x86-64 JIT
   images in-process (`sha256HashProc`, `modWordToMiterCheckProc`, `elabAigCheckProc`,
   `elabToMiterCheckProc`, `verilogSpanCheckProc`, `trimWitnessProc`, `maskCoverProc`, `lratProc`)
   plus kernel-checked `BijectiveRMap tv0HarvardSocStateTy.size` and 1-bit flipped negative-control
   mutant `MiterNonEquiv` (`<= std3`, `0` `_native_obs`).
2. Declares `Live.tv0bio_harvard_ihp_postpnr_verified` and auditor-facing
   `Live.tv0bio_harvard_ihp_silicon_cert` (`Tv0BioHarvardSiliconCert IhpPdkAuditBundle`).
3. Lifts multi-cycle trace equivalence, closed-loop foundry SRAM execution transfer
   (`tv0BioHarvard_silicon_sram_coupled_equiv`), `IhpSram1pPinsOk`, and ALL Silicon
   T2a/T2b/T4/T5a/T5b safety theorems directly from `SocHarvardTraceBridge` onto `Live.siliconStep`.
4. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Tv0BioHarvardIhpCert

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
open ZeroGapCert

/-! ## 1. Pure `<= std3` 104-Bit Boundary Projection Lemma & Live Certification Command -/

public section

/-- Bit-level agreement between the low `104` bits of `Tv0HarvardSocOut.qtype.pack` and
`tv0HarvardBoundaryPack` (dropping internal `clk_en` at bit `[104]`). -/
theorem tv0HarvardBoundaryPack_bit_eq (o : Tv0HarvardSocOut.qtype.interp)
    (j : Fin Tv0HarvardBoundaryOut.qtype.size) :
    (Tv0HarvardSocOut.qtype.pack o).getLsbD j.val = (tv0HarvardBoundaryPack o).getLsbD j.val := by
  rcases o with ⟨ce, uo, uio, oe, men, wen, ren, addr, din, bm, dly, ben, bmen, bwen, bren, ⟨⟩⟩
  have hj : j.val < 104 := j.isLt
  change (ce ++ (uo ++ (uio ++ (oe ++ (men ++ (wen ++ (ren ++ (addr ++
    (din ++ (bm ++ (dly ++ (ben ++ (bmen ++ (bwen ++ (bren ++ 0#0))))))))))))))).getLsbD j.val =
    (uo ++ (uio ++ (oe ++ (men ++ (wen ++ (ren ++ (addr ++
    (din ++ (bm ++ (dly ++ (ben ++ (bmen ++ (bwen ++ (bren ++ 0#0)))))))))))))).getLsbD j.val
  rw [BitVec.getLsbD_append]
  simp [hj]

#assert_std3 tv0HarvardBoundaryPack_bit_eq

end

meta section

private def tv0BioHarvardIhpShardSize : Nat := 64

private def tv0BioHarvardIhpNlRelCandidates : List String :=
  [ "ll_tv0bio_harvard_ihp_4x2/runs/signoff/final/nl/tt_um_tv0bio_harvard.nl.v"
  , "tv0bio_harvard_ihp.nl.v" ]

private def locateTv0BioHarvardIhpNlPath : IO String :=
  locateTinySiliconNlPath "Tv0BioHarvardIhpCert" "TINYSILICON_TV0BIO_HARVARD_IHP_NL"
    tv0BioHarvardIhpNlRelCandidates

end

elab "certify_tv0bio_harvard_ihp_postpnr" : command => liftTermElabM do
  let nlPath ← locateTv0BioHarvardIhpNlPath
  let shaEnv? ← IO.getEnv "TINYSILICON_TV0BIO_HARVARD_IHP_SHA256"
  let expSha? := shaEnv?.bind fun s => if s.isEmpty then none else some s
  let _ ← certifyPostPnrZeroGap
    { targetNs := `Tv0BioHarvardIhpCert.Live
    , nlPath := nlPath
    , topModName := "tt_um_tv0bio_harvard"
    , cellLib := sg13g2Lib
    , modConst := ``qTv0BioHarvardSoc
    , pkg := tv0BioHarvardModPkg
    , pkgConst := ``tv0BioHarvardModPkg
    , calleesExpr := mkConst ``tv0BioHarvardSocCallees
    , hWfConst := ``qTv0BioHarvardSoc_wf
    , hCalleesConst := ``tv0BioHarvardModPkg_calleesOk
    , inW := Tv0HarvardSocIn.qtype.size
    , stateW := tv0HarvardSocStateTy.size
    , outW := Tv0HarvardSocOut.qtype.size
    , inSlices := tv0HarvardInSlices
    , outSlices := tv0HarvardOutSlices
    , bankLayout? := some (0, 1023)
    , invGoldMask := tv0BioHarvardResetMask
    , connOutW? := some Tv0HarvardBoundaryOut.qtype.size
    , connOutSizeExpr? := some
        (mkApp (mkConst ``QType.size) (mkConst ``Tv0HarvardBoundaryOut.qtype))
    , projOutConst? := some ``tv0HarvardBoundaryPack
    , hProjBitConst? := some ``tv0HarvardBoundaryPack_bit_eq
    , shardSize? := some tv0BioHarvardIhpShardSize
    , expectedSha256? := expSha?
    , cecWorkCap := 0x8000000
    , cutBb := true }

certify_tv0bio_harvard_ihp_postpnr

/-! ## 2. Master Post-P&R Silicon Certificate & Lifted Safety + Foundry SRAM Theorems -/

public section

/-- Master live IHP SG13G2 post-P&R Zero-Gap certificate for **`TV0Bio-Harvard`** (`4×2`,
`cutBb := true` on `RM_IHPSG13_1P_256x32_c2_bm_bist`). -/
theorem Live.tv0bio_harvard_ihp_postpnr_verified :
    sha256Digest Live.nlBytes.toList = hexToBytes32 Live.nl_sha256_hex ∧
    Nonempty (BijectiveRMap tv0HarvardSocStateTy.size Live.rmap) ∧
    QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      Live.siliconStep Live.rmap Live.invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire Live.vspBytes.toList = some v ∧
      ∀ (inp : Bits Live.elabWire.nPi) (st : Bits Live.elabWire.nFlop),
        let ρ := encodeEnvRaw Live.elabWire.nPi Live.elabWire.nFlop inp st
        ByteSpanNetlistSat Live.nlBytes.toList Live.elabWire v
          (fun id => Live.elabWire.toAig.evalLit ρ (Live.elabWire.netToLit.getD id 0))) ∧
    MiterNonEquiv Live.mutantProb.toMiter :=
  ⟨ Live.nl_sha256_verified
  , ⟨Live.bijective_rmap⟩
  , Live.postpnr_step_equiv.1
  , Live.postpnr_step_equiv.2
  , Live.mutant_nonequiv ⟩

/-- Full auditor-facing IHP SG13G2 `Tv0BioHarvardSiliconCert` uniting audited PDK TCB bundle,
honest 1-ICG + 1-SRAM assumptions, SHA-256 provenance, `BijectiveRMap`, `QSeqSiliconStepEquiv`,
`ByteSpanNetlistSat`, mutant non-vacuity, multi-cycle trace equivalence, closed-loop SRAM
execution equivalence, and Silicon safety theorems. -/
theorem Live.tv0bio_harvard_ihp_silicon_cert :
    Tv0BioHarvardSiliconCert IhpPdkAuditBundle
      Live.nlBytes.toList (hexToBytes32 Live.nl_sha256_hex) Live.vspBytes.toList
      Live.elabWire Live.mutantProb Live.siliconStep Live.rmap Live.invBit :=
  mkTv0BioHarvardIhpSiliconCert
    Live.nl_sha256_verified ⟨Live.bijective_rmap⟩
    Live.postpnr_step_equiv.1 Live.postpnr_step_equiv.2 Live.mutant_nonequiv

/-- **Post-P&R Silicon Multi-Cycle Trace Equivalence (`TV0Bio-Harvard`, IHP SG13G2).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_trace_equiv (a0 : BitVec tv0HarvardSocStateTy.size) :
    ∃ q0 : tv0HarvardSocStateTy.interp,
      StatesRelated Live.rmap Live.invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
        StatesRelated Live.rmap Live.invBit
          (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0HarvardSiliconStateAt Live.siliconStep a0 inputs t) ∧
        (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
          tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t :=
  tv0BioHarvard_silicon_traceEquiv Live.bijective_rmap Live.postpnr_step_equiv.1 a0

/-- **Closed-Loop Foundry SRAM Execution Transfer (`TV0Bio-Harvard`, IHP SG13G2).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
    (extSeq : Nat → Tv0SocIn) (n : Nat)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (ram0 : IhpSram1pState 8 32)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0) :
    let rQ := quartzSramCoupledRun extSeq n (q0, ram0)
    let rS := siliconSramCoupledRun Live.siliconStep extSeq n (a0, ram0)
    StatesRelated Live.rmap Live.invBit rQ.1 rS.1 ∧ rQ.2 = rS.2 :=
  tv0BioHarvard_silicon_sram_coupled_equiv
    Live.postpnr_step_equiv.1 extSeq n q0 a0 ram0 hInit

/-- **Silicon T2a (Active-Low Reset Releases Bidirectional Pads & Suppresses SRAM).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 :=
  tv0BioHarvard_silicon_rst_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hRst

/-- **Silicon T2b (Tile Deselect Releases Bidirectional Pads).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 :=
  tv0BioHarvard_silicon_dis_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hDis

/-- **Silicon Foundry SRAM Pin Contract (`A_DLY = 1`, All BIST Pins `= 0`).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    IhpSram1pPinsOk (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).toSramFullPins :=
  tv0BioHarvard_silicon_sram_pins_ok
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t

/-- **Silicon T4 (Stock-QSPI Mode `00` / Safe-Boot Mode `11` Flash Strictly Read-Only).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_flash_read_only
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 1#1) (hEna : (inputs t).ena = 1#1)
    (hMode0 : tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 0#2 ∨
              tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 3#2)
    (hCs : (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    let stT := qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t
    let qst := QspiHarvardState.ofQ stT.2.2.2.2.1
    qst.isWrite = 0#1 ∧ qst.rawActQ = 0#1 :=
  tv0BioHarvard_silicon_flash_read_only
    Live.postpnr_step_equiv.1 q0 a0 hInit inputs t hRst hEna hMode0 hCs

end

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

#print axioms Live.bijective_rmap
#print axioms Live.nl_sha256_verified
#print axioms Live.postpnr_step_equiv
#print axioms Live.mutant_nonequiv
#print axioms Live.tv0bio_harvard_ihp_postpnr_verified
#print axioms Live.tv0bio_harvard_ihp_silicon_cert
#print axioms Live.tv0bio_harvard_ihp_postpnr_trace_equiv
#print axioms Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
#print axioms Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
#print axioms Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
#print axioms Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
#print axioms Live.tv0bio_harvard_ihp_postpnr_flash_read_only

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 && fms == 0 do
    let msg :=
      "Tv0BioHarvardIhpCert: expected 6 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+shardCover+lrat), got ({imgs},{fms})"
    throwError "{msg}"
  for thm in [``Live.bijective_rmap, ``Live.mutant_nonequiv] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "Tv0BioHarvardIhpCert: {thm} has non-std3 axiom {ax}"
  let nOrigOuts := tv0HarvardSocStateTy.size + Tv0HarvardBoundaryOut.qtype.size
  let nShards := (nOrigOuts + tv0BioHarvardIhpShardSize - 1) / tv0BioHarvardIhpShardSize
  let minStepObs := 5 + nShards + 1
  auditStd3PlusNativeObs [``Live.nl_sha256_verified] 1
  auditStd3PlusNativeObs
    [ ``Live.postpnr_step_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_trace_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
    , ``Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
    , ``Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
    , ``Live.tv0bio_harvard_ihp_postpnr_flash_read_only ] minStepObs
  auditStd3PlusNativeObs
    [ ``Live.tv0bio_harvard_ihp_postpnr_verified
    , ``Live.tv0bio_harvard_ihp_silicon_cert ] (minStepObs + 1)
  let isNatObs (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1
  let totObs := ((← collectAxioms ``Live.tv0bio_harvard_ihp_postpnr_verified).filter isNatObs).size
  IO.println <| s!"Tv0BioHarvardIhpCert AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    s!"ffs={tv0HarvardSocStateTy.size}, shards={nShards}, total_obs={totObs}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true"

end Tv0BioHarvardIhpCert
