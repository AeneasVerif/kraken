/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapCert
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3TraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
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
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
meta import Tier1.Host
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import Tier1.Host.CecX64

/-!
# Live Post-P&R GF180MCU Zero-Gap Proof for `TV0Bio v3` (`TinySilicon.Tv0BioV3Gf180Cert`)

End-to-end live Tier-1 JIT-attested Zero-Gap certification of the LibreLane-signed-off
GlobalFoundries GF180MCU (`gf180mcuD`, 180nm 7T 5V/3.3V) post-P&R gate-level netlist
`tt_um_leanqbe_tv0bio.nl.v` against
`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3.qTv0BioV3Soc` (`18`-bit Tiny Tapeout input,
`1,301` FFs = `148` AON + `1,153` clock-gated behind `gf180mcu_fd_sc_mcu7t5v0__icgtp_2`,
`24` physical output pins):

1. Invokes `ZeroGapCert.certifyPostPnrZeroGap` with COI sharding (`shardSize? := some 256`),
   `bankLayout? := some (0, 1153)`, `invGoldMask := tv0V3ResetOnesMask`, and projected 24-pin
   outputs `tv0V3PinPack` over the live post-P&R netlist (configurable via
   `TINYSILICON_TV0BIO_V3_GF180_NL` or `TINYSILICON_ARTIFACT_DIR`, fallback `/tmp/tiny_silicon`),
   executing all 6 verified x86-64 JIT images in-process (`sha256HashProc`,
   `modWordToMiterCheckProc`, `elabAigCheckProc`, `elabToMiterCheckProc`, `verilogSpanCheckProc`,
   `trimWitnessProc`, `maskCoverProc`, `lratProc`) plus kernel-checked
   `BijectiveRMap tv0V3SocStateTy.size` and 1-bit flipped negative-control mutant `MiterNonEquiv`
   (`<= std3`, `0` `_native_obs`).
2. Declares `Live.tv0bio_v3_gf180_postpnr_verified` and full auditor-facing
   `Live.tv0bio_v3_gf180_silicon_cert` (`Tv0BioV3SiliconCert Gf180PdkAuditBundle`).
3. Lifts multi-cycle trace equivalence + ALL Silicon T2a/T2b/T3/T4/T5a/T5b safety theorems directly
   from `SocV3TraceBridge` onto `Live.siliconStep`.
4. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Tv0BioV3Gf180Cert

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
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3TraceBridge
open ZeroGapCert

/-! ## 1. Pure `<= std3` 24-Pin Projection Lemma & Live Post-P&R Certification Command -/

public section

/-- Bit-level agreement between the low `24` bits of `Tv0V3SocOut.qtype.pack` and
`tv0V3PinPack` (dropping internal `clk_en` at bit `[24]`). -/
theorem tv0V3PinPack_bit_eq (o : Tv0V3SocOut.qtype.interp) (j : Fin Tv0SocOut.qtype.size) :
    (Tv0V3SocOut.qtype.pack o).getLsbD j.val = (tv0V3PinPack o).getLsbD j.val := by
  rcases o with ⟨ce, uo, uio, oe, ⟨⟩⟩
  have hj : j.val < 24 := j.isLt
  change (ce ++ (uo ++ (uio ++ (oe ++ 0#0)))).getLsbD j.val =
    (uo ++ (uio ++ (oe ++ 0#0))).getLsbD j.val
  rw [BitVec.getLsbD_append]
  simp [hj]

#assert_std3 tv0V3PinPack_bit_eq

end

meta section

private def tv0BioV3Gf180ShardSize : Nat := 256

private def tv0V3ResetOnesMask : Nat :=
  let st0 := tv0V3SocStateTy.unpack (BitVec.ofNat tv0V3SocStateTy.size 0)
  let inpRst : Tv0SocIn := { ui_in := 0#8, uio_in := 0#8, ena := 0#1, rst_n := 0#1 }
  (tv0V3SocStateTy.pack (qTv0BioV3Soc.stepFn st0 inpRst.toQ).1).toNat

private def tv0BioV3Gf180NlRelCandidates : List String :=
  [ "ll_tv0bio_gf180_v3_clean/runs/gf180_v3_clean/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180_v3_signoff/runs/gf180_v3_signoff/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180_v3_route/runs/gf180_v3_route/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180_v3_fit/runs/gf180_v3_fit/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "tv0bio_v3_gf180.nl.v" ]

private def locateTv0BioV3Gf180NlPath : IO String :=
  locateTinySiliconNlPath "Tv0BioV3Gf180Cert" "TINYSILICON_TV0BIO_V3_GF180_NL"
    tv0BioV3Gf180NlRelCandidates

end

elab "certify_tv0bio_v3_gf180_postpnr" : command => liftTermElabM do
  let nlPath ← locateTv0BioV3Gf180NlPath
  let _ ← certifyPostPnrZeroGap
    { targetNs := `Tv0BioV3Gf180Cert.Live
    , nlPath := nlPath
    , topModName := "tt_um_leanqbe_tv0bio"
    , cellLib := gf180Lib
    , modConst := ``qTv0BioV3Soc
    , pkg := tv0BioV3ModPkg
    , pkgConst := ``tv0BioV3ModPkg
    , calleesExpr := mkConst ``tv0BioV3SocCallees
    , hWfConst := ``qTv0BioV3Soc_wf
    , hCalleesConst := ``tv0BioV3ModPkg_calleesOk
    , inW := Tv0SocIn.qtype.size
    , stateW := tv0V3SocStateTy.size
    , outW := Tv0V3SocOut.qtype.size
    , inSlices := tv0BioInSlices
    , outSlices := tv0BioOutSlices
    , bankLayout? := some (0, 1153)
    , invGoldMask := tv0V3ResetOnesMask
    , connOutW? := some Tv0SocOut.qtype.size
    , connOutSizeExpr? := some (mkApp (mkConst ``QType.size) (mkConst ``Tv0SocOut.qtype))
    , projOutConst? := some ``tv0V3PinPack
    , hProjBitConst? := some ``tv0V3PinPack_bit_eq
    , shardSize? := some tv0BioV3Gf180ShardSize }

certify_tv0bio_v3_gf180_postpnr

/-! ## 2. Master Post-P&R Silicon Certificate & Lifted Silicon T2a/T2b/T3/T4/T5a/T5b Theorems -/

public section

/-- Master live GF180MCU post-P&R Zero-Gap certificate for `TV0Bio v3` (`1,301` FFs): unites
SHA-256 provenance of `tt_um_leanqbe_tv0bio.nl.v`, kernel-checked `BijectiveRMap 1301`, exact
single-step `QSeqSiliconStepEquiv` through `tv0V3PinPack`, raw Verilog byte-span satisfaction
`ByteSpanNetlistSat`, and certified negative-control mutant non-equivalence `MiterNonEquiv`. -/
theorem Live.tv0bio_v3_gf180_postpnr_verified :
    sha256Digest Live.nlBytes.toList = hexToBytes32 Live.nl_sha256_hex ∧
    Nonempty (BijectiveRMap tv0V3SocStateTy.size Live.rmap) ∧
    QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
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

/-- Full auditor-facing GF180MCU `Tv0BioV3SiliconCert` uniting audited PDK TCB bundle, honest
1-ICG assumptions, SHA-256 provenance, `BijectiveRMap 1301`, `QSeqSiliconStepEquiv`,
`ByteSpanNetlistSat`, mutant non-vacuity, multi-cycle trace equivalence, and Silicon T2–T5. -/
theorem Live.tv0bio_v3_gf180_silicon_cert :
    Tv0BioV3SiliconCert Gf180PdkAuditBundle
      Live.nlBytes.toList (hexToBytes32 Live.nl_sha256_hex) Live.vspBytes.toList
      Live.elabWire Live.mutantProb Live.siliconStep Live.rmap Live.invBit :=
  mkTv0BioV3Gf180SiliconCert
    Live.nl_sha256_verified ⟨Live.bijective_rmap⟩
    Live.postpnr_step_equiv.1 Live.postpnr_step_equiv.2 Live.mutant_nonequiv

/-- **Post-P&R Silicon Multi-Cycle Trace Equivalence (`TV0Bio v3`, GF180MCU).** -/
theorem Live.tv0bio_v3_gf180_postpnr_trace_equiv (a0 : BitVec tv0V3SocStateTy.size) :
    ∃ q0 : tv0V3SocStateTy.interp,
      StatesRelated Live.rmap Live.invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
        StatesRelated Live.rmap Live.invBit
          (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0V3SiliconStateAt Live.siliconStep a0 inputs t) ∧
        (Tv0V3SocOut.ofQ (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t)).toPins =
          tv0V3SiliconOutAt Live.siliconStep a0 inputs t :=
  tv0BioV3_silicon_traceEquiv Live.bijective_rmap Live.postpnr_step_equiv.1 a0

/-- **Silicon T2a (Reset Releases Bidirectional Pads & Both Quad-SPI CS#).** -/
theorem Live.tv0bio_v3_gf180_postpnr_rst_releases_uio
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0V3SiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1 :=
  tv0BioV3_silicon_rst_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hRst

/-- **Silicon T2b (Deselect Releases Bidirectional Pads).** -/
theorem Live.tv0bio_v3_gf180_postpnr_dis_releases_uio
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    (tv0V3SiliconOutAt Live.siliconStep a0 inputs t).uio_oe = 0#8 :=
  tv0BioV3_silicon_dis_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hDis

/-- **Silicon T3 (Sticky Fail-Closed HALT Locks Core, Holds `uo_out[7] = 1`, Gates `gclk`).** -/
theorem Live.tv0bio_v3_gf180_postpnr_halt_sticky
    (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t0 : Nat)
    (hHalt0 : tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1)
    (hNoRst : ∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) :
    ∀ t, t0 ≤ t →
      tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) =
        tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) ∧
      (tv0V3SiliconOutAt Live.siliconStep a0 inputs t).uo_out.extractLsb' 7 1 = 1#1 ∧
      (WfeState.ofQ (tv0V3WfeSt
        (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) (t + 1)))).clkEnQ = 0#1 :=
  tv0BioV3_silicon_halt_sticky
    Live.postpnr_step_equiv.1 q0 a0 hInit inputs t0 hHalt0 hNoRst

/-- **Silicon T4 (External Quad Flash Strictly Read-Only — Opcode `0xEB` Only).** -/
theorem Live.tv0bio_v3_gf180_postpnr_flash_read_only
    (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t : Nat)
    (hCs : (tv0V3SiliconOutAt Live.siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    (QspiV3State.ofQ (tv0V3QspiSt
      (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t))).isWrite = 0#1 :=
  tv0BioV3_silicon_flash_read_only
    Live.postpnr_step_equiv.1 q0 a0 hInit inputs t hCs

/-- **Silicon T5a (Multi-Cycle Post-P&R PWM Anti-Shoot-Through).** -/
theorem Live.tv0bio_v3_gf180_postpnr_pwm_never_shootThrough
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    let uo := (tv0V3SiliconOutAt Live.siliconStep a0 inputs t).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) :=
  tv0BioV3_silicon_pwm_never_shootThrough
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t

/-- **Silicon T5b (0-Cycle Post-P&R Hardware Fault PWM Clamp).** -/
theorem Live.tv0bio_v3_gf180_postpnr_fault_clamps_pwm
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hFlt : (inputs t).ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (tv0V3SiliconOutAt Live.siliconStep a0 inputs t).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 :=
  tv0BioV3_silicon_fault_clamps_pwm
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hFlt

end

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

#print axioms Live.bijective_rmap
#print axioms Live.nl_sha256_verified
#print axioms Live.postpnr_step_equiv
#print axioms Live.mutant_nonequiv
#print axioms Live.tv0bio_v3_gf180_postpnr_verified
#print axioms Live.tv0bio_v3_gf180_silicon_cert
#print axioms Live.tv0bio_v3_gf180_postpnr_trace_equiv
#print axioms Live.tv0bio_v3_gf180_postpnr_rst_releases_uio
#print axioms Live.tv0bio_v3_gf180_postpnr_dis_releases_uio
#print axioms Live.tv0bio_v3_gf180_postpnr_halt_sticky
#print axioms Live.tv0bio_v3_gf180_postpnr_flash_read_only
#print axioms Live.tv0bio_v3_gf180_postpnr_pwm_never_shootThrough
#print axioms Live.tv0bio_v3_gf180_postpnr_fault_clamps_pwm

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 && fms == 0 do
    let msg :=
      "Tv0BioV3Gf180Cert: expected 6 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+shardCover+lrat), got ({imgs},{fms})"
    throwError "{msg}"
  for thm in [``Live.bijective_rmap, ``Live.mutant_nonequiv] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "Tv0BioV3Gf180Cert: {thm} has non-std3 axiom {ax}"
  let nOrigOuts := tv0V3SocStateTy.size + Tv0SocOut.qtype.size
  let nShards := (nOrigOuts + tv0BioV3Gf180ShardSize - 1) / tv0BioV3Gf180ShardSize
  let minStepObs := 5 + nShards + 1
  auditStd3PlusNativeObs [``Live.nl_sha256_verified] 1
  auditStd3PlusNativeObs
    [ ``Live.postpnr_step_equiv
    , ``Live.tv0bio_v3_gf180_postpnr_trace_equiv
    , ``Live.tv0bio_v3_gf180_postpnr_rst_releases_uio
    , ``Live.tv0bio_v3_gf180_postpnr_dis_releases_uio
    , ``Live.tv0bio_v3_gf180_postpnr_halt_sticky
    , ``Live.tv0bio_v3_gf180_postpnr_flash_read_only
    , ``Live.tv0bio_v3_gf180_postpnr_pwm_never_shootThrough
    , ``Live.tv0bio_v3_gf180_postpnr_fault_clamps_pwm ] minStepObs
  auditStd3PlusNativeObs
    [ ``Live.tv0bio_v3_gf180_postpnr_verified
    , ``Live.tv0bio_v3_gf180_silicon_cert ] (minStepObs + 1)
  let isNatObs (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1
  let totObs := ((← collectAxioms ``Live.tv0bio_v3_gf180_postpnr_verified).filter isNatObs).size
  IO.println <| s!"Tv0BioV3Gf180Cert AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    s!"ffs={tv0V3SocStateTy.size}, shards={nShards}, total_obs={totObs}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true"

end Tv0BioV3Gf180Cert
