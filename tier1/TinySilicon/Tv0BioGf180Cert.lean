/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapCert
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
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
# Live Post-P&R GF180MCU Zero-Gap Proof for `tt_um_leanqbe_tv0bio` (`TinySilicon.Tv0BioGf180Cert`)

End-to-end live Tier-1 JIT-attested Zero-Gap certification of the LibreLane-signed-off
GlobalFoundries GF180MCU (`gf180mcuD`, 180nm 7T 5V/3.3V) post-P&R gate-level netlist
`tt_um_leanqbe_tv0bio.nl.v` against `LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc.qTv0BioSoc`
(`18`-bit Tiny Tapeout input, `1,073` FFs, `24`-bit output):

1. Invokes `ZeroGapCert.certifyPostPnrZeroGap` with COI sharding (`shardSize? := some 256`) over
   the live post-P&R netlist (configurable via `TINYSILICON_TV0BIO_GF180_NL` or
   `TINYSILICON_ARTIFACT_DIR`, fallback `/tmp/tiny_silicon`), executing all 6 verified x86-64 JIT
   images in-process (`sha256HashProc`, `modWordToMiterCheckProc`, `elabAigCheckProc`,
   `elabToMiterCheckProc`, `verilogSpanCheckProc`, `trimWitnessProc`, `maskCoverProc`, `lratProc`)
   plus kernel-checked `BijectiveRMap tv0SocStateTy.size` and 1-bit flipped negative-control mutant
   `MiterNonEquiv` (`<= std3`, `0` `_native_obs`).
2. Declares `Tv0BioGf180Cert.Live.tv0bio_gf180_postpnr_verified` uniting SHA-256 provenance,
   bijective flip-flop mapping, exact `QSeqSiliconStepEquiv`, raw Verilog `ByteSpanNetlistSat`,
   and certified mutant non-equivalence (`MiterNonEquiv`).
3. Lifts `tv0Bio_rst_releases_uio`, `tv0Bio_dis_releases_uio`, `tv0Bio_pwm_never_shootThrough`,
   and `tv0Bio_fault_clamps_pwm` directly onto the post-P&R silicon transition function
   `Live.siliconStep` across ALL arbitrary power-on flip-flop states (`BitVec tv0SocStateTy.size`)
   and ALL cycles (`t : Nat`).
4. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Tv0BioGf180Cert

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
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
open ZeroGapCert

/-! ## 1. Live Post-P&R Netlist Locator & COI-Sharded Certification Command -/

meta section

private def tv0BioGf180ShardSize : Nat := 256

private def tv0BioGf180NlRelCandidates : List String :=
  [ "ll_tv0bio_gf180_v2_zero3/runs/gf180_v2_zero3/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180_v2/runs/gf180_v2/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180_opt/runs/gf180_opt/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "ll_tv0bio_gf180/runs/gf180_base/final/nl/tt_um_leanqbe_tv0bio.nl.v"
  , "tv0bio_gf180.nl.v" ]

private def locateTv0BioGf180NlPath : IO String :=
  locateTinySiliconNlPath "Tv0BioGf180Cert" "TINYSILICON_TV0BIO_GF180_NL"
    tv0BioGf180NlRelCandidates

end

elab "certify_tv0bio_gf180_postpnr" : command => liftTermElabM do
  let nlPath ← locateTv0BioGf180NlPath
  let _ ← certifyPostPnrZeroGap
    { targetNs := `Tv0BioGf180Cert.Live
    , nlPath := nlPath
    , topModName := "tt_um_leanqbe_tv0bio"
    , cellLib := gf180Lib
    , modConst := ``qTv0BioSoc
    , pkg := tv0BioModPkg
    , pkgConst := ``tv0BioModPkg
    , calleesExpr := mkConst ``tv0BioSocCallees
    , hWfConst := ``qTv0BioSoc_wf
    , hCalleesConst := ``tv0BioModPkg_calleesOk
    , inW := Tv0SocIn.qtype.size
    , stateW := tv0SocStateTy.size
    , outW := Tv0SocOut.qtype.size
    , inSlices := tv0BioInSlices
    , outSlices := tv0BioOutSlices
    , shardSize? := some tv0BioGf180ShardSize }

certify_tv0bio_gf180_postpnr

/-! ## 2. Master Post-P&R Silicon Certificate & Safety Interlock Lifting -/

/-- Master live GF180MCU post-P&R Zero-Gap certificate for `tt_um_leanqbe_tv0bio`: unites
SHA-256 provenance of `tt_um_leanqbe_tv0bio.nl.v`, kernel-checked `BijectiveRMap 1073`, exact
single-step `QSeqSiliconStepEquiv`, raw Verilog byte-span satisfaction `ByteSpanNetlistSat`, and
certified negative-control mutant non-equivalence `MiterNonEquiv`. -/
theorem Live.tv0bio_gf180_postpnr_verified :
    sha256Digest Live.nlBytes.toList = hexToBytes32 Live.nl_sha256_hex ∧
    Nonempty (BijectiveRMap tv0SocStateTy.size Live.rmap) ∧
    QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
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

/-- **Post-P&R Silicon Reset Releases Bidirectional Pads:** Active-low reset (`rst_n = 0#1`)
unconditionally releases all 8 Tiny Tapeout `uio_oe` pads (`0#8`) and deasserts both SPI
chip-selects (`uio_out[0] = 1`, `uio_out[6] = 1`) from EVERY arbitrary GF180MCU flip-flop state
`a : BitVec tv0SocStateTy.size`. -/
theorem Live.tv0bio_gf180_postpnr_rst_releases_uio
    (a : BitVec tv0SocStateTy.size) (inp : Tv0SocIn) (hRst : inp.rst_n = 0#1) :
    let out := Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack (Live.siliconStep a inp.toQ).2)
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1 :=
  safetyOut_of_qSeqSiliconStepEquiv
    tv0Bio_layout.2.1 Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits =>
      let out := Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)
      out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1)
    a inp.toQ trivial fun q => by
      dsimp only
      rw [QType.unpack_pack]
      exact tv0Bio_rst_releases_uio q inp hRst

/-- **Post-P&R Silicon Deselect Releases Bidirectional Pads:** Whenever tile select is low
(`ena = 0#1`), the post-P&R GF180MCU netlist unconditionally releases all 8 `uio_oe` pads (`0#8`)
from EVERY arbitrary flip-flop state `a : BitVec tv0SocStateTy.size`. -/
theorem Live.tv0bio_gf180_postpnr_dis_releases_uio
    (a : BitVec tv0SocStateTy.size) (inp : Tv0SocIn) (hDis : inp.ena = 0#1) :
    (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack (Live.siliconStep a inp.toQ).2)).uio_oe = 0#8 :=
  safetyOut_of_qSeqSiliconStepEquiv
    tv0Bio_layout.2.1 Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits => (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)).uio_oe = 0#8)
    a inp.toQ trivial fun q => by
      rw [QType.unpack_pack]
      exact tv0Bio_dis_releases_uio q inp hDis

/-- **Post-P&R Silicon PWM Anti-Shoot-Through:** Across ALL arbitrary power-on GF180MCU flip-flop
states `a : BitVec tv0SocStateTy.size` and ALL inputs `inp : Tv0SocIn`, the post-P&R netlist
NEVER drives physical PWM pins `uo_out[5]` (`pwm_hi`) and `uo_out[6]` (`pwm_lo`) high
simultaneously. -/
theorem Live.tv0bio_gf180_postpnr_pwm_never_shootThrough
    (a : BitVec tv0SocStateTy.size) (inp : Tv0SocIn) :
    let uo := (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack (Live.siliconStep a inp.toQ).2)).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) :=
  safetyOut_of_qSeqSiliconStepEquiv
    tv0Bio_layout.2.1 Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits =>
      let uo := (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)).uo_out
      ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1))
    a inp.toQ trivial fun q => by
      dsimp only
      rw [QType.unpack_pack]
      exact tv0Bio_pwm_never_shootThrough q inp

/-- **Post-P&R Silicon 0-Cycle PWM Fault Clamp:** Whenever hardware `ui_in[5] = 1#1` (`fault_in`),
the post-P&R GF180MCU netlist immediately clamps both physical PWM pins `uo_out[5]` and
`uo_out[6]` to `0#1` in 0 extra cycles from EVERY arbitrary flip-flop state `a`. -/
theorem Live.tv0bio_gf180_postpnr_fault_clamps_pwm
    (a : BitVec tv0SocStateTy.size) (inp : Tv0SocIn)
    (hFlt : inp.ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack (Live.siliconStep a inp.toQ).2)).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 :=
  safetyOut_of_qSeqSiliconStepEquiv
    tv0Bio_layout.2.1 Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits =>
      let uo := (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)).uo_out
      uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1)
    a inp.toQ trivial fun q => by
      dsimp only
      rw [QType.unpack_pack]
      exact tv0Bio_fault_clamps_pwm q inp hFlt

/-- **Multi-Cycle Post-P&R Silicon PWM Anti-Shoot-Through:** From EVERY arbitrary power-on state
`a0 : BitVec tv0SocStateTy.size` and EVERY input stream `inputs : Nat → Tv0SocIn`, at EVERY
cycle `t : Nat`, the post-P&R GF180MCU silicon netlist never shoots through. -/
theorem Live.tv0bio_gf180_postpnr_trace_pwm_never_shootThrough
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    let uo := (Tv0SocOut.ofQ
      (Tv0SocOut.qtype.unpack
        (siliconOutAt Live.siliconStep a0 (fun k => (inputs k).toQ) t))).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) :=
  safetyOut_trace_of_qSeqSiliconStepEquiv
    tv0Bio_layout.2.1 Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun _ bits =>
      let uo := (Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)).uo_out
      ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1))
    a0 (fun k => (inputs k).toQ) (fun _ => trivial) (fun q inp _ => by
      dsimp only
      rw [QType.unpack_pack]
      have h := tv0Bio_pwm_never_shootThrough q (Tv0SocIn.ofQ inp)
      rwa [Tv0SocIn.toQ_ofQ] at h) t

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

#print axioms Live.bijective_rmap
#print axioms Live.nl_sha256_verified
#print axioms Live.postpnr_step_equiv
#print axioms Live.mutant_nonequiv
#print axioms Live.tv0bio_gf180_postpnr_verified
#print axioms Live.tv0bio_gf180_postpnr_rst_releases_uio
#print axioms Live.tv0bio_gf180_postpnr_dis_releases_uio
#print axioms Live.tv0bio_gf180_postpnr_pwm_never_shootThrough
#print axioms Live.tv0bio_gf180_postpnr_fault_clamps_pwm
#print axioms Live.tv0bio_gf180_postpnr_trace_pwm_never_shootThrough

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 && fms == 0 do
    let msg :=
      "Tv0BioGf180Cert: expected 6 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+shardCover+lrat), got ({imgs},{fms})"
    throwError "{msg}"
  for thm in [``Live.bijective_rmap, ``Live.mutant_nonequiv] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "Tv0BioGf180Cert: {thm} has non-std3 axiom {ax}"
  let nOrigOuts := tv0SocStateTy.size + Tv0SocOut.qtype.size
  let nShards := (nOrigOuts + tv0BioGf180ShardSize - 1) / tv0BioGf180ShardSize
  let minStepObs := 5 + nShards + 1
  auditStd3PlusNativeObs [``Live.nl_sha256_verified] 1
  auditStd3PlusNativeObs
    [ ``Live.postpnr_step_equiv
    , ``Live.tv0bio_gf180_postpnr_rst_releases_uio
    , ``Live.tv0bio_gf180_postpnr_dis_releases_uio
    , ``Live.tv0bio_gf180_postpnr_pwm_never_shootThrough
    , ``Live.tv0bio_gf180_postpnr_fault_clamps_pwm
    , ``Live.tv0bio_gf180_postpnr_trace_pwm_never_shootThrough ] minStepObs
  auditStd3PlusNativeObs [``Live.tv0bio_gf180_postpnr_verified] (minStepObs + 1)
  let isNatObs (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1
  let totObs := ((← collectAxioms ``Live.tv0bio_gf180_postpnr_verified).filter isNatObs).size
  IO.println <| s!"Tv0BioGf180Cert AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    s!"ffs={tv0SocStateTy.size}, shards={nShards}, total_obs={totObs}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true"

end Tv0BioGf180Cert
