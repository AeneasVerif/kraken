/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapCert
public import LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard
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
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard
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
# Live Post-P&R IHP SG13G2 Zero-Gap Proof for `tiny_safeguard` (`TinySilicon.SafeGuardCert`)

End-to-end live Tier-1 JIT-attested Zero-Gap certification of the LibreLane-signed-off IHP
SG13G2 (130nm BiCMOS) post-P&R gate-level netlist `tiny_safeguard.nl.v` against
`LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard.qSafeGuard` (`30`-bit input, `19` FFs, `4`-bit
output):

1. Invokes `ZeroGapCert.certifyPostPnrZeroGap` over the live post-P&R netlist (configurable via
   `TINYSILICON_SAFEGUARD_NL` or `TINYSILICON_ARTIFACT_DIR`, fallback `/tmp/tiny_silicon`),
   executing all 5 verified x86-64 JIT images in-process (`sha256HashProc`,
   `modWordToMiterCheckProc`, `elabAigCheckProc`, `elabToMiterCheckProc`, `verilogSpanCheckProc`,
   `lratProc`) plus kernel-checked `BijectiveRMap 19` and 1-bit flipped negative-control mutant
   `MiterNonEquiv` (`<= std3`, `0` `_native_obs`).
2. Declares `SafeGuardCert.Live.safeguard_ihp_postpnr_verified` uniting SHA-256 provenance,
   bijective flip-flop mapping, exact `QSeqSiliconStepEquiv`, raw Verilog `ByteSpanNetlistSat`,
   and certified mutant non-equivalence (`MiterNonEquiv`).
3. Lifts `safeGuard_never_shootThrough` and `safeGuard_fault_clamps_immediately` directly onto
   the post-P&R silicon transition function `Live.siliconStep` across ALL arbitrary power-on
   flip-flop states (`BitVec 19`) and ALL cycles (`t : Nat`).
4. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 50000000

namespace SafeGuardCert

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open ZeroGapCert

/-! ## 1. Live Post-P&R Netlist Locator & Certification Command -/

meta section

private def safeGuardNlRelCandidates : List String :=
  [ "ll_safeguard/runs/sg_ihp/final/nl/tiny_safeguard.nl.v"
  , "tiny_safeguard.nl.v" ]

private def locateSafeGuardNlPath : IO String :=
  locateTinySiliconNlPath "SafeGuardCert" "TINYSILICON_SAFEGUARD_NL" safeGuardNlRelCandidates

end

elab "certify_safeguard_ihp_postpnr" : command => liftTermElabM do
  let nlPath ← locateSafeGuardNlPath
  let _ ← certifyPostPnrZeroGap
    { targetNs := `SafeGuardCert.Live
    , nlPath := nlPath
    , topModName := "tiny_safeguard"
    , cellLib := sg13g2Lib
    , modConst := ``qSafeGuard
    , pkg := safeGuardModPkg
    , pkgConst := ``safeGuardModPkg
    , hWfConst := ``qSafeGuard_wf
    , hCalleesConst := ``safeGuardModPkg_calleesOk
    , inW := SafeGuardIn.qtype.size
    , stateW := SafeGuardState.qtype.size
    , outW := SafeGuardOut.qtype.size
    , inSlices := structPortSlices SafeGuardIn.qtype "in_bus"
    , outSlices := structPortSlices SafeGuardOut.qtype "out_bus" }

certify_safeguard_ihp_postpnr

/-! ## 2. Master Post-P&R Silicon Certificate & Safety Interlock Lifting -/

/-- Master live IHP SG13G2 post-P&R Zero-Gap certificate for `tiny_safeguard`: unites SHA-256
provenance of `tiny_safeguard.nl.v`, kernel-checked `BijectiveRMap 19`, exact single-step
`QSeqSiliconStepEquiv`, raw Verilog byte-span satisfaction `ByteSpanNetlistSat`, and certified
negative-control mutant non-equivalence `MiterNonEquiv`. -/
theorem Live.safeguard_ihp_postpnr_verified :
    sha256Digest Live.nlBytes.toList = hexToBytes32 Live.nl_sha256_hex ∧
    Nonempty (BijectiveRMap SafeGuardState.qtype.size Live.rmap) ∧
    QSeqSiliconStepEquiv qSafeGuard (fun _ => True) SafeGuardOut.qtype.pack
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

/-- **Post-P&R Silicon Anti-Shoot-Through:** Across ALL arbitrary power-on IHP SG13G2 flip-flop
states `a : BitVec 19` (including unconstrained `.undef`) and ALL inputs `inp : SafeGuardIn`, the
post-P&R `tiny_safeguard` silicon netlist NEVER drives `pwmHi = 1#1` and `pwmLo = 1#1` together. -/
theorem Live.safeguard_ihp_postpnr_never_shootThrough
    (a : BitVec SafeGuardState.qtype.size) (inp : SafeGuardIn) :
    let out := SafeGuardOut.ofQ (SafeGuardOut.qtype.unpack (Live.siliconStep a inp.toQ).2)
    ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1) :=
  safetyOut_of_qSeqSiliconStepEquiv
    safeGuardState_noPadding Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits =>
      let out := SafeGuardOut.ofQ (SafeGuardOut.qtype.unpack bits)
      ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1))
    a inp.toQ trivial fun q => by
      dsimp only
      rw [QType.unpack_pack]
      have h := safeGuard_never_shootThrough (SafeGuardState.ofQ q) inp
      rwa [SafeGuardState.toQ_ofQ] at h

/-- **Post-P&R Silicon 0-Cycle Fault Clamp:** Whenever hardware `inp.faultIn = 1#1`, the post-P&R
`tiny_safeguard` silicon netlist immediately clamps `pwmHi = 0#1`, `pwmLo = 0#1`, and asserts
`safeClamped = 1#1` in 0 extra cycles from EVERY arbitrary flip-flop state `a : BitVec 19`. -/
theorem Live.safeguard_ihp_postpnr_fault_clamps
    (a : BitVec SafeGuardState.qtype.size) (inp : SafeGuardIn) (hFlt : inp.faultIn = 1#1) :
    let out := SafeGuardOut.ofQ (SafeGuardOut.qtype.unpack (Live.siliconStep a inp.toQ).2)
    out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 ∧ out.safeClamped = 1#1 :=
  safetyOut_of_qSeqSiliconStepEquiv
    safeGuardState_noPadding Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun bits =>
      let out := SafeGuardOut.ofQ (SafeGuardOut.qtype.unpack bits)
      out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 ∧ out.safeClamped = 1#1)
    a inp.toQ trivial fun q => by
      dsimp only
      rw [QType.unpack_pack]
      have h := safeGuard_fault_clamps_immediately (SafeGuardState.ofQ q) inp hFlt
      rwa [SafeGuardState.toQ_ofQ] at h

/-- **Multi-Cycle Post-P&R Silicon Anti-Shoot-Through:** From EVERY arbitrary power-on state
`a0 : BitVec 19` and EVERY input stream `inputs : Nat → SafeGuardIn`, at EVERY cycle `t : Nat`,
the post-P&R silicon netlist never shoots through. -/
theorem Live.safeguard_ihp_postpnr_trace_never_shootThrough
    (a0 : BitVec SafeGuardState.qtype.size) (inputs : Nat → SafeGuardIn) (t : Nat) :
    let out := SafeGuardOut.ofQ
      (SafeGuardOut.qtype.unpack (siliconOutAt Live.siliconStep a0 (fun k => (inputs k).toQ) t))
    ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1) :=
  safetyOut_trace_of_qSeqSiliconStepEquiv
    safeGuardState_noPadding Live.bijective_rmap Live.postpnr_step_equiv.1
    (P := fun _ bits =>
      let out := SafeGuardOut.ofQ (SafeGuardOut.qtype.unpack bits)
      ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1))
    a0 (fun k => (inputs k).toQ) (fun _ => trivial) (fun q inp _ => by
      dsimp only
      rw [QType.unpack_pack]
      have h := safeGuard_never_shootThrough (SafeGuardState.ofQ q) (SafeGuardIn.ofQ inp)
      rwa [SafeGuardState.toQ_ofQ, SafeGuardIn.toQ_ofQ] at h) t

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

#print axioms Live.bijective_rmap
#print axioms Live.nl_sha256_verified
#print axioms Live.postpnr_step_equiv
#print axioms Live.mutant_nonequiv
#print axioms Live.safeguard_ihp_postpnr_verified
#print axioms Live.safeguard_ihp_postpnr_never_shootThrough
#print axioms Live.safeguard_ihp_postpnr_fault_clamps
#print axioms Live.safeguard_ihp_postpnr_trace_never_shootThrough

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    let msg :=
      "SafeGuardCert: expected 5 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+lrat), got ({imgs},{fms})"
    throwError "{msg}"
  for thm in [``Live.bijective_rmap, ``Live.mutant_nonequiv] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "SafeGuardCert: {thm} has non-std3 axiom {ax}"
  auditStd3PlusNativeObs [``Live.nl_sha256_verified] 1
  auditStd3PlusNativeObs
    [ ``Live.postpnr_step_equiv
    , ``Live.safeguard_ihp_postpnr_never_shootThrough
    , ``Live.safeguard_ihp_postpnr_fault_clamps
    , ``Live.safeguard_ihp_postpnr_trace_never_shootThrough ] 5
  auditStd3PlusNativeObs [``Live.safeguard_ihp_postpnr_verified] 6
  IO.println <| s!"SafeGuardCert AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, 5_pos+1_sha256_obs, " ++
    "strictly_std3_plus_obs=true"

end SafeGuardCert
