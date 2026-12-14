/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioModuleCec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
import Tier1.Host.None
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Lean
meta import LeanQbeAttest
meta import Tier1.Host.None
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Tier1.PostKit
meta import Bao1xNetlist.JitCecCore
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import Bao1xBioNetlist.BioModuleCec
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
meta import LeanQbe.T.Native.Std3Guard

/-!
# Opt-in Live `MetaM` Theorem Target for Fabricated BIO Leaves (`BioLivePioDividerThm`)

Opt-in Tier-1 theorem module (NOT in `defaultTargets` in `tier1/lakefile.toml`, so CI without the
external netlist stays green). When built with `BAOCHIP_BIO_NETLIST_DIR` pointing at the external
SHA-256-pinned `bio_netlist_redacted.v`:

1. Reads the external netlist **once** fail-closed via S0's `BioNetlistLocate.bioNetlistPath`
   (rejecting the in-repo placeholder and checking exact byte size `9,992,158`), then attests
   SHA-256 directly on the **exact in-memory `nlBytes` buffer** via LeanQbe's in-process verified
   x86-64 JIT `NativeHmacHkdf.sha256HashProc` (~20 ms, zero external `sha256sum` subprocess, zero
   TOCTOU file re-open), declaring `Live.bioNetlist_sha256_verified` (`<= std3` + `1`
   `_native_obs`).
2. Slices the already-verified byte buffer directly (`extractWantedModulesFast`) down to
   `cdc_blinded` (`9` FF, dual-clock `clk_a↑`/`clk_b↑`) and `pio_divider0` (`26` FF + child
   `SNPS_CLOCK_GATE_HIGH_pio_divider00`), lowers each via S1's `BioElab`, reorders PIs/POs directly
   on `ElabNetlist` (`reorderElabToGoldIo`), proves `fastCheckElabWf`, `fastCompileQSeqToAigSeq`,
   `fastElabToAigerSeq`, `PackedPerm16k.checkPermBijective`, and `fastBuildStepMiterProb` in Lean's
   kernel, and declares:
   - **`Live.cdcBlinded_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms; verified live at
     compile time via `cecInterpRealization`, `mode=std3_cond+verified_interp`)
   - **`Live.pioDivider0_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms; conditional-only
     at compile time when `runInterpCheck := false`, honestly logged as `mode=std3_cond_no_cec`,
     while `bio_live_leaf_cec` executes compiled `cecInterpRealization` over all 17 leaf modules
     including `pio_divider0..3`).
   Flipping `Tier1.Host.None` → `Tier1.Host.CecX64` closes both unconditionally via `runExec`
   (`mode=native_obs`, `<= std3 + 1 _native_obs`).
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace BioLivePioDividerThm

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open JitCecCore
open BioNetlistLocate
open Bao1xBioNetlist.BioElab
open Bao1xBioNetlist.BioModuleCec

public section

/-- Lift a verified `sha256HashProc` execution postcondition directly into
`sha256Digest msgSb.toList = expected` (`<= std3`). -/
theorem bioLeafSha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! :=
    hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

end

meta section

/-- Fast native-`String.splitOn` extractor isolating `module <name> ... endmodule` blocks directly
from the in-memory verified `nlBytes` buffer (zero TOCTOU file re-open, ~968 module chunks instead
of 10M-byte bytecode loops). -/
private def extractWantedModulesFast (bytes : ByteArray) (wanted : List String) : String :=
  Id.run do
  let txt := "\n" ++ String.fromUTF8! bytes
  let parts := txt.splitOn "\nmodule "
  let mut out : Array String := #[]
  for seg in parts.drop 1 do
    let modNm := String.ofList (seg.toList.takeWhile fun c => c.isAlphanum || c == '_')
    if wanted.contains modNm then
      match seg.splitOn "\nendmodule" with
      | body :: _ => out := out.push ("module " ++ body ++ "\nendmodule\n")
      | [] => pure ()
  return String.join out.toList

end

public section
run_meta do
  Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``sha256HashProc
  Core.withCurrHeartbeats <|
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfReal
  let t0 ← IO.monoMsNow
  -- 1. Single-read fail-closed locate + exact size + verified x86-64 JIT SHA-256 attestation
  --    (zero external subprocesses, zero TOCTOU file re-open)
  let nlPath ← bioNetlistPath
  let nlBytes ← IO.FS.readBinFile nlPath
  if isPlaceholderBytes nlBytes then
    throwError "BioLivePioDividerThm: refusing to run on in-repo placeholder `{nlPath}`"
  unless nlBytes.size == bioNetlistSize do
    throwError "BioLivePioDividerThm: size mismatch {nlBytes.size} != {bioNetlistSize}"
  let (shaRes, hShaPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] {}
  unless shaRes.rc == 1 && shaRes.outputs.size == 1 do
    throwError "BioLivePioDividerThm: sha256HashProc failed (rc={shaRes.rc})"
  let gotShaBA := shaRes.outputs[0]!
  unless gotShaBA.toList == bioNetlistSha256Bytes do
    throwError "BioLivePioDividerThm: SHA-256 mismatch against pinned BioArtifacts.bioNetlistSha256"
  Core.withCurrHeartbeats do
    let shaParts ← Tier1.PostKit.destructNativePost hShaPost 1 (some 1)
    let msgSb := shaParts.inSbs[0]!
    let outSb := (shaParts.outSbs?.getD #[])[0]!
    let expectedE := mkConst ``bioNetlistSha256Bytes
    let hShaOut := Tier1.PostKit.mkSbToListEqOfList outSb expectedE
    let shaPrf := mkApp6 (mkConst ``bioLeafSha256Digest_eq_of_runExecPost)
      msgSb outSb shaParts.rcE expectedE hShaPost hShaOut
    let nlBytesNm := `BioLivePioDividerThm.Live.bioNetlist_bytes
    addDecl <| .defnDecl
      { name := nlBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
      , hints := .regular 0, safety := .safe }
    let shaThmTy ← mkEq
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst nlBytesNm)))
      expectedE
    addDecl <| .thmDecl
      { name := `BioLivePioDividerThm.Live.bioNetlist_sha256_verified
      , levelParams := [], type := shaThmTy, value := shaPrf }
  let tRead ← IO.monoMsNow
  -- 2. Slice target leaves directly from SHA-256-verified `nlBytes` (no TOCTOU re-open)
  let (rawDesign, classified) ← Core.withCurrHeartbeats do
    let wanted := ["cdc_blinded", "pio_divider0", "SNPS_CLOCK_GATE_HIGH_pio_divider00"]
    let sliced := extractWantedModulesFast nlBytes wanted
    let rawDesign ← IO.ofExcept (parseDesign sliced)
    let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
    pure (rawDesign, classified)
  let tParse ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [Slice]: verified SHA-256 on {nlBytes.size} B \
({tRead - t0} ms), parsed {rawDesign.modules.length} modules ({tParse - tRead} ms)"
  -- 3. Live theorem #1: `cdc_blinded` (9 FF, dual-clock clk_a/clk_b) vs `qCdcBlinded`
  let (cdcThm, cdcMode, invCntCdc) ← Core.withCurrHeartbeats do
    let lowCdc ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified "cdc_blinded"
      { tieDftZero := true, dropScanOuts := true
      , autoAliasCtsTo? := some "clk_b", multiClock := true, rebuildIcg := false }
    let regCdc := disambiguateReportRegKeys lowCdc.report
    let alCdc ← IO.ofExcept <| alignModule
      CdcBlindedIn.qtype CdcBlindedState.qtype CdcBlindedOut.qtype cdcBlindedAlignSpec
      lowCdc.elabBase lowCdc.domains lowCdc.multiClock
      lowCdc.piBitKeysMsb lowCdc.poBitKeysMsb regCdc
    let nlCdc ← IO.ofExcept <|
      reorderElabToGoldIo CdcBlindedIn.qtype CdcBlindedOut.qtype lowCdc.elabNet alCdc
    let some gGoldCdc := fastCompileQSeqToAigSeq qCdcBlinded
      | throwError "BioLivePioDividerThm: fastCompileQSeqToAigSeq qCdcBlinded failed"
    let some gImplCdc := fastElabToAigerSeq nlCdc
      | throwError "BioLivePioDividerThm: fastElabToAigerSeq nlCdc failed"
    let (invCdc, invCntCdc, misCdc) := inferFlopPolarities gGoldCdc gImplCdc alCdc.flopPerm []
    unless misCdc == 0 do
      throwError "BioLivePioDividerThm: cdc_blinded simulation mismatch ({misCdc})"
    let rmCdc ← IO.ofExcept <| buildSignedRMap alCdc.flopPerm invCdc []
    let (cdcThm, cdcMode) ← Core.withCurrHeartbeats <| declareElabTraceEquivLive
      `BioLivePioDividerThm.Live "cdcBlinded"
      ``CdcBlindedIn.qtype ``CdcBlindedState.qtype ``CdcBlindedOut.qtype
      ``qCdcBlinded ``qCdcBlinded_wf
      qCdcBlinded nlCdc rmCdc
    pure (cdcThm, cdcMode, invCntCdc)
  let tCdc ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [cdc_blinded]: declared `{cdcThm}` \
(9 FF, inv={invCntCdc}, mode={cdcMode.describe}, {tCdc - tParse} ms)"
  -- 4. Live theorem #2: `pio_divider0` (26 FF, single-clock clk) vs `qPioDivider`
  let (pioThm, pioMode, invCntPio) ← Core.withCurrHeartbeats do
    let lowPio ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified "pio_divider0"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
    let regPio := disambiguateReportRegKeys lowPio.report
    let alPio ← IO.ofExcept <| alignModule
      PioDividerIn.qtype PioDividerState.qtype PioDividerOut.qtype
      (pioDividerAlignSpec "pio_divider0")
      lowPio.elabBase lowPio.domains lowPio.multiClock
      lowPio.piBitKeysMsb lowPio.poBitKeysMsb regPio
    let nlPio ← IO.ofExcept <|
      reorderElabToGoldIo PioDividerIn.qtype PioDividerOut.qtype lowPio.elabNet alPio
    let some gGoldPio := fastCompileQSeqToAigSeq qPioDivider
      | throwError "BioLivePioDividerThm: fastCompileQSeqToAigSeq qPioDivider failed"
    let some gImplPio := fastElabToAigerSeq nlPio
      | throwError "BioLivePioDividerThm: fastElabToAigerSeq nlPio failed"
    let (invPio, invCntPio, misPio) := inferFlopPolarities gGoldPio gImplPio alPio.flopPerm []
    unless misPio == 0 do
      throwError "BioLivePioDividerThm: pio_divider0 simulation mismatch ({misPio})"
    let rmPio ← IO.ofExcept <| buildSignedRMap alPio.flopPerm invPio []
    let (pioThm, pioMode) ← Core.withCurrHeartbeats <| declareElabTraceEquivLive
      `BioLivePioDividerThm.Live "pioDivider0"
      ``PioDividerIn.qtype ``PioDividerState.qtype ``PioDividerOut.qtype
      ``qPioDivider ``qPioDivider_wf
      qPioDivider nlPio rmPio (shardSize := 2) (runInterpCheck := false)
    pure (pioThm, pioMode, invCntPio)
  let tEnd ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [pio_divider0]: declared `{pioThm}` \
(26 FF, inv={invCntPio}, mode={pioMode.describe}, {tEnd - tCdc} ms, total={tEnd - t0} ms)"
end

#print axioms Live.bioNetlist_sha256_verified
#print axioms Live.cdcBlinded_bv_traceEquiv_of_cecPost
#print axioms Live.pioDivider0_bv_traceEquiv_of_cecPost

run_meta do
  auditStd3PlusNativeObs [``Live.bioNetlist_sha256_verified] 1
  for nm in [``Live.cdcBlinded_bv_traceEquiv_of_cecPost,
             ``Live.pioDivider0_bv_traceEquiv_of_cecPost] do
    let axs ← collectAxioms nm
    for ax in axs do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "BioLivePioDividerThm: `{nm}` has non-std3 axiom {ax}"
  IO.println "BioLivePioDividerThm AXIOM AUDIT OK: sha256=1_obs, leaf_thms=std3"

end BioLivePioDividerThm
