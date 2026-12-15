/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusZeroGap
public import Bao1xOssBusNetlist.OssBusWordPkgsPx2x9
import Tier1.Host.CecX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Tier1.Host.CecX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Bao1xOssBusNetlist.OssBusZeroGap
meta import Bao1xOssBusNetlist.OssBusWordPkgsPx2x9

/-!
# Opt-In Live Zero-Gap x86-64 JIT CEC: `oss_pxbar_2x9_bio_gl.v` (`3,416` FF)

Certifies Yosys `0.65` synthesized `oss_pxbar_2x9_bio_gl.v` (`3,416` FF, `2×9` BIO AXI4-Lite
crossbar) against `OssBus.PxbarCore.qOssPxbar2x9Bio` via all 5 verified x86-64 JIT images
(`NativeHmacHkdf`, `NativeWordAig`, `NativeElabAig`, `NativeVerilogSpan`, `Tier1.Host.CecX64`;
`imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly `<= std3` + pinned `_native_obs`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusRefinesBridge
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec.Live

private def sNames2x9 : Array String := #["s0_axil", "s1_axil"]

private def mNamesBio9 : Array String :=
  #["bio_bdma", "bio_imem0", "bio_imem1", "bio_imem2", "bio_imem3",
    "bio_fifo0", "bio_fifo1", "bio_fifo2", "bio_fifo3"]

private def buildPxbar2x9BijectiveRMap (rpt : ClockTraceReport) : Except String RMap := do
  let rmG ← buildPxbarRMap sNames2x9 mNamesBio9 (buildQBitMap rpt)
    (flattenLeafBitPathsArr Pxbar2x9State.qtype)
  let n := Pxbar2x9State.qtype.size
  let mut inv : Array Nat := Array.replicate n n
  for g in [0:n] do
    match rmG.entries.getD g .free with
    | .goldBit u false =>
      if u < n then inv := inv.set! u g else .error s!"bad u={u}"
    | _ => .error s!"non-bijective entry at {g}"
  let mut es : Array RMapEntry := Array.mkEmpty n
  for u in [0:n] do
    let g := inv[u]!
    if g ≥ n then .error s!"unmapped u={u}"
    es := es.push (.goldBit g false)
  .ok { entries := es, piConsts := [] }

end

public section

set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "oss_pxbar_2x9_bio" ossPxbar2x9BioSynthPin.fileName
    "oss_pxbar_2x9_bio" false
    (mkConst ``Pxbar2x9In.qtype) (mkConst ``Pxbar2x9State.qtype) (mkConst ``Pxbar2x9Out.qtype)
    (mkConst ``qOssPxbar2x9Bio) (mkConst ``qOssPxbar2x9Bio_wf) (mkConst ``pxbar2x9Cert)
    ``pkgPxbar2x9 qOssPxbar2x9Bio pxbar2x9Cert
    (fun _ _ => .error "no ticks")
    (pxbarMapPi sNames2x9 mNamesBio9)
    (pxbarMapPo sNames2x9 mNamesBio9)
    buildPxbar2x9BijectiveRMap false

end

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLivePxbar2x9Cec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [``Live.oss_pxbar_2x9_bio_zero_gap_verified] 6
  IO.println s!"OssBusLivePxbar2x9Cec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 1/1 <= std3 + obs"

end Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec
