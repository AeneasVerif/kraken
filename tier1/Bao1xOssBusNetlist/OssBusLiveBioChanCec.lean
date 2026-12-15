/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusProjHelpers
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
meta import Bao1xOssBusNetlist.OssBusProjHelpers

/-!
# Opt-In Live Zero-Gap x86-64 JIT CEC: `oss_bio_chan` (`.sfr`, `2,607` FF, Dual-Clock)

Certifies Yosys `0.65` synthesized `oss_bio_chan_gl.v` (`2,607` FF, dual-clock `sys_clk`/`p_clk`,
`base = 0x124000`, `1,137,643` B) against `OssBus.BioChannel.qBioChannel 0x124000#24` (`2,842` FF)
via all 5 verified x86-64 JIT images (`NativeHmacHkdf`, `NativeWordAig`, `NativeElabAig`,
`NativeVerilogSpan`, `Tier1.Host.CecX64`; `imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly
`<= std3` + pinned `_native_obs`) plus structurally linked 1-bit flipped mutant (`rc = 10` SAT).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveBioChanCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusRefinesBridge
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open Bao1xOssBusNetlist.OssBusProjHelpers
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveBioChanCec.Live

end

public section

set_option maxHeartbeats 700000 in
run_meta do
  let baseE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 24) (mkRawNatLit 0x124000)
  let stInvE ← withLocalDeclD `q (mkApp (mkConst ``QType.interp) (mkConst ``BioChanState.qtype))
    fun qF => mkLambdaFVars #[qF]
      (mkApp (mkConst ``BioChanDeadBitsInv) (mkApp (mkConst ``BioChanState.ofQ) qF))
  certifyProjectedZeroGapNativeX64 liveNs "oss_bio_chan" ossBioChanSynthPin.fileName
    "oss_bio_chan" true
    (mkConst ``BioChanIn.qtype) (mkConst ``BioChanState.qtype) (mkConst ``BioChanOut.qtype)
    (mkApp (mkConst ``qBioChannel) baseE) (mkApp (mkConst ``qBioChannel_wf) baseE)
    (mkConst ``bioChanCert) stInvE (mkApp (mkConst ``bioChanDeadBitsInv_preserved) baseE)
    (mkConst ``bioChanIsConst0) (mkConst ``bioChanMergedTgt) (mkConst ``bioChan_hConst0)
    (mkConst ``bioChan_hMerged) ``pkgBioChan (qBioChannel 0x124000#24) bioChanCert
    bioChanTickMap bioChanPiMap bioChanPoMap buildBioChanRMap
    (fun g => g != 2474)
    true

run_meta do
  let prf ← mkAppM ``And.intro
    #[mkConst ``Live.oss_bio_chan_zero_gap_verified, mkConst ``Live.oss_bio_chan_mutant_nonequiv]
  let bundleNm := liveNs ++ `oss_bio_chan_all_verified
  let _ ← addThmC bundleNm (← inferType prf) prf
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLiveBioChanCec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [bundleNm] 7
  IO.println s!"OssBusLiveBioChanCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 1/1+mut <= std3 + obs"

end

end Bao1xOssBusNetlist.OssBusLiveBioChanCec
