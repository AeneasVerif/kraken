/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusProjHelpers
public import Bao1xOssBusNetlist.OssBusWordPkgsChanPorts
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
meta import Bao1xOssBusNetlist.OssBusWordPkgsChanPorts

/-!
# Opt-In Live Zero-Gap x86-64 JIT CEC: BIO FIFO Channels `.fifo 0..3` (`OssBusLiveBioChanFifoCec`)

Certifies all four Yosys `0.65` synthesized Path 1 BIO FIFO channel netlists (`2,607` FF each,
dual-clock `sys_clk`/`p_clk`, `0x129000..0x12C000`) against `OssBus.BioChannel.qBioChannel` via
all 5 verified x86-64 JIT images (`imgs = 5`, `flat = 0`, ZERO open hypotheses, `<= std3` + obs):
1. `oss_bio_chan_fifo0_gl.v` (`base = 0x129000`) ≡ `qBioChannel 0x129000#24`
2. `oss_bio_chan_fifo1_gl.v` (`base = 0x12A000`) ≡ `qBioChannel 0x12A000#24`
3. `oss_bio_chan_fifo2_gl.v` (`base = 0x12B000`) ≡ `qBioChannel 0x12B000#24`
4. `oss_bio_chan_fifo3_gl.v` (`base = 0x12C000`) ≡ `qBioChannel 0x12C000#24`
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveBioChanFifoCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusRefinesBridge
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open Bao1xOssBusNetlist.OssBusProjHelpers
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveBioChanFifoCec.Live

private def runFifoChan {pkg : ModWordPkg} (pfx fileName top : String) (baseNat : Nat)
    (certName pkgName : Name) (cert : OssModWordCert pkg (qBioChannel (BitVec.ofNat 24 baseNat))) :
    MetaM Unit := do
  let baseE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 24) (mkRawNatLit baseNat)
  let stInvE ← withLocalDeclD `q (mkApp (mkConst ``QType.interp) (mkConst ``BioChanState.qtype))
    fun qF => mkLambdaFVars #[qF]
      (mkApp (mkConst ``BioChanDeadBitsInv) (mkApp (mkConst ``BioChanState.ofQ) qF))
  certifyProjectedZeroGapNativeX64 liveNs pfx fileName top true
    (mkConst ``BioChanIn.qtype) (mkConst ``BioChanState.qtype) (mkConst ``BioChanOut.qtype)
    (mkApp (mkConst ``qBioChannel) baseE) (mkApp (mkConst ``qBioChannel_wf) baseE)
    (mkConst certName) stInvE (mkApp (mkConst ``bioChanDeadBitsInv_preserved) baseE)
    (mkConst ``bioChanIsConst0) (mkConst ``bioChanMergedTgt) (mkConst ``bioChan_hConst0)
    (mkConst ``bioChan_hMerged) pkgName (qBioChannel (BitVec.ofNat 24 baseNat)) cert
    bioChanTickMap bioChanPiMap bioChanPoMap buildBioChanRMap
    (fun g => g != 2474)
    false

end

public section

set_option maxHeartbeats 700000 in
run_meta do
  runFifoChan "oss_bio_chan_fifo0" ossBioChanFifo0SynthPin.fileName "oss_bio_chan_fifo0"
    0x129000 ``bioChanFifo0Cert ``pkgBioChanFifo0 bioChanFifo0Cert

set_option maxHeartbeats 700000 in
run_meta do
  runFifoChan "oss_bio_chan_fifo1" ossBioChanFifo1SynthPin.fileName "oss_bio_chan_fifo1"
    0x12A000 ``bioChanFifo1Cert ``pkgBioChanFifo1 bioChanFifo1Cert

set_option maxHeartbeats 700000 in
run_meta do
  runFifoChan "oss_bio_chan_fifo2" ossBioChanFifo2SynthPin.fileName "oss_bio_chan_fifo2"
    0x12B000 ``bioChanFifo2Cert ``pkgBioChanFifo2 bioChanFifo2Cert

set_option maxHeartbeats 700000 in
run_meta do
  runFifoChan "oss_bio_chan_fifo3" ossBioChanFifo3SynthPin.fileName "oss_bio_chan_fifo3"
    0x12C000 ``bioChanFifo3Cert ``pkgBioChanFifo3 bioChanFifo3Cert

run_meta do
  let thms : List Name :=
    [ ``Live.oss_bio_chan_fifo0_zero_gap_verified
    , ``Live.oss_bio_chan_fifo1_zero_gap_verified
    , ``Live.oss_bio_chan_fifo2_zero_gap_verified
    , ``Live.oss_bio_chan_fifo3_zero_gap_verified ]
  let mut prf := mkConst thms.head!
  for nm in thms.tail! do prf ← mkAppM ``And.intro #[prf, mkConst nm]
  let bundleNm := liveNs ++ `bio_chan_fifo_all_verified
  let _ ← addThmC bundleNm (← inferType prf) prf
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLiveBioChanFifoCec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [bundleNm] 24
  IO.println s!"OssBusLiveBioChanFifoCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 4/4 <= std3"

end

end Bao1xOssBusNetlist.OssBusLiveBioChanFifoCec
