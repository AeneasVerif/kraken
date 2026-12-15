/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusZeroGap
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

/-!
# Opt-In Live Zero-Gap x86-64 JIT CEC: Path 2 Daric OSS Bridges (`OssBusLiveDaricCec`)

Certifies all four Yosys `0.65` synthesized Path 2 open-source AMBA replacement bridge netlists
from `baochip/baochip-1x` (`oss-sim` @ `40a7b05be`) against `OssBus.DaricOssBridge` via all 5
verified x86-64 JIT images (`NativeHmacHkdf`, `NativeWordAig`, `NativeElabAig`,
`NativeVerilogSpan`, `Tier1.Host.CecX64`; `imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly
`<= std3` + pinned `_native_obs`):

1. `oss_ahb_to_apb_gl.v` (`56` FF) ≡ `qOssAhbToApb` (closed zero-gap + linked mutant).
2. `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF) ≡ `qOssAhbToApbBioMux` (closed zero-gap + linked mutant).
3. `oss_ahb_to_ahb_sync_b0_gl.v` (`83` FF) ≡ `qOssAhbToAhbSyncB0` (closed zero-gap).
4. `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF) ≡ `qOssAhbToAhbSync` (closed zero-gap + linked mutant).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveDaricCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveDaricCec.Live

private def buildAhbToApbBijectiveRMap (isBioMux : Bool) (rpt : ClockTraceReport) :
    Except String RMap := do
  let stMap := buildPathBitIndexMap OssAhbToApbState.qtype
  let mut es : Array RMapEntry := Array.mkEmpty rpt.flops.length
  for tf in rpt.flops do
    let nm := cleanYosysName tf.qBit.name
    let b := tf.qBit.bit
    let (gp, gb) : List String × Nat ← match nm with
      | "state_q" => .ok (["state_q"], b)
      | "uapbbdg.state_q" => .ok (["state_q"], b)
      | "PADDR" =>
        if b < 2 then .error s!"unexpected PADDR[{b}]"
        else .ok (["addr_q"], b - 2)
      | "paddrdec" =>
        if isBioMux then .ok (["addr_q"], b + 10) else .error s!"unexpected paddrdec[{b}]"
      | "PWRITE" => .ok (["wr_q"], 0)
      | "PPROT" => .ok (["pprot_q"], if b == 0 then 0 else 1)
      | "PSTRB" => .ok (["pstrb_q"], b)
      | "HRDATA" => .ok (["rwdata_q"], b)
      | other => .error s!"oss_ahb_to_apb unknown flop `{other}[{b}]`"
    let some gIdx := stMap.get? (gp, gb)
      | .error s!"oss_ahb_to_apb unknown state bit {gp}[{gb}]"
    es := es.push (.goldBit gIdx false)
  .ok { entries := es, piConsts := [] }

private def buildAhbToAhbSyncB0BijectiveRMap (rpt : ClockTraceReport) : Except String RMap := do
  let stMap := buildPathBitIndexMap OssAhbToAhbSyncB0State.qtype
  let mut es : Array RMapEntry := Array.mkEmpty rpt.flops.length
  for tf in rpt.flops do
    let nm := cleanYosysName tf.qBit.name
    let b := tf.qBit.bit
    let (gp, gb) : List String × Nat ← match nm with
      | "fsm_q" => .ok (["fsm_q"], b)
      | "HREADYOUTS" => .ok (["fsm_q"], 2)
      | "HRESPS" => .ok (["fsm_q"], 3)
      | "lock_trans_valid_q" => .ok (["lock_trans_valid_q"], 0)
      | "HADDRM" => .ok (["haddr_q"], b)
      | "HWRITEM" => .ok (["hwrite_q"], 0)
      | "HSIZEM" => .ok (["hsize_q"], b)
      | "HPROTM" => .ok (["hprot_q"], b)
      | "HMASTERM" => .ok (["hmaster_q"], b)
      | "HMASTLOCKM" => .ok (["hmastlock_q"], 0)
      | "hold_htrans_q" => .ok (["hold_htrans_msb_q"], 0)
      | "HRDATAS" => .ok (["hdata_q"], b)
      | "HTRANSM" => .ok (["htransm_msb_q"], 0)
      | other => .error s!"sync_b0 unknown flop `{other}[{b}]`"
    let some gIdx := stMap.get? (gp, gb)
      | .error s!"sync_b0 unknown state bit {gp}[{gb}]"
    es := es.push (.goldBit gIdx false)
  .ok { entries := es, piConsts := [] }

private def buildAhbToAhbSyncB1BijectiveRMap (rpt : ClockTraceReport) : Except String RMap := do
  let stMap := buildPathBitIndexMap OssAhbToAhbSyncState.qtype
  let mut es : Array RMapEntry := Array.mkEmpty rpt.flops.length
  for tf in rpt.flops do
    let nm := cleanYosysName tf.qBit.name
    let b := tf.qBit.bit
    let (gp, gb) : List String × Nat ← match nm with
      | "fsm_q" => .ok (["fsm_q"], b)
      | "HREADYOUTS" => .ok (["fsm_q"], 2)
      | "HRESPS" => .ok (["fsm_q"], 3)
      | "lock_trans_valid_q" => .ok (["lock_trans_valid_q"], 0)
      | "HADDRM" => .ok (["haddr_q"], b)
      | "HWRITEM" => .ok (["hwrite_q"], 0)
      | "HSIZEM" => .ok (["hsize_q"], b)
      | "HPROTM" => .ok (["hprot_q"], b)
      | "HMASTERM" => .ok (["hmaster_q"], b)
      | "HMASTLOCKM" => .ok (["hmastlock_q"], 0)
      | "hold_htrans_q" => .ok (["hold_htrans_q"], b)
      | "HRDATAS" => .ok (["hdata_q"], b)
      | "gen_burst.u_err_canc.HTRANSS" => .ok (["htransm_q"], b)
      | "HBURSTM" => .ok (["hburst_q"], b)
      | "gen_burst.u_err_canc.control_q" => .ok (["ec_control_q"], 0)
      | "gen_burst.u_err_canc.gen_q" => .ok (["ec_gen_q"], b)
      | other => .error s!"sync_b1 unknown flop `{other}[{b}]`"
    let some gIdx := stMap.get? (gp, gb)
      | .error s!"sync_b1 unknown state bit {gp}[{gb}]"
    es := es.push (.goldBit gIdx false)
  .ok { entries := es, piConsts := [] }

end

public section

-- 1. `oss_ahb_to_apb_gl.v` (56 FF) vs `qOssAhbToApb` (closed zero-gap + linked mutant)
set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "oss_ahb_to_apb" ossAhbToApbSynthPin.fileName
    "oss_ahb_to_apb" false
    (mkConst ``OssAhbToApbIn.qtype) (mkConst ``OssAhbToApbState.qtype)
    (mkConst ``OssAhbToApbOut.qtype) (mkConst ``qOssAhbToApb) (mkConst ``qOssAhbToApb_wf)
    (mkConst ``ossAhbToApbCert) ``pkgAhbToApb qOssAhbToApb ossAhbToApbCert
    (fun _ _ => .error "no ticks")
    (fun p b => if p == "HCLK" then .ok none else .ok (some ([p.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    (buildAhbToApbBijectiveRMap false) true

-- 2. `oss_ahb_to_apb_bio_mux_gl.v` (56 FF) vs `qOssAhbToApbBioMux` (closed zero-gap + mutant)
set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "oss_ahb_to_apb_bio_mux"
    ossAhbToApbBioMuxSynthPin.fileName "oss_ahb_to_apb_bio_mux" false
    (mkConst ``OssAhbToApbBioMuxIn.qtype) (mkConst ``OssAhbToApbState.qtype)
    (mkConst ``OssAhbToApbBioMuxOut.qtype) (mkConst ``qOssAhbToApbBioMux)
    (mkConst ``qOssAhbToApbBioMux_wf) (mkConst ``ossAhbToApbBioMuxCert) ``pkgBioMux
    qOssAhbToApbBioMux ossAhbToApbBioMuxCert
    (fun _ _ => .error "no ticks")
    (fun p b =>
      if p == "HCLK" then .ok none
      else if p == "PRDATA_VEC" then .ok (some (["prdata_vec", toString (b / 32)], b % 32))
      else .ok (some ([p.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    (buildAhbToApbBijectiveRMap true) true

-- 3. `oss_ahb_to_ahb_sync_b0_gl.v` (83 FF) vs `qOssAhbToAhbSyncB0` (closed zero-gap)
set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "oss_ahb_to_ahb_sync_b0"
    ossAhbToAhbSyncB0SynthPin.fileName "oss_ahb_to_ahb_sync" false
    (mkConst ``OssAhbToAhbSyncIn.qtype) (mkConst ``OssAhbToAhbSyncB0State.qtype)
    (mkConst ``OssAhbToAhbSyncOut.qtype) (mkConst ``qOssAhbToAhbSyncB0)
    (mkConst ``qOssAhbToAhbSyncB0_wf) (mkConst ``ossAhbToAhbSyncB0Cert) ``pkgSyncB0
    qOssAhbToAhbSyncB0 ossAhbToAhbSyncB0Cert
    (fun _ _ => .error "no ticks")
    (fun p b => if p == "HCLK" then .ok none else .ok (some ([p.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    buildAhbToAhbSyncB0BijectiveRMap false

-- 4. `oss_ahb_to_ahb_sync_b1_gl.v` (91 FF) vs `qOssAhbToAhbSync` (closed zero-gap + mutant)
set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "oss_ahb_to_ahb_sync_b1"
    ossAhbToAhbSyncB1SynthPin.fileName "oss_ahb_to_ahb_sync" false
    (mkConst ``OssAhbToAhbSyncIn.qtype) (mkConst ``OssAhbToAhbSyncState.qtype)
    (mkConst ``OssAhbToAhbSyncOut.qtype) (mkConst ``qOssAhbToAhbSync)
    (mkConst ``qOssAhbToAhbSync_wf) (mkConst ``ossAhbToAhbSyncB1Cert) ``pkgSyncB1
    qOssAhbToAhbSync ossAhbToAhbSyncB1Cert
    (fun _ _ => .error "no ticks")
    (fun p b => if p == "HCLK" then .ok none else .ok (some ([p.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    buildAhbToAhbSyncB1BijectiveRMap true

run_meta do
  let thms : List Name :=
    [ ``Live.oss_ahb_to_apb_sha256_verified
    , ``Live.oss_ahb_to_apb_bio_mux_sha256_verified
    , ``Live.oss_ahb_to_ahb_sync_b0_sha256_verified
    , ``Live.oss_ahb_to_ahb_sync_b1_sha256_verified
    , ``Live.oss_ahb_to_apb_zero_gap_verified
    , ``Live.oss_ahb_to_apb_bio_mux_zero_gap_verified
    , ``Live.oss_ahb_to_ahb_sync_b0_zero_gap_verified
    , ``Live.oss_ahb_to_ahb_sync_b1_zero_gap_verified
    , ``Live.oss_ahb_to_apb_mutant_nonequiv
    , ``Live.oss_ahb_to_apb_bio_mux_mutant_nonequiv
    , ``Live.oss_ahb_to_ahb_sync_b1_mutant_nonequiv ]
  let mut prf := mkConst thms.head!
  for nm in thms.tail! do prf ← mkAppM ``And.intro #[prf, mkConst nm]
  let bundleNm := liveNs ++ `daric_all_verified
  let _ ← addThmC bundleNm (← inferType prf) prf
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLiveDaricCec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [bundleNm] 27
  IO.println s!"OssBusLiveDaricCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 11/11 <= std3 + obs"

end

end Bao1xOssBusNetlist.OssBusLiveDaricCec
