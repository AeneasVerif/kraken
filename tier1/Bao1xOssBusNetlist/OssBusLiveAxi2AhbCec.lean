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
# Opt-In Live Zero-Gap x86-64 JIT CEC: `axi2ahb_gl.v` (`2,428` FF)

Certifies Yosys `0.65` synthesized `axi2ahb_gl.v` (`2,428` FF, including the `prgen_fifo`
`ptrOut == 31` priority-mux fallthrough) against `OssBus.Axi2Ahb.qAxi2Ahb` via all 5 verified
x86-64 JIT images (`NativeHmacHkdf`, `NativeWordAig`, `NativeElabAig`, `NativeVerilogSpan`,
`Tier1.Host.CecX64`; `imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly `<= std3` + pinned
`_native_obs`) plus structurally linked 1-bit negative-control mutant (`rc = 10` SAT).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec.Live

private def buildAxi2AhbBijectiveRMap (rpt : ClockTraceReport) : Except String RMap := do
  let qMap := buildQBitMap rpt
  let stPaths := flattenLeafBitPathsArr Axi2AhbState.qtype
  let nFF := rpt.flops.length
  let mut invArr : Array Nat := Array.replicate nFF stPaths.size
  for g in [0:stPaths.size] do
    let (gp, gb) := stPaths[g]!
    let key : String × Nat := match gp with
      | ["cmd", "read"] => ("axi2ahb_cmd.read", 0)
      | ["cmd", "cmdEmpty"] => ("axi2ahb_cmd.cmd_empty", 0)
      | ["cmd", "cmdErr"] => ("axi2ahb_cmd.cmd_err", 0)
      | ["cmd", "cmdRead"] => ("axi2ahb_cmd.cmd_read", 0)
      | ["cmd", "cmdSize"] => ("axi2ahb_cmd.cmd_fifo.dout", 2 + gb)
      | ["cmd", "cmdLen"] => ("axi2ahb_cmd.cmd_fifo.dout", 4 + gb)
      | ["cmd", "cmdAddr"] => ("axi2ahb_cmd.cmd_fifo.dout", 8 + gb)
      | ["cmd", "cmdId"] => ("axi2ahb_cmd.cmd_fifo.dout", 40 + gb)
      | ["ctrl", "cmdCounter"] => ("axi2ahb_ctrl.cmd_counter", gb)
      | ["ctrl", "rdataPhase"] => ("axi2ahb_ctrl.rdata_phase", 0)
      | ["ctrl", "wdataPhase"] => ("axi2ahb_ctrl.wdata_phase", 0)
      | ["ctrl", "htrans"] => ("HTRANS", gb)
      | ["ctrl", "hburst"] => ("HBURST", gb)
      | ["ctrl", "hsize"] => ("HSIZE", gb)
      | ["ctrl", "hwrite"] => ("HWRITE", 0)
      | ["ctrl", "haddr"] => ("HADDR", gb)
      | ["wr", "burstCnt"] => ("axi2ahb_wr_fifo.burst_cnt", gb)
      | ["wr", "dataFifo", "dout"] => ("HWDATA", gb)
      | ["wr", "dataFifo", "doutEmpty"] => ("axi2ahb_wr_fifo.data_fifo.dout_empty", 0)
      | ["wr", "dataFifo", "ptrIn"] => ("axi2ahb_wr_fifo.data_fifo.ptr_in", gb)
      | ["wr", "dataFifo", "ptrOut"] => ("axi2ahb_wr_fifo.data_fifo.ptr_out", gb)
      | ["wr", "dataFifo", "fullMask"] => ("axi2ahb_wr_fifo.data_fifo.full_mask", gb)
      | ["wr", "dataFifo", "fifo", idx] => (s!"axi2ahb_wr_fifo.data_fifo.fifo[{idx}]", gb)
      | ["wr", "respEmpty"] => ("axi2ahb_wr_fifo.resp_empty", 0)
      | ["wr", "brespHi"] => ("BRESP", 1)
      | ["wr", "bid"] => ("BID", gb)
      | ["rd", "rvalid"] => ("RVALID", 0)
      | ["rd", "burstCnt"] => ("axi2ahb_rd_fifo.burst_cnt", gb)
      | ["rd", "dataFifo", "dout"] =>
        if gb == 0 then ("RLAST", 0) else if gb == 1 then ("RRESP", 1)
        else if gb < 6 then ("RID", gb - 2) else ("RDATA", gb - 6)
      | ["rd", "dataFifo", "doutEmpty"] => ("axi2ahb_rd_fifo.data_fifo.dout_empty", 0)
      | ["rd", "dataFifo", "ptrIn"] => ("axi2ahb_rd_fifo.data_fifo.ptr_in", gb)
      | ["rd", "dataFifo", "ptrOut"] => ("axi2ahb_rd_fifo.data_fifo.ptr_out", gb)
      | ["rd", "dataFifo", "fullMask"] => ("axi2ahb_rd_fifo.data_fifo.full_mask", gb)
      | ["rd", "dataFifo", "fifo", idx] => (s!"axi2ahb_rd_fifo.data_fifo.fifo[{idx}]", gb)
      | _ => ("?", gb)
    let some u := qMap.get? key | .error s!"axi2ahb missing flop `{key.1}[{key.2}]`"
    invArr := invArr.set! u g
  let mut es : Array RMapEntry := Array.mkEmpty nFF
  for u in [0:nFF] do
    let g := invArr[u]!
    if g ≥ stPaths.size then .error s!"axi2ahb unmapped flop {u}"
    es := es.push (.goldBit g false)
  .ok { entries := es, piConsts := [] }

end

public section

set_option maxHeartbeats 700000 in
run_meta do
  certifyBijectiveZeroGapNativeX64 liveNs "axi2ahb" axi2AhbSynthPin.fileName "axi2ahb" false
    (mkConst ``Axi2AhbIn.qtype) (mkConst ``Axi2AhbState.qtype) (mkConst ``Axi2AhbOut.qtype)
    (mkConst ``qAxi2Ahb) (mkConst ``qAxi2Ahb_wf) (mkConst ``axi2AhbCert) ``pkgAxi2Ahb
    qAxi2Ahb axi2AhbCert
    (fun _ _ => .error "no ticks")
    (fun pNm b =>
      if pNm == "clk" then .ok none
      else if pNm == "reset" then .ok (some (["rst"], 0))
      else .ok (some ([pNm.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    buildAxi2AhbBijectiveRMap true

run_meta do
  let prf ← mkAppM ``And.intro
    #[mkConst ``Live.axi2ahb_zero_gap_verified, mkConst ``Live.axi2ahb_mutant_nonequiv]
  let bundleNm := liveNs ++ `axi2ahb_all_verified
  let _ ← addThmC bundleNm (← inferType prf) prf
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLiveAxi2AhbCec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [bundleNm] 7
  IO.println s!"OssBusLiveAxi2AhbCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 1/1+mut <= std3 + obs"

end

end Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec
