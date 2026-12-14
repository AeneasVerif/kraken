/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusChanCommon
import Tier1.Host.CecX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Tier1.Host.CecX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Bao1xOssBusNetlist.OssBusChanCommon

/-!
# Opt-In Live x86-64 JIT Gate-Level CEC: `axi2ahb_gl.v` (`2,428` FF)

Certifies Yosys `0.65` synthesized `axi2ahb_gl.v` (`2,428` FF, `122` POs) against
`OssBus.Axi2Ahb.qAxi2Ahb` (`2,428` FF) using verified x86-64 `NativeHmacHkdf.sha256HashProc` +
`Tier1.Host.CecX64` (`cecProc`), plus 1-bit negative-control mutant (`rc = 10` SAT) and inline
axiom audit (`imgs = 2`, `flat = 0`, strictly `<= std3` + pinned `_native_obs`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open Bao1xOssBusNetlist.OssBusChanCommon
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec.Live

private def buildAxi2AhbRMap (qMap : Std.HashMap (String × Nat) Nat)
    (stPaths : Array (List String × Nat)) : Except String RMap := do
  let mut es : Array RMapEntry := Array.mkEmpty stPaths.size
  for (gp, gb) in stPaths do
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
    es := es.push (← lookupFlop qMap key)
  .ok { entries := es, piConsts := [] }

end

public section

set_option maxHeartbeats 700000 in
run_meta do
  certifyLargeChannelX64 liveNs "axi2ahb" axi2AhbSynthPin.fileName "axi2ahb" false
    (mkConst ``Axi2AhbIn.qtype) (mkConst ``Axi2AhbState.qtype) (mkConst ``Axi2AhbOut.qtype)
    (mkConst ``qAxi2Ahb) (mkConst ``qAxi2Ahb_wf) qAxi2Ahb
    (fun _ _ => .error "no ticks")
    (fun pNm b =>
      if pNm == "clk" then .ok none
      else if pNm == "reset" then .ok (some (["rst"], 0))
      else .ok (some ([pNm.toLower], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm.toUpper, gb) | _ => .error "po")
    buildAxi2AhbRMap

end

#print axioms Live.axi2ahb_sha256_verified
#print axioms Live.axi2ahb_miter_equiv
#print axioms Live.axi2ahb_netlist_equiv
#print axioms Live.axi2ahb_mutant_nonequiv

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 2 && fms == 0 do
    throwError "OssBusLiveAxi2AhbCec: expected imgs=2, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs
    [ ``Live.axi2ahb_sha256_verified, ``Live.axi2ahb_miter_equiv
    , ``Live.axi2ahb_netlist_equiv, ``Live.axi2ahb_mutant_nonequiv ] 1
  IO.println s!"OssBusLiveAxi2AhbCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 4/4 <= std3 + obs"

end Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec
