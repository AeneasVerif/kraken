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
# Opt-In Live Zero-Gap x86-64 JIT CEC: `oss_bio_chan_gl.v` (`2,607` FF)

Certifies Yosys `0.65` synthesized dual-clock `oss_bio_chan_gl.v` (`sys_clk` `129` FF + `p_clk`
`2,478` FF = `2,607` FF) against `OssBus.BioChannel.qBioChannel 0x124000#24` (`2,842` FF, exact
`235`-FF constant/dead/merged `BioChanDeadBitsInv` including Yosys-merged `cmdAddr[0] = cmdErr`)
via all 5 verified x86-64 JIT images (`NativeHmacHkdf`, `NativeWordAig`, `NativeElabAig`,
`NativeVerilogSpan`, `Tier1.Host.CecX64`; `imgs = 5`, `flat = 0`, ZERO open hypotheses, strictly
`<= std3` + pinned `_native_obs`), plus structurally linked 1-bit negative-control mutant (`rc = 10`
SAT).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveBioChanCec

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open Bao1xOssBusNetlist.OssBusProjHelpers
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveBioChanCec.Live

private def mapBioChanCdcFlop (qMap : Std.HashMap (String × Nat) Nat)
    (sub : List String) (gb : Nat) : Except String RMapEntry :=
  match sub with
  | [_, _, "m_clkmode_0"] | [_, _, "m_clkmode_1"]
  | [_, _, "s_clkmode_0"] | [_, _, "s_clkmode_1"] => .ok (.constVal false)
  | ["wr", "sDom", "s_axil_awprot_reg"] | ["wr", "mDom", "m_axil_awprot_reg"]
  | ["rd", "sDom", "s_axil_arprot_reg"] | ["rd", "mDom", "m_axil_arprot_reg"] =>
    .ok (.constVal false)
  | ["wr", "sDom", "s_axil_wstrb_reg"] | ["wr", "mDom", "m_axil_wstrb_reg"] => .ok .free
  | ["wr", "sDom", "s_axil_awaddr_reg"] =>
    if gb ≥ 24 then .ok .free
    else lookupFlop qMap ("axil_cdc.axil_cdc_wr_inst.s_axil_awaddr_reg", gb)
  | ["wr", "mDom", "m_axil_awaddr_reg"] =>
    if gb ≥ 24 then .ok .free else lookupFlop qMap ("axi2ahb.AWADDR", gb)
  | ["rd", "sDom", "s_axil_araddr_reg"] =>
    if gb ≥ 24 then .ok .free
    else lookupFlop qMap ("axil_cdc.axil_cdc_rd_inst.s_axil_araddr_reg", gb)
  | ["rd", "mDom", "m_axil_araddr_reg"] =>
    if gb ≥ 24 then .ok .free else lookupFlop qMap ("axi2ahb.ARADDR", gb)
  | ["wr", "sDom", "s_axil_bresp_reg"] =>
    if gb == 0 then .ok (.constVal false) else lookupFlop qMap ("s_axil_payload_resp", 1)
  | ["wr", "mDom", "m_axil_bresp_reg"] =>
    if gb == 0 then .ok (.constVal false)
    else lookupFlop qMap ("axil_cdc.axil_cdc_wr_inst.m_axil_bresp_reg", 1)
  | ["rd", "sDom", "s_axil_rresp_reg"] =>
    if gb == 0 then .ok (.constVal false) else lookupFlop qMap ("s_axil_payload_resp_1", 1)
  | ["rd", "mDom", "m_axil_rresp_reg"] =>
    if gb == 0 then .ok (.constVal false)
    else lookupFlop qMap ("axil_cdc.axil_cdc_rd_inst.m_axil_rresp_reg", 1)
  | ["wr", "sDom", "s_axil_bvalid_reg"] => lookupFlop qMap ("s_axil_valid_2", 0)
  | ["wr", "mDom", "m_axil_awvalid_reg"] => lookupFlop qMap ("axi2ahb.AWVALID", 0)
  | ["wr", "mDom", "m_axil_wdata_reg"] => lookupFlop qMap ("axi2ahb.WDATA", gb)
  | ["wr", "mDom", "m_axil_wvalid_reg"] => lookupFlop qMap ("axi2ahb.WVALID", 0)
  | ["rd", "sDom", "s_axil_rdata_reg"] => lookupFlop qMap ("s_axil_payload_data_1", gb)
  | ["rd", "sDom", "s_axil_rvalid_reg"] => lookupFlop qMap ("s_axil_valid_4", 0)
  | ["rd", "mDom", "m_axil_arvalid_reg"] => lookupFlop qMap ("axi2ahb.ARVALID", 0)
  | ["wr", _, fld] => lookupFlop qMap (s!"axil_cdc.axil_cdc_wr_inst.{fld}", gb)
  | ["rd", _, fld] => lookupFlop qMap (s!"axil_cdc.axil_cdc_rd_inst.{fld}", gb)
  | _ => .error s!"chan cdc unknown {sub}"

private def mapBioChanA2aFlop (qMap : Std.HashMap (String × Nat) Nat)
    (sub : List String) (gb : Nat) : Except String RMapEntry :=
  match sub with
  | ["cmd", "read"] => lookupFlop qMap ("axi2ahb.axi2ahb_cmd.read", 0)
  | ["cmd", "cmdEmpty"] => lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_empty", 0)
  | ["cmd", "cmdErr"] => lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_err", 0)
  | ["cmd", "cmdRead"] => lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_read", 0)
  | ["cmd", "cmdId"] | ["cmd", "cmdLen"] => .ok (.constVal false)
  | ["cmd", "cmdSize"] =>
    if gb == 1 then .ok (.constVal false)
    else lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_fifo.dout", 2)
  | ["cmd", "cmdAddr"] =>
    if gb == 0 then lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_err", 0)
    else if gb < 24 then lookupFlop qMap ("axi2ahb.axi2ahb_cmd.cmd_fifo.dout", 8 + gb)
    else .ok .free
  | ["ctrl", "cmdCounter"] => lookupFlop qMap ("axi2ahb.axi2ahb_ctrl.cmd_counter", gb)
  | ["ctrl", "rdataPhase"] => lookupFlop qMap ("axi2ahb.axi2ahb_ctrl.rdata_phase", 0)
  | ["ctrl", "wdataPhase"] => lookupFlop qMap ("axi2ahb.axi2ahb_ctrl.wdata_phase", 0)
  | ["ctrl", "htrans"] => lookupFlop qMap ("axi2ahb.HTRANS", gb)
  | ["ctrl", "hburst"] => .ok (.constVal false)
  | ["ctrl", "hsize"] =>
    if gb == 1 then .ok (.constVal false) else lookupFlop qMap ("ahb2apb0", 1)
  | ["ctrl", "hwrite"] => lookupFlop qMap ("axi2ahb.HWRITE", 0)
  | ["ctrl", "haddr"] =>
    if gb ≥ 24 then .ok .free else lookupFlop qMap ("addr", gb)
  | ["wr", "burstCnt"] => lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.burst_cnt", gb)
  | ["wr", "dataFifo", "dout"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.data_fifo.dout", gb)
  | ["wr", "dataFifo", "doutEmpty"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.data_fifo.dout_empty", 0)
  | ["wr", "dataFifo", "ptrIn"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.data_fifo.ptr_in", gb)
  | ["wr", "dataFifo", "ptrOut"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.data_fifo.ptr_out", gb)
  | ["wr", "dataFifo", "fullMask"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.data_fifo.full_mask", gb)
  | ["wr", "dataFifo", "fifo", idx] =>
    lookupFlop qMap (s!"axi2ahb.axi2ahb_wr_fifo.data_fifo.fifo[{idx}]", gb)
  | ["wr", "respEmpty"] => lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.resp_empty", 0)
  | ["wr", "brespHi"] => lookupFlop qMap ("axi2ahb.axi2ahb_wr_fifo.resp_fifo.dout", 5)
  | ["wr", "bid"] => .ok .free
  | ["rd", "rvalid"] => lookupFlop qMap ("axi2ahb.RVALID", 0)
  | ["rd", "burstCnt"] => lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.burst_cnt", gb)
  | ["rd", "dataFifo", "dout"] =>
    if gb == 0 then lookupFlop qMap ("axi2ahb.RLAST", 0)
    else if gb == 1 then lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.dout", 2)
    else if gb < 6 then .ok .free
    else lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.dout", gb + 1)
  | ["rd", "dataFifo", "doutEmpty"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.dout_empty", 0)
  | ["rd", "dataFifo", "ptrIn"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.ptr_in", gb)
  | ["rd", "dataFifo", "ptrOut"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.ptr_out", gb)
  | ["rd", "dataFifo", "fullMask"] =>
    lookupFlop qMap ("axi2ahb.axi2ahb_rd_fifo.data_fifo.full_mask", gb)
  | ["rd", "dataFifo", "fifo", idx] =>
    if gb < 2 then lookupFlop qMap (s!"axi2ahb.axi2ahb_rd_fifo.data_fifo.fifo[{idx}]", gb)
    else if gb < 6 then .ok .free
    else lookupFlop qMap (s!"axi2ahb.axi2ahb_rd_fifo.data_fifo.fifo[{idx}]", gb - 4)
  | _ => .error s!"chan a2a unknown {sub}"

private def buildBioChanRMap (qMap : Std.HashMap (String × Nat) Nat)
    (stPaths : Array (List String × Nat)) : Except String RMap := do
  let mut es : Array RMapEntry := Array.mkEmpty stPaths.size
  for (gp, gb) in stPaths do
    let e ← match gp with
      | "cdc" :: sub => mapBioChanCdcFlop qMap sub gb
      | "a2a" :: sub => mapBioChanA2aFlop qMap sub gb
      | ["apb", "fsm"] => lookupFlop qMap ("fsm0", gb)
      | ["apb", "pstrbLo"] =>
        if gb == 2 then .ok (.constVal false) else lookupFlop qMap ("pstrb", gb)
      | ["apb", nm] => lookupFlop qMap (nm, gb)
      | _ => .error s!"chan unknown {gp}"
    es := es.push e
  .ok { entries := es, piConsts := [] }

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
    (fun clk _ =>
      if clk == "sys_clk" then .ok ["ticks", "tick_sys_clk"]
      else if clk == "p_clk" then .ok ["ticks", "tick_p_clk"]
      else .error s!"clk {clk}")
    (fun pNm b => match pNm with
      | "sys_clk" | "p_clk" => .ok none
      -- Explicitly allowlisted zero-fanout LiteX Endpoint stream framing pins
      | "s_axil_first" | "s_axil_last" | "s_axil_first_1" | "s_axil_last_1"
      | "s_axil_first_2" | "s_axil_last_2" | "s_axil_first_3" | "s_axil_last_3"
      | "s_axil_first_4" | "s_axil_last_4" => .ok none
      | "sys_rst" => .ok (some (["sys_rst"], 0))
      | "p_rst" => .ok (some (["p_rst"], 0))
      | "s_axil_valid" => .ok (some (["s", "aw", "valid"], 0))
      | "s_axil_payload_addr" => .ok (some (["s", "aw", "addr"], b))
      | "s_axil_payload_prot" => .ok (some (["s", "aw", "prot"], b))
      | "s_axil_valid_1" => .ok (some (["s", "w", "valid"], 0))
      | "s_axil_payload_data" => .ok (some (["s", "w", "data"], b))
      | "s_axil_payload_strb" => .ok (some (["s", "w", "strb"], b))
      | "s_axil_ready_2" => .ok (some (["s", "bready"], 0))
      | "s_axil_valid_3" => .ok (some (["s", "ar", "valid"], 0))
      | "s_axil_payload_addr_1" => .ok (some (["s", "ar", "addr"], b))
      | "s_axil_payload_prot_1" => .ok (some (["s", "ar", "prot"], b))
      | "s_axil_ready_4" => .ok (some (["s", "rready"], 0))
      | "prdata" | "pready" | "pslverr" => .ok (some ([pNm], b))
      | other => .error s!"oss_bio_chan unexpected PI `{other}[{b}]`")
    (fun gp gb => match gp with
      | ["s", "awready"] => .ok ("s_axil_ready", 0)
      | ["s", "wready"] => .ok ("s_axil_ready_1", 0)
      | ["s", "b", "resp"] => .ok ("s_axil_payload_resp", gb)
      | ["s", "b", "valid"] => .ok ("s_axil_valid_2", 0)
      | ["s", "arready"] => .ok ("s_axil_ready_3", 0)
      | ["s", "r", "data"] => .ok ("s_axil_payload_data_1", gb)
      | ["s", "r", "resp"] => .ok ("s_axil_payload_resp_1", gb)
      | ["s", "r", "valid"] => .ok ("s_axil_valid_4", 0)
      | [nm] => .ok (nm, gb)
      | _ => .error "po")
    buildBioChanRMap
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
