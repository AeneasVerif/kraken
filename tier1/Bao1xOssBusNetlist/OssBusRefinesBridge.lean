/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusChanCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus
public meta import Lean
public meta import Bao1xOssBusNetlist.OssBusChanCommon
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus

/-!
# Pure `<= std3` Projected State Extractor & Shared `Pxbar` Alignment (`OssBusRefinesBridge`)

Host-image-free shared helpers for the 5-image zero-gap `OssBus` netlist suite:
1. `rmProjSt`: pure `<= std3` projected bit-vector state extractor (`nFF ≤ State.size`) used by
   `OssBusZeroGap.oss_zero_gap_projected_live` and `OssBusLiveRefinesAmbaBus`.
2. Fail-closed `Pxbar` port & flop alignment helpers (`pxbarMapPi` with explicit allowlist of the
   12 zero-fanout LiteX Endpoint framing / `prot` suffixes, `pxbarMapPo`, and `buildPxbarRMap`).
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusRefinesBridge

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open Bao1xOssBusNetlist.OssBusChanCommon

/-! ## 1. Pure `<= std3` Projected State Extractor (`rmProjSt`) -/

@[expose] public section

/-- Projected bit-vector extractor for a non-bijective `RMap` (`gImpl` → `gGold`) given a
right-inverse map `invIdx : Fin nFF → Fin State.size` selecting one live Gold bit per Impl FF. -/
def rmProjSt {State : QType} {nFF : Nat} (invIdx : Fin nFF → Fin State.size)
    (qSt : State.interp) : BitVec nFF :=
  bvOfFn fun u => (State.pack qSt).getLsbD (invIdx u).val

end

/-! ## 2. Fail-Closed `Pxbar` Port & Flop Alignment Helpers -/

public meta section

/-- Explicitly allowlisted zero-fanout LiteX `Endpoint` stream framing and unused `prot` PI
suffixes across `oss_pxbar_{1x9_bio,2x9_bio,2x15_full}_gl.v` (`0` cell fanout, `0` assigns). -/
private def unusedPxbarPiSuffixes : Array String :=
  #["_first", "_last", "_first_1", "_last_1", "_first_2", "_last_2",
    "_first_3", "_last_3", "_first_4", "_last_4", "_payload_prot", "_payload_prot_1"]

/-- Map Migen `AXILiteCrossbar` PI port names to Quartz `Pxbar*In` paths (fail-closed on any
unknown PI outside the explicit mapped ports and `unusedPxbarPiSuffixes`). -/
def pxbarMapPi (sNames mNames : Array String) (pNm : String) (b : Nat) :
    Except String (Option (List String × Nat)) := do
  if pNm == "sys_clk" then return none
  if pNm == "sys_rst" then return some (["rst"], 0)
  let matchSlave (pfx : String) (sPath : List String) : Option (List String × Nat) :=
    if pNm == pfx ++ "_valid" then some (sPath ++ ["aw", "valid"], 0)
    else if pNm == pfx ++ "_payload_addr" then some (sPath ++ ["aw", "addr"], b)
    else if pNm == pfx ++ "_valid_1" then some (sPath ++ ["w", "valid"], 0)
    else if pNm == pfx ++ "_payload_data" then some (sPath ++ ["w", "data"], b)
    else if pNm == pfx ++ "_payload_strb" then some (sPath ++ ["w", "strb"], b)
    else if pNm == pfx ++ "_ready_2" then some (sPath ++ ["bready"], 0)
    else if pNm == pfx ++ "_valid_3" then some (sPath ++ ["ar", "valid"], 0)
    else if pNm == pfx ++ "_payload_addr_1" then some (sPath ++ ["ar", "addr"], b)
    else if pNm == pfx ++ "_ready_4" then some (sPath ++ ["rready"], 0)
    else none
  if sNames.size == 1 then
    if let some r := matchSlave sNames[0]! ["s"] then return some r
  else
    if let some r := matchSlave sNames[0]! ["s0"] then return some r
    if let some r := matchSlave sNames[1]! ["s1"] then return some r
  for idx in [0:mNames.size] do
    let pfx := mNames[idx]!
    let mp := ["m", toString idx]
    if pNm == pfx ++ "_ready" then return some (mp ++ ["awready"], 0)
    else if pNm == pfx ++ "_ready_1" then return some (mp ++ ["wready"], 0)
    else if pNm == pfx ++ "_valid_2" then return some (mp ++ ["b", "valid"], 0)
    else if pNm == pfx ++ "_payload_resp" then return some (mp ++ ["b", "resp"], b)
    else if pNm == pfx ++ "_ready_3" then return some (mp ++ ["arready"], 0)
    else if pNm == pfx ++ "_valid_4" then return some (mp ++ ["r", "valid"], 0)
    else if pNm == pfx ++ "_payload_data_1" then return some (mp ++ ["r", "data"], b)
    else if pNm == pfx ++ "_payload_resp_1" then return some (mp ++ ["r", "resp"], b)
  for pfx in sNames do
    if unusedPxbarPiSuffixes.any (fun suf => pNm == pfx ++ suf) then return none
  for pfx in mNames do
    if unusedPxbarPiSuffixes.any (fun suf => pNm == pfx ++ suf) then return none
  .error s!"pxbarMapPi: unexpected PI `{pNm}[{b}]`"

/-- Map Quartz `Pxbar*Out` paths to Migen `AXILiteCrossbar` PO port names. -/
def pxbarMapPo (sNames mNames : Array String) (gp : List String) (gb : Nat) :
    Except String (String × Nat) := do
  let slaveRsp (pfx : String) : List String → Except String (String × Nat)
    | ["awready"] => .ok (pfx ++ "_ready", 0)
    | ["wready"] => .ok (pfx ++ "_ready_1", 0)
    | ["b", "valid"] => .ok (pfx ++ "_valid_2", 0)
    | ["b", "resp"] => .ok (pfx ++ "_payload_resp", gb)
    | ["arready"] => .ok (pfx ++ "_ready_3", 0)
    | ["r", "valid"] => .ok (pfx ++ "_valid_4", 0)
    | ["r", "data"] => .ok (pfx ++ "_payload_data_1", gb)
    | ["r", "resp"] => .ok (pfx ++ "_payload_resp_1", gb)
    | other => .error s!"slaveRsp {other}"
  let masterReq (pfx : String) : List String → Except String (String × Nat)
    | ["aw", "valid"] => .ok (pfx ++ "_valid", 0)
    | ["aw", "addr"] => .ok (pfx ++ "_payload_addr", gb)
    | ["w", "valid"] => .ok (pfx ++ "_valid_1", 0)
    | ["w", "data"] => .ok (pfx ++ "_payload_data", gb)
    | ["w", "strb"] => .ok (pfx ++ "_payload_strb", gb)
    | ["bready"] => .ok (pfx ++ "_ready_2", 0)
    | ["ar", "valid"] => .ok (pfx ++ "_valid_3", 0)
    | ["ar", "addr"] => .ok (pfx ++ "_payload_addr_1", gb)
    | ["rready"] => .ok (pfx ++ "_ready_4", 0)
    | other => .error s!"masterReq {other}"
  match gp with
  | "s" :: sub => slaveRsp sNames[0]! sub
  | "s0" :: sub => slaveRsp sNames[0]! sub
  | "s1" :: sub => slaveRsp sNames[1]! sub
  | "m" :: idxStr :: sub =>
    let some idx := idxStr.toNat? | .error s!"bad m idx {idxStr}"
    masterReq mNames[idx]! sub
  | other => .error s!"pxbar po {other}"

private def mapPxbarSlaveFlop (qMap : Std.HashMap (String × Nat) Nat)
    (isWr : Bool) (nS : Nat) (sIdx : Nat) (sPfx : String) (sub : List String) (gb : Nat) :
    Except String RMapEntry := do
  let inst :=
    if isWr then "axil_crossbar.axil_crossbar_wr_inst"
    else "axil_crossbar.axil_crossbar_rd_inst"
  let sif := s!"{inst}.s_ifaces[{sIdx}]"
  match sub with
  | ["sFifo", "fifo_wr_ptr_reg"] => lookupFlop qMap (s!"{sif}.fifo_wr_ptr_reg", gb)
  | ["sFifo", "fifo_rd_ptr_reg"] => lookupFlop qMap (s!"{sif}.fifo_rd_ptr_reg", gb)
  | ["sFifo", "fifo_select", kStr] => lookupFlop qMap (s!"{sif}.fifo_select[{kStr}]", gb)
  | ["sFifo", "fifo_decerr", kStr] => lookupFlop qMap (s!"{sif}.fifo_decerr[{kStr}]", 0)
  | ["sFifo", "fifo_rd_select_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_select", gb)
    else lookupFlop qMap (s!"{sif}.fifo_rd_select_reg", gb)
  | ["sFifo", "fifo_rd_decerr_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_decerr", 0)
    else lookupFlop qMap (s!"{sif}.fifo_rd_decerr_reg", 0)
  | ["sFifo", "fifo_rd_valid_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_valid", 0)
    else lookupFlop qMap (s!"{sif}.fifo_rd_valid_reg", 0)
  | ["sFifo", "fifo_half_full_reg"] => lookupFlop qMap (s!"{sif}.fifo_half_full_reg", 0)
  | ["sAddr", "state_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.state_reg", 0)
  | ["sAddr", "s_axil_aready_reg"] =>
    if nS == 1 then
      lookupFlop qMap
        (if isWr then s!"{inst}.int_s_axil_awready" else s!"{inst}.int_s_axil_arready", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_aready", 0)
  | ["sAddr", "m_select_reg"] => lookupFlop qMap (s!"{sif}.a_select", gb)
  | ["sAddr", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_axil_avalid", 0)
  | ["sAddr", "m_decerr_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_decerr_reg", 0)
  | ["sAddr", "m_wc_valid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_wc_valid", 0)
  | ["sAddr", "m_rc_valid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_rc_valid", 0)
  | ["sWCtl", "w_select_reg"] => lookupFlop qMap (s!"{sif}.w_select_reg", gb)
  | ["sWCtl", "w_drop_reg"] => lookupFlop qMap (s!"{sif}.w_drop_reg", 0)
  | ["sWCtl", "w_select_valid_reg"] => lookupFlop qMap (s!"{sif}.w_select_valid_reg", 0)
  | ["sReg", "aw", "s_axil_aready_reg"] => lookupFlop qMap (s!"{sPfx}_ready", 0)
  | ["sReg", "aw", "m_axil_aaddr_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_awaddr", sIdx * 32 + gb)
  | ["sReg", "aw", "m_axil_avalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_awvalid", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_avalid", 0)
  | ["sReg", "w", "s_axil_wready_reg"] => lookupFlop qMap (s!"{sPfx}_ready_1", 0)
  | ["sReg", "w", "m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_wdata", sIdx * 32 + gb)
  | ["sReg", "w", "m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_wstrb", sIdx * 4 + gb)
  | ["sReg", "w", "m_axil_wvalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_wvalid", 0)
    else lookupFlop qMap (s!"{sif}.reg_inst.genblk2.m_axil_wvalid_reg", 0)
  | ["sReg", "w", "temp_m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wdata_reg", gb)
  | ["sReg", "w", "temp_m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wstrb_reg", gb)
  | ["sReg", "w", "temp_m_axil_wvalid_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wvalid_reg", 0)
  | ["sReg", "b", "m_axil_bready_reg"] => lookupFlop qMap (s!"{sif}.m_axil_bready_mux", 0)
  | ["sReg", "b", "s_axil_bresp_reg"] => lookupFlop qMap (s!"{sPfx}_payload_resp", gb)
  | ["sReg", "b", "s_axil_bvalid_reg"] => lookupFlop qMap (s!"{sPfx}_valid_2", 0)
  | ["sReg", "ar", "s_axil_aready_reg"] => lookupFlop qMap (s!"{sPfx}_ready_3", 0)
  | ["sReg", "ar", "m_axil_aaddr_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_araddr", sIdx * 32 + gb)
  | ["sReg", "ar", "m_axil_avalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_arvalid", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_avalid", 0)
  | ["sReg", "r", "m_axil_rready_reg"] => lookupFlop qMap (s!"{sif}.m_axil_rready_mux", 0)
  | ["sReg", "r", "s_axil_rdata_reg"] => lookupFlop qMap (s!"{sPfx}_payload_data_1", gb)
  | ["sReg", "r", "s_axil_rresp_reg"] => lookupFlop qMap (s!"{sPfx}_payload_resp_1", gb)
  | ["sReg", "r", "s_axil_rvalid_reg"] => lookupFlop qMap (s!"{sPfx}_valid_4", 0)
  | ["sReg", "r", "temp_s_axil_rdata_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rdata_reg", gb)
  | ["sReg", "r", "temp_s_axil_rresp_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rresp_reg", gb)
  | ["sReg", "r", "temp_s_axil_rvalid_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rvalid_reg", 0)
  | other => .error s!"slave flop {other}"

private def mapPxbarMasterFlop (qMap : Std.HashMap (String × Nat) Nat)
    (isWr : Bool) (mIdx : Nat) (mPfx : String) (sub : List String) (gb : Nat) :
    Except String RMapEntry := do
  let inst :=
    if isWr then "axil_crossbar.axil_crossbar_wr_inst"
    else "axil_crossbar.axil_crossbar_rd_inst"
  let mif := s!"{inst}.m_ifaces[{mIdx}]"
  match sub with
  | ["fifo", "fifo_wr_ptr_reg"] => lookupFlop qMap (s!"{mif}.fifo_wr_ptr_reg", gb)
  | ["fifo", "fifo_rd_ptr_reg"] => lookupFlop qMap (s!"{mif}.fifo_rd_ptr_reg", gb)
  | ["fifo", "fifo_half_full_reg"] => lookupFlop qMap (s!"{mif}.fifo_half_full_reg", 0)
  | ["fifo", "fifo_select", kStr] => lookupFlop qMap (s!"{mif}.fifo_select[{kStr}]", 0)
  | ["wCtl", "w_select_reg"] => lookupFlop qMap (s!"{mif}.w_select_reg", 0)
  | ["wCtl", "w_select_valid_reg"] => lookupFlop qMap (s!"{mif}.w_select_valid_reg", 0)
  | ["wCtl", "w_select_new_reg"] => lookupFlop qMap (s!"{mif}.w_select_new_reg", 0)
  | ["arb", "grant_reg"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant", 0)
  | ["arb", "grant0"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant", 0)
  | ["arb", "grant_encoded"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant_encoded", 0)
  | ["arb", "grant_valid"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant_valid", 0)
  | ["arb", "mask_reg"] => lookupFlop qMap (s!"{mif}.a_arb_inst.mask_reg", gb)
  | ["reg", "s_axil_aready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk1.genblk1.s_axil_arready_reg", 0)
  | ["reg", "m_axil_aaddr_reg"] => lookupFlop qMap (s!"{mPfx}_payload_addr_1", gb)
  | ["reg", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid_3", 0)
  | ["reg", "aw", "s_axil_aready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk1.genblk1.s_axil_awready_reg", 0)
  | ["reg", "aw", "m_axil_aaddr_reg"] => lookupFlop qMap (s!"{mPfx}_payload_addr", gb)
  | ["reg", "aw", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid", 0)
  | ["reg", "w", "s_axil_wready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.s_axil_wready_reg", 0)
  | ["reg", "w", "m_axil_wdata_reg"] => lookupFlop qMap (s!"{mPfx}_payload_data", gb)
  | ["reg", "w", "m_axil_wstrb_reg"] => lookupFlop qMap (s!"{mPfx}_payload_strb", gb)
  | ["reg", "w", "m_axil_wvalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid_1", 0)
  | ["reg", "w", "temp_m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wdata_reg", gb)
  | ["reg", "w", "temp_m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wstrb_reg", gb)
  | ["reg", "w", "temp_m_axil_wvalid_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wvalid_reg", 0)
  | other => .error s!"master flop {other}"

/-- Build the exact 1:1 `RMap` (`impl → gold`) for any `oss_pxbar_*_gl.v` crossbar netlist. -/
def buildPxbarRMap (sNames mNames : Array String)
    (qMap : Std.HashMap (String × Nat) Nat) (stPaths : Array (List String × Nat)) :
    Except String RMap := do
  let nS := sNames.size
  let mut es : Array RMapEntry := Array.mkEmpty stPaths.size
  for (gp, gb) in stPaths do
    let e ← match gp with
      | "wr" :: "s" :: sub => mapPxbarSlaveFlop qMap true nS 0 sNames[0]! sub gb
      | "wr" :: "s0" :: sub => mapPxbarSlaveFlop qMap true nS 0 sNames[0]! sub gb
      | "wr" :: "s1" :: sub => mapPxbarSlaveFlop qMap true nS 1 sNames[1]! sub gb
      | "rd" :: "s" :: sub => mapPxbarSlaveFlop qMap false nS 0 sNames[0]! sub gb
      | "rd" :: "s0" :: sub => mapPxbarSlaveFlop qMap false nS 0 sNames[0]! sub gb
      | "rd" :: "s1" :: sub => mapPxbarSlaveFlop qMap false nS 1 sNames[1]! sub gb
      | "wr" :: "m" :: idxStr :: sub =>
        let some idx := idxStr.toNat? | .error "bad m idx"
        mapPxbarMasterFlop qMap true idx mNames[idx]! sub gb
      | "rd" :: "m" :: idxStr :: sub =>
        let some idx := idxStr.toNat? | .error "bad m idx"
        mapPxbarMasterFlop qMap false idx mNames[idx]! sub gb
      | other => .error s!"pxbar flop {other}"
    es := es.push e
  .ok { entries := es, piConsts := [] }

end

end Bao1xOssBusNetlist.OssBusRefinesBridge
