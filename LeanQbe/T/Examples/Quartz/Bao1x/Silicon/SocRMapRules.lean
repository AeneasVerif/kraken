/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

@[expose] public section

/-!
# Complete `6,923`-FF Non-Core V2 `RMap` Rules
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SocRMapRules`)

Declarative, path-keyed `RMapBuilder` mapping rules binding ALL **`6,923` non-`VexCore` flip-flops**
of `WholeChipInfra.elabFullCramAxi11548` directly to the clean V2 `QType` paths of:

1. **`AxiFabric` (`1,250` FF):**
   - `crossbar` (`754` FF, `.array`-indexed `masters[0..2]` / `threads[0..1]`),
   - `adapter0` (`248` FF, `axi_axil_adapter`),
   - `adapter1` (`248` FF, `axi_axil_adapter_1`).
2. **`SramWrappers` (`1,249` FF):**
   - `SocSramWrappers` (`129` FF): `fdreCosim` (`1` FF) + `mboxSram0` (`64` FF, `Ram_1w_1rs`) +
     `mboxSram1` (`64` FF, `Ram_1w_1rs_1`),
   - `VexCacheSramWrappers` (`1,120` FF): `4×128` `icacheBanks` + `4×44` `icacheTags` +
     `4×44` `dcacheTags` + `4×64` `dcacheData` (all `.array`-indexed `0..3` with
     `undftQa`/`undftQb`).
3. **`CsrSubsys` (`4,424` FF):**
   - `bridge` (`21`), `irqBanks[0..19]` (`2,600`), `mailbox` (`250`), `ticktimerSusres` (`926`),
     `cramsocTimer` (`168`), `d11cTime` (`97`), `coreUser` (`219`), `idleSleep` (`13`),
     `resetStatus` (`64`), `debugResetSync` (`2`), `csrWtest` (`64`) — every peripheral co-owning
     its `readBank` and CDC `MultiReg`s!

Exposes parameterized `SocMountConfig`, `classifyNonCoreFlop`, `mapNonCoreFlop`,
`buildSocPerm` (`5,803` FF for `CramAxiSocCec`), and `buildNonCorePerm` (`6,923` FF for
`Baochip1xWholeCec`), plus a live `main` self-check against `elabFullCramAxi11548`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SocRMapRules

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

/-! ## 1. Canonical V2 Non-Core State Schemas (`5,803` FF & `6,923` FF) -/

/-- Exact `5,803`-FF `CramAxiSoc` state layout (matches
  `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc.CramAxiSocState` 1:1). -/
abbrev SocState5803 : QType := .struct "CramAxiSocState"
  [ ("crossbar",  CrossbarState.qtype)
  , ("adapter0",  AxiAxilAdapterState.qtype)
  , ("adapter1",  AxiAxilAdapterState.qtype)
  , ("fdreCosim", FdreState.qtype)
  , ("mboxSram0", RamObsState 32)
  , ("mboxSram1", RamObsState 32)
  , ("csrSubsys", CsrSubsysState) ]

/-- Exact `1,120`-FF VexRiscv cache SRAM observability state (`.array`-indexed `0..3`, `0` padding
  bits). -/
abbrev VexCacheSramsState : QType := .struct "VexCacheSramsState"
  [ ("icacheBanks", .array (RamObsState 64) 4)
  , ("icacheTags",  .array (RamObsState 22) 4)
  , ("dcacheTags",  .array (RamObsState 22) 4)
  , ("dcacheData",  .array (RamObsState 32) 4) ]

/-- Complete `6,923`-FF non-`VexCore` V2 state (`5,803` `CramAxiSoc` + `1,120` `VexCacheSrams`). -/
abbrev NonCoreState6923 : QType := .struct "NonCoreState6923"
  [ ("soc",           SocState5803)
  , ("vexCacheSrams", VexCacheSramsState) ]

theorem socRMap_state_dims :
    SocState5803.size = 5803 ∧
    SocState5803.hasNoPadding = true ∧
    VexCacheSramsState.size = 1120 ∧
    VexCacheSramsState.hasNoPadding = true ∧
    NonCoreState6923.size = 6923 ∧
    NonCoreState6923.hasNoPadding = true := by
  decide

/-! ## 2. Bucket Classification & Parameterized `SocMountConfig` -/

/-- Exact 4-way classification of all `6,923` non-`VexCore` silicon flip-flops. -/
inductive NonCoreBucket where
  | axiFabric            -- 1,250 FF (`crossbar` 754 + `adapter0` 248 + `adapter1` 248)
  | socSramWrappers      --   129 FF (`fdre_cosim` 1 + `Ram_1w_1rs` 64 + `Ram_1w_1rs_1` 64)
  | csrSubsys            -- 4,424 FF (`CsrSubsys`: `3,062 aclk↑ + 1,362 always_on↑`)
  -- 1,120 FF (`4×128` icacheBanks + `4×44` icacheTags + `4×44` dcacheTags + `4×64` dcacheData)
  | vexCacheSramWrappers
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Classify an unwrapped `cram_axi` flop instance path; returns `none` iff it belongs to `VexCore`
  (`4,625` FF). -/
def classifyNonCoreFlop (origInst : String) : Option NonCoreBucket :=
  if origInst.startsWith "VexRiscvAxi4/" then
    if origInst.contains "/rbmux/" || origInst.contains "undft_qa_reg" ||
      origInst.contains "undft_qb_reg" then
      some .vexCacheSramWrappers
    else
      none
  else if origInst.startsWith "axi_axil_adapter/" ||
          origInst.startsWith "axi_axil_adapter_1/" ||
          origInst.startsWith "axi_crossbar/" then
    some .axiFabric
  else if origInst.startsWith "Ram_1w_1rs/" ||
          origInst.startsWith "Ram_1w_1rs_1/" ||
          origInst.startsWith "fdre_cosim/" then
    some .socSramWrappers
  else
    some .csrSubsys

/-- Configurable mount prefixes for embedding V2 non-core subsystems inside any top-level `QType`.
-/
structure SocMountConfig where
  crossbarPrefix      : List String := ["crossbar"]
  adapter0Prefix      : List String := ["adapter0"]
  adapter1Prefix      : List String := ["adapter1"]
  fdreCosimPrefix     : List String := ["fdreCosim"]
  mboxSram0Prefix     : List String := ["mboxSram0"]
  mboxSram1Prefix     : List String := ["mboxSram1"]
  csrSubsysPrefix     : List String := ["csrSubsys"]
  vexCacheSramsPrefix : List String := ["vexCacheSrams"]
  deriving Repr, Inhabited

/-- Default mount config matching `CramAxiSocState` (`5,803` FF). -/
def defaultSocMount : SocMountConfig := {}

/-- Default mount config matching `NonCoreState6923` (`6,923` FF). -/
def defaultNonCoreMount : SocMountConfig :=
  { crossbarPrefix      := ["soc", "crossbar"]
  , adapter0Prefix      := ["soc", "adapter0"]
  , adapter1Prefix      := ["soc", "adapter1"]
  , fdreCosimPrefix     := ["soc", "fdreCosim"]
  , mboxSram0Prefix     := ["soc", "mboxSram0"]
  , mboxSram1Prefix     := ["soc", "mboxSram1"]
  , csrSubsysPrefix     := ["soc", "csrSubsys"]
  , vexCacheSramsPrefix := ["vexCacheSrams"] }

/-! ## 3. Shared Silicon Flop Unwrapping & Bit-Suffix Helpers -/

def stripPfx? (s pfx : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString else none

def splitSlashOnce (s : String) : Option (String × String) :=
  match s.splitOn "/" with
  | [] | [_] => none
  | h :: t => some (h, String.intercalate "/" t)

/-- Unwrap `H_cram_axi_11548` harness instance name `u/<origInst>[/u<k>][/f]` → `(origInst, lane)`.
-/
def unwrapHarnessFlopInst (instName : String) : String × Nat :=
  let noU := (stripPfx? instName "u/").getD instName
  let base := if noU.endsWith "/f" then (noU.dropEnd 2).toString else noU
  let len := base.length
  if len >= 3 then
    let tail3 := (base.drop (len - 3)).toString
    if tail3 == "/u1" then ((base.dropEnd 3).toString, 0)
    else if tail3 == "/u2" then ((base.dropEnd 3).toString, 1)
    else if tail3 == "/u3" then ((base.dropEnd 3).toString, 2)
    else if tail3 == "/u4" then ((base.dropEnd 3).toString, 3)
    else (base, 0)
  else (base, 0)

def splitRegKeyBit (rk : String) : String × Nat :=
  if rk.endsWith "]" then
    match rk.splitOn "[" with
    | [stem, tail] =>
      let digits := (tail.dropEnd 1).toString
      match digits.toNat? with
      | some b => (stem, b)
      | none => (rk, 0)
    | _ => (rk, 0)
  else (rk, 0)

def stripRegSuffix (stem : String) : String :=
  if stem.endsWith "_reg_" then (stem.dropEnd 5).toString
  else if stem.endsWith "_reg" then (stem.dropEnd 4).toString
  else stem

def parseIdx? (s : String) : Option Nat :=
  if s.startsWith "[" && s.endsWith "]" then ((s.drop 1).dropEnd 1).toString.toNat?
  else s.toNat?

def mapPrefixPath (pfx : String) (qPath : List String) (r : String) :
    Option (List String × Nat × Bool) :=
  (stripPfx? r pfx).bind fun rest => (parseIdx? rest).map fun b => (qPath, b, false)

/-! ## 4. Subsystem 1: `AxiFabric` (`1,250` FF = `248 + 248 + 754`) -/

/-- Map an `axi_axil_adapter{,_1}` silicon regKey (relative to adapter root) to
  `AxiAxilAdapterState`
  path. -/
def mapAdapterKey (k : String) : Except String (List String × Nat × Bool) := do
  match k.splitOn "/" with
  | [side, rest] =>
    if side == "axi_axil_adapter_rd_inst" then
      let exact? : Option (List String × Nat × Bool) := match rest with
        | "state_reg_reg_[0]"      => some (["rd", "state"], 0, false)
        | "id_reg_reg_[0]"         => some (["rd", "id"], 0, false)
        | "s_axi_arready_reg_reg"  => some (["rd", "sArready"], 0, false)
        | "s_axi_rid_reg_reg_[0]"  => some (["rd", "sR", "rid"], 0, false)
        | "s_axi_rlast_reg_reg"    => some (["rd", "sR", "rlast"], 0, false)
        | "s_axi_rvalid_reg_reg"   => some (["rd", "sR", "rvalid"], 0, false)
        | "m_axil_arvalid_reg_reg" => some (["rd", "mAr", "valid"], 0, false)
        | "m_axil_rready_reg_reg"  => some (["rd", "mRready"], 0, false)
        | _                        => none
      if let some p := exact? then return p
      for (pfx, qp) in
          [ ("addr_reg_reg_",          ["rd", "addr"])
          , ("burst_reg_reg_",         ["rd", "burst"])
          , ("burst_size_reg_reg_",    ["rd", "burstSize"])
          , ("s_axi_rdata_reg_reg_",   ["rd", "sR", "rdata"])
          , ("s_axi_rresp_reg_reg_",   ["rd", "sR", "rresp"])
          , ("m_axil_araddr_reg_reg_", ["rd", "mAr", "addr"])
          , ("m_axil_arprot_reg_reg_", ["rd", "mAr", "prot"]) ] do
        if let some hit := mapPrefixPath pfx qp rest then return hit
      .error s!"unmapped adapter rd key: `{k}`"
    else if side == "axi_axil_adapter_wr_inst" then
      let exact? : Option (List String × Nat × Bool) := match rest with
        | "id_reg_reg_[0]"         => some (["wr", "id"], 0, false)
        | "burst_active_reg_reg"   => some (["wr", "burstActive"], 0, false)
        | "first_transfer_reg_reg" => some (["wr", "firstTransfer"], 0, false)
        | "s_axi_awready_reg_reg"  => some (["wr", "sOut", "awready"], 0, false)
        | "s_axi_wready_reg_reg"   => some (["wr", "sOut", "wready"], 0, false)
        | "s_axi_bid_reg_reg_[0]"  => some (["wr", "sOut", "bid"], 0, false)
        | "s_axi_bvalid_reg_reg"   => some (["wr", "sOut", "bvalid"], 0, false)
        | "m_axil_awvalid_reg_reg" => some (["wr", "mAw", "valid"], 0, false)
        | "m_axil_wvalid_reg_reg"  => some (["wr", "mW", "valid"], 0, false)
        | "m_axil_bready_reg_reg"  => some (["wr", "mBready"], 0, false)
        | _                        => none
      if let some p := exact? then return p
      for (pfx, qp) in
          [ ("state_reg_reg_",         ["wr", "state"])
          , ("addr_reg_reg_",          ["wr", "addr"])
          , ("burst_reg_reg_",         ["wr", "burst"])
          , ("burst_size_reg_reg_",    ["wr", "burstSize"])
          , ("s_axi_bresp_reg_reg_",   ["wr", "sOut", "bresp"])
          , ("m_axil_awaddr_reg_reg_", ["wr", "mAw", "addr"])
          , ("m_axil_awprot_reg_reg_", ["wr", "mAw", "prot"])
          , ("m_axil_wdata_reg_reg_",  ["wr", "mW", "data"])
          , ("m_axil_wstrb_reg_reg_",  ["wr", "mW", "strb"]) ] do
        if let some hit := mapPrefixPath pfx qp rest then return hit
      .error s!"unmapped adapter wr key: `{k}`"
    else .error s!"unexpected adapter side: `{k}`"
  | _ => .error s!"unexpected adapter key: `{k}`"

/-- Map an `axi_crossbar` silicon regKey (relative to crossbar root) to `CrossbarState` path
(with `.array`-indexed `masters[0..2]` and `threads[0..1]`). -/
def parseMbffLane (k : String) : Option (String × Nat) :=
  match k.splitOn "#" with
  | [stem, laneStr] => laneStr.toNat?.map (stem, ·)
  | _ => none

def mapCrossbarKey (k : String) : Except String (List String × Nat × Bool) := do
  -- Multi-bit cell special lanes in `axi_crossbar`
  if let some (stem, lane) := parseMbffLane k then
    if stem.contains "trans_count_reg_reg_2___" then
      let side := if stem.startsWith "axi_crossbar_rd_inst/" then "rd" else "wr"
      let mIdx := if stem.contains "m_ifaces_0__" then "0"
                  else if stem.contains "m_ifaces_1__" then "1" else "2"
      let bit := 2 - lane
      return if side == "rd" then (["rd", "masters", mIdx, "tc"], bit, false)
             else (["wr", "masters", mIdx, "own", "transCount"], bit, false)
    else if stem.contains "s_ifaces_0__decerr_len_reg_reg_3___" then
      return (["rd", "decerr", "len"], 3 - lane, false)
    else if stem.contains "s_ifaces_0__decerr_len_reg_reg_7___" then
      return (["rd", "decerr", "len"], 7 - lane, false)
    else if stem.contains "s_ifaces_0__w_select_reg_reg_1___" then
      return (["wr", "s0", "wSelect"], 1 - lane, false)

  match k.splitOn "/" with
  | [topSide, r] =>
    let side := if topSide == "axi_crossbar_rd_inst" then "rd" else "wr"
    if r.startsWith "m_ifaces_" then
      let mIdx := (r.drop 9).take 1 |>.toString
      let tail := (r.drop 12).toString
      match tail with
      | "trans_count_reg_reg_[0]" =>
        return if side == "rd" then (["rd", "masters", mIdx, "tc"], 0, false)
               else (["wr", "masters", mIdx, "own", "transCount"], 0, false)
      | "w_select_new_reg_reg"   => return (["wr", "masters", mIdx, "own", "wSelectNew"], 0, false)
      | "w_select_reg_reg_[0]"   => return (["wr", "masters", mIdx, "own", "wSelect"], 0, false)
      | "w_select_valid_reg_reg" => return (["wr", "masters", mIdx, "own", "wSelectValid"], 0,
        false)
      | _ => .error s!"unmapped crossbar own master key: `{k}`"
    else
      match r with
      | "s_ifaces_0__decerr_m_axi_rid_reg_reg_[0]" => return (["rd", "decerr", "rid"], 0, false)
      | "s_ifaces_0__decerr_m_axi_rlast_reg_reg"   => return (["rd", "decerr", "rlast"], 0, false)
      | "s_ifaces_0__decerr_m_axi_rvalid_reg_reg"  => return (["rd", "decerr", "rvalid"], 0, false)
      | "s_ifaces_0__w_drop_reg_reg"               => return (["wr", "s0", "wDrop"], 0, false)
      | "s_ifaces_0__w_select_valid_reg_reg"       => return (["wr", "s0", "wSelectValid"], 0,
        false)
      | "s_ifaces_0__decerr_m_axi_bid_reg_reg_[0]" => return (["wr", "s0", "decerrBid"], 0, false)
      | "s_ifaces_0__decerr_m_axi_bvalid_reg_reg"  => return (["wr", "s0", "decerrBvalid"], 0,
        false)
      | _ => .error s!"unmapped crossbar own slave key: `{k}`"

  | [topSide, sub, r] =>
    let side := if topSide == "axi_crossbar_rd_inst" then "rd" else "wr"
    if sub == "s_ifaces_0__addr_inst" then
      let exact? : Option (List String × Nat × Bool) := match r with
        | "state_reg_reg_[0]"        => some ([side, "addr", "ctrl", "state"], 0, false)
        | "s_axi_aready_reg_reg"     => some ([side, "addr", "ctrl", "sAready"], 0, false)
        | "m_axi_avalid_reg_reg"     => some ([side, "addr", "ctrl", "mAvalid"], 0, false)
        | "m_decerr_reg_reg"         => some ([side, "addr", "ctrl", "mDecerr"], 0, false)
        | "m_wc_valid_reg_reg"       => some (["wr", "mWcValid"], 0, false)
        | "m_rc_valid_reg_reg"       => some ([side, "addr", "ctrl", "mRcValid"], 0, false)
        | "thread_id_reg_reg_0__[0]" => some ([side, "addr", "track", "threads", "0", "id"], 0,
          false)
        | "thread_id_reg_reg_1__[0]" => some ([side, "addr", "track", "threads", "1", "id"], 0,
          false)
        | _                          => none
      if let some hit := exact? then return hit
      for (pfx, qp) in
          [ ("m_select_reg_reg_",        [side, "addr", "ctrl", "mSelect"])
          , ("trans_count_reg_reg_",     [side, "addr", "track", "transCount"])
          , ("thread_m_reg_reg_0__",     [side, "addr", "track", "threads", "0", "m"])
          , ("thread_m_reg_reg_1__",     [side, "addr", "track", "threads", "1", "m"])
          , ("thread_count_reg_reg_0__", [side, "addr", "track", "threads", "0", "count"])
          , ("thread_count_reg_reg_1__", [side, "addr", "track", "threads", "1", "count"]) ] do
        if let some hit := mapPrefixPath pfx qp r then return hit
      .error s!"unmapped crossbar addr key: `{k}`"
    else if sub == "s_ifaces_0__r_arb_inst" || sub == "s_ifaces_0__b_arb_inst" then
      let ap := if sub == "s_ifaces_0__r_arb_inst" then ["rd", "rArb"] else ["wr", "bArb"]
      if r == "grant_valid_reg_reg" then return (ap ++ ["grantValid"], 0, false)
      if let some hit := mapPrefixPath "grant_reg_reg_" (ap ++ ["grant"]) r then return hit
      if let some hit :=
        mapPrefixPath "grant_encoded_reg_reg_" (ap ++ ["grantEncoded"]) r then return hit
      match r with
      | "mask_reg_reg_[1]" => return (ap ++ ["mask"], 0, false)
      | "mask_reg_reg_[2]" => return (ap ++ ["mask"], 1, false)
      | "mask_reg_reg_[3]" => return (ap ++ ["mask"], 2, false)
      | _ => .error s!"unmapped crossbar arb4 key: `{k}`"
    else if sub.endsWith "__a_arb_inst" then
      let mIdx := (sub.drop 9).take 1 |>.toString
      let ap := [side, "masters", mIdx, "arb"]
      match r with
      | "grant_reg_reg_[0]"         => return (ap ++ ["grant"], 0, false)
      | "grant_valid_reg_reg"       => return (ap ++ ["grantValid"], 0, false)
      | "grant_encoded_reg_reg_[0]" => return (ap ++ ["grantEncoded"], 0, false)
      | _ => .error s!"unmapped crossbar arb1 key: `{k}`"
    else if sub.endsWith "__reg_inst" then
      let mIdx := (sub.drop 9).take 1 |>.toString
      if side == "rd" then
        let rp := ["rd", "masters", mIdx, "ar"]
        match r with
        | "genblk1_s_axi_arready_reg_reg"  => return (rp ++ ["sReady"], 0, false)
        | "genblk1_m_axi_arvalid_reg_reg"  => return (rp ++ ["mValid"], 0, false)
        | "genblk1_m_axi_arid_reg_reg_[0]" => return (rp ++ ["payload", "id"], 0, false)
        | "genblk1_m_axi_arlock_reg_reg"   => return (rp ++ ["payload", "lock"], 0, false)
        | _ =>
          for f in ["addr", "len", "size", "burst", "cache", "prot", "qos", "region"] do
            if let some hit := mapPrefixPath s!"genblk1_m_axi_ar{f}_reg_reg_" (rp ++ ["payload",
              f]) r then
              return hit
          .error s!"unmapped crossbar regRd key: `{k}`"
      else
        let mp := ["wr", "masters", mIdx]
        match r with
        | "genblk1_s_axi_awready_reg_reg"     => return (mp ++ ["aw", "sReady"], 0, false)
        | "genblk1_m_axi_awvalid_reg_reg"     => return (mp ++ ["aw", "mValid"], 0, false)
        | "genblk1_m_axi_awid_reg_reg_[0]"    => return (mp ++ ["aw", "payload", "id"], 0, false)
        | "genblk1_m_axi_awlock_reg_reg"      => return (mp ++ ["aw", "payload", "lock"], 0, false)
        | "genblk2_s_axi_wready_reg_reg"      => return (mp ++ ["w", "sReady"], 0, false)
        | "genblk2_m_axi_wvalid_reg_reg"      => return (mp ++ ["w", "main", "valid"], 0, false)
        | "genblk2_m_axi_wlast_reg_reg"       => return (mp ++ ["w", "main", "payload", "last"], 0,
          false)
        | "genblk2_temp_m_axi_wvalid_reg_reg" => return (mp ++ ["w", "temp", "valid"], 0, false)
        | "genblk2_temp_m_axi_wlast_reg_reg"  => return (mp ++ ["w", "temp", "payload", "last"], 0,
          false)
        | _ =>
          for f in ["addr", "len", "size", "burst", "cache", "prot", "qos", "region"] do
            if let some hit := mapPrefixPath s!"genblk1_m_axi_aw{f}_reg_reg_" (mp ++ ["aw",
              "payload", f]) r then
              return hit
          for f in ["data", "strb"] do
            if let some hit := mapPrefixPath s!"genblk2_m_axi_w{f}_reg_reg_" (mp ++ ["w", "main",
              "payload", f]) r then
              return hit
            if let some hit := mapPrefixPath s!"genblk2_temp_m_axi_w{f}_reg_reg_" (mp ++ ["w",
              "temp", "payload", f]) r then
              return hit
          .error s!"unmapped crossbar regWr key: `{k}`"
    else .error s!"unmapped crossbar subinst key: `{k}`"
  | _ => .error s!"unexpected crossbar key format: `{k}`"

/-! ## 5. Subsystem 2: `SramWrappers` (`129` SoC + `1,120` Vex Cache = `1,249` FF) -/

def parseRamObsKey (rk : String) : Except String (String × Nat) := do
  let leaf := (rk.splitOn "/").getLastD rk
  let (stem, bit) := splitRegKeyBit leaf
  if stem.startsWith "undft_qa_reg" then return ("undftQa", bit)
  else if stem.startsWith "undft_qb_reg" then return ("undftQb", bit)
  else .error s!"unexpected SRAM wrapper flop regKey: `{rk}`"

/-- Map a `SocSramWrappers` (`129` FF = `fdre_cosim` + `Ram_1w_1rs` + `Ram_1w_1rs_1`) flop. -/
def mapSocSramFlop (mount : SocMountConfig) (origInst rk : String) :
    Except String (List String × Nat × Bool) := do
  if origInst.startsWith "fdre_cosim/" then
    return (mount.fdreCosimPrefix ++ ["q"], 0, false)
  let (fld, bit) ← parseRamObsKey rk
  if origInst.startsWith "Ram_1w_1rs/" then
    return (mount.mboxSram0Prefix ++ [fld], bit, false)
  else if origInst.startsWith "Ram_1w_1rs_1/" then
    return (mount.mboxSram1Prefix ++ [fld], bit, false)
  else
    .error s!"unrecognized SocSramWrappers flop `{origInst}` (`{rk}`)"

/-- Map a `VexCacheSramWrappers` (`1,120` FF = 16 `Ram_1w_1rs_*` inside `VexRiscvAxi4`) flop. -/
def mapVexCacheSramFlop (mount : SocMountConfig) (origInst rk : String) :
    Except String (List String × Nat × Bool) := do
  let (fld, bit) ← parseRamObsKey rk
  if let some rest := stripPfx? origInst "VexRiscvAxi4/IBusCachedPlugin_cache/banks_" then
    let w := (rest.take 1).toString
    return (mount.vexCacheSramsPrefix ++ ["icacheBanks", w, fld], bit, false)
  else if let some rest := stripPfx? origInst "VexRiscvAxi4/IBusCachedPlugin_cache/ways_" then
    let w := (rest.take 1).toString
    return (mount.vexCacheSramsPrefix ++ ["icacheTags", w, fld], bit, false)
  else if let some rest := stripPfx? origInst "VexRiscvAxi4/dataCache_1/ways_" then
    let w := (rest.take 1).toString
    if rest.contains "_tags/" then
      return (mount.vexCacheSramsPrefix ++ ["dcacheTags", w, fld], bit, false)
    else if rest.contains "_data/" then
      return (mount.vexCacheSramsPrefix ++ ["dcacheData", w, fld], bit, false)
    else
      .error s!"unrecognized dataCache SRAM wrapper `{origInst}`"
  else
    .error s!"unrecognized VexCache SRAM wrapper `{origInst}`"

/-! ## 6. Subsystem 3: `CsrSubsys` (`4,424` FF) -/

def irqIfIdxToArrayIdx (ifIdx : Nat) : Option Nat :=
  (irqArrayTable.find? fun e => e.ifIdx == ifIdx).map (·.idx)

def multiRegToPath (j : Nat) (stage : String) : Except String (List String) :=
  let base := ["ticktimerSusres", "aon", "cdc"]
  match j with
  | 0  => .ok (base ++ ["pauseSync", stage])
  | 1  => .ok (base ++ ["loadXfer", "fwd", "sync", stage])
  | 2  => .ok (base ++ ["loadXfer", "ack", "sync", stage])
  | 3  => .ok (base ++ ["pausedSync", stage])
  | 4  => .ok (base ++ ["timerSync", "ping", "sync", stage])
  | 5  => .ok (base ++ ["timerSync", "pong", "sync", stage])
  | 6  => .ok (base ++ ["timerSync", "bufSync", stage])
  | 7  => .ok (base ++ ["resumeSync", "ping", "sync", stage])
  | 8  => .ok (base ++ ["resumeSync", "pong", "sync", stage])
  | 9  => .ok (base ++ ["resumeSync", "bufSync", stage])
  | 10 => .ok (base ++ ["resetXfer", "fwd", "sync", stage])
  | 11 => .ok (base ++ ["resetXfer", "ack", "sync", stage])
  | 12 => .ok (base ++ ["ping", "fwd", "sync", stage])
  | 13 => .ok (base ++ ["ping", "ack", "sync", stage])
  | 14 => .ok (base ++ ["pong", "fwd", "sync", stage])
  | 15 => .ok (base ++ ["pong", "ack", "sync", stage])
  | _  => .error s!"out-of-range multiregimpl index {j}"

/-- Map a top-level `cram_axi` CSR subsystem flop regKey to its `CsrSubsysState` path. -/
def mapCsrSubsysKey (rk : String) : Except String (List String × Nat × Bool) := do
  let (rawStem, bit) := splitRegKeyBit rk
  let stem := stripRegSuffix rawStem

  match stem with
  -- 1. Shared 21-FF CsrBridge
  | "cramsoc_axilite2csr_state" => return (["bridge", "axiliteState"], bit, false)
  | "cramsoc_last_was_read"     => return (["bridge", "lastWasRead"], 0, false)
  | "socbushandler_slave_sel_reg0" => return (["bridge", "awSel"], 0, false)
  | "socbushandler_slave_sel_reg1" => return (["bridge", "arSel"], 0, false)
  | "socbushandler_axiliterequestcounter0_counter" => return (["bridge", "awReqCnt"], bit, false)
  | "socbushandler_axiliterequestcounter1_counter" => return (["bridge", "arReqCnt"], bit, false)
  -- 2. SysCtrl & Timers
  | "csr_wtest_storage"         => return (["csrWtest", "wtest"], bit, false)
  | "latched_value"             => return (["resetStatus", "latchedValue"], bit, false)
  | "debug_reset"               => return (["debugResetSync", "debugReset"], 0, false)
  | "reset_debug_logic"         => return (["debugResetSync", "resetDebugLogic"], 0, false)
  | "cpu_int_active"            => return (["idleSleep", "noIrqPending"], 0, false)
  | "active_timeout"            => return (["idleSleep", "timeout", "activeTimeout"], bit, false)
  | "ibus_r_active"             => return (["idleSleep", "timeout", "ibusRActive"], 0, false)
  | "dbus_r_active"             => return (["idleSleep", "timeout", "dbusRActive"], 0, false)
  | "dbus_w_active"             => return (["idleSleep", "timeout", "dbusWActive"], 0, false)
  | "pbus_r_active"             => return (["idleSleep", "timeout", "pbusRActive"], 0, false)
  | "pbus_w_active"             => return (["idleSleep", "timeout", "pbusWActive"], 0, false)
  | "d11ctime_control_storage"  => return (["d11cTime", "csr", "control"], bit, false)
  | "d11ctime_counter"          => return (["d11cTime", "aon", "counter"], bit, false)
  | "d11ctime_heartbeat"        => return (["d11cTime", "aon", "heartbeat"], 0, false)
  -- 3. `cramsoc_timer` (136 FF)
  | "cramsoc_load_storage"         => return (["cramsocTimer", "csr", "load"], bit, false)
  | "cramsoc_reload_storage"       => return (["cramsocTimer", "csr", "reload"], bit, false)
  | "cramsoc_en_storage"           => return (["cramsocTimer", "csr", "en"], 0, false)
  | "cramsoc_update_value_storage" => return (["cramsocTimer", "csr", "updateValueStorage"], 0,
    false)
  | "cramsoc_update_value_re"      => return (["cramsocTimer", "csr", "updateValueRe"], 0, false)
  | "cramsoc_pending_re"           => return (["cramsocTimer", "csr", "pendingRe"], 0, false)
  | "cramsoc_pending_r"            => return (["cramsocTimer", "csr", "pendingR"], 0, false)
  | "cramsoc_enable_storage"       => return (["cramsocTimer", "csr", "enable"], 0, false)
  | "cramsoc_value_status"         => return (["cramsocTimer", "core", "valueStatus"], bit, false)
  | "cramsoc_zero_pending"         => return (["cramsocTimer", "core", "zeroPending"], 0, false)
  | "cramsoc_zero_trigger_d"       => return (["cramsocTimer", "core", "zeroTriggerD"], 0, false)
  | "cramsoc_value"                => return (["cramsocTimer", "core", "value"], bit, false)
  -- 4. `coreuser` (187 FF)
  | "coreuser_control_storage"   => return (["coreUser", "csr", "control"], bit, false)
  | "coreuser_map_lo_storage"    => return (["coreUser", "csr", "mapLo"], bit, false)
  | "coreuser_map_hi_storage"    => return (["coreUser", "csr", "mapHi"], bit, false)
  | "coreuser_uservalue_storage" => return (["coreUser", "csr", "userValue"], bit, false)
  | "coreuser_protect_storage"   => return (["coreUser", "csr", "protect"], 0, false)
  | "coreuser_enable1"           => return (["coreUser", "pipe", "enable1"], 0, false)
  | "coreuser_invert_priv1"      => return (["coreUser", "pipe", "invertPriv1"], 0, false)
  | "coreuser_vex"               => return (["coreUser", "pipe", "coreuserVex"], bit, false)
  | "vex_mm"                     => return (["coreUser", "pipe", "vexMm"], 0, false)
  | "coreuser_coreuser"          => return (["coreUser", "pipe", "coreuserRd"], bit, false)
  | "coreuser_mm"                => return (["coreUser", "pipe", "mmRd"], 0, false)
  | "coreuser_user_default"      => return (["coreUser", "cam", "fallbackUser"], bit, false)
  -- 5. `susres` (76 FF)
  | "susres_control_storage"     => return (["ticktimerSusres", "aclk", "susres", "control",
    "storage"], bit, false)
  | "susres_control_re"          => return (["ticktimerSusres", "aclk", "susres", "control", "re"],
    0, false)
  | "susres_resume_time_storage" => return (["ticktimerSusres", "aclk", "susres", "resumeTime"],
    bit, false)
  | "susres_state_storage"       => return (["ticktimerSusres", "aclk", "susres", "state"], bit,
    false)
  | "susres_interrupt_storage"   => return (["ticktimerSusres", "aclk", "susres", "interrupt",
    "storage"], 0, false)
  | "susres_interrupt_re"        => return (["ticktimerSusres", "aclk", "susres", "interrupt",
    "re"], 0, false)
  | "susres_pending_r"           => return (["ticktimerSusres", "aclk", "susres", "pendingWr",
    "storage"], 0, false)
  | "susres_pending_re"          => return (["ticktimerSusres", "aclk", "susres", "pendingWr",
    "re"], 0, false)
  | "susres_enable_storage"      => return (["ticktimerSusres", "aclk", "susres", "enable"], 0,
    false)
  | "susres_soft_int_pending"    => return (["ticktimerSusres", "aon", "susresEv", "pending"], 0,
    false)
  | "susres_soft_int_trigger_d"  => return (["ticktimerSusres", "aon", "susresEv", "triggerD"], 0,
    false)
  -- 6. `ticktimer` core + CSR (198 FF)
  | "ticktimer_control_storage"         => return (["ticktimerSusres", "aclk", "ticktimer",
    "control", "storage"], 0, false)
  | "ticktimer_control_re"              => return (["ticktimerSusres", "aclk", "ticktimer",
    "control", "re"], 0, false)
  | "ticktimer_msleep_target_storage"   => return (["ticktimerSusres", "aclk", "ticktimer",
    "msleepTarget"], bit, false)
  | "ticktimer_msleep_target_re"        => return (["ticktimerSusres", "aclk", "ticktimer",
    "msleepTargetRe"], 0, false)
  | "ticktimer_enable_storage"          => return (["ticktimerSusres", "aclk", "ticktimer",
    "enable"], 0, false)
  | "ticktimer_clocks_per_tick_storage" => return (["ticktimerSusres", "aclk", "ticktimer",
    "clocksPerTick"], bit, false)
  | "ticktimer_prescaler"               => return (["ticktimerSusres", "aon", "ticktimer",
    "prescaler"], bit, false)
  | "ticktimer_timer0"                  => return (["ticktimerSusres", "aon", "ticktimer",
    "timer0"], bit, false)
  | "ticktimer_paused1"                 => return (["ticktimerSusres", "aon", "ticktimer",
    "paused1"], 0, false)
  | "ticktimer_lockout_alarm"           => return (["ticktimerSusres", "aon", "ticktimer",
    "lockoutAlarm"], 0, false)
  -- 7. `mailbox` + `mb_client` (186 FF)
  | "cramsoc_mailbox_state"       => return (["mailbox", "mailbox", "endpoint", "fsm", "phase"],
    bit, false)
  | "cramsoc_mailboxclient_state" => return (["mailbox", "mbClient", "endpoint", "fsm", "phase"],
    bit, false)
  | "mailbox_loopback_storage"    => return (["mailbox", "mailbox", "loopback"], 0, false)
  | "mb_client_w_pending"         => return (["mailbox", "mbClient", "wPending"], 0, false)
  | "mailbox_w_over_bit"          => return (["mailbox", "mailbox", "endpoint", "ev", "txErr"], 0,
    false)
  | "mailbox_r_over_bit"          => return (["mailbox", "mailbox", "endpoint", "ev", "rxErr"], 0,
    false)
  | "mailbox_syncfifobufferedmacro0_syncfifobufferedmacro0_readable" => return (["mailbox",
    "mailbox", "txFifo", "readable"], 0, false)
  | "mailbox_syncfifobufferedmacro0_fifo_level"   => return (["mailbox", "mailbox", "txFifo",
    "level"], bit, false)
  | "mailbox_syncfifobufferedmacro0_fifo_produce" => return (["mailbox", "mailbox", "txFifo",
    "produce"], bit, false)
  | "mailbox_syncfifobufferedmacro0_fifo_consume" => return (["mailbox", "mailbox", "txFifo",
    "consume"], bit, false)
  | "mailbox_syncfifobufferedmacro1_syncfifobufferedmacro1_readable" => return (["mailbox",
    "mailbox", "rxFifo", "readable"], 0, false)
  | "mailbox_syncfifobufferedmacro1_fifo_level"   => return (["mailbox", "mailbox", "rxFifo",
    "level"], bit, false)
  | "mailbox_syncfifobufferedmacro1_fifo_produce" => return (["mailbox", "mailbox", "rxFifo",
    "produce"], bit, false)
  | "mailbox_syncfifobufferedmacro1_fifo_consume" => return (["mailbox", "mailbox", "rxFifo",
    "consume"], bit, false)
  | _ => pure ()

  -- 4b. `coreuser_lut{0..7}1` & `coreuser_user{0..7}1`
  if stem.startsWith "coreuser_lut" && stem.endsWith "1" && stem.length == 14 then
    let idxStr := (stem.drop 12).take 1 |>.toString
    if let some i := idxStr.toNat? then
      if i < 8 then return (["coreUser", "cam", "lut", toString i], bit, false)
  if stem.startsWith "coreuser_user" && stem.endsWith "1" && stem.length == 15 then
    let idxStr := (stem.drop 13).take 1 |>.toString
    if let some i := idxStr.toNat? then
      if i < 8 then return (["coreUser", "cam", "users", toString i], bit, false)

  -- 6b. `ticktimer` BlindXfer pulses & BusSync64 buses
  for (pName, v2Name) in [("ticktimer_load_xfer", "loadXfer"), ("ticktimer_reset_xfer",
    "resetXfer"),
                          ("ticktimer_ping", "ping"), ("ticktimer_pong", "pong")] do
    let pfx := pName ++ "_"
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      let base := ["ticktimerSusres", "aon", "cdc", v2Name]
      match sub with
      | "blind"             => return (base ++ ["blind"], 0, false)
      | "ps_toggle_i"       => return (base ++ ["fwd", "toggleI"], 0, false)
      | "ps_toggle_o_r"     => return (base ++ ["fwd", "toggleOR"], 0, false)
      | "ps_ack_toggle_i"   => return (base ++ ["ack", "toggleI"], 0, false)
      | "ps_ack_toggle_o_r" => return (base ++ ["ack", "toggleOR"], 0, false)
      | _ => pure ()
  for (bName, v2Name) in [("ticktimer_timer_sync", "timerSync"), ("ticktimer_resume_sync",
    "resumeSync")] do
    let pfx := bName ++ "_"
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      let base := ["ticktimerSusres", "aon", "cdc", v2Name]
      match sub with
      | "o"               => return (base ++ ["o"], bit, false)
      | "ibuffer"         => return (base ++ ["ibuffer"], bit, false)
      | "count"           => return (base ++ ["count"], bit, false)
      | "starter"         => return (base ++ ["starter"], 0, false)
      | "ping_o1"         => return (base ++ ["pingO1"], 0, false)
      | "ping_toggle_i"   => return (base ++ ["ping", "toggleI"], 0, false)
      | "ping_toggle_o_r" => return (base ++ ["ping", "toggleOR"], 0, false)
      | "pong_toggle_i"   => return (base ++ ["pong", "toggleI"], 0, false)
      | "pong_toggle_o_r" => return (base ++ ["pong", "toggleOR"], 0, false)
      | _ => pure ()

  -- 7b. `mailbox_*` & `mb_client_*` endpoint fields
  for (pfx, basePath) in [("mailbox_", ["mailbox", "mailbox", "endpoint"]),
                          ("mb_client_", ["mailbox", "mbClient", "endpoint"])] do
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      match sub with
      | "wdata_storage"        => return (basePath ++ ["csr", "wdata", "storage"], bit, false)
      | "wdata_re"             => return (basePath ++ ["csr", "wdata", "re"], 0, false)
      | "pending_r"            => return (basePath ++ ["csr", "pendingWr", "storage"], bit, false)
      | "pending_re"           => return (basePath ++ ["csr", "pendingWr", "re"], 0, false)
      | "enable_storage"       => return (basePath ++ ["csr", "enable"], bit, false)
      | "control_storage"      => return (basePath ++ ["csr", "control", "storage"], 0, false)
      | "control_re"           => return (basePath ++ ["csr", "control", "re"], 0, false)
      | "done_storage"         => return (basePath ++ ["csr", "done", "storage"], 0, false)
      | "done_re"              => return (basePath ++ ["csr", "done", "re"], 0, false)
      | "available_pending"    => return (basePath ++ ["ev", "availablePending"], 0, false)
      | "abort_init_pending"   => return (basePath ++ ["ev", "abortInit", "pending"], 0, false)
      | "abort_init_trigger_d" => return (basePath ++ ["ev", "abortInit", "triggerD"], 0, false)
      | "abort_done_pending"   => return (basePath ++ ["ev", "abortDone", "pending"], 0, false)
      | "abort_done_trigger_d" => return (basePath ++ ["ev", "abortDone", "triggerD"], 0, false)
      | "error_pending"        => return (basePath ++ ["ev", "error", "pending"], 0, false)
      | "error_trigger_d"      => return (basePath ++ ["ev", "error", "triggerD"], 0, false)
      | "tx_err"               => return (basePath ++ ["ev", "txErr"], 0, false)
      | "rx_err"               => return (basePath ++ ["ev", "rxErr"], 0, false)
      | "abort_ack1"           => return (basePath ++ ["fsm", "abortAck"], 0, false)
      | "abort_in_progress1"   => return (basePath ++ ["fsm", "abortInProgress"], 0, false)
      | "w_abort"              => return (basePath ++ ["fsm", "wAbort"], 0, false)
      | _ => pure ()

  -- 8. `interface{0..28}_bank_bus_dat_r` (`608` FF, co-owned inside each peripheral!)
  if stem.startsWith "interface" && stem.endsWith "_bank_bus_dat_r" then
    let numPart := (stem.drop 9).dropEnd 15 |>.toString
    if let some ifIdx := numPart.toNat? then
      match ifIdx with
      | 0  => return (["coreUser", "readBank"], bit, false)
      | 1  => return (["csrWtest", "readBank"], bit, false)
      | 2  => return (["d11cTime", "readBank"], bit, false)
      | 23 => return (["mailbox", "mailbox", "readBank", "datR"], bit, false)
      | 24 => return (["mailbox", "mbClient", "readBank", "datR"], bit, false)
      | 25 => return (["resetStatus", "readBank"], bit, false)
      | 26 => return (["ticktimerSusres", "aclk", "readBank26", "datR"], bit, false)
      | 27 => return (["ticktimerSusres", "aclk", "readBank27", "datR"], bit, false)
      | 28 => return (["cramsocTimer", "readBank"], bit, false)
      | _  =>
        if let some k := irqIfIdxToArrayIdx ifIdx then
          return (["irqBanks", toString k, "aclk", "readBank", "datR"], bit, false)

  -- 9. `multiregimpl{0..15}_{regs0|regs1}` (`284` FF, co-owned inside `ticktimerSusres.aon.cdc`!)
  if stem.startsWith "multiregimpl" then
    let rest := (stem.drop 12).toString
    match rest.splitOn "_" with
    | [idxStr, regs] =>
      if let some j := idxStr.toNat? then
        let stage := if regs == "regs0" then "stage0" else "stage1"
        let p ← multiRegToPath j stage
        return (p, bit, false)
    | _ => pure ()

  -- 10. `irqarray{0..19}_*` (`2,280` FF)
  if stem.startsWith "irqarray" then
    let rest := (stem.drop 8).toString
    match rest.splitOn "_" with
    | idxStr :: subParts =>
      if let some k := idxStr.toNat? then
        let sub := "_".intercalate subParts
        let baseAclk := ["irqBanks", toString k, "aclk", "csr"]
        match sub with
        | "soft_storage"           => return (baseAclk ++ ["soft", "storage"], bit, false)
        | "soft_re"                => return (baseAclk ++ ["soft", "re"], 0, false)
        | "edge_triggered_storage" => return (baseAclk ++ ["edgeTriggered"], bit, false)
        | "polarity_storage"       => return (baseAclk ++ ["polarity"], bit, false)
        | "pending_r"              => return (baseAclk ++ ["pendingWr", "storage"], bit, false)
        | "pending_re"             => return (baseAclk ++ ["pendingWr", "re"], 0, false)
        | "enable_storage"         => return (baseAclk ++ ["enable"], bit, false)
        | _ =>
          if sub.startsWith "eventsourceflex" then
            let fRest := (sub.drop 15).toString
            match fRest.splitOn "_" with
            | chStr :: fldParts =>
              if let some ch := chStr.toNat? then
                let fld := "_".intercalate fldParts
                if ch ≥ 16 * k && ch < 16 * (k + 1) then
                  if fld == "pending" then return (["irqBanks", toString k, "aon", "pending"],
                    ch - 16 * k, false)
                  else if fld == "trigger_d" then return (["irqBanks", toString k, "aon",
                    "triggerD"], ch - 16 * k, false)
            | _ => pure ()
    | _ => pure ()

  .error s!"unmapped CsrSubsys flop key: `{rk}` (stem=`{stem}`, bit={bit})"

/-! ## 7. Unified Non-Core Mapper & Bijective Permutation Builders (`5,803` FF & `6,923` FF) -/

/-- Map any of the `6,923` non-`VexCore` silicon flops (given unwrapped `origInst`, `lane`, and
`regKey`)
to its exact V2 `(path, bitIdx, inv)` using `mount`. -/
def mapNonCoreFlop (mount : SocMountConfig) (origInst rk : String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  match classifyNonCoreFlop origInst with
  | none => .error s!"mapNonCoreFlop called on VexCore flop `{origInst}`"
  | some .axiFabric =>
    if origInst.startsWith "axi_axil_adapter/" || origInst.startsWith "axi_axil_adapter_1/" then
      let pfx :=
        if origInst.startsWith "axi_axil_adapter_1/"
          then mount.adapter1Prefix else mount.adapter0Prefix
      let subRk :=
        if origInst.endsWith "axi_axil_adapter_wr_inst/addr_reg_reg_31_29_27_" then
          let b := match lane with | 0 => 31 | 1 => 29 | 2 => 28 | _ => 27
          s!"axi_axil_adapter_wr_inst/addr_reg_reg_[{b}]"
        else
          match splitSlashOnce rk with | some (_, rest) => rest | none => rk
      let (rel, b, inv) ← mapAdapterKey subRk
      return (pfx ++ rel, b, inv)
    else
      let subRk := match splitSlashOnce rk with | some (_, rest) => rest | none => rk
      let (rel, b, inv) ← mapCrossbarKey subRk
      return (mount.crossbarPrefix ++ rel, b, inv)
  | some .socSramWrappers =>
    mapSocSramFlop mount origInst rk
  | some .vexCacheSramWrappers =>
    mapVexCacheSramFlop mount origInst rk
  | some .csrSubsys =>
    let (rel, b, inv) ← mapCsrSubsysKey rk
    return (mount.csrSubsysPrefix ++ rel, b, inv)

/-- Build the bijective `5,803`-FF `RMap` for `CramAxiSoc` (`axiFabric` + `socSramWrappers` +
`csrSubsys`)
from any `ClockTraceReport` containing the `5,803` SoC flops (e.g., standalone `cram_axi` with
`VexRiscvAxi4`
cut, OR full `11,548`-FF `elabFullCramAxi11548`). -/
def buildSocPerm (ty : QType) (mount : SocMountConfig) (rep : ClockTraceReport) :
    Except String (Array Nat × RMap) := do
  let rptArr := rep.flops.toArray
  let regKeys := reportRegKeys rep
  let mut items : Array (String × String × Nat) := #[]
  for i in [0:rptArr.size] do
    let (orig, ln) := unwrapHarnessFlopInst rptArr[i]!.instName
    match classifyNonCoreFlop orig with
    | some .axiFabric | some .socSramWrappers | some .csrSubsys =>
      items := items.push (orig, regKeys[i]!, ln)
    | _ => pure ()
  if items.size != 5803 then
    .error s!"buildSocPerm: expected 5803 Soc flops, found {items.size}"
  let (perm, rm) ← buildPermFromNetlistFlops ty items
    (fun (orig, rk, ln) => mapNonCoreFlop mount orig rk ln) false
  unless checkBijectivePermRMap rm 5803 do
    .error "buildSocPerm: checkBijectivePermRMap(5803) failed!"
  return (perm, rm)

/-- Build the bijective `6,923`-FF `RMap` for ALL non-`VexCore` flops (`5,803` `CramAxiSoc` +
`1,120` `VexCacheSramWrappers`) from `elabFullCramAxi11548`'s `ClockTraceReport`. -/
def buildNonCorePerm (ty : QType) (mount : SocMountConfig) (rep : ClockTraceReport) :
    Except String (Array Nat × RMap) := do
  let rptArr := rep.flops.toArray
  let regKeys := reportRegKeys rep
  let mut items : Array (String × String × Nat) := #[]
  for i in [0:rptArr.size] do
    let (orig, ln) := unwrapHarnessFlopInst rptArr[i]!.instName
    if (classifyNonCoreFlop orig).isSome then
      items := items.push (orig, regKeys[i]!, ln)
  if items.size != 6923 then
    .error s!"buildNonCorePerm: expected 6923 non-VexCore flops, found {items.size}"
  let (perm, rm) ← buildPermFromNetlistFlops ty items
    (fun (orig, rk, ln) => mapNonCoreFlop mount orig rk ln) false
  unless checkBijectivePermRMap rm 6923 do
    .error "buildNonCorePerm: checkBijectivePermRMap(6923) failed!"
  return (perm, rm)

/-! ## 8. Live Self-Check Against `WholeChipInfra.elabFullCramAxi11548` -/

def runSelfCheck : IO UInt32 := do
  let t0 ← IO.monoMsNow
  IO.println "=== [SocRMapRules] Live Bijection Self-Check vs `elabFullCramAxi11548` ==="
  let (_, e) ← elabFullCramAxi11548
  let rptArr := e.report.flops.toArray
  let mut nVex := 0; let mut nAxi := 0; let mut nSocSram := 0; let mut nCsr := 0;
    let mut nVexSram := 0
  for tf in rptArr do
    let (orig, _) := unwrapHarnessFlopInst tf.instName
    match classifyNonCoreFlop orig with
    | none => nVex := nVex + 1
    | some .axiFabric => nAxi := nAxi + 1
    | some .socSramWrappers => nSocSram := nSocSram + 1
    | some .csrSubsys => nCsr := nCsr + 1
    | some .vexCacheSramWrappers => nVexSram := nVexSram + 1
  IO.println (
    s!"  Flop partition: VexCore={nVex}, AxiFabric={nAxi}, SocSram={nSocSram}, " ++
      s!"CsrSubsys={nCsr}, VexCacheSram={nVexSram} (total={rptArr.size})")
  let (_, rm5803) ← IO.ofExcept <| buildSocPerm SocState5803 defaultSocMount e.report
  let (_, rm6923) ← IO.ofExcept <| buildNonCorePerm NonCoreState6923 defaultNonCoreMount e.report
  let bij5803 := checkBijectivePermRMap rm5803 5803
  let bij6923 := checkBijectivePermRMap rm6923 6923
  let wallMs := (← IO.monoMsNow) - t0
  IO.println (
    s!"  [PASS] SocState5803:     checkBijectivePermRMap(5803) = {bij5803} (0 unmapped, 0 " ++
      s!"collisions)")
  IO.println (
    s!"  [PASS] NonCoreState6923: checkBijectivePermRMap(6923) = {bij6923} (0 unmapped, 0 " ++
      s!"collisions)")
  IO.println s!"=== SUMMARY: 5,803/5,803 Soc + 6,923/6,923 NonCore BIJECTIVE, wall={wallMs}ms ==="
  return if bij5803 && bij6923 then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SocRMapRules


end
