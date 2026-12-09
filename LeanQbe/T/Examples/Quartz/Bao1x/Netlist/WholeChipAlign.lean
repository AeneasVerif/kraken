/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Declarative Whole-Chip Baochip-1x Alignment (`WholeChipAlign`)

Compressed, table-driven replacement for `SocRMapRules`, `WholeChipWiringSpec`, and
`Baochip1xWholeCec` containing strictly the chip-specific alignment glue for taped-out Baochip-1x
(`cram_axi`, `11,548` physical FFs, `5` clock domains, `18` cut SRAM macros, `2,319` connected POs):

1. **Top Harness & Elaboration Helpers:** `buildCramAxiTopHarness`, `IcgConnSigs`,
   `extractIcgConns`, `topoSortDrivers`, `collectPortBitKeysMsb`, `FullChipIcgElab`.
2. **Canonical `16` PO Shard Groups:** `classifyCramAxiPoPort`, `cramAxiCanonicalPoShardGroups`.
3. **Declarative `11,548`-FF Bijective `RMap` (`buildFull11548RMap`):**
   - Table-driven non-core rules (`6,923` FF: `AxiFabric` `1,250` + `SramWrappers` `1,249` +
     `CsrSubsys` `4,424`),
   - Table-driven `VexCore` rules (`4,625` FF: pipeline stages, `RegFile`, `MulDiv`, `AesZkn`,
     `CsrTrap`, `Mmu`, `ICache`, `DataCache`, `DbusAxi`, `DebugPlugin`, `SystemDebugger`, `JTAG`).
4. **PI/PO Alignment & Sharding:** `buildFullPiAlignment`, `buildFullPoAlignment`,
   `applyGoldPiAliases`, `remapImplAigerToGoldIo`, `build31NonMul1FfShards`.
5. **Unconditional `132`-FF `MulStage1` Cut:** `buildGoldMul1ShellAndLanes`,
   `buildImplMul1ShellAndLanes`.
6. **Six Whole-Chip Negative-Control Mutants:** `qChipMutVexToXbar`, `qChipMutSocToVexIrq`,
   `qChipMutVexToCacheSram`, `qChipMutWfiToSleepReq`, `qChipMutDbgRstSync`, `qChipMutPoIbus`.
-/

set_option autoImplicit false

namespace WholeChipAlign

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

public section

/-! ## 1. Top-Level Harness, ICG Probes & Canonical `16` PO Shard Groups -/

def cramAxiTopModName : String :=
  "cram_axi_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW_7_DW_" ++
    "22I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64"

structure TopHarness where
  harnessName    : String
  harnessVerilog : String
  deriving Repr, Inhabited

/-- Build the top-level functional-mode Verilog harness (`test_se = 0`, `cmatpg/cmbist = 0`,
`cts0/1 = 0`, `test_si* = 0`, `ZCTSNET_{22,24,26} = always_on`, `test_so*` open). -/
def buildCramAxiTopHarness (rawDesign : VerilogDesign)
    (harnessName : String := "H_cram_axi_11548") : Except String TopHarness := do
  let some rawMod := rawDesign.findModule? cramAxiTopModName
    | .error s!"top module `{cramAxiTopModName}` not found in rawDesign"
  let dt := buildDeclTable rawMod
  let mut hdrPorts : Array String := #[]
  let mut declLines : Array String := #[]
  let mut connItems : Array String := #[]
  for p in rawMod.ports do
    let some d := dt.get? p | .error s!"port `{p}` missing declaration"
    let rngStr := match d.range with | some r => s!"[{r.msb}:{r.lsb}] " | none => ""
    if isFunctionalZeroTiePort p then
      connItems := connItems.push s!".{p}({d.width}'h0)"
    else if isTopAlwaysOnBranchPort true p then
      connItems := connItems.push s!".{p}(always_on)"
    else if isScanOutPort p then
      connItems := connItems.push s!".{p}()"
    else
      hdrPorts := hdrPorts.push p
      let dirStr ← match d.dir with
        | some .input => .ok "input"
        | some .output => .ok "output"
        | _ => .error s!"unsupported port direction on `{p}`"
      declLines := declLines.push s!"  {dirStr} {rngStr}{p};"
      connItems := connItems.push s!".{p}({p})"
  let verilog :=
    s!"module {harnessName} ({", ".intercalate hdrPorts.toList});\n" ++
    "\n".intercalate declLines.toList ++ "\n" ++
    s!"  {cramAxiTopModName} u ({", ".intercalate connItems.toList});\nendmodule\n"
  .ok { harnessName := harnessName, harnessVerilog := verilog }

/-- Classify any `cram_axi` PO port name into its canonical `16`-group shard ID. -/
def classifyCramAxiPoPort (p : String) : String :=
  if p.startsWith "ibus_axi_" then "ibus_axi"
  else if p.startsWith "dbus_axi_" then "dbus_axi"
  else if p.startsWith "p_axi_" then "p_axi"
  else if p == "jtag_tdo" then "jtag"
  else if p.startsWith "mbox_" then "mailbox"
  else if p == "coreuser_vex" || p == "vex_mm" then "coreuser"
  else if p == "sleep_req" || p == "test" then "sys_misc"
  else if p.startsWith "rbif_rdram1kx32_0__" || p.startsWith "rbif_rdram1kx32_1__"
    then "rbif_mbox_1kx32"
  else if p.startsWith "rbif_rdram1kx32_" then "rbif_dcache_1kx32"
  else if p.startsWith "rbif_rdram128x22_" then "rbif_tags_128x22"
  else if p.startsWith "rbif_rdram512x64_" then "rbif_icache_512x64"
  else if p.startsWith "bb_in__u_Ram_1w_1rs" then "cut_sram_mbox_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_dataCache_1_ways_" && p.contains "_data_"
    then "cut_sram_dcache_data_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_dataCache_1_ways_" && p.contains "_tags_"
    then "cut_sram_dcache_tags_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_IBusCachedPlugin_cache_ways_"
    then "cut_sram_icache_tags_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_IBusCachedPlugin_cache_banks_"
    then "cut_sram_icache_banks_in"
  else s!"unclassified_po:{p}"

/-- Canonical `16` disjoint PO-shard predicates covering 100% of connected POs (`2,319` bits). -/
def cramAxiCanonicalPoShardGroups : Array (String × (String → Bool) × String) :=
  #[ ("ibus_axi",                 "IBus AXI master outputs")
   , ("dbus_axi",                 "DBus AXI crossbar M2 master outputs")
   , ("p_axi",                    "Peripheral AXI-Lite master outputs")
   , ("jtag",                     "jtag_tdo")
   , ("mailbox",                  "External mailbox outputs")
   , ("coreuser",                 "coreuser_vex + vex_mm")
   , ("sys_misc",                 "sleep_req + test")
   , ("rbif_mbox_1kx32",          "Mailbox SRAM BIST readback")
   , ("rbif_dcache_1kx32",        "DCache data SRAM BIST readback")
   , ("rbif_tags_128x22",         "DCache + ICache tag SRAM BIST readback")
   , ("rbif_icache_512x64",       "ICache bank SRAM BIST readback")
   , ("cut_sram_mbox_in",         "2x rdram1kx32 Mailbox cmd cones")
   , ("cut_sram_dcache_data_in",  "4x rdram1kx32 DCache data cmd cones")
   , ("cut_sram_dcache_tags_in",  "4x rdram128x22 DCache tag cmd cones")
   , ("cut_sram_icache_tags_in",  "4x rdram128x22 ICache tag cmd cones")
   , ("cut_sram_icache_banks_in", "4x rdram512x64 ICache bank cmd cones")
   ].map fun (gid, notes) => (s!"po_{gid}", fun p => classifyCramAxiPoPort p == gid, notes)

/-! ## 2. String & Declarative Table-Matching Helpers -/

private def stripPfx? (s pfx : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString else none

private def splitSlashOnce (s : String) : Option (String × String) :=
  match s.splitOn "/" with | [] | [_] => none | h :: t => some (h, "/".intercalate t)

/-- Unwrap `H_cram_axi_11548` instance `u/<origInst>[/u<k>][/f]` → `(origInst, lane)`. -/
def unwrapChipFlopInst (instName : String) : String × Nat :=
  let noU := (stripPfx? instName "u/").getD instName
  let base := if noU.endsWith "/f" then (noU.dropEnd 2).toString else noU
  if base.length >= 3 then
    let t3 := (base.drop (base.length - 3)).toString
    match t3 with
    | "/u1" => ((base.dropEnd 3).toString, 0) | "/u2" => ((base.dropEnd 3).toString, 1)
    | "/u3" => ((base.dropEnd 3).toString, 2) | "/u4" => ((base.dropEnd 3).toString, 3)
    | _ => (base, 0)
  else (base, 0)

private def splitBit (rk : String) : String × Nat :=
  if rk.endsWith "]" then
    match rk.splitOn "[" with
    | [st, tl] => match ((tl.dropEnd 1).toString).toNat? with | some b => (st, b) | none => (rk, 0)
    | _ => (rk, 0)
  else (rk, 0)

private def stripRegSuf (s : String) : String :=
  if s.endsWith "_reg_" then (s.dropEnd 5).toString
  else if s.endsWith "_reg" then (s.dropEnd 4).toString else s

mutual
  private def qtypeBitNamesLsb (pfx : String) : QType → Array String
    | .bits w =>
      if w == 0 then #[]
      else if w == 1 then #[pfx]
      else (Array.range w).map fun b => if pfx.isEmpty then s!"[{b}]" else s!"{pfx}[{b}]"
    | .pair a b =>
      let p1 := if pfx.isEmpty then "fst" else s!"{pfx}.fst"
      let p2 := if pfx.isEmpty then "snd" else s!"{pfx}.snd"
      qtypeBitNamesLsb p2 b ++ qtypeBitNamesLsb p1 a
    | .either a b =>
      let w := 1 + max a.size b.size
      (Array.range w).map fun k => s!"{pfx}[{k}]"
    | .struct _ fs => qstructBitNamesLsb pfx fs
    | .array elem len =>
      (Array.range len).foldl (fun acc i => acc ++ qtypeBitNamesLsb s!"{pfx}[{i}]" elem) #[]

  private def qstructBitNamesLsb (pfx : String) : QStruct → Array String
    | [] => #[]
    | (fnm, ft) :: rest =>
      let childPfx := if pfx.isEmpty then fnm else s!"{pfx}.{fnm}"
      qstructBitNamesLsb pfx rest ++ qtypeBitNamesLsb childPfx ft
end

private partial def stripTrailingUnderscores (s : String) : String :=
  match stripSuffix? s "_" with
  | some s' => if s'.isEmpty then s else stripTrailingUnderscores s'
  | none => s

private partial def collectRegStripBases (s : String) (acc : List String := []) : List String :=
  let s0 := stripTrailingUnderscores s
  let acc' := if acc.contains s0 then acc else acc ++ [s0]
  match stripSuffix? s0 "_reg" with
  | some s' =>
    let s1 := stripTrailingUnderscores s'
    if s1.isEmpty then acc' else collectRegStripBases s1 acc'
  | none => acc'

private def parseBracketBit? (k : String) : String × Option Nat :=
  match k.splitOn "[" with
  | [base, rest] =>
    match stripSuffix? rest "]" with
    | some numStr =>
      let cs := numStr.toList
      if !cs.isEmpty && cs.all Char.isDigit then
        let n := cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
        (base, some n)
      else (k, none)
    | none => (k, none)
  | _ => (k, none)

private def candidateSpecKeys (nlRegKey : String) : List String :=
  let (rawBase, bit?) := parseBracketBit? nlRegKey
  let bases := (collectRegStripBases rawBase).reverse
  match bit? with
  | some b =>
    let indexed := bases.flatMap fun bs => [s!"{bs}[{b}]", s!"{bs}_{b}"]
    let plain := if b == 0 then bases else []
    (indexed ++ plain ++ [nlRegKey]).eraseDups
  | none =>
    let all := bases.flatMap fun bs => [bs, s!"{bs}[0]"]
    (all ++ [nlRegKey]).eraseDups

private def parseIdx? (s : String) : Option Nat :=
  if s.startsWith "[" && s.endsWith "]" then ((s.drop 1).dropEnd 1).toString.toNat? else s.toNat?

private def lookupExact (tbl : List (String × List String)) (k : String) (b : Nat) :
    Option (List String × Nat × Bool) :=
  (tbl.find? (·.1 == k)).map fun (_, p) => (p, b, false)

private def lookupPfx (tbl : List (String × List String)) (r : String) :
    Option (List String × Nat × Bool) :=
  tbl.findSome? fun (pfx, qp) =>
    (stripPfx? r pfx).bind fun rest => (parseIdx? rest).map fun b => (qp, b, false)

private def lookupScalarOrVec (tbl : List (String × List String × Bool)) (k : String) (b : Nat) :
    Option (List String × Nat × Bool) :=
  (tbl.find? (·.1 == k)).map fun (_, p, isVec) => (p, if isVec then b else 0, false)

/-! ## 3. Declarative Non-Core `6,923`-FF `RMap` Rules -/

private def isVexCoreFlop (orig : String) : Bool :=
  orig.startsWith "VexRiscvAxi4/" &&
    !(orig.contains "/rbmux/" || orig.contains "undft_qa_reg" || orig.contains "undft_qb_reg")

private def adpRdExact : List (String × List String) :=
  [ ("state_reg_reg_[0]", ["rd", "state"]), ("id_reg_reg_[0]", ["rd", "id"])
  , ("s_axi_arready_reg_reg", ["rd", "sArready"]), ("s_axi_rid_reg_reg_[0]", ["rd", "sR", "rid"])
  , ("s_axi_rlast_reg_reg", ["rd", "sR", "rlast"]), ("s_axi_rvalid_reg_reg", ["rd", "sR", "rvalid"])
  , ("m_axil_arvalid_reg_reg", ["rd", "mAr", "valid"]), ("m_axil_rready_reg_reg", ["rd", "mRready"])
  ]

private def adpRdPfx : List (String × List String) :=
  [ ("addr_reg_reg_", ["rd", "addr"]), ("burst_reg_reg_", ["rd", "burst"])
  , ("burst_size_reg_reg_", ["rd", "burstSize"]), ("s_axi_rdata_reg_reg_", ["rd", "sR", "rdata"])
  , ("s_axi_rresp_reg_reg_", ["rd", "sR", "rresp"])
  , ("m_axil_araddr_reg_reg_", ["rd", "mAr", "addr"])
  , ("m_axil_arprot_reg_reg_", ["rd", "mAr", "prot"]) ]

private def adpWrExact : List (String × List String) :=
  [ ("id_reg_reg_[0]", ["wr", "id"]), ("burst_active_reg_reg", ["wr", "burstActive"])
  , ("first_transfer_reg_reg", ["wr", "firstTransfer"])
  , ("s_axi_awready_reg_reg", ["wr", "sOut", "awready"])
  , ("s_axi_wready_reg_reg", ["wr", "sOut", "wready"])
  , ("s_axi_bid_reg_reg_[0]", ["wr", "sOut", "bid"])
  , ("s_axi_bvalid_reg_reg", ["wr", "sOut", "bvalid"])
  , ("m_axil_awvalid_reg_reg", ["wr", "mAw", "valid"])
  , ("m_axil_wvalid_reg_reg", ["wr", "mW", "valid"]), ("m_axil_bready_reg_reg", ["wr", "mBready"]) ]

private def adpWrPfx : List (String × List String) :=
  [ ("state_reg_reg_", ["wr", "state"]), ("addr_reg_reg_", ["wr", "addr"])
  , ("burst_reg_reg_", ["wr", "burst"]), ("burst_size_reg_reg_", ["wr", "burstSize"])
  , ("s_axi_bresp_reg_reg_", ["wr", "sOut", "bresp"])
  , ("m_axil_awaddr_reg_reg_", ["wr", "mAw", "addr"])
  , ("m_axil_awprot_reg_reg_", ["wr", "mAw", "prot"])
  , ("m_axil_wdata_reg_reg_", ["wr", "mW", "data"]), ("m_axil_wstrb_reg_reg_", ["wr", "mW", "strb"])
  ]

private def mapAdapterKey (k : String) : Except String (List String × Nat × Bool) := do
  match k.splitOn "/" with
  | ["axi_axil_adapter_rd_inst", r] =>
    match lookupExact adpRdExact r 0 <|> lookupPfx adpRdPfx r with
    | some hit => .ok hit | none => .error s!"unmapped adapter rd: `{k}`"
  | ["axi_axil_adapter_wr_inst", r] =>
    match lookupExact adpWrExact r 0 <|> lookupPfx adpWrPfx r with
    | some hit => .ok hit | none => .error s!"unmapped adapter wr: `{k}`"
  | _ => .error s!"unexpected adapter key: `{k}`"

private def xbarSlaveOwnTbl : List (String × List String) :=
  [ ("s_ifaces_0__decerr_m_axi_rid_reg_reg_[0]", ["rd", "decerr", "rid"])
  , ("s_ifaces_0__decerr_m_axi_rlast_reg_reg",   ["rd", "decerr", "rlast"])
  , ("s_ifaces_0__decerr_m_axi_rvalid_reg_reg",  ["rd", "decerr", "rvalid"])
  , ("s_ifaces_0__w_drop_reg_reg",               ["wr", "s0", "wDrop"])
  , ("s_ifaces_0__w_select_valid_reg_reg",       ["wr", "s0", "wSelectValid"])
  , ("s_ifaces_0__decerr_m_axi_bid_reg_reg_[0]", ["wr", "s0", "decerrBid"])
  , ("s_ifaces_0__decerr_m_axi_bvalid_reg_reg",  ["wr", "s0", "decerrBvalid"]) ]

private def mapCrossbarKey (k : String) : Except String (List String × Nat × Bool) := do
  match k.splitOn "#" with
  | [stem, lnS] =>
    if let some ln := lnS.toNat? then
      if stem.contains "trans_count_reg_reg_2___" then
        let side := if stem.startsWith "axi_crossbar_rd_inst/" then "rd" else "wr"
        let mIdx := if stem.contains "m_ifaces_0__" then "0"
                    else if stem.contains "m_ifaces_1__" then "1" else "2"
        return (if side == "rd" then ["rd", "masters", mIdx, "tc"]
                else ["wr", "masters", mIdx, "own", "transCount"], 2 - ln, false)
      else if stem.contains "s_ifaces_0__decerr_len_reg_reg_3___" then
        return (["rd", "decerr", "len"], 3 - ln, false)
      else if stem.contains "s_ifaces_0__decerr_len_reg_reg_7___" then
        return (["rd", "decerr", "len"], 7 - ln, false)
      else if stem.contains "s_ifaces_0__w_select_reg_reg_1___" then
        return (["wr", "s0", "wSelect"], 1 - ln, false)
  | _ => pure ()
  match k.splitOn "/" with
  | [topSide, r] =>
    let side := if topSide == "axi_crossbar_rd_inst" then "rd" else "wr"
    if r.startsWith "m_ifaces_" then
      let m := (r.drop 9).take 1 |>.toString
      match (r.drop 12).toString with
      | "trans_count_reg_reg_[0]" =>
        .ok (if side == "rd" then ["rd", "masters", m, "tc"]
             else ["wr", "masters", m, "own", "transCount"], 0, false)
      | "w_select_new_reg_reg"   => .ok (["wr", "masters", m, "own", "wSelectNew"], 0, false)
      | "w_select_reg_reg_[0]"   => .ok (["wr", "masters", m, "own", "wSelect"], 0, false)
      | "w_select_valid_reg_reg" => .ok (["wr", "masters", m, "own", "wSelectValid"], 0, false)
      | _ => .error s!"unmapped crossbar master: `{k}`"
    else match lookupExact xbarSlaveOwnTbl r 0 with
      | some h => .ok h | none => .error s!"unmapped crossbar slave: `{k}`"
  | [topSide, sub, r] =>
    let side := if topSide == "axi_crossbar_rd_inst" then "rd" else "wr"
    if sub == "s_ifaces_0__addr_inst" then
      let exact :=
        [ ("state_reg_reg_[0]", [side, "addr", "ctrl", "state"])
        , ("s_axi_aready_reg_reg", [side, "addr", "ctrl", "sAready"])
        , ("m_axi_avalid_reg_reg", [side, "addr", "ctrl", "mAvalid"])
        , ("m_decerr_reg_reg", [side, "addr", "ctrl", "mDecerr"])
        , ("m_wc_valid_reg_reg", ["wr", "mWcValid"])
        , ("m_rc_valid_reg_reg", [side, "addr", "ctrl", "mRcValid"])
        , ("thread_id_reg_reg_0__[0]", [side, "addr", "track", "threads", "0", "id"])
        , ("thread_id_reg_reg_1__[0]", [side, "addr", "track", "threads", "1", "id"]) ]
      let pfxs :=
        [ ("m_select_reg_reg_", [side, "addr", "ctrl", "mSelect"])
        , ("trans_count_reg_reg_", [side, "addr", "track", "transCount"])
        , ("thread_m_reg_reg_0__", [side, "addr", "track", "threads", "0", "m"])
        , ("thread_m_reg_reg_1__", [side, "addr", "track", "threads", "1", "m"])
        , ("thread_count_reg_reg_0__", [side, "addr", "track", "threads", "0", "count"])
        , ("thread_count_reg_reg_1__", [side, "addr", "track", "threads", "1", "count"]) ]
      match lookupExact exact r 0 <|> lookupPfx pfxs r with
      | some h => .ok h | none => .error s!"unmapped crossbar addr: `{k}`"
    else if sub == "s_ifaces_0__r_arb_inst" || sub == "s_ifaces_0__b_arb_inst" then
      let ap := if sub == "s_ifaces_0__r_arb_inst" then ["rd", "rArb"] else ["wr", "bArb"]
      if r == "grant_valid_reg_reg" then .ok (ap ++ ["grantValid"], 0, false)
      else match lookupPfx [("grant_reg_reg_", ap ++ ["grant"]),
                            ("grant_encoded_reg_reg_", ap ++ ["grantEncoded"])] r with
      | some h => .ok h
      | none => match r with
        | "mask_reg_reg_[1]" => .ok (ap ++ ["mask"], 0, false)
        | "mask_reg_reg_[2]" => .ok (ap ++ ["mask"], 1, false)
        | "mask_reg_reg_[3]" => .ok (ap ++ ["mask"], 2, false)
        | _ => .error s!"unmapped crossbar arb4: `{k}`"
    else if sub.endsWith "__a_arb_inst" then
      let ap := [side, "masters", (sub.drop 9).take 1 |>.toString, "arb"]
      match r with
      | "grant_reg_reg_[0]"         => .ok (ap ++ ["grant"], 0, false)
      | "grant_valid_reg_reg"       => .ok (ap ++ ["grantValid"], 0, false)
      | "grant_encoded_reg_reg_[0]" => .ok (ap ++ ["grantEncoded"], 0, false)
      | _ => .error s!"unmapped crossbar arb1: `{k}`"
    else if sub.endsWith "__reg_inst" then
      let m := (sub.drop 9).take 1 |>.toString
      let aFlds := ["addr", "len", "size", "burst", "cache", "prot", "qos", "region"]
      if side == "rd" then
        let rp := ["rd", "masters", m, "ar"]
        let ex := [ ("genblk1_s_axi_arready_reg_reg", rp ++ ["sReady"])
                  , ("genblk1_m_axi_arvalid_reg_reg", rp ++ ["mValid"])
                  , ("genblk1_m_axi_arid_reg_reg_[0]", rp ++ ["payload", "id"])
                  , ("genblk1_m_axi_arlock_reg_reg", rp ++ ["payload", "lock"]) ]
        let ps := aFlds.map fun f => (s!"genblk1_m_axi_ar{f}_reg_reg_", rp ++ ["payload", f])
        match lookupExact ex r 0 <|> lookupPfx ps r with
        | some h => .ok h | none => .error s!"unmapped crossbar regRd: `{k}`"
      else
        let mp := ["wr", "masters", m]
        let ex := [ ("genblk1_s_axi_awready_reg_reg", mp ++ ["aw", "sReady"])
                  , ("genblk1_m_axi_awvalid_reg_reg", mp ++ ["aw", "mValid"])
                  , ("genblk1_m_axi_awid_reg_reg_[0]", mp ++ ["aw", "payload", "id"])
                  , ("genblk1_m_axi_awlock_reg_reg", mp ++ ["aw", "payload", "lock"])
                  , ("genblk2_s_axi_wready_reg_reg", mp ++ ["w", "sReady"])
                  , ("genblk2_m_axi_wvalid_reg_reg", mp ++ ["w", "main", "valid"])
                  , ("genblk2_m_axi_wlast_reg_reg", mp ++ ["w", "main", "payload", "last"])
                  , ("genblk2_temp_m_axi_wvalid_reg_reg", mp ++ ["w", "temp", "valid"])
                  , ("genblk2_temp_m_axi_wlast_reg_reg", mp ++ ["w", "temp", "payload", "last"]) ]
        let ps := (aFlds.map fun f =>
            (s!"genblk1_m_axi_aw{f}_reg_reg_", mp ++ ["aw", "payload", f]))
          ++ (["data", "strb"].flatMap fun f =>
            [ (s!"genblk2_m_axi_w{f}_reg_reg_", mp ++ ["w", "main", "payload", f])
            , (s!"genblk2_temp_m_axi_w{f}_reg_reg_", mp ++ ["w", "temp", "payload", f]) ])
        match lookupExact ex r 0 <|> lookupPfx ps r with
        | some h => .ok h | none => .error s!"unmapped crossbar regWr: `{k}`"
    else .error s!"unmapped crossbar subinst: `{k}`"
  | _ => .error s!"unexpected crossbar key: `{k}`"

private def csrExactTbl : List (String × List String × Bool) :=
  [ ("cramsoc_axilite2csr_state", ["bridge", "axiliteState"], true)
  , ("cramsoc_last_was_read", ["bridge", "lastWasRead"], false)
  , ("socbushandler_slave_sel_reg0", ["bridge", "awSel"], false)
  , ("socbushandler_slave_sel_reg1", ["bridge", "arSel"], false)
  , ("socbushandler_axiliterequestcounter0_counter", ["bridge", "awReqCnt"], true)
  , ("socbushandler_axiliterequestcounter1_counter", ["bridge", "arReqCnt"], true)
  , ("csr_wtest_storage", ["csrWtest", "wtest"], true)
  , ("latched_value", ["resetStatus", "latchedValue"], true)
  , ("debug_reset", ["debugResetSync", "debugReset"], false)
  , ("reset_debug_logic", ["debugResetSync", "resetDebugLogic"], false)
  , ("cpu_int_active", ["idleSleep", "noIrqPending"], false)
  , ("active_timeout", ["idleSleep", "timeout", "activeTimeout"], true)
  , ("ibus_r_active", ["idleSleep", "timeout", "ibusRActive"], false)
  , ("dbus_r_active", ["idleSleep", "timeout", "dbusRActive"], false)
  , ("dbus_w_active", ["idleSleep", "timeout", "dbusWActive"], false)
  , ("pbus_r_active", ["idleSleep", "timeout", "pbusRActive"], false)
  , ("pbus_w_active", ["idleSleep", "timeout", "pbusWActive"], false)
  , ("d11ctime_control_storage", ["d11cTime", "csr", "control"], true)
  , ("d11ctime_counter", ["d11cTime", "aon", "counter"], true)
  , ("d11ctime_heartbeat", ["d11cTime", "aon", "heartbeat"], false)
  , ("cramsoc_load_storage", ["cramsocTimer", "csr", "load"], true)
  , ("cramsoc_reload_storage", ["cramsocTimer", "csr", "reload"], true)
  , ("cramsoc_en_storage", ["cramsocTimer", "csr", "en"], false)
  , ("cramsoc_update_value_storage", ["cramsocTimer", "csr", "updateValueStorage"], false)
  , ("cramsoc_update_value_re", ["cramsocTimer", "csr", "updateValueRe"], false)
  , ("cramsoc_pending_re", ["cramsocTimer", "csr", "pendingRe"], false)
  , ("cramsoc_pending_r", ["cramsocTimer", "csr", "pendingR"], false)
  , ("cramsoc_enable_storage", ["cramsocTimer", "csr", "enable"], false)
  , ("cramsoc_value_status", ["cramsocTimer", "core", "valueStatus"], true)
  , ("cramsoc_zero_pending", ["cramsocTimer", "core", "zeroPending"], false)
  , ("cramsoc_zero_trigger_d", ["cramsocTimer", "core", "zeroTriggerD"], false)
  , ("cramsoc_value", ["cramsocTimer", "core", "value"], true)
  , ("coreuser_control_storage", ["coreUser", "csr", "control"], true)
  , ("coreuser_map_lo_storage", ["coreUser", "csr", "mapLo"], true)
  , ("coreuser_map_hi_storage", ["coreUser", "csr", "mapHi"], true)
  , ("coreuser_uservalue_storage", ["coreUser", "csr", "userValue"], true)
  , ("coreuser_protect_storage", ["coreUser", "csr", "protect"], false)
  , ("coreuser_enable1", ["coreUser", "pipe", "enable1"], false)
  , ("coreuser_invert_priv1", ["coreUser", "pipe", "invertPriv1"], false)
  , ("coreuser_vex", ["coreUser", "pipe", "coreuserVex"], true)
  , ("vex_mm", ["coreUser", "pipe", "vexMm"], false)
  , ("coreuser_coreuser", ["coreUser", "pipe", "coreuserRd"], true)
  , ("coreuser_mm", ["coreUser", "pipe", "mmRd"], false)
  , ("coreuser_user_default", ["coreUser", "cam", "fallbackUser"], true)
  , ("susres_control_storage", ["ticktimerSusres", "aclk", "susres", "control", "storage"], true)
  , ("susres_control_re", ["ticktimerSusres", "aclk", "susres", "control", "re"], false)
  , ("susres_resume_time_storage", ["ticktimerSusres", "aclk", "susres", "resumeTime"], true)
  , ("susres_state_storage", ["ticktimerSusres", "aclk", "susres", "state"], true)
  , ("susres_interrupt_storage",
      ["ticktimerSusres", "aclk", "susres", "interrupt", "storage"], false)
  , ("susres_interrupt_re", ["ticktimerSusres", "aclk", "susres", "interrupt", "re"], false)
  , ("susres_pending_r", ["ticktimerSusres", "aclk", "susres", "pendingWr", "storage"], false)
  , ("susres_pending_re", ["ticktimerSusres", "aclk", "susres", "pendingWr", "re"], false)
  , ("susres_enable_storage", ["ticktimerSusres", "aclk", "susres", "enable"], false)
  , ("susres_soft_int_pending", ["ticktimerSusres", "aon", "susresEv", "pending"], false)
  , ("susres_soft_int_trigger_d", ["ticktimerSusres", "aon", "susresEv", "triggerD"], false)
  , ("ticktimer_control_storage",
      ["ticktimerSusres", "aclk", "ticktimer", "control", "storage"], false)
  , ("ticktimer_control_re", ["ticktimerSusres", "aclk", "ticktimer", "control", "re"], false)
  , ("ticktimer_msleep_target_storage",
      ["ticktimerSusres", "aclk", "ticktimer", "msleepTarget"], true)
  , ("ticktimer_msleep_target_re",
      ["ticktimerSusres", "aclk", "ticktimer", "msleepTargetRe"], false)
  , ("ticktimer_enable_storage", ["ticktimerSusres", "aclk", "ticktimer", "enable"], false)
  , ("ticktimer_clocks_per_tick_storage",
      ["ticktimerSusres", "aclk", "ticktimer", "clocksPerTick"], true)
  , ("ticktimer_prescaler", ["ticktimerSusres", "aon", "ticktimer", "prescaler"], true)
  , ("ticktimer_timer0", ["ticktimerSusres", "aon", "ticktimer", "timer0"], true)
  , ("ticktimer_paused1", ["ticktimerSusres", "aon", "ticktimer", "paused1"], false)
  , ("ticktimer_lockout_alarm", ["ticktimerSusres", "aon", "ticktimer", "lockoutAlarm"], false)
  , ("cramsoc_mailbox_state", ["mailbox", "mailbox", "endpoint", "fsm", "phase"], true)
  , ("cramsoc_mailboxclient_state", ["mailbox", "mbClient", "endpoint", "fsm", "phase"], true)
  , ("mailbox_loopback_storage", ["mailbox", "mailbox", "loopback"], false)
  , ("mb_client_w_pending", ["mailbox", "mbClient", "wPending"], false)
  , ("mailbox_w_over_bit", ["mailbox", "mailbox", "endpoint", "ev", "txErr"], false)
  , ("mailbox_r_over_bit", ["mailbox", "mailbox", "endpoint", "ev", "rxErr"], false)
  , ("mailbox_syncfifobufferedmacro0_syncfifobufferedmacro0_readable",
      ["mailbox", "mailbox", "txFifo", "readable"], false)
  , ("mailbox_syncfifobufferedmacro0_fifo_level", ["mailbox", "mailbox", "txFifo", "level"], true)
  , ("mailbox_syncfifobufferedmacro0_fifo_produce",
      ["mailbox", "mailbox", "txFifo", "produce"], true)
  , ("mailbox_syncfifobufferedmacro0_fifo_consume",
      ["mailbox", "mailbox", "txFifo", "consume"], true)
  , ("mailbox_syncfifobufferedmacro1_syncfifobufferedmacro1_readable",
      ["mailbox", "mailbox", "rxFifo", "readable"], false)
  , ("mailbox_syncfifobufferedmacro1_fifo_level", ["mailbox", "mailbox", "rxFifo", "level"], true)
  , ("mailbox_syncfifobufferedmacro1_fifo_produce",
      ["mailbox", "mailbox", "rxFifo", "produce"], true)
  , ("mailbox_syncfifobufferedmacro1_fifo_consume",
      ["mailbox", "mailbox", "rxFifo", "consume"], true)
  ]

private def multiRegPaths : Array (List String) :=
  #[ ["pauseSync"], ["loadXfer", "fwd", "sync"], ["loadXfer", "ack", "sync"], ["pausedSync"]
   , ["timerSync", "ping", "sync"], ["timerSync", "pong", "sync"], ["timerSync", "bufSync"]
   , ["resumeSync", "ping", "sync"], ["resumeSync", "pong", "sync"], ["resumeSync", "bufSync"]
   , ["resetXfer", "fwd", "sync"], ["resetXfer", "ack", "sync"]
   , ["ping", "fwd", "sync"], ["ping", "ack", "sync"]
   , ["pong", "fwd", "sync"], ["pong", "ack", "sync"]
   ]

private def mboxEpTbl : List (String × List String × Bool) :=
  [ ("wdata_storage", ["csr", "wdata", "storage"], true)
  , ("wdata_re", ["csr", "wdata", "re"], false)
  , ("pending_r", ["csr", "pendingWr", "storage"], true)
  , ("pending_re", ["csr", "pendingWr", "re"], false)
  , ("enable_storage", ["csr", "enable"], true)
  , ("control_storage", ["csr", "control", "storage"], false)
  , ("control_re", ["csr", "control", "re"], false)
  , ("done_storage", ["csr", "done", "storage"], false)
  , ("done_re", ["csr", "done", "re"], false)
  , ("available_pending", ["ev", "availablePending"], false)
  , ("abort_init_pending", ["ev", "abortInit", "pending"], false)
  , ("abort_init_trigger_d", ["ev", "abortInit", "triggerD"], false)
  , ("abort_done_pending", ["ev", "abortDone", "pending"], false)
  , ("abort_done_trigger_d", ["ev", "abortDone", "triggerD"], false)
  , ("error_pending", ["ev", "error", "pending"], false)
  , ("error_trigger_d", ["ev", "error", "triggerD"], false)
  , ("tx_err", ["ev", "txErr"], false), ("rx_err", ["ev", "rxErr"], false)
  , ("abort_ack1", ["fsm", "abortAck"], false)
  , ("abort_in_progress1", ["fsm", "abortInProgress"], false)
  , ("w_abort", ["fsm", "wAbort"], false) ]

private def mapCsrSubsysKey (rk : String) : Except String (List String × Nat × Bool) := do
  let (rawStem, bit) := splitBit rk
  let stem := stripRegSuf rawStem
  if let some h := lookupScalarOrVec csrExactTbl stem bit then return h
  if stem.startsWith "coreuser_lut" && stem.endsWith "1" && stem.length == 14 then
    if let some i := ((stem.drop 12).take 1).toString.toNat? then
      if i < 8 then return (["coreUser", "cam", "lut", toString i], bit, false)
  if stem.startsWith "coreuser_user" && stem.endsWith "1" && stem.length == 15 then
    if let some i := ((stem.drop 13).take 1).toString.toNat? then
      if i < 8 then return (["coreUser", "cam", "users", toString i], bit, false)
  for (pName, v2) in [("ticktimer_load_xfer_", "loadXfer"), ("ticktimer_reset_xfer_", "resetXfer"),
                      ("ticktimer_ping_", "ping"), ("ticktimer_pong_", "pong")] do
    if let some sub := stripPfx? stem pName then
      let tbl := [("blind", ["blind"]), ("ps_toggle_i", ["fwd", "toggleI"]),
                  ("ps_toggle_o_r", ["fwd", "toggleOR"]), ("ps_ack_toggle_i", ["ack", "toggleI"]),
                  ("ps_ack_toggle_o_r", ["ack", "toggleOR"])]
      if let some (rel, _, _) := lookupExact tbl sub 0 then
        return (["ticktimerSusres", "aon", "cdc", v2] ++ rel, 0, false)
  for (bName, v2) in
      [("ticktimer_timer_sync_", "timerSync"), ("ticktimer_resume_sync_", "resumeSync")] do
    if let some sub := stripPfx? stem bName then
      let tbl :=
        [ ("o", ["o"], true), ("ibuffer", ["ibuffer"], true), ("count", ["count"], true)
        , ("starter", ["starter"], false), ("ping_o1", ["pingO1"], false)
        , ("ping_toggle_i", ["ping", "toggleI"], false)
        , ("ping_toggle_o_r", ["ping", "toggleOR"], false)
        , ("pong_toggle_i", ["pong", "toggleI"], false)
        , ("pong_toggle_o_r", ["pong", "toggleOR"], false) ]
      if let some (rel, b', inv) := lookupScalarOrVec tbl sub bit then
        return (["ticktimerSusres", "aon", "cdc", v2] ++ rel, b', inv)
  for (pfx, base) in [("mailbox_", ["mailbox", "mailbox", "endpoint"]),
                      ("mb_client_", ["mailbox", "mbClient", "endpoint"])] do
    if let some sub := stripPfx? stem pfx then
      if let some (rel, b', inv) := lookupScalarOrVec mboxEpTbl sub bit then
        return (base ++ rel, b', inv)
  if stem.startsWith "interface" && stem.endsWith "_bank_bus_dat_r" then
    if let some ifIdx := ((stem.drop 9).dropEnd 15).toString.toNat? then
      let fixed := [(0, ["coreUser", "readBank"]), (1, ["csrWtest", "readBank"]),
                    (2, ["d11cTime", "readBank"]), (23, ["mailbox", "mailbox", "readBank", "datR"]),
                    (24, ["mailbox", "mbClient", "readBank", "datR"]),
                    (25, ["resetStatus", "readBank"]),
                    (26, ["ticktimerSusres", "aclk", "readBank26", "datR"]),
                    (27, ["ticktimerSusres", "aclk", "readBank27", "datR"]),
                    (28, ["cramsocTimer", "readBank"])]
      if let some (_, p) := fixed.find? (·.1 == ifIdx) then return (p, bit, false)
      if let some k := (irqArrayTable.find? (·.ifIdx == ifIdx)).map (·.idx) then
        return (["irqBanks", toString k, "aclk", "readBank", "datR"], bit, false)
  if let some rest := stripPfx? stem "multiregimpl" then
    match rest.splitOn "_" with
    | [jS, regs] =>
      if let some j := jS.toNat? then
        if h : j < multiRegPaths.size then
          let stg := if regs == "regs0" then "stage0" else "stage1"
          return (["ticktimerSusres", "aon", "cdc"] ++ multiRegPaths[j] ++ [stg], bit, false)
    | _ => pure ()
  if let some rest := stripPfx? stem "irqarray" then
    match rest.splitOn "_" with
    | kS :: subParts =>
      if let some k := kS.toNat? then
        let sub := "_".intercalate subParts
        let base := ["irqBanks", toString k, "aclk", "csr"]
        let tbl := [("soft_storage", ["soft", "storage"], true), ("soft_re", ["soft", "re"], false),
                    ("edge_triggered_storage", ["edgeTriggered"], true),
                    ("polarity_storage", ["polarity"], true),
                    ("pending_r", ["pendingWr", "storage"], true),
                    ("pending_re", ["pendingWr", "re"], false),
                    ("enable_storage", ["enable"], true)]
        if let some (rel, b', inv) := lookupScalarOrVec tbl sub bit then
          return (base ++ rel, b', inv)
        if let some fRest := stripPfx? sub "eventsourceflex" then
          match fRest.splitOn "_" with
          | chS :: fldParts =>
            if let some ch := chS.toNat? then
              let fld := "_".intercalate fldParts
              if ch ≥ 16 * k && ch < 16 * (k + 1) then
                if fld == "pending" then
                  return (["irqBanks", toString k, "aon", "pending"], ch - 16 * k, false)
                else if fld == "trigger_d" then
                  return (["irqBanks", toString k, "aon", "triggerD"], ch - 16 * k, false)
          | _ => pure ()
    | _ => pure ()
  .error s!"unmapped CsrSubsys flop key: `{rk}` (stem=`{stem}`)"

private def mapNonCoreFlop (orig rk : String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  if orig.startsWith "axi_axil_adapter/" || orig.startsWith "axi_axil_adapter_1/" then
    let pfx :=
      if orig.startsWith "axi_axil_adapter_1/" then ["soc", "adapter1"] else ["soc", "adapter0"]
    let subRk :=
      if orig.endsWith "axi_axil_adapter_wr_inst/addr_reg_reg_31_29_27_" then
        let b := match lane with | 0 => 31 | 1 => 29 | 2 => 28 | _ => 27
        s!"axi_axil_adapter_wr_inst/addr_reg_reg_[{b}]"
      else match splitSlashOnce rk with | some (_, rest) => rest | none => rk
    let (rel, b, inv) ← mapAdapterKey subRk
    return (pfx ++ rel, b, inv)
  else if orig.startsWith "axi_crossbar/" then
    let subRk := match splitSlashOnce rk with | some (_, rest) => rest | none => rk
    let (rel, b, inv) ← mapCrossbarKey subRk
    return (["soc", "crossbar"] ++ rel, b, inv)
  else if orig.startsWith "fdre_cosim/" then
    return (["soc", "fdreCosim", "q"], 0, false)
  else if orig.startsWith "Ram_1w_1rs/" || orig.startsWith "Ram_1w_1rs_1/" ||
          orig.startsWith "VexRiscvAxi4/" then
    let (stem, bit) := splitBit ((rk.splitOn "/").getLastD rk)
    let fld ← if stem.startsWith "undft_qa_reg" then .ok "undftQa"
              else if stem.startsWith "undft_qb_reg" then .ok "undftQb"
              else .error s!"unexpected SRAM key `{rk}`"
    if orig.startsWith "Ram_1w_1rs/" then return (["soc", "mboxSram0", fld], bit, false)
    if orig.startsWith "Ram_1w_1rs_1/" then return (["soc", "mboxSram1", fld], bit, false)
    if let some r := stripPfx? orig "VexRiscvAxi4/IBusCachedPlugin_cache/banks_" then
      return (["cacheSrams", "icacheBanks", (r.take 1).toString, fld], bit, false)
    if let some r := stripPfx? orig "VexRiscvAxi4/IBusCachedPlugin_cache/ways_" then
      return (["cacheSrams", "icacheTags", (r.take 1).toString, fld], bit, false)
    if let some r := stripPfx? orig "VexRiscvAxi4/dataCache_1/ways_" then
      let arr := if r.contains "_tags/" then "dcacheTags" else "dcacheData"
      return (["cacheSrams", arr, (r.take 1).toString, fld], bit, false)
    .error s!"unrecognized SRAM flop `{orig}`"
  else
    let (rel, b, inv) ← mapCsrSubsysKey rk
    return (["soc", "csrSubsys"] ++ rel, b, inv)

/-! ## 4. Declarative `VexCore` `4,625`-FF `RMap` Rules & Unified `buildFull11548RMap` -/

private def medelegTags : Array String :=
  #["IAM", "IAF", "II", "LAM", "LAF", "SAM", "SAF", "EU", "ES", "IPF", "LPF", "SPF"]

private def csrAddrs37Arr : Array Nat :=
  #[ 256, 260, 261, 320, 321, 322, 323, 324, 384, 768, 769, 770, 771, 772, 773, 832, 833, 834, 835
   , 836, 2496, 2816, 2818, 2944, 2946, 3008, 3072, 3074, 3200, 3202, 3264, 3520, 3857, 3858, 3859
   , 3860, 4032 ]

private def parseVexHierFlopKeys (report : ClockTraceReport) :
    Except String (Std.HashMap Nat (String × Nat)) := do
  let rptArr := report.flops.toArray
  let mut vexIdxs : Array Nat := #[]
  let mut unwrapped : Array (String × Nat) := #[]
  for i in [0:rptArr.size] do
    let (orig, ln) := unwrapChipFlopInst rptArr[i]!.instName
    if isVexCoreFlop orig then
      vexIdxs := vexIdxs.push i
      unwrapped := unwrapped.push ((stripPfx? orig "VexRiscvAxi4/").getD orig, ln)
  let mut laneCnt : Std.HashMap String Nat := {}
  for (orig, ln) in unwrapped do laneCnt := laneCnt.insert orig (max (laneCnt.getD orig 0) (ln + 1))
  let mut claimed : Std.HashSet (String × Nat) := {}
  for (orig, _) in unwrapped do
    let nl := laneCnt.getD orig 1
    let (b0, nums) := trailingNums orig
    let base := (stripSuffix? b0 "_").getD b0
    if nums.length == nl then for b in nums do claimed := claimed.insert (base, b)
    else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
      for k in [0:nl] do claimed := claimed.insert (base, nums[0]! - k)
  let mut out : Std.HashMap Nat (String × Nat) := {}
  let mut seen : Std.HashSet (String × Nat) := {}
  for j in [0:unwrapped.size] do
    let (orig, ln) := unwrapped[j]!
    let nl := laneCnt.getD orig 1
    let (b0, nums) := trailingNums orig
    let base := (stripSuffix? b0 "_").getD b0
    let cleanBase := if base.endsWith "_reg" then (base.dropEnd 4).toString else base
    let key ←
      if nums.isEmpty then
        if nl == 1 then .ok (cleanBase, 0) else .error s!"multi-lane scalar `{orig}`"
      else if nums.length == nl then .ok (cleanBase, nums.getD ln 0)
      else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
        .ok (cleanBase, nums[0]! - ln)
      else if nums.length == 3 && nl == 4 then
        let a := nums[0]!; let b := nums[1]!; let c := nums[2]!
        let c1? := if b ≥ c && b - c + 1 == 3 then some [a, b, b - 1, c] else none
        let c2? := if a ≥ b && a - b + 1 == 3 then some [a, a - 1, b, c] else none
        match c1?, c2? with
        | some c1, _ =>
          if c1.all (fun bit => !claimed.contains (base, bit)) then
            .ok (cleanBase, c1.getD ln 0)
          else match c2? with
            | some c2 => .ok (cleanBase, c2.getD ln 0) | none => .error s!"ambig `{orig}`"
        | none, some c2 => .ok (cleanBase, c2.getD ln 0)
        | none, none => .error s!"unrecognized MB4 `{orig}`"
      else .error s!"unrecognized Vex flop `{orig}`"
    if seen.contains key then .error s!"duplicate Vex flop key `{key}`"
    seen := seen.insert key; out := out.insert vexIdxs[j]! key
  .ok out

private def mapJtagKey (rk : String) : Option String := Id.run do
  let leaf := (rk.splitOn "/").getLastD rk
  let ex : List (String × String) :=
    [ ("inputArea_target", "vexCore.jtagTckPos.flowCcSrc.target")
    , ("inputArea_data_last", "vexCore.jtagTckPos.flowCcSrc.data.last")
    , ("inputArea_data_fragment", "vexCore.jtagTckPos.flowCcSrc.data.fragment")
    , ("buffers_0", "vexCore.debugAclk.jtagAclk.flowCcDst.buf0")
    , ("buffers_1", "vexCore.debugAclk.jtagAclk.flowCcDst.buf1")
    , ("outputArea_hit", "vexCore.debugAclk.jtagAclk.flowCcDst.hit")
    , ("outputArea_flow_m2sPipe_valid", "vexCore.debugAclk.jtagAclk.flowCcDst.m2sValid")
    , ("outputArea_flow_m2sPipe_payload_last",
        "vexCore.debugAclk.jtagAclk.flowCcDst.m2sPayload.last")
    , ("outputArea_flow_m2sPipe_payload_fragment",
        "vexCore.debugAclk.jtagAclk.flowCcDst.m2sPayload.fragment")
    , ("system_rsp_valid", "vexCore.debugAclk.jtagAclk.rsp.valid")
    , ("system_rsp_payload_error", "vexCore.debugAclk.jtagAclk.rsp.error")
    , ("jtag_tap_bypass", "vexCore.jtagTckPos.tap.bypass")
    , ("jtag_tap_tdoUnbufferd_regNext", "vexCore.jtagTckNeg.tdoReg")
    , ("jtag_writeArea_data", "vexCore.jtagTckPos.tap.writeData")
    , ("jtag_writeArea_valid", "vexCore.jtagTckPos.tap.writeValid") ]
  let pfxs : List (String × String) :=
    [ ("system_rsp_payload_data[", "vexCore.debugAclk.jtagAclk.rsp.data[")
    , ("jtag_tap_fsm_state[", "vexCore.jtagTckPos.tap.fsmState[")
    , ("jtag_tap_instruction[", "vexCore.jtagTckPos.tap.instruction[")
    , ("jtag_tap_instructionShift[", "vexCore.jtagTckPos.tap.instructionShift[")
    , ("jtag_idcodeArea_shifter[", "vexCore.jtagTckPos.tap.idcodeShifter[")
    , ("jtag_readArea_full_shifter[", "vexCore.jtagTckPos.tap.readShifter[") ]
  for c in candidateSpecKeys leaf do
    if let some (_, tgt) := ex.find? (·.1 == c) then return some tgt
    for (p, t) in pfxs do if let some rest := stripPfx? c p then return some (t ++ rest)
  return none

private def mapIcacheKey (k : String) : Except String String := do
  let leaf := (k.splitOn "/").getLastD k
  let ex : List (String × String) :=
    [ ("decodeStage_hit_error_reg", "decode.hitError")
    , ("decodeStage_hit_valid_reg", "decode.hitValid")
    , ("decodeStage_mmuRsp_allowExecute_reg", "decode.mmu.tlb.allowExec")
    , ("decodeStage_mmuRsp_exception_reg", "decode.mmu.tlb.exception")
    , ("decodeStage_mmuRsp_isPaging_reg", "decode.mmu.tlb.isPaging")
    , ("decodeStage_mmuRsp_refilling_reg", "decode.mmu.tlb.refilling")
    , ("lineLoader_cmdSent_reg", "loader.cmdSent")
    , ("lineLoader_flushPending_reg", "loader.flushPending")
    , ("lineLoader_hadError_reg", "loader.hadError"), ("lineLoader_valid_reg", "loader.valid")
    , ("u_zz_when_InstructionCache_l342_reg", "loader.flushReadyPrev") ]
  if let some (_, t) := ex.find? (·.1 == leaf) then return t
  let (st, b) := splitBit leaf
  if st == "decodeStage_mmuRsp_physicalAddress_reg_" then
    return if b < 12 then s!"decode.mmu.pageOff[{b}]" else s!"decode.mmu.tlb.ppn[{b - 12}]"
  if st == "lineLoader_address_reg_" && b ≥ 5 then return s!"loader.lineAddr[{b - 5}]"
  let vecs : List (String × String) :=
    [ ("io_cpu_fetch_data_regNextWhen_reg_", "decode.fetchData")
    , ("lineLoader_flushCounter_reg_", "loader.flushCounter")
    , ("lineLoader_wayToAllocate_value_reg_", "loader.wayToAllocate")
    , ("lineLoader_wordIndex_reg_", "loader.wordIndex") ]
  if let some (_, t) := vecs.find? (·.1 == st) then return s!"{t}[{b}]"
  .error s!"unmapped ICache flop: {k}"

private def mapDcacheKey (k : String) : Except String String := do
  let leaf := (k.splitOn "/").getLastD k
  let ex : List (String × String) :=
    [ ("stageA_request_wr_reg", "stageA.req.wr"), ("stageA_request_isLrsc_reg", "stageA.req.isLrsc")
    , ("stageA_request_isAmo_reg", "stageA.req.isAmo")
    , ("stageA_request_amoCtrl_swap_reg", "stageA.req.amoSwap")
    , ("stageB_mmuRsp_isIoAccess_reg", "stageBMmu.isIoAccess")
    , ("stageB_mmuRsp_isPaging_reg", "stageBMmu.isPaging")
    , ("stageB_mmuRsp_allowRead_reg", "stageBMmu.allowRead")
    , ("stageB_mmuRsp_allowWrite_reg", "stageBMmu.allowWrite")
    , ("stageB_mmuRsp_exception_reg", "stageBMmu.exception")
    , ("stageB_mmuRsp_refilling_reg", "stageBMmu.refilling")
    , ("stageB_request_wr_reg", "stageB.req.wr"), ("stageB_request_isLrsc_reg", "stageB.req.isLrsc")
    , ("stageB_request_isAmo_reg", "stageB.req.isAmo")
    , ("stageB_request_amoCtrl_swap_reg", "stageB.req.amoSwap")
    , ("stageB_unaligned_reg", "stageB.unaligned")
    , ("stageB_amo_internal_resultRegValid_reg", "ctrl.amoResultValid")
    , ("stageB_flusher_waitDone_reg", "ctrl.flusherWaitDone")
    , ("stageB_flusher_start_reg", "ctrl.flusherStart")
    , ("stageB_lrSc_reserved_reg", "ctrl.lrScReserved")
    , ("memCmdSent_reg", "ctrl.memCmdSent"), ("loader_valid_reg", "ctrl.loaderValid")
    , ("loader_error_reg", "ctrl.loaderError")
    , ("loader_valid_regNext_reg", "ctrl.loaderValidPrev") ]
  if let some (_, t) := ex.find? (·.1 == leaf) then return t
  let (st, b) := splitBit leaf
  for w in [0:4] do
    if st == s!"stageB_dataReadRsp_{w}_reg_" then return s!"stageB.ways[{w}][{b}]"
    if leaf == s!"stageB_tagsReadRsp_{w}_error_reg" then return s!"stageB.tagErrs[{w}]"
  let vecs : List (String × String) :=
    [ ("stageA_request_size_reg_", "stageA.req.size")
    , ("stageA_request_amoCtrl_alu_reg_", "stageA.req.amoAlu")
    , ("stageA_mask_reg_", "stageA.mask")
    , ("stage0_dataColisions_regNextWhen_reg_", "stageA.collisions")
    , ("stageB_mmuRsp_physicalAddress_reg_", "stageBMmu.physicalAddress")
    , ("stageB_request_size_reg_", "stageB.req.size")
    , ("stageB_request_amoCtrl_alu_reg_", "stageB.req.amoAlu")
    , ("stageB_dataColisions_reg_", "stageB.collisions")
    , ("stageB_waysHitsBeforeInvalidate_reg_", "stageB.waysHits")
    , ("stageB_mask_reg_", "stageB.mask")
    , ("stageB_amo_resultReg_reg_", "ctrl.amoResultReg")
    , ("stageB_flusher_counter_reg_", "ctrl.flusherCounter")
    , ("loader_counter_value_reg_", "ctrl.loaderCounter")
    , ("loader_waysAllocator_reg_", "ctrl.loaderWays") ]
  if let some (_, t) := vecs.find? (·.1 == st) then return s!"{t}[{b}]"
  .error s!"unmapped DataCache flop: `{k}`"

private def mapDebugPluginKey (f : ElabFlop) (tf : TracedFlop) : String :=
  let stripUV (s : String) :=
    let s1 := (stripPfx? s "u/").getD s
    (stripPfx? s1 "VexRiscvAxi4/").getD s1
  let qn := stripUV tf.qBit.name
  let instNoLane := stripUV (unwrapChipFlopInst f.instName).1
  let (nm, b) :=
    if qn.startsWith "__flop_q_" || qn.startsWith "net" || qn.startsWith "u/n" ||
       qn.startsWith "o_resetOut" then
      let (st, nums) := trailingNums instNoLane
      (stripRegSuf st, nums.reverse.headD 0)
    else if qn.endsWith "_" && tf.qBit.bit == 0 then
      let (st, nums) := trailingNums qn
      match nums.reverse with | b :: _ => ((stripSuffix? st "_").getD st, b) | [] => (qn, 0)
    else (if qn.startsWith "n_zz_" then "u_zz_" ++ (qn.drop 5).toString else qn, tf.qBit.bit)
  let tbl : List (String × String) :=
    [ ("debug_resetOut", "resetItRegNext"), ("DebugPlugin_resetIt_regNext", "resetItRegNext")
    , ("DebugPlugin_resetIt", "resetIt"), ("DebugPlugin_haltedByBreak", "haltedByBreak")
    , ("DebugPlugin_isPipBusy", "isPipBusy"), ("debug_bus_cmd_fire_regNext", "busCmdFireReg")
    , ("u_zz_when_DebugPlugin_l257", "readDataLoSel"), ("DebugPlugin_debugUsed", "debugUsed")
    , ("DebugPlugin_disableEbreak", "disableEbreak"), ("DebugPlugin_godmode", "godmode")
    , ("DebugPlugin_haltIt", "haltIt"), ("DebugPlugin_stepIt", "stepIt") ]
  match tbl.find? (·.1 == nm) with
  | some (_, v) => v
  | none =>
    if nm == "debug_bus_rsp_data" || nm == "DebugPlugin_busReadDataReg" then s!"busReadDataReg[{b}]"
    else match stripPfx? nm "DebugPlugin_hardwareBreakpoints_" with
      | some rest => match rest.splitOn "_" with
        | [w, "pc"] => s!"breakpoints[{w}].pcHi[{b}]" | [w, "valid"] => s!"breakpoints[{w}].valid"
        | _ => s!"{nm}[{b}]"
      | none => nm

private def stageWbCtrlSuf : List (String × String × Bool) :=
  [ ("envCtrl", "ENV_CTRL", true), ("isAes", "IS_AES", false), ("isMul", "IS_MUL", false)
  , ("memEn", "MEMORY_ENABLE", false), ("memLrsc", "MEMORY_LRSC", false)
  , ("memWr", "MEMORY_WR", false), ("rfWe", "REGFILE_WRITE_VALID", false) ]

private def stageMemCtrlSuf : List (String × String × Bool) :=
  [ ("bypMem", "BYPASSABLE_MEMORY_STAGE", false), ("isCsr", "IS_CSR", false)
  , ("isDiv", "IS_DIV", false), ("shiftCtrl", "SHIFT_CTRL", true) ]

private def stageExCtrlSuf : List (String × String × Bool) :=
  [ ("aluBwCtrl", "ALU_BITWISE_CTRL", true), ("aluCtrl", "ALU_CTRL", true)
  , ("branchCtrl", "BRANCH_CTRL", true), ("bypEx", "BYPASSABLE_EXECUTE_STAGE", false)
  , ("csrRdOp", "CSR_READ_OPCODE", false), ("csrWrOp", "CSR_WRITE_OPCODE", false)
  , ("doEbreak", "DO_EBREAK", false), ("isRs1Signed", "IS_RS1_SIGNED", false)
  , ("isRs2Signed", "IS_RS2_SIGNED", false), ("isSfenceVma", "IS_SFENCE_VMA", false)
  , ("isSfenceVma2", "IS_SFENCE_VMA2", false), ("memAmo", "MEMORY_AMO", false)
  , ("memForceCons", "MEMORY_FORCE_CONSTISTENCY", false), ("memMgmt", "MEMORY_MANAGMENT", false)
  , ("predBranched", "PREDICTION_HAD_BRANCHED2", false), ("src1Ctrl", "SRC1_CTRL", true)
  , ("src2Ctrl", "SRC2_CTRL", true), ("src2ForceZero", "SRC2_FORCE_ZERO", false)
  , ("srcLessUns", "SRC_LESS_UNSIGNED", false), ("srcUseSubLess", "SRC_USE_SUB_LESS", false) ]

private def lookupStageSuf (pfx : String) (tbl : List (String × String × Bool))
    (fld : String) (b : Nat) : Except String (String × Nat) :=
  match tbl.find? (·.1 == fld) with
  | some (_, suf, isVec) => .ok (pfx ++ suf, if isVec then b else 0)
  | none => .error s!"unknown stage ctrl field `{fld}` under `{pfx}`"

private def resolveVexDirectStateBit (path : List String) (b : Nat) :
    Except String (String × Nat) :=
  match path with
  | ["debugAclk", "inject", "injectFsm"]   => .ok ("switch_Fetcher_l365", b)
  | ["debugAclk", "inject", "stepInhibit"] => .ok ("u_zz_3", 0)
  | ["debugAclk", "inject", "injectInst"] =>
    .ok ("IBusCachedPlugin_injectionPort_payload_regNext", b)
  | ["cpuAclk", "fetch", "booted"]    => .ok ("IBusCachedPlugin_fetchPc_booted", 0)
  | ["cpuAclk", "fetch", "inc"]       => .ok ("IBusCachedPlugin_fetchPc_inc", 0)
  | ["cpuAclk", "fetch", "pcReg"]     => .ok ("IBusCachedPlugin_fetchPc_pcReg", b)
  | ["cpuAclk", "fetch", "s1InValid"] =>
    .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1", 0)
  | ["cpuAclk", "fetch", "s2Valid"] =>
    .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_valid", 0)
  | ["cpuAclk", "fetch", "s2Pc"] =>
    .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_payload", b)
  | ["cpuAclk", "decomp", "decodePc"] => .ok ("IBusCachedPlugin_decodePc_pcReg", b)
  | ["cpuAclk", "decomp", "bufData"]  => .ok ("IBusCachedPlugin_decompressor_bufferData", b)
  | ["cpuAclk", "decomp", "bufValid"] => .ok ("IBusCachedPlugin_decompressor_bufferValid", 0)
  | ["cpuAclk", "decomp", "bufValidLatch"] =>
    .ok ("IBusCachedPlugin_decompressor_bufferValidLatch", 0)
  | ["cpuAclk", "decomp", "throw2Latch"] =>
    .ok ("IBusCachedPlugin_decompressor_throw2BytesLatch", 0)
  | ["cpuAclk", "decomp", "throw2Reg"] =>
    .ok ("IBusCachedPlugin_decompressor_throw2BytesReg", 0)
  -- Pipeline stages (`ex`, `mem`, `wb`, `ptwShare`)
  | ["cpuAclk", "stages", "ex", "valid"] => .ok ("execute_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "ex", "pc"]    => .ok ("decode_to_execute_PC", b)
  | ["cpuAclk", "stages", "ex", "inst"]  => .ok ("decode_to_execute_INSTRUCTION", b)
  | ["cpuAclk", "stages", "ex", "isRvc"] => .ok ("decode_to_execute_IS_RVC", 0)
  | ["cpuAclk", "stages", "ex", "rs1"]   => .ok ("decode_to_execute_RS1", b)
  | ["cpuAclk", "stages", "ex", "rs2"]   => .ok ("decode_to_execute_RS2", b)
  | ["cpuAclk", "stages", "ex", "ctrl", f] =>
    lookupStageSuf "decode_to_execute_" stageExCtrlSuf f b
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", f] =>
    lookupStageSuf "decode_to_execute_" stageMemCtrlSuf f b
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb", f] =>
    lookupStageSuf "decode_to_execute_" stageWbCtrlSuf f b
  | ["cpuAclk", "stages", "mem", "valid"] => .ok ("memory_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "mem", "pc"]    => .ok ("execute_to_memory_PC", b)
  | ["cpuAclk", "stages", "mem", "inst", "rd"]     => .ok ("execute_to_memory_INSTRUCTION", b + 7)
  | ["cpuAclk", "stages", "mem", "inst", "funct3"] => .ok ("execute_to_memory_INSTRUCTION", b + 12)
  | ["cpuAclk", "stages", "mem", "inst", "opLo2"]  => .ok ("execute_to_memory_INSTRUCTION", b + 26)
  | ["cpuAclk", "stages", "mem", "inst", "xretPriv"] =>
    .ok ("execute_to_memory_INSTRUCTION", b + 28)
  | ["cpuAclk", "stages", "mem", "inst", "hi2"]    => .ok ("execute_to_memory_INSTRUCTION", b + 30)
  | ["cpuAclk", "stages", "mem", "rs1"]      => .ok ("execute_to_memory_RS1", b)
  | ["cpuAclk", "stages", "mem", "branchDo"] => .ok ("execute_to_memory_BRANCH_DO", 0)
  | ["cpuAclk", "stages", "mem", "rfData"]   => .ok ("execute_to_memory_REGFILE_WRITE_DATA", b)
  | ["cpuAclk", "stages", "mem", "storeData"] =>
    .ok ("execute_to_memory_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "mem", "shiftRight"]     => .ok ("execute_to_memory_SHIFT_RIGHT", b)
  | ["cpuAclk", "stages", "mem", "branchCalcHi31"] => .ok ("execute_to_memory_BRANCH_CALC", b + 1)
  | ["cpuAclk", "stages", "mem", "ctrl", f] =>
    lookupStageSuf "execute_to_memory_" stageMemCtrlSuf f b
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", f] =>
    lookupStageSuf "execute_to_memory_" stageWbCtrlSuf f b
  | ["cpuAclk", "stages", "wb", "valid"] => .ok ("writeBack_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "wb", "pc"]    => .ok ("memory_to_writeBack_PC", b)
  | ["cpuAclk", "stages", "wb", "inst", "rd"]     => .ok ("memory_to_writeBack_INSTRUCTION", b + 7)
  | ["cpuAclk", "stages", "wb", "inst", "funct3"] =>
    .ok ("memory_to_writeBack_INSTRUCTION", b + 12)
  | ["cpuAclk", "stages", "wb", "inst", "xretPriv"] =>
    .ok ("memory_to_writeBack_INSTRUCTION", b + 28)
  | ["cpuAclk", "stages", "wb", "rfData"] =>
    .ok ("memory_to_writeBack_REGFILE_WRITE_DATA", b)
  | ["cpuAclk", "stages", "wb", "storeData"] =>
    .ok ("memory_to_writeBack_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "wb", "ctrl", f] =>
    lookupStageSuf "memory_to_writeBack_" stageWbCtrlSuf f b
  | ["cpuAclk", "stages", "ptwShare", "mem"] => .ok ("execute_to_memory_IS_DBUS_SHARING", 0)
  | ["cpuAclk", "stages", "ptwShare", "wb"]  => .ok ("memory_to_writeBack_IS_DBUS_SHARING", 0)
  -- RegFile, MulDiv, AesZkn
  | ["cpuAclk", "regFile", "bootX0Clr"]       => .ok ("u_zz_2", 0)
  | ["cpuAclk", "regFile", "wbBuf", "valid"]  => .ok ("HazardSimplePlugin_writeBackBuffer_valid", 0)
  | ["cpuAclk", "regFile", "wbBuf", "address"] =>
    .ok ("HazardSimplePlugin_writeBackBuffer_payload_address", b)
  | ["cpuAclk", "regFile", "wbBuf", "data"] =>
    .ok ("HazardSimplePlugin_writeBackBuffer_payload_data", b)
  | ["cpuAclk", "regFile", "regFile", rIdx]   => .ok (s!"RegFilePlugin_regFile_reg_{rIdx}_", b)
  | ["cpuAclk", "mulDiv", "div", "rs2"]         => .ok ("memory_DivPlugin_rs2", b)
  | ["cpuAclk", "mulDiv", "div", "rs1"]         => .ok ("memory_DivPlugin_rs1", b)
  | ["cpuAclk", "mulDiv", "div", "divResult"]   => .ok ("memory_DivPlugin_div_result", b)
  | ["cpuAclk", "mulDiv", "div", "needRevert"]  => .ok ("memory_DivPlugin_div_needRevert", 0)
  | ["cpuAclk", "mulDiv", "div", "divDone"]     => .ok ("memory_DivPlugin_div_done", 0)
  | ["cpuAclk", "mulDiv", "div", "counter"]     => .ok ("memory_DivPlugin_div_counter_value", b)
  | ["cpuAclk", "mulDiv", "div", "accumulator"] => .ok ("memory_DivPlugin_accumulator", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHH"] => .ok ("execute_to_memory_MUL_HH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHL"] => .ok ("execute_to_memory_MUL_HL", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLH"] => .ok ("execute_to_memory_MUL_LH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLL"] => .ok ("execute_to_memory_MUL_LL", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulLow"]    => .ok ("memory_to_writeBack_MUL_LOW", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulHH"]     => .ok ("memory_to_writeBack_MUL_HH", b)
  | ["cpuAclk", "aesZkn", "romOut"]  => .ok ("memory_AesZknPlugin_rom_storage/data", b)
  | ["cpuAclk", "aesZkn", "m2wCalc"] => .ok ("memory_to_writeBack_CALC", b)
  -- CsrTrap
  | ["cpuAclk", "csrTrap", "file", "privilege"]      => .ok ("u_zz_CsrPlugin_privilege", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mpp"] => .ok ("CsrPlugin_mstatus_MPP", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", f] =>
    match f with
    | "spp" => .ok ("CsrPlugin_sstatus_SPP", 0) | "mie" => .ok ("CsrPlugin_mstatus_MIE", 0)
    | "mpie" => .ok ("CsrPlugin_mstatus_MPIE", 0) | "sie" => .ok ("CsrPlugin_sstatus_SIE", 0)
    | "spie" => .ok ("CsrPlugin_sstatus_SPIE", 0) | "mxr" => .ok ("MmuPlugin_status_mxr", 0)
    | "sum" => .ok ("MmuPlugin_status_sum", 0) | "mprv" => .ok ("MmuPlugin_status_mprv", 0)
    | _ => .error s!"unmapped mstatus {f}"
  | ["cpuAclk", "csrTrap", "file", "satp", "mode"] => .ok ("MmuPlugin_satp_mode", 0)
  | ["cpuAclk", "csrTrap", "file", "satp", "asid"] => .ok ("MmuPlugin_satp_asid", b)
  | ["cpuAclk", "csrTrap", "file", "satp", "ppn"]  => .ok ("MmuPlugin_satp_ppn", b)
  | ["cpuAclk", "csrTrap", "file", "medeleg"] => .ok (s!"CsrPlugin_medeleg_{medelegTags[b]!}", 0)
  | ["cpuAclk", "csrTrap", "file", bank, f] =>
    let p := if bank == "mTrap" then "m" else if bank == "sTrap" then "s" else ""
    if p != "" then match f with
      | "tvecBase" => .ok (s!"CsrPlugin_{p}tvec_base", b)
      | "tvecMode" => .ok (s!"CsrPlugin_{p}tvec_mode", b)
      | "epc" => .ok (s!"CsrPlugin_{p}epc", b)
      | "causeIrq" => .ok (s!"CsrPlugin_{p}cause_interrupt", 0)
      | "causeCode" => .ok (s!"CsrPlugin_{p}cause_exceptionCode", b)
      | "tval" => .ok (s!"CsrPlugin_{p}tval", b)
      | "scratch" => .ok (s!"CsrPlugin_{p}scratch", b)
      | _ => .error s!"unmapped {bank}.{f}"
    else match bank, f with
    | "irqCsrs", "extIrqPending" => .ok ("externalInterruptArray_regNext", b)
    | "irqCsrs", "mExtIrqMask"   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit", b)
    | "irqCsrs", "sExtIrqMask"   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit_1", b)
    | "irqCsrs", "mideleg" =>
      .ok (#["CsrPlugin_mideleg_SS", "CsrPlugin_mideleg_ST", "CsrPlugin_mideleg_SE"][b]!, 0)
    | "irqCsrs", "mie" =>
      .ok (#["CsrPlugin_mie_MSIE", "CsrPlugin_mie_MTIE", "CsrPlugin_mie_MEIE"][b]!, 0)
    | "irqCsrs", "mip" =>
      .ok (#["CsrPlugin_mip_MSIP", "CsrPlugin_mip_MTIP", "CsrPlugin_mip_MEIP"][b]!, 0)
    | "irqCsrs", "sie" =>
      .ok (#["CsrPlugin_sie_SSIE", "CsrPlugin_sie_STIE", "CsrPlugin_sie_SEIE"][b]!, 0)
    | "irqCsrs", "sip" =>
      let tags := #["SSIP", "STIP", "SEIP_SOFT", "SEIP_INPUT"]
      .ok (s!"CsrPlugin_sip_{tags[b]!}", 0)
    | "misa", "base" => .ok ("CsrPlugin_misa_base", b)
    | "misa", "ext"  => .ok ("CsrPlugin_misa_extensions", b)
    | _, _ => .error s!"unmapped csrTrap.file.{bank}.{f}"
  | ["cpuAclk", "csrTrap", "file", "mcycle"]   => .ok ("CsrPlugin_mcycle", b)
  | ["cpuAclk", "csrTrap", "file", "minstret"] => .ok ("CsrPlugin_minstret", b)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq", "valid"] => .ok ("CsrPlugin_interrupt_valid", 0)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq", "targetPrivM"] =>
    .ok ("CsrPlugin_interrupt_targetPrivilege", 1)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq", "code"] =>
    .ok ("CsrPlugin_interrupt_code", b + 1)
  | ["cpuAclk", "csrTrap", "micro", "wfiWake"] => .ok ("execute_CsrPlugin_wfiWake", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "excValids"] =>
    let stgs := #["decode", "execute", "memory", "writeBack"]
    .ok (s!"CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_{stgs[b]!}", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "excCode"] =>
    .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_code", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "excBadAddr"] =>
    .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_badAddr", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "hadException"] => .ok ("CsrPlugin_hadException", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "libPcValids"] =>
    .ok (s!"CsrPlugin_pipelineLiberator_pcValids_{b}", 0)
  | ["cpuAclk", "csrTrap", "micro", "csrDecOh"] =>
    .ok (s!"execute_CsrPlugin_csr_{csrAddrs37Arr[b]!}", 0)
  | ["cpuAclk", "csrTrap", "micro", "pipelinedRead"] =>
    .ok ("execute_to_memory_PIPELINED_CSR_READ", b)
  -- MMU & TLB
  | ["cpuAclk", "mmu", "ptw", "state"]        => .ok ("MmuPlugin_shared_state_1", b)
  | ["cpuAclk", "mmu", "ptw", "portSortedOh"] => .ok ("MmuPlugin_shared_portSortedOh", b)
  | ["cpuAclk", "mmu", "ptw", "vpn1"]         => .ok ("MmuPlugin_shared_vpn_1", b)
  | ["cpuAclk", "mmu", "ptw", "vpn0"]         => .ok ("MmuPlugin_shared_vpn_0", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn1"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN1", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn0"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN0", b)
  | ["cpuAclk", "mmu", "ptw", "rsp", "valid"] => .ok ("MmuPlugin_shared_dBusRspStaged_valid", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "error"] =>
    .ok ("MmuPlugin_shared_dBusRspStaged_payload_error", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "redo"] =>
    .ok ("MmuPlugin_shared_dBusRspStaged_payload_redo", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte", f] =>
    match f with
    | "v" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 0)
    | "r" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 1)
    | "w" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 2)
    | "x" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 3)
    | "u" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 4)
    | "ppn0" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 10)
    | "ppn1" => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 20)
    | _ => .error s!"unmapped pte {f}"
  | ["cpuAclk", "mmu", bank, "entryToReplace"] =>
    .ok (s!"MmuPlugin_ports_{if bank == "itlb" then 0 else 1}_entryToReplace_value", b)
  | ["cpuAclk", "mmu", bank, "ways", w, "tag", fld] =>
    let pfx := s!"MmuPlugin_ports_{if bank == "itlb" then 0 else 1}_cache_{w}_"
    match fld with
    | "valid" => .ok (s!"{pfx}valid", 0) | "superPage" => .ok (s!"{pfx}superPage", 0)
    | "vpn1" => .ok (s!"{pfx}virtualAddress_1", b) | "vpn0" => .ok (s!"{pfx}virtualAddress_0", b)
    | _ => .error s!"unmapped TLB tag {fld}"
  | ["cpuAclk", "mmu", bank, "ways", w, fld] =>
    let pfx := s!"MmuPlugin_ports_{if bank == "itlb" then 0 else 1}_cache_{w}_"
    match fld with
    | "exception" | "allowExecute" | "allowWrite" | "allowRead" | "allowUser" => .ok (pfx ++ fld, 0)
    | "ppn1" => .ok (s!"{pfx}physicalAddress_1", b) | "ppn0" => .ok (s!"{pfx}physicalAddress_0", b)
    | _ => .error s!"unmapped TLB way {fld}"
  -- DbusAxi (`rsp` / `m2s` / `s2m`)
  | ["cpuAclk", "dbusAxi", "rsp", "valid"]  => .ok ("dBus_rsp_regNext_valid", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "error"]  => .ok ("dBus_rsp_regNext_payload_error", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "data"]   => .ok ("dBus_rsp_regNext_payload_data", b)
  | ["cpuAclk", "dbusAxi", dir, "valid"] =>
    let suf := if dir == "m2s" then "rValid" else "s2mPipe_rValid"
    .ok ("toplevel_dataCache_1_io_mem_cmd_" ++ suf, 0)
  | ["cpuAclk", "dbusAxi", dir, "payload", f] =>
    let mid := if dir == "m2s" then "rData_" else "s2mPipe_rData_"
    .ok ("toplevel_dataCache_1_io_mem_cmd_" ++ mid ++ f,
      if f == "wr" || f == "last" then 0 else b)
  | ["cpuAclk", "dbusAxi", "pendingWrites"] => .ok ("u_zz_dBus_cmd_ready", b)
  | ["cpuAclk", "dbusAxi", "inBurst"]       => .ok ("u_zz_4", 0)
  | ["cpuAclk", "dbusAxi", "forkAddrEn"]    => .ok ("u_zz_when_Stream_l992_2", 0)
  | ["cpuAclk", "dbusAxi", "forkDataEn"]    => .ok ("u_zz_when_Stream_l992_3", 0)
  | _ => .error s!"resolveVexDirectStateBit: unmapped {path}[{b}]"

/-- Build the complete `11,548`-FF bijective permutation `RMap`
(`VexCore 4,625` + `NonCore 6,923`). -/
def buildFull11548RMap (e : FullChipIcgElab) : Except String (Array Nat × RMap) := do
  let stNames  := qtypeBitNamesLsb "" Baochip1xState
  let stLeaves := flattenLeafBitPathsArr Baochip1xState
  let mut specIdxOfName : Std.HashMap String Nat := {}
  for i in [0:stNames.size] do specIdxOfName := specIdxOfName.insert stNames[i]! i
  let mut leafOfVexHier : Std.HashMap (String × Nat) (List String × Nat) := {}
  for i in [0:stLeaves.size] do
    let (lp, b) := stLeaves[i]!
    match lp with
    | "vexCore" :: rest =>
      let isDirect := match rest with
        | "cpuAclk" :: "icache" :: _ | "cpuAclk" :: "dcache" :: _ => false
        | "cpuAclk" :: _ | "debugAclk" :: "inject" :: _ => true
        | _ => false
      if isDirect then
        leafOfVexHier := leafOfVexHier.insert (← resolveVexDirectStateBit rest b) (lp, b)
    | _ => pure ()
  let vexHierByIdx ← parseVexHierFlopKeys e.report
  let regKeys := reportRegKeys e.report
  let rptArr  := e.report.flops.toArray
  let leafOfName (tgt : String) : Except String (List String × Nat × Bool) :=
    match specIdxOfName.get? tgt with
    | some idx => let (lp, b) := stLeaves[idx]!; .ok (lp, b, false)
    | none => .error s!"missing Baochip1xState bit `{tgt}`"
  buildPermFromNetlistFlops Baochip1xState (Array.range e.nlTicks.flops.size) (fun idx => do
    let f := e.nlTicks.flops[idx]!; let tf := rptArr[idx]!; let rk := regKeys[idx]!
    let (orig, lane) := unwrapChipFlopInst tf.instName
    if !isVexCoreFlop orig then mapNonCoreFlop orig rk lane
    else if f.instName.contains "jtagBridge_1/" then
      let some tgt := mapJtagKey rk | .error s!"unmatched jtagBridge_1 `{rk}`"
      leafOfName tgt
    else if f.instName.contains "systemDebugger_1/" then
      let tgt ←
        if f.instName.endsWith "dispatcher_counter_reg_2_1_/u2/f" then
          .ok "vexCore.debugAclk.sysDbg.counter[1]"
        else if f.instName.endsWith "dispatcher_counter_reg_2_1_/u1/f" then
          .ok "vexCore.debugAclk.sysDbg.counter[2]"
        else
          let leaf := (rk.splitOn "/").getLastD rk
          let mut hit? : Option String := none
          for c in candidateSpecKeys leaf do
            let c' := (stripPfx? c "dispatcher_").getD c
            if hit?.isNone && specIdxOfName.contains s!"vexCore.debugAclk.sysDbg.{c'}" then
              hit? := some s!"vexCore.debugAclk.sysDbg.{c'}"
          match hit? with | some t => .ok t | none => .error s!"unmatched sysDbg `{rk}`"
      leafOfName tgt
    else if f.instName.contains "dataCache_1/" then
      leafOfName s!"vexCore.cpuAclk.dcache.{← mapDcacheKey rk}"
    else if f.instName.contains "IBusCachedPlugin_cache/" then
      leafOfName s!"vexCore.cpuAclk.icache.{← mapIcacheKey rk}"
    else if f.instName.contains "DebugPlugin" || f.instName.contains "debug_bus" ||
            f.instName.contains "debug_resetOut" then
      leafOfName s!"vexCore.debugAclk.plugin.{mapDebugPluginKey f tf}"
    else
      let some hk := vexHierByIdx.get? idx | .error s!"missing vexHierByIdx[{idx}]"
      match leafOfVexHier.get? hk with
      | some (lp, b) => .ok (lp, b, false)
      | none => .error s!"unmapped direct Vex flop: hk=`{hk}` rk=`{rk}` inst=`{f.instName}`") false

/-! ## 5. Declarative PI/PO Alignment, IO Remapping & `31` Non-Mul1 FF Shards -/

private def findCutPort (cutPorts : List CutBlackboxPort) (instPfx pinName : String)
    (expDir : PortDir) : Except String String :=
  match cutPorts.find? fun cp =>
      (cp.instName == instPfx || cp.instName.startsWith (instPfx ++ "/")) &&
      cp.pinName == pinName && cp.exposedDir == expDir with
  | some cp => .ok cp.exposedPort
  | none => .error s!"missing cut blackbox port ({instPfx}, .{pinName}, {repr expDir})"

private inductive PiTarget where
  | tick (clk pol : String)
  | const0
  | port (nm : String) (bit : Nat)
  | cutQa (instPfx : String) (bit : Nat)

private def resolvePiTarget (path : List String) (b : Nat) : Except String PiTarget :=
  match path with
  | ["ticks", "aclkPos"] => .ok (.tick "aclk" "posedge")
  | ["ticks", "aonPos"]  => .ok (.tick "always_on" "posedge")
  | ["ticks", "aclkNeg"] => .ok (.tick "aclk" "negedge")
  | ["ticks", "tckPos"]  => .ok (.tick "jtag_tck" "posedge")
  | ["ticks", "tckNeg"]  => .ok (.tick "jtag_tck" "negedge")
  | ["testSe"] | ["func", "m2WrIn", "buser"] | ["func", "m2RdIn", "ruser"]
  | ["func", "cacheSramExt", "cmBist"] | ["func", "cacheSramExt", "cmAtpg"]
  | ["func", "mboxSramExt", "cmBist"]  | ["func", "mboxSramExt", "cmAtpg"] => .ok .const0
  | ["func", "rst"]                 => .ok (.port "rst" 0)
  | ["func", "jtagTrstN"]           => .ok (.port "jtag_trst_n" 0)
  | ["func", "jtag", "tms"]         => .ok (.port "jtag_tms" 0)
  | ["func", "jtag", "tdi"]         => .ok (.port "jtag_tdi" 0)
  | ["func", "ibusRsp", "cmdReady"] => .ok (.port "ibus_axi_arready" 0)
  | ["func", "ibusRsp", "rspValid"] => .ok (.port "ibus_axi_rvalid" 0)
  | ["func", "ibusRsp", "rspData"]  => .ok (.port "ibus_axi_rdata" b)
  | ["func", "ibusRsp", "rspResp"]  => .ok (.port "ibus_axi_rresp" b)
  | ["func", "ibusMon", "rlast"]    => .ok (.port "ibus_axi_rlast" 0)
  | ["func", "pAxiRsp", "awready"]    => .ok (.port "p_axi_awready" 0)
  | ["func", "pAxiRsp", "wready"]     => .ok (.port "p_axi_wready" 0)
  | ["func", "pAxiRsp", "b", "resp"]  => .ok (.port "p_axi_bresp" b)
  | ["func", "pAxiRsp", "b", "valid"] => .ok (.port "p_axi_bvalid" 0)
  | ["func", "pAxiRsp", "arready"]    => .ok (.port "p_axi_arready" 0)
  | ["func", "pAxiRsp", "r", "data"]  => .ok (.port "p_axi_rdata" b)
  | ["func", "pAxiRsp", "r", "resp"]  => .ok (.port "p_axi_rresp" b)
  | ["func", "pAxiRsp", "r", "valid"] => .ok (.port "p_axi_rvalid" 0)
  | ["func", "m2WrIn", fld] | ["func", "m2RdIn", fld] => .ok (.port s!"dbus_axi_{fld}" b)
  | ["func", "irqBanks", kS]        => .ok (.port s!"irqarray_bank{kS}" b)
  | ["func", "extMbox", "wValid"]   => .ok (.port "mbox_w_valid" 0)
  | ["func", "extMbox", "wDone"]    => .ok (.port "mbox_w_done" 0)
  | ["func", "extMbox", "wAbort"]   => .ok (.port "mbox_w_abort" 0)
  | ["func", "extMbox", "rReady"]   => .ok (.port "mbox_r_ready" 0)
  | ["func", "extMbox", "wDat"]     => .ok (.port "mbox_w_dat" b)
  | ["func", "defaultUser"]         => .ok (.port "default_user" b)
  | ["func", "defaultMm"]           => .ok (.port "default_mm" 0)
  | ["func", "trimmingReset"]       => .ok (.port "trimming_reset" (14 + b))
  | ["func", "cacheSramExt", "aclk"] | ["func", "mboxSramExt", "aclk"]       => .ok (.port "aclk" 0)
  | ["func", "cacheSramExt", "sramTrm"] | ["func", "mboxSramExt", "sramTrm"] =>
    .ok (.port "vexsramtrm" b)
  | ["func", "cacheSramExt", kind, wS, fld] =>
    if fld == "ramclk" || fld == "ramclkb" then .ok (.port s!"rbif_rdram1kx32_0__{fld}" b)
    else match kind with
      | "icBankRbif" => .ok (.port s!"rbif_rdram512x64_{wS}__{fld}" b)
      | "icTagRbif"  => .ok (.port s!"rbif_rdram128x22_{wS.toNat! + 4}__{fld}" b)
      | "dcTagRbif"  => .ok (.port s!"rbif_rdram128x22_{wS}__{fld}" b)
      | "dcDataRbif" => .ok (.port s!"rbif_rdram1kx32_{wS.toNat! + 2}__{fld}" b)
      | _ => .error s!"unmapped cacheSramExt rbif {kind}"
  | ["func", "cacheSramExt", "icBankQa", wS] =>
    .ok (.cutQa s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_{wS}" b)
  | ["func", "cacheSramExt", "icTagQa", wS] =>
    .ok (.cutQa s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_{wS}_tags" b)
  | ["func", "cacheSramExt", "dcTagQa", wS] =>
    .ok (.cutQa s!"u/VexRiscvAxi4/dataCache_1/ways_{wS}_tags" b)
  | ["func", "cacheSramExt", "dcDataQa", wS] =>
    .ok (.cutQa s!"u/VexRiscvAxi4/dataCache_1/ways_{wS}_data" b)
  | ["func", "mboxSramExt", "rbif0Ramclk"]  => .ok (.port "rbif_rdram1kx32_0__ramclk" 0)
  | ["func", "mboxSramExt", "rbif0Ramclkb"] => .ok (.port "rbif_rdram1kx32_0__ramclkb" 0)
  | ["func", "mboxSramExt", "rbif0", fld]   => .ok (.port s!"rbif_rdram1kx32_0__{fld}" b)
  | ["func", "mboxSramExt", "rbif1", fld]   => .ok (.port s!"rbif_rdram1kx32_1__{fld}" b)
  | ["func", "mboxSramExt", "bbOutQa0"]     => .ok (.cutQa "u/Ram_1w_1rs" b)
  | ["func", "mboxSramExt", "bbOutQa1"]     => .ok (.cutQa "u/Ram_1w_1rs_1" b)
  | other => .error s!"unmapped Baochip1xSiliconWrapIn leaf: {other}[{b}]"

def buildFullPiAlignment (e : FullChipIcgElab) :
    Except String (Array (Option Nat) × Std.HashMap Nat Nat × List (Nat × Bool)) := do
  let mut siPiIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:e.piBitKeysMsb.size] do
    siPiIdx := siPiIdx.insert e.piBitKeysMsb[i]! (e.domains.size + i)
  let findTick (clk pol : String) : Except String Nat := do
    for d in e.domainAudit do if d.clockRoot == clk && d.polarity == pol then return d.domainIdx
    .error s!"missing clock domain ({clk}, {pol})"
  let goldPis := flattenLeafBitPathsArr Baochip1xSiliconWrapIn
  let mut implToGold : Array (Option Nat) := Array.replicate e.nlTicks.piIds.size none
  let mut goldPiAlias : Std.HashMap Nat Nat := {}
  let mut piConsts : Array (Nat × Bool) := #[]
  for gIdx in [0:goldPis.size] do
    let (path, b) := goldPis[gIdx]!
    match ← resolvePiTarget path b with
    | .const0 => piConsts := piConsts.push (gIdx, false)
    | tgt =>
      let siIdx ← match tgt with
        | .tick clk pol => findTick clk pol
        | .port nm bit => match siPiIdx.get? (nm, bit) with
          | some i => .ok i | none => .error s!"silicon PI `({nm}, {bit})` not found"
        | .cutQa pfx bit =>
          let pn ← findCutPort e.cutSramPorts pfx "qa" .input
          match siPiIdx.get? (pn, bit) with
          | some i => .ok i | none => .error s!"silicon QA PI `({pn}, {bit})` not found"
        | .const0 => .error "unreachable"
      if siIdx >= implToGold.size then .error s!"PI index {siIdx} OOB"
      match implToGold[siIdx]! with
      | none => implToGold := implToGold.set! siIdx (some gIdx)
      | some prevG => goldPiAlias := goldPiAlias.insert gIdx prevG
  .ok (implToGold, goldPiAlias, piConsts.toList)

def buildFullPoAlignment (e : FullChipIcgElab) :
    Except String (Array (Option Nat) × Array String × Nat) := do
  let mut siPoIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:e.poBitKeysMsb.size] do siPoIdx := siPoIdx.insert e.poBitKeysMsb[i]! i
  let lookupSi (port : String) (b : Nat) : Except String (Nat × String) :=
    match siPoIdx.get? (port, b) with
    | some idx => .ok (idx, port) | none => .error s!"silicon PO `({port}, {b})` not found"
  let ramIn (instPfx pin : String) : Except String String :=
    findCutPort e.cutSramPorts instPfx pin .output
  let goldPos := flattenLeafBitPathsArr Baochip1xOut
  let mut goldToImpl : Array (Option Nat) := Array.mkEmpty goldPos.size
  let mut poNames : Array String := Array.mkEmpty goldPos.size
  let mut connCount : Nat := 0
  for j in [0:goldPos.size] do
    let (path, b) := goldPos[j]!
    let hit? : Option (Nat × String) ← match path with
      | ["ibusCmd", "cmdValid"] => some <$> lookupSi "ibus_axi_arvalid" 0
      | ["ibusCmd", "cmdAddr"]  => some <$> lookupSi "ibus_axi_araddr" b
      | ["ibusCmd", "cmdSize"] | ["testSo122"] | ["testSo123"]
      | ["m2Aw", "user"] | ["m2Aw", "payload", "region"]
      | ["m2Ar", "user"] | ["m2Ar", "payload", "region"] | ["m2Ar", "payload", "qos"]
      | ["mboxRam0", "rdData"] | ["mboxRam0", "rbsRamRdatab"]
      | ["mboxRam1", "rdData"] | ["mboxRam1", "rbsRamRdatab"]
      | ["cacheSramsOut", _, _, "rdData"] | ["cacheSramsOut", _, _, "rbsRamRdatab"] => pure none
      | ["jtagTdo"]             => some <$> lookupSi "jtag_tdo" 0
      | ["pAxiReq", "aw", "prot"] =>
        if b == 1 then pure none else some <$> lookupSi "p_axi_awprot" b
      | ["pAxiReq", "aw", fld]    => some <$> lookupSi s!"p_axi_aw{fld}" b
      | ["pAxiReq", "w",  fld]    => some <$> lookupSi s!"p_axi_w{fld}" b
      | ["pAxiReq", "bready"]     => some <$> lookupSi "p_axi_bready" 0
      | ["pAxiReq", "ar", "prot"] =>
        if b == 1 then pure none else some <$> lookupSi "p_axi_arprot" b
      | ["pAxiReq", "ar", fld]    => some <$> lookupSi s!"p_axi_ar{fld}" b
      | ["pAxiReq", "rready"]     => some <$> lookupSi "p_axi_rready" 0
      | ["m2Aw", "payload", "qos"] =>
        if b == 0 then some <$> lookupSi "dbus_axi_awqos" 0 else pure none
      | ["m2Aw", "payload", fld]  => some <$> lookupSi s!"dbus_axi_aw{fld}" b
      | ["m2Aw", "valid"]         => some <$> lookupSi "dbus_axi_awvalid" 0
      | ["m2W", "payload", fld]   => some <$> lookupSi s!"dbus_axi_w{fld}" b
      | ["m2W", "user"]           => some <$> lookupSi "dbus_axi_wuser" 0
      | ["m2W", "valid"]          => some <$> lookupSi "dbus_axi_wvalid" 0
      | ["m2Bready"]              => some <$> lookupSi "dbus_axi_bready" 0
      | ["m2Ar", "payload", fld]  => some <$> lookupSi s!"dbus_axi_ar{fld}" b
      | ["m2Ar", "valid"]         => some <$> lookupSi "dbus_axi_arvalid" 0
      | ["m2Rready"]              => some <$> lookupSi "dbus_axi_rready" 0
      | ["coreuserVex"] => some <$> lookupSi "coreuser_vex" b
      | ["vexMm"]       => some <$> lookupSi "vex_mm" 0
      | ["sleepReq"]    => some <$> lookupSi "sleep_req" 0
      | ["mboxWReady"]  => some <$> lookupSi "mbox_w_ready" 0
      | ["mboxRValid"]  => some <$> lookupSi "mbox_r_valid" 0
      | ["mboxRDone"]   => some <$> lookupSi "mbox_r_done" 0
      | ["mboxRAbort"]  => some <$> lookupSi "mbox_r_abort" 0
      | ["mboxRDat"]    => some <$> lookupSi "mbox_r_dat" b
      | ["mboxRam0", "rbsRamRdata"] => some <$> lookupSi "rbif_rdram1kx32_0__ramrdata" b
      | ["mboxRam1", "rbsRamRdata"] => some <$> lookupSi "rbif_rdram1kx32_1__ramrdata" b
      | ["mboxRam0", _, pin] => some <$> lookupSi (← ramIn "u/Ram_1w_1rs" pin) b
      | ["mboxRam1", _, pin] => some <$> lookupSi (← ramIn "u/Ram_1w_1rs_1" pin) b
      | ["cacheSramsOut", "icacheBanks", wS, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram512x64_{wS}__ramrdata" b
      | ["cacheSramsOut", "icacheTags", wS, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram128x22_{wS.toNat! + 4}__ramrdata" b
      | ["cacheSramsOut", "dcacheTags", wS, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram128x22_{wS}__ramrdata" b
      | ["cacheSramsOut", "dcacheData", wS, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram1kx32_{wS.toNat! + 2}__ramrdata" b
      | ["cacheSramsOut", "icacheBanks", wS, _, pin] =>
        let p ← ramIn s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_{wS}" pin
        some <$> lookupSi p b
      | ["cacheSramsOut", "icacheTags", wS, _, pin] =>
        let p ← ramIn s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_{wS}_tags" pin
        some <$> lookupSi p b
      | ["cacheSramsOut", "dcacheTags", wS, _, pin] =>
        let p ← ramIn s!"u/VexRiscvAxi4/dataCache_1/ways_{wS}_tags" pin
        some <$> lookupSi p b
      | ["cacheSramsOut", "dcacheData", wS, _, pin] =>
        let p ← ramIn s!"u/VexRiscvAxi4/dataCache_1/ways_{wS}_data" pin
        some <$> lookupSi p b
      | other => .error s!"unmapped Baochip1xOut leaf: {other}[{b}]"
    match hit? with
    | some (siIdx, siPort) =>
      goldToImpl := goldToImpl.push (some siIdx); poNames := poNames.push siPort
      connCount := connCount + 1
    | none => goldToImpl := goldToImpl.push none; poNames := poNames.push "__unconnected__"
  .ok (goldToImpl, poNames, connCount)

def isIrqGroup (lo hi : Nat) (p : List String) : Bool :=
  match p with
  | "soc" :: "csrSubsys" :: "irqBanks" :: kS :: _ =>
    match kS.toNat? with | some k => k ≥ lo && k ≤ hi | none => false
  | _ => false

/-- Canonical `31` non-`MulStage1` FF shards covering all `11,416` non-`MulStage1` flops. -/
def build31NonMul1FfShards (fullRMap : RMap) : IO (Array CecShard) := do
  let implFor (p : List String) : IO (Array Nat) := do
    let gIdxs ← IO.ofExcept <| selectPathRangeIndices Baochip1xState p
    IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 gIdxs
  let byPaths (nm : String) (ps : List (List String)) : IO CecShard := do
    let mut acc : Array Nat := #[]
    for p in ps do acc := acc ++ (← implFor p)
    pure { name := nm, latchIdxs := acc }
  let byIrq (nm : String) (lo hi : Nat) : IO CecShard := do
    let g := selectPathBitIndices Baochip1xState (isIrqGroup lo hi)
    pure { name := nm, latchIdxs := ← IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 g }
  let pathSpecs : Array (String × List (List String)) :=
    #[ ("vex_aes_rom_32",        [["vexCore", "cpuAclk", "aesZkn", "romOut"]])
     , ("vex_aes_calc_32",       [["vexCore", "cpuAclk", "aesZkn", "m2wCalc"]])
     , ("vex_mul_wb_84",         [["vexCore", "cpuAclk", "mulDiv", "mulWb"]])
     , ("vex_div_136",           [["vexCore", "cpuAclk", "mulDiv", "div"]])
     , ("vex_regfile_1063",      [["vexCore", "cpuAclk", "regFile"]])
     , ("vex_fetch_decomp_120",
         [["vexCore", "cpuAclk", "fetch"], ["vexCore", "cpuAclk", "decomp"]])
     , ("vex_stage_regs_508",    [["vexCore", "cpuAclk", "stages"]])
     , ("vex_csr_trap_709",      [["vexCore", "cpuAclk", "csrTrap"]])
     , ("vex_mmu_831",           [["vexCore", "cpuAclk", "mmu"]])
     , ("vex_icache_114",        [["vexCore", "cpuAclk", "icache"]])
     , ("vex_dcache_264",        [["vexCore", "cpuAclk", "dcache"]])
     , ("vex_dbus_axi_188",      [["vexCore", "cpuAclk", "dbusAxi"]])
     , ("vex_debug_aclk_327",    [["vexCore", "debugAclk"]])
     , ("vex_jtag_tck_85",       [["vexCore", "jtagTckPos"], ["vexCore", "jtagTckNeg"]])
     , ("sram_icache_banks_512", [["cacheSrams", "icacheBanks"]])
     , ("sram_icache_tags_176",  [["cacheSrams", "icacheTags"]])
     , ("sram_dcache_tags_176",  [["cacheSrams", "dcacheTags"]])
     , ("sram_dcache_data_256",  [["cacheSrams", "dcacheData"]])
     , ("soc_crossbar_754",      [["soc", "crossbar"]])
     , ("soc_adapter0_248",      [["soc", "adapter0"]])
     , ("soc_adapter1_248",      [["soc", "adapter1"]])
     , ("soc_srams_129",         [["soc", "fdreCosim"], ["soc", "mboxSram0"], ["soc", "mboxSram1"]])
     , ("soc_csr_bridge_21",     [["soc", "csrSubsys", "bridge"]])
     , ("soc_mailbox_250",       [["soc", "csrSubsys", "mailbox"]])
     , ("soc_ticktimer_926",     [["soc", "csrSubsys", "ticktimerSusres"]])
     , ("soc_timers_265",
         [["soc", "csrSubsys", "cramsocTimer"], ["soc", "csrSubsys", "d11cTime"]])
     , ("soc_sysctrl_362",
         [ ["soc", "csrSubsys", "coreUser"], ["soc", "csrSubsys", "idleSleep"]
         , ["soc", "csrSubsys", "resetStatus"], ["soc", "csrSubsys", "debugResetSync"]
         , ["soc", "csrSubsys", "csrWtest"] ]) ]
  let mut out : Array CecShard := Array.mkEmpty 31
  for (nm, ps) in pathSpecs do out := out.push (← byPaths nm ps)
  out := out.push (← byIrq "soc_irq_0_4_650" 0 4)
  out := out.push (← byIrq "soc_irq_5_9_650" 5 9)
  out := out.push (← byIrq "soc_irq_10_14_650" 10 14)
  out := out.push (← byIrq "soc_irq_15_19_650" 15 19)
  pure out

/-! ## 6. Unconditional `132`-FF `MulStage1` Cut (`buildGoldMul1ShellAndLanes` / `Impl`) -/

private def peelIteWithElse (g : AigerSeq) (lit qLit : UInt32) : Option (UInt32 × UInt32) := do
  if (lit &&& 1) != 1 then none
  let base := g.I + g.L + 1
  let v := (lit >>> 1).toNat
  if v < base then none
  let (na, nb) := g.ands.getD (v - base) (0, 0)
  if (na &&& 1) != 1 || (nb &&& 1) != 1 then none
  let va := (na >>> 1).toNat; let vb := (nb >>> 1).toNat
  if va < base || vb < base then none
  let (a1, a2) := g.ands.getD (va - base) (0, 0)
  let (b1, b2) := g.ands.getD (vb - base) (0, 0)
  let matchPair (x1 x2 y1 y2 : UInt32) : Option (UInt32 × UInt32) :=
    match if x1 == qLit then some x2 else if x2 == qLit then some x1 else none with
    | none => none
    | some nc =>
      let c := nc ^^^ 1
      if y1 == c then some (c, y2) else if y2 == c then some (c, y1) else none
  matchPair a1 a2 b1 b2 <|> matchPair b1 b2 a1 a2

private partial def peelGoldEnableChain (g : AigerSeq) (lit qLit : UInt32)
    (acc : Array UInt32 := #[]) : Array UInt32 × UInt32 :=
  match peelIteWithElse g lit qLit with
  | some (c, t) => peelGoldEnableChain g t qLit (acc.push c)
  | none => (acc, lit)

def buildGoldMul1ShellAndLanes (gGold : AigerSeq) (mul1GoldIdxs : Array Nat) :
    Except String (AigerSeq × AigerSeq) := do
  if mul1GoldIdxs.size != 132 then .error s!"expected 132 Mul1 latches, got {mul1GoldIdxs.size}"
  let mut enChains : Array (Array UInt32) := Array.mkEmpty 132
  let mut dLits : Array UInt32 := Array.mkEmpty 132
  for k in [0:132] do
    let gIdx := mul1GoldIdxs[k]!
    let (ens, dLit) := peelGoldEnableChain gGold (gGold.latchNext.getD gIdx 0)
      (UInt32.ofNat (2 * (gGold.I + 1 + gIdx)))
    if ens.isEmpty then .error s!"failed to peel enable ITE on Mul1 latch #{k}"
    enChains := enChains.push ens; dLits := dLits.push dLit
  let newI := gGold.I + 132
  let shiftLit (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ gGold.I then l else UInt32.ofNat (2 * (v + 132)) ^^^ (l &&& 1)
  let mut newAnds : Array (UInt32 × UInt32) := gGold.ands.map fun (a, b) =>
    let a' := shiftLit a; let b' := shiftLit b; if a' ≤ b' then (a', b') else (b', a')
  let emitAnd (ands : Array (UInt32 × UInt32)) (a b : UInt32) :=
    if a == 0 || b == 0 || a == (b ^^^ 1) then (ands, (0 : UInt32))
    else if a == 1 then (ands, b)
    else if b == 1 || a == b then (ands, a)
    else
      let outLit := UInt32.ofNat (2 * (newI + gGold.L + 1 + ands.size))
      (ands.push (if a ≤ b then (a, b) else (b, a)), outLit)
  let emitIte (ands : Array (UInt32 × UInt32)) (c t f : UInt32) :=
    let (a1, ct) := emitAnd ands c t; let (a2, ncf) := emitAnd a1 (c ^^^ 1) f
    let (a3, nd) := emitAnd a2 (ct ^^^ 1) (ncf ^^^ 1); (a3, nd ^^^ 1)
  let mut newLatchNext := gGold.latchNext.map shiftLit
  for k in [0:132] do
    let gIdx := mul1GoldIdxs[k]!; let qSh := UInt32.ofNat (2 * (newI + 1 + gIdx))
    let mut cur := UInt32.ofNat (2 * (gGold.I + k + 1)); let ens := enChains[k]!
    for idxRev in [0:ens.size] do
      let (ands', iteL) := emitIte newAnds (shiftLit ens[ens.size - 1 - idxRev]!) cur qSh
      newAnds := ands'; cur := iteL
    newLatchNext := newLatchNext.set! gIdx cur
  .ok ({ I := newI, L := gGold.L, O := gGold.O, A := newAnds.size
       , latchNext := newLatchNext, latchReset := gGold.latchReset
       , outs := gGold.outs.map shiftLit, ands := newAnds }
      , { gGold with O := 132, outs := dLits })

def buildImplMul1ShellAndLanes (e : FullChipIcgElab) (gGoldI gGoldO : Nat)
    (implPiToGoldPi goldPoToImplPo : Array (Option Nat))
    (mul1ImplIdxs : Array Nat) (fullRMap : RMap) : Except String (AigerSeq × AigerSeq) := do
  if mul1ImplIdxs.size != 132 then .error s!"expected 132 Mul1 flops, got {mul1ImplIdxs.size}"
  let nl := e.nlTicks; let baseNet := nl.numNets
  let mut newPiIds := nl.piIds; let mut newFlops := nl.flops
  let mut lanePoSigs : Array NetSig := Array.mkEmpty 132; let mut shellPiMap := implPiToGoldPi
  for k in [0:132] do
    let u := mul1ImplIdxs[k]!
    match fullRMap.entries.getD u .free with
    | .goldBit _ false => pure () | other => .error s!"unexpected Mul1 RMap #{k}: {repr other}"
    let f := nl.flops[u]!
    lanePoSigs := lanePoSigs.push f.dSig
    newPiIds := newPiIds.push (baseNet + k)
    newFlops := newFlops.set! u { f with dSig := .net (baseNet + k) }
    shellPiMap := shellPiMap.push (some (gGoldI + k))
  let nlShell : ElabNetlist :=
    { nl with numNets := baseNet + 132, piIds := newPiIds, flops := newFlops }
  if !SiliconAlign.fastCheckElabWf nlShell then .error "fastCheckElabWf failed on nlShell"
  let some gShRaw := fastElabToAigerSeq nlShell | .error "fastElabToAigerSeq failed on nlShell"
  let gSh ← remapImplAigerToGoldIo gShRaw (gGoldI + 132) gGoldO shellPiMap goldPoToImplPo
    e.piBitKeysMsb e.domains.size
  let nlLanes : ElabNetlist := { nl with poSigs := lanePoSigs }
  if !SiliconAlign.fastCheckElabWf nlLanes then .error "fastCheckElabWf failed on nlLanes"
  let some gLnRaw := fastElabToAigerSeq nlLanes | .error "fastElabToAigerSeq failed on nlLanes"
  let gLn ← remapImplAigerToGoldIo gLnRaw gGoldI 132 implPiToGoldPi ((Array.range 132).map some)
    e.piBitKeysMsb e.domains.size
  .ok (gSh, gLn)

/-! ## 7. Six Whole-Chip Cross-Subsystem Negative-Control Mutants -/

def qChipMutVexToXbar : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_vex_to_xbar" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_vex_to_xbar" "arg" fun arg => (quartz|
      let (st, inp) := arg
      let vc := st.vexCore; let cpu := vc.cpuAclk; let ax := cpu.dbusAxi
      let s2m := ax.s2m; let pay := s2m.payload
      let pay' := { pay with address := pay.address ^^^ 0x10000000#32 }
      let st' := { st with vexCore := { vc with cpuAclk := { cpu with dbusAxi :=
        { ax with s2m := { s2m with payload := pay' } } } } }
      chipFn((st', inp)))

def qChipMutSocToVexIrq : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_soc_to_vex_irq" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_soc_to_vex_irq" "arg" fun arg => (quartz|
      let (st, inp) := arg
      let sc := st.soc; let cs := sc.csrSubsys; let arr := cs.irqBanks
      let b0 := arr[0#5]; let ao := b0.aon
      let b0' := { b0 with aon := { ao with pending := ao.pending ^^^ 1#16 } }
      let st' := { st with soc := { sc with csrSubsys := { cs with irqBanks := arr[0#5 := b0'] } } }
      chipFn((st', inp)))

def qChipMutVexToCacheSram : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_vex_to_cache_sram" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_vex_to_cache_sram" "arg" fun arg => (quartz|
      let (st, inp) := arg
      let vc := st.vexCore; let cpu := vc.cpuAclk; let ic := cpu.icache; let ld := ic.loader
      let ld' := { ld with lineAddr := ld.lineAddr ^^^ 1#27 }
      let st' := { st with vexCore := { vc with cpuAclk :=
        { cpu with icache := { ic with loader := ld' } } } }
      chipFn((st', inp)))

def qChipMutWfiToSleepReq : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_wfi_to_sleep" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_wfi_to_sleep" "arg" fun arg => (quartz|
      let (st, inp) := arg
      let vc := st.vexCore; let cpu := vc.cpuAclk; let sg := cpu.stages; let ex := sg.ex
      let st' := { st with vexCore := { vc with cpuAclk := { cpu with stages :=
        { sg with ex := { ex with valid := !ex.valid } } } } }
      chipFn((st', inp)))

def qChipMutDbgRstSync : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_dbg_rst_sync" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_dbg_rst_sync" "arg" fun arg => (quartz|
      let (st, inp) := arg
      let vc := st.vexCore; let dbg := vc.debugAclk; let pl := dbg.plugin
      let st' := { st with vexCore := { vc with debugAclk := { dbg with plugin :=
        { pl with resetItRegNext := !pl.resetItRegNext } } } }
      chipFn((st', inp)))

def qChipMutPoIbus : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_po_ibus" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_po_ibus" "arg" fun arg => (quartz|
      let (stN, out) := chipFn(arg)
      let ib := out.ibusCmd
      (stN, { out with ibusCmd := { ib with cmdAddr := ib.cmdAddr ^^^ 0x20#32 } }))

end

end WholeChipAlign
