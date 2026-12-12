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
public import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards

/-!
# Declarative Whole-Block `11,849`-FF BIO Alignment & Wave-3 Shard Plan
  (`BioWholeBlockAlign`)

Pure Tier-0 (`<= std3`, `0` `CecProc` imports, `0` netlist excerpts — public RTL names, patterns,
and counts only) whole-block alignment and Wave-3 sharding specification for Baochip-1x `bio_bdma`
(`11,849` physical FFs across `4` clock domains, `4 × bioram1kx32` + `1 × CM7AAB_DW_640` cuts):

1. **Multi-Bit Bank Disambiguation & Packed-Permutation `RMap` (`<= std3`):**
   - `decompBitsBothAll`, `disambiguateBioRegKeys`: resolves Synopsys DC multi-bit `MB2`/`MB4`
     banks (both descending `hi_lo_` and ascending `lo_hi_` ranges, plus `___` merged-register
     names and cross-element 2D `MB4` banks).
   - `rmapOfPackedPerm` / `rmapOfPackedPerm_entries` / `rmapOfPackedPerm_wf`: symbolic `O(1)`
     `RMap` bridge from `PackedPerm16k` (`<= std3`).
2. **Complete `11,849`-FF Bijective Register Map (`buildBio11849RMap`):**
   - Declaratively maps all `11,849` elaborated flops of `bio_bdma` (`4,808` cores + `1,196`
     FIFOs + `104` dividers + `9` `ctl_action_ack_cdc` + `128` imem wrappers + `2,278` SFR bank
     + `5` `prv_axil` + `619` `axil_demux` + `660` `mem_cdc`/`peri_cdc` + `112` `cdc_l2p` bank
     + `768` per-core glue + `981` shared `aclk` glue + `181` `pclk` glue = `11,849` FF) into
     `BioBdmaState` (`0..11848`).
3. **Complete PI & PO Alignment (`buildBioPiAlignment`, `buildBioPoAlignment`):**
   - Maps all `1,039` bits of `BioBdmaSiliconWrapIn` (`4` clock ticks + `1,029` functional/cut
     PIs + `6` functional-mode zero ties `test_se`/`cmatpg`/`cmbist`/`sramtrm[2:0]`) to the
     `2,049` elaborated netlist PIs.
   - Maps all `1,297` bits of `BioBdmaOut` to the `1,499` elaborated netlist POs, explicitly
     accounting for the `55` documented undriven top-level output bits (`32` `bio_gpio_*__pu`
     excluded from `BioBdmaOut`, `23` `axim`/`ahbm` bits zero-tied in both sides), `67` excluded
     `test_so*` scan outputs, `4` RAM `.clk` cut pins, `31` allowlisted bridge clock/scan/CTS cut
     pins, and `135` functional `peri_axi2ahb` AXI/AHB constant tie-off pins (`WLAST=1`, `134`
     zero-tied pins) explicitly checked against their RTL constants!
4. **Wave-3 Complete `47`-Shard Partition (`bioWave3FfShards`, `bioWave3PoShards`, `<= std3`):**
   - `37` disjoint FF shards (`1` S9 `mul_rd_ff_256` cut shard covering the exact `4 × 64 = 256`
     `cores[0..3].pcpi_mul.rd` flops + `36` non-mul subsystem shards covering the remaining
     `11,593` flops = `11,849` FF exact) and `10` disjoint PO shards covering all `1,297`
     `BioBdmaOut` bits (`13,146` total miter compare points).
   - Kernel-checked (`<= std3`) coverage and pairwise-disjointness theorems!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes

public section

/-! ## 1. Packed-Permutation `RMap` & Multi-Bit Bank Disambiguation Helpers -/

/-- Construct a bijective signed `Cec.Seq.RMap` directly from `(n, fwd, invMask, piConsts)`
so entry correspondence holds symbolically with zero per-index case splits. -/
@[expose] def rmapOfPackedPerm (n : Nat) (fwd : PackedPerm16k) (invMask : Nat)
    (piConsts : List (Nat × Bool) := []) : RMap where
  entries := Array.ofFn (n := n) fun i => .goldBit (fwd.get i.val) (invMask.testBit i.val)
  piConsts := piConsts

/-- Symbolic entry-correspondence lemma for `rmapOfPackedPerm` (`<= std3`): `piConsts` is
preserved, `entries.size = n`, and each entry `j < n` equals
`.goldBit (permFn h j) (invMask.testBit j)`. -/
theorem rmapOfPackedPerm_entries {n : Nat} {fwd inv : PackedPerm16k}
    (h : PackedPerm16k.checkPermBijective n fwd inv = true) (invMask : Nat)
    (piConsts : List (Nat × Bool) := []) :
    (rmapOfPackedPerm n fwd invMask piConsts).piConsts = piConsts ∧
    (rmapOfPackedPerm n fwd invMask piConsts).entries.size = n ∧
    ∀ j : Fin n,
      (rmapOfPackedPerm n fwd invMask piConsts).entries.getD j.val .free =
        .goldBit (PackedPerm16k.permFn h j).val (invMask.testBit j.val) := by
  refine ⟨rfl, by simp [rmapOfPackedPerm], fun j => ?_⟩
  simp [rmapOfPackedPerm, PackedPerm16k.permFn]

/-- Well-formedness of `rmapOfPackedPerm` whenever `checkPermBijective` succeeds (`<= std3`). -/
theorem rmapOfPackedPerm_wf {n I0 L0 L1 : Nat} {fwd inv : PackedPerm16k}
    (h : PackedPerm16k.checkPermBijective n fwd inv = true) (invMask : Nat)
    (hL0 : L0 = n) (hL1 : L1 = n) :
    (rmapOfPackedPerm n fwd invMask []).Wf I0 L0 L1 := by
  refine
    { entries_sz := by simp [rmapOfPackedPerm, hL1]
    , entries_bd := fun i hi => by
        have hi' : i < n := by simpa [rmapOfPackedPerm] using hi
        simp only [rmapOfPackedPerm, Array.getElem_ofFn]
        rw [hL0]
        exact (PackedPerm16k.checkPermBijective_sound h i hi').1
    , pi_bd := fun _ hc => (by cases hc)
    , pi_sorted := by simp [rmapOfPackedPerm] }

/-- Enumerate all valid Synopsys DC multi-bit index decompositions of trailing numeric tokens
`nums` into `n` lanes, supporting descending ranges (`a > b`, e.g. `3_0_`), ascending ranges
(`a < b`, e.g. `0_3_`, `24_27_`), and singletons (preferring descending ranges first). -/
@[expose] def decompBitsBothAll : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], n => if n == 0 then [[]] else []
  | fuel + 1, a :: rest, n =>
    let descRanged : List (List Nat) :=
      match rest with
      | b :: rest2 =>
        let cnt := a - b + 1
        if a > b && cnt ≤ n then
          (decompBitsBothAll fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a - ·)) ++ tl
        else []
      | [] => []
    let ascRanged : List (List Nat) :=
      match rest with
      | b :: rest2 =>
        let cnt := b - a + 1
        if a < b && cnt ≤ n then
          (decompBitsBothAll fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a + ·)) ++ tl
        else []
      | [] => []
    let single : List (List Nat) :=
      if n ≥ 1 then (decompBitsBothAll fuel rest (n - 1)).map (a :: ·) else []
    (descRanged ++ ascRanged ++ single).eraseDups

/-- Disambiguated BIO register-key extractor extending `SiliconAlign.reportRegKeys`:
resolves ambiguous descending/ascending multi-bit bank names by eliminating candidates colliding
with already-claimed `(base, bit)` pairs across sibling instances. -/
def disambiguateBioRegKeys (report : ClockTraceReport) : Array String := Id.run do
  let unwrapped := report.flops.toArray.map fun tf => unwrapHarnessFlopInst tf.instName
  let laneCount : Std.HashMap String Nat := unwrapped.foldl (fun acc (orig, ln) =>
    acc.insert orig (max (acc.getD orig 0) (ln + 1))) {}
  let mut uniqOrigs : Array String := #[]
  let mut seenOrig : Std.HashSet String := {}
  for (orig, _) in unwrapped do
    if !seenOrig.contains orig then
      seenOrig := seenOrig.insert orig
      uniqOrigs := uniqOrigs.push orig
  let mut candsByOrig : Std.HashMap String (String × List (List Nat)) := {}
  let mut resolved : Std.HashMap String (List Nat) := {}
  let mut claimed : Std.HashSet (String × Nat) := {}
  for orig in uniqOrigs do
    let nL := laneCount.getD orig 1
    let (base, nums) := trailingNums orig
    let cands :=
      if nums.isEmpty then (if nL == 1 then [[]] else [])
      else decompBitsBothAll (nums.length + 2) nums nL
    candsByOrig := candsByOrig.insert orig (base, cands)
    if cands.length == 1 then
      let bits := cands.head!
      resolved := resolved.insert orig bits
      for b in bits do claimed := claimed.insert (base, b)
  for _ in [0:8] do
    let mut changed := false
    for orig in uniqOrigs do
      if resolved.contains orig then continue
      let (base, cands) := candsByOrig.getD orig ("", [])
      let valid := cands.filter fun bits => bits.all fun b => !claimed.contains (base, b)
      if valid.length == 1 then
        let bits := valid.head!
        resolved := resolved.insert orig bits
        for b in bits do claimed := claimed.insert (base, b)
        changed := true
    if !changed then break
  return unwrapped.map fun (orig, ln) =>
    let nL := laneCount.getD orig 1
    let (base, _) := trailingNums orig
    match resolved.get? orig with
    | some [] => orig
    | some bits => s!"{base}[{bits.getD ln 0}]"
    | none => regKey orig ln nL

private def dotP (s : String) : List String := s.splitOn "."

/-- Total kernel-reducible decimal parser on `List Char`. -/
@[expose] def parseNatChars? (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

private def parseRegKeyBit (rk : String) : String × Option Nat :=
  let rev := rk.toList.reverse
  match rev with
  | ']' :: rest =>
    let digsRev := rest.takeWhile (· != '[')
    let after := rest.dropWhile (· != '[')
    match after with
    | '[' :: baseRev =>
      match parseNatChars? digsRev.reverse with
      | some b => (String.ofList baseRev.reverse, some b)
      | none => (rk, none)
    | _ => (rk, none)
  | _ => (rk, none)

private def stripTrailingUs (s : String) : String :=
  let trimmed := (s.toList.reverse.dropWhile (· == '_')).reverse
  if trimmed.isEmpty then s else String.ofList trimmed

private def stripRegSuffix (s : String) : String :=
  let s0 := stripTrailingUs s
  let rev := s0.toList.reverse
  match rev with
  | 'g' :: 'e' :: 'r' :: '_' :: rest =>
    if rest.isEmpty then s0 else stripTrailingUs (String.ofList rest.reverse)
  | _ => s0

private def parseNatStr? (s : String) : Option Nat :=
  parseNatChars? s.toList

private def parse2DRegKey? (arrName : String) (leaf : String) (lane : Nat) :
    Option (Nat × Nat) := do
  let (rawBase, bit?) := parseRegKeyBit leaf
  let b ← bit?
  let pfx := s!"{arrName}_reg_"
  let rest ← stripPrefix? (stripTrailingUs rawBase) pfx
  let toks := rest.splitOn "_"
  let idxs ← toks.mapM parseNatStr?
  match idxs with
  | [i] => some (i, b)
  | _ =>
    if lane < idxs.length then some (idxs[lane]!, b) else none

private def parse3DRegKey? (arrName : String) (leaf : String) : Option (Nat × Nat × Nat) := do
  let (rawBase, bit?) := parseRegKeyBit leaf
  let b ← bit?
  let pfx := s!"{arrName}_reg_"
  let rest ← stripPrefix? rawBase pfx
  match rest.splitOn "__" with
  | [iS, jS, _] =>
    let i ← parseNatStr? iS; let j ← parseNatStr? jS; some (i, j, b)
  | [iS, jS] =>
    let i ← parseNatStr? iS; let j ← parseNatStr? (stripTrailingUs jS); some (i, j, b)
  | _ => none

/-! ## 2. Declarative `11,849`-FF Bijective Register Map (`buildBio11849RMap`) -/

private def picoMemFields : List String :=
  [ "mem_valid", "mem_instr", "mem_wdata", "mem_wstrb", "mem_state", "mem_wordsize"
  , "mem_rdata_q", "mem_do_prefetch", "mem_do_rinst", "mem_do_rdata", "mem_do_wdata"
  , "mem_la_secondword", "mem_la_firstword_reg", "last_mem_valid", "prefetched_high_word"
  , "clear_prefetched_high_word_q", "mem_16bit_buffer" ]

private def picoDecTopFields : List String :=
  [ "decoded_rd", "decoded_rs1", "decoded_rs2", "decoded_imm"
  , "decoder_trigger", "decoder_pseudo_trigger", "compressed_instr" ]

private def picoFlowFields : List String :=
  [ "instr_lui", "instr_auipc", "instr_jal", "instr_jalr", "instr_beq", "instr_bne"
  , "instr_blt", "instr_bge", "instr_bltu", "instr_bgeu", "instr_ecall_ebreak", "instr_fence" ]

private def picoMemInstrFields : List String :=
  [ "instr_lb", "instr_lh", "instr_lw", "instr_lbu", "instr_lhu"
  , "instr_sb", "instr_sh", "instr_sw" ]

private def picoAluImmFields : List String :=
  [ "instr_addi", "instr_slti", "instr_sltiu", "instr_xori", "instr_ori"
  , "instr_andi", "instr_slli", "instr_srli", "instr_srai" ]

private def picoAluRegFields : List String :=
  [ "instr_add", "instr_sub", "instr_sll", "instr_slt", "instr_sltu"
  , "instr_xor", "instr_srl", "instr_sra", "instr_or", "instr_and" ]

private def picoClsFields : List String :=
  [ "is_lui_auipc_jal", "is_lb_lh_lw_lbu_lhu", "is_slli_srli_srai"
  , "is_jalr_addi_slti_sltiu_xori_ori_andi", "is_sb_sh_sw"
  , "is_lui_auipc_jal_jalr_addi_add_sub", "is_slti_blt_slt", "is_sltiu_bltu_sltu"
  , "is_beq_bne_blt_bge_bltu_bgeu", "is_lbu_lhu_lw", "is_alu_reg_imm"
  , "is_alu_reg_reg", "is_compare" ]

private def picoExecFields : List String :=
  [ "reg_op1", "reg_op2", "reg_out", "reg_sh", "alu_out_q", "pcpi_insn", "pcpi_valid"
  , "pcpi_timeout_counter", "pcpi_timeout", "trap", "latched_store", "latched_stalu"
  , "latched_branch", "latched_compr", "latched_is_lu", "latched_is_lh", "latched_is_lb"
  , "latched_rd" ]

private def mapPicoCoreFlop (coreIdx : String) (sub : List String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  let pfx := ["cores", coreIdx]
  match sub with
  | ["cpuregs", leaf] =>
    if let some (rIdx, b) := parse2DRegKey? "regs" leaf lane then
      return (pfx ++ ["cpuregs", "regs", toString rIdx], b, false)
    let (rawB, b?) := parseRegKeyBit leaf
    let nm := stripRegSuffix rawB
    if nm == "gpio_mask" || nm == "event_mask" then
      return (pfx ++ ["cpuregs", nm], b?.getD 0, false)
    .error s!"unmapped cpuregs flop: `{leaf}`"
  | ["genblk1_pcpi_mul", leaf] =>
    let (rawB, b?) := parseRegKeyBit leaf
    let nm := stripRegSuffix rawB
    if nm == "rd" || nm == "rs1" || nm == "rs2" || nm == "active" || nm == "shift_out" then
      return (pfx ++ ["pcpi_mul", nm], b?.getD 0, false)
    .error s!"unmapped pcpi_mul flop: `{leaf}`"
  | [leaf] =>
    let (rawB, b?) := parseRegKeyBit leaf
    let nm := stripRegSuffix rawB
    let b := b?.getD 0
    if nm == "mem_addr" && b ≥ 2 then
      return (pfx ++ ["core", "mem", "mem_addr_hi"], b - 2, false)
    if nm == "decoded_imm_j" && b ≥ 1 then
      return (pfx ++ ["core", "dec", "decoded_imm_j_hi"], b - 1, false)
    if nm == "reg_pc" && b ≥ 1 then
      return (pfx ++ ["core", "exec", "reg_pc_hi"], b - 1, false)
    if nm == "reg_next_pc" && b ≥ 1 then
      return (pfx ++ ["core", "exec", "reg_next_pc_hi"], b - 1, false)
    if nm == "dbg_pc" && b ≥ 1 then
      return (pfx ++ ["core", "exec", "dbg_pc_hi"], b - 1, false)
    if nm == "cpu_state" then
      let slot? := match b with
        | 0 => some 0 | 1 => some 1 | 3 => some 2 | 5 => some 3 | 6 => some 4 | 7 => some 5
        | _ => none
      match slot? with
      | some s => return (pfx ++ ["core", "exec", "cpu_state"], s, false)
      | none => .error s!"unexpected picorv32 cpu_state bit {b}"
    if picoMemFields.contains nm then return (pfx ++ ["core", "mem", nm], b, false)
    if picoDecTopFields.contains nm then return (pfx ++ ["core", "dec", nm], b, false)
    if picoFlowFields.contains nm then return (pfx ++ ["core", "dec", "flow", nm], b, false)
    if picoMemInstrFields.contains nm then return (pfx ++ ["core", "dec", "mem", nm], b, false)
    if picoAluImmFields.contains nm then return (pfx ++ ["core", "dec", "aluImm", nm], b, false)
    if picoAluRegFields.contains nm then return (pfx ++ ["core", "dec", "aluReg", nm], b, false)
    if picoClsFields.contains nm then return (pfx ++ ["core", "dec", "cls", nm], b, false)
    if picoExecFields.contains nm then return (pfx ++ ["core", "exec", nm], b, false)
    .error s!"unmapped picorv32 local flop: `{leaf}` (nm=`{nm}`, b={b})"
  | _ => .error s!"unexpected picorv32 sub-path: {sub}"

private def mapAxilDemuxFlop (sub : List String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  let (side, rest) ← match sub with
    | "axil_crossbar_wr_inst" :: r => .ok ("wr", r)
    | "axil_crossbar_rd_inst" :: r => .ok ("rd", r)
    | _ => .error s!"unexpected axil_demux path: {sub}"
  let pfx := ["axilDemux", side]
  match rest with
  | [leaf] =>
    -- Merged `___` 6-bit FIFO pointer banks (`5..2` and `1..0`)
    if let [stem, lnS] := leaf.splitOn "#" then
      if let some ln := lnS.toNat? then
        let fifoPath? : Option (List String) :=
          if stem.startsWith "m_ifaces_0__" then some (pfx ++ ["m0", "fifo"])
          else if stem.startsWith "m_ifaces_1__" then some (pfx ++ ["m1", "fifo"])
          else if stem.startsWith "s_ifaces_0__" then some (pfx ++ ["sFifo"])
          else none
        let ptrFld? : Option String :=
          if stem.contains "fifo_rd_ptr_reg" then some "fifo_rd_ptr_reg"
          else if stem.contains "fifo_wr_ptr_reg" then some "fifo_wr_ptr_reg"
          else none
        let hi? : Option Nat :=
          if stem.contains "_reg_reg_5___" then some 5
          else if stem.contains "_reg_reg_1___" then some 1
          else none
        match fifoPath?, ptrFld?, hi? with
        | some fp, some pf, some hi =>
          if ln ≤ hi then return (fp ++ [pf], hi - ln, false)
          else .error s!"axil_demux # bank lane {ln} > hi={hi}: `{leaf}`"
        | _, _, _ => .error s!"unmapped axil_demux # bank: `{leaf}`"
    if let some (idx, _) := parse2DRegKey? "s_ifaces_0__fifo_select" leaf lane then
      return (pfx ++ ["sFifo", "fifo_select", toString idx], 0, false)
    let (rawB, b?) := parseRegKeyBit leaf
    let nm := stripRegSuffix rawB
    let b := b?.getD 0
    if let some r := stripPrefix? nm "s_ifaces_0__" then
      if r == "fifo_decerr" || r == "fifo_select" then
        return (pfx ++ ["sFifo", r, toString b], 0, false)
      if r == "fifo_half_full_reg" || r == "fifo_rd_valid_reg" ||
         r == "fifo_rd_decerr_reg" || r == "fifo_rd_select_reg" then
        return (pfx ++ ["sFifo", r], 0, false)
      if side == "wr" && (r == "w_select_reg" || r == "w_drop_reg" || r == "w_select_valid_reg")
      then
        return (pfx ++ ["sWCtl", r], 0, false)
    if let some r := stripPrefix? nm "m_ifaces_" then
      let m := (r.take 1).toString
      let fld := (r.drop 3).toString
      if fld == "fifo_half_full_reg" then
        return (pfx ++ [s!"m{m}", "fifo", fld], 0, false)
      if side == "wr" &&
         (fld == "w_select_reg" || fld == "w_select_valid_reg" || fld == "w_select_new_reg") then
        return (pfx ++ [s!"m{m}", "wCtl", fld], 0, false)
    .error s!"unmapped axil_demux local flop ({side}): `{leaf}` (nm=`{nm}`)"
  | [subInst, leaf] =>
    let (rawB, b?) := parseRegKeyBit leaf
    let nm := stripRegSuffix rawB
    let b := b?.getD 0
    if subInst == "s_ifaces_0__addr_inst" then
      return (pfx ++ ["sAddr", nm], b, false)
    if subInst == "s_ifaces_0__reg_inst" then
      let fld :=
        (stripPrefix? nm "genblk1_").getD <|
          (stripPrefix? nm "genblk2_").getD <|
            (stripPrefix? nm "genblk3_").getD nm
      return (pfx ++ ["sReg", fld], b, false)
    if subInst.startsWith "m_ifaces_" && subInst.endsWith "__a_arb_inst" then
      let m := ((subInst.drop 9).take 1).toString
      return (pfx ++ [s!"m{m}", "arb", nm], b, false)
    if subInst.startsWith "m_ifaces_" && subInst.endsWith "__reg_inst" then
      let m := ((subInst.drop 9).take 1).toString
      if let some g1 := stripPrefix? nm "genblk1_" then
        let fld :=
          if g1 == "s_axil_awready_reg" || g1 == "s_axil_arready_reg" then "s_axil_aready_reg"
          else if g1 == "m_axil_awaddr_reg" || g1 == "m_axil_araddr_reg" then "m_axil_aaddr_reg"
          else if g1 == "m_axil_awprot_reg" || g1 == "m_axil_arprot_reg" then "m_axil_aprot_reg"
          else if g1 == "m_axil_awvalid_reg" || g1 == "m_axil_arvalid_reg" then
            "m_axil_avalid_reg"
          else g1
        let regSub := if side == "wr" then ["reg", "aw"] else ["reg"]
        return (pfx ++ [s!"m{m}"] ++ regSub ++ [fld], b, false)
      if let some g2 := stripPrefix? nm "genblk2_" then
        return (pfx ++ [s!"m{m}", "reg", "w", g2], b, false)
    .error s!"unmapped axil_demux subinst flop ({side}/{subInst}): `{leaf}` (lane={lane})"
  | _ => .error s!"unexpected axil_demux depth: {sub}"

private def mapAxilCdcFlop (cdcName : String) (sub : List String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  let (side, leaf) ← match sub with
    | ["axil_cdc_wr_inst", l] => .ok ("wr", l)
    | ["axil_cdc_rd_inst", l] => .ok ("rd", l)
    | _ => .error s!"unexpected {cdcName} path: {sub}"
  if let some (stg, b) := parse2DRegKey? "m_clkmode" leaf lane then
    return ([cdcName, side, "sDom", s!"m_clkmode_{stg}"], b, false)
  if let some (stg, b) := parse2DRegKey? "s_clkmode" leaf lane then
    return ([cdcName, side, "mDom", s!"s_clkmode_{stg}"], b, false)
  let (rawB, b?) := parseRegKeyBit leaf
  let nm := stripRegSuffix rawB
  let b := b?.getD 0
  if nm == "m_flag_sync_reg_1" || nm == "m_flag_sync_reg_2" then
    return ([cdcName, side, "sDom", nm], b, false)
  if nm == "s_flag_sync_reg_1" || nm == "s_flag_sync_reg_2" then
    return ([cdcName, side, "mDom", nm], b, false)
  if nm.startsWith "s_" then
    return ([cdcName, side, "sDom", nm], b, false)
  if nm.startsWith "m_" then
    return ([cdcName, side, "mDom", nm], b, false)
  .error s!"unmapped {cdcName}/{side} flop: `{leaf}` (nm=`{nm}`)"

private def mainSfrInstTbl : List (String × String) :=
  [ ("sfr_ctrl_apb_sfr",         "sfrBank.main.coreFifo.ctrl.regularBits")
  , ("sfr_cfginfo_apb_sfr",      "sfrBank.main.coreFifo.cfginfo")
  , ("sfr_config_apb_sfr",       "sfrBank.main.coreFifo.config")
  , ("sfr_flevel_apb_sfr",       "sfrBank.main.coreFifo.flevel")
  , ("sfr_txf0_apb_sfr",         "sfrBank.main.coreFifo.txf.0.sfrdatarr")
  , ("sfr_txf1_apb_sfr",         "sfrBank.main.coreFifo.txf.1.sfrdatarr")
  , ("sfr_txf2_apb_sfr",         "sfrBank.main.coreFifo.txf.2.sfrdatarr")
  , ("sfr_txf3_apb_sfr",         "sfrBank.main.coreFifo.txf.3.sfrdatarr")
  , ("sfr_rxf0_apb_sfr",         "sfrBank.main.coreFifo.rxf.0.sfrdatarr")
  , ("sfr_rxf1_apb_sfr",         "sfrBank.main.coreFifo.rxf.1.sfrdatarr")
  , ("sfr_rxf2_apb_sfr",         "sfrBank.main.coreFifo.rxf.2.sfrdatarr")
  , ("sfr_rxf3_apb_sfr",         "sfrBank.main.coreFifo.rxf.3.sfrdatarr")
  , ("sfr_elevel_apb_sfr",       "sfrBank.main.coreFifo.elevel")
  , ("sfr_etype_apb_sfr",        "sfrBank.main.coreFifo.etype")
  , ("sfr_event_set_apb_sfr",    "sfrBank.main.coreFifo.eventSet.sfrdatarr")
  , ("sfr_event_clr_apb_sfr",    "sfrBank.main.coreFifo.eventClr.sfrdatarr")
  , ("sfr_event_status_apb_sfr", "sfrBank.main.coreFifo.eventStatus")
  , ("sfr_extclock_apb_sfr",     "sfrBank.main.coreFifo.extclock")
  , ("sfr_fifo_clr_apb_sfr",     "sfrBank.main.coreFifo.fifoClr.sfrdatarr")
  , ("sfr_qdiv0_apb_sfr",        "sfrBank.main.qdivIoIrq.qdiv.0")
  , ("sfr_qdiv1_apb_sfr",        "sfrBank.main.qdivIoIrq.qdiv.1")
  , ("sfr_qdiv2_apb_sfr",        "sfrBank.main.qdivIoIrq.qdiv.2")
  , ("sfr_qdiv3_apb_sfr",        "sfrBank.main.qdivIoIrq.qdiv.3")
  , ("sfr_sync_bypass_apb_sfr",  "sfrBank.main.qdivIoIrq.syncBypass")
  , ("sfr_io_oe_inv_apb_sfr",    "sfrBank.main.qdivIoIrq.ioOeInv")
  , ("sfr_io_o_inv_apb_sfr",     "sfrBank.main.qdivIoIrq.ioOInv")
  , ("sfr_io_i_inv_apb_sfr",     "sfrBank.main.qdivIoIrq.ioIInv")
  , ("sfr_irqmask_0_apb_sfr",    "sfrBank.main.qdivIoIrq.irqmask.0")
  , ("sfr_irqmask_1_apb_sfr",    "sfrBank.main.qdivIoIrq.irqmask.1")
  , ("sfr_irqmask_2_apb_sfr",    "sfrBank.main.qdivIoIrq.irqmask.2")
  , ("sfr_irqmask_3_apb_sfr",    "sfrBank.main.qdivIoIrq.irqmask.3")
  , ("sfr_irq_edge_apb_sfr",     "sfrBank.main.qdivIoIrq.irqEdge")
  , ("sfr_dbg_padout",           "sfrBank.main.qdivIoIrq.dbgPadout")
  , ("sfr_dbg_padoe",            "sfrBank.main.qdivIoIrq.dbgPadoe")
  , ("sfr_dbg0_apb_sfr",         "sfrBank.main.qdivIoIrq.dbg.0")
  , ("sfr_dbg1_apb_sfr",         "sfrBank.main.qdivIoIrq.dbg.1")
  , ("sfr_dbg2_apb_sfr",         "sfrBank.main.qdivIoIrq.dbg.2")
  , ("sfr_dbg3_apb_sfr",         "sfrBank.main.qdivIoIrq.dbg.3")
  , ("sfr_mem_gutter",           "sfrBank.main.dmaFilter.memGutter")
  , ("sfr_peri_gutter",          "sfrBank.main.dmaFilter.periGutter")
  , ("sfr_filter_base_0",        "sfrBank.main.dmaFilter.filterBase.0")
  , ("sfr_filter_base_1",        "sfrBank.main.dmaFilter.filterBase.1")
  , ("sfr_filter_base_2",        "sfrBank.main.dmaFilter.filterBase.2")
  , ("sfr_filter_base_3",        "sfrBank.main.dmaFilter.filterBase.3")
  , ("sfr_filter_bounds_0",      "sfrBank.main.dmaFilter.filterBounds.0")
  , ("sfr_filter_bounds_1",      "sfrBank.main.dmaFilter.filterBounds.1")
  , ("sfr_filter_bounds_2",      "sfrBank.main.dmaFilter.filterBounds.2")
  , ("sfr_filter_bounds_3",      "sfrBank.main.dmaFilter.filterBounds.3") ]

private def mainSfrInstMap : Std.HashMap String String :=
  mainSfrInstTbl.foldl (fun m (k, v) => m.insert k v) {}

private def topArSfrTbl : List (String × String) :=
  [ ("sfr_ctrl_ar_reg",       "sfrBank.main.coreFifo.ctrl.ar")
  , ("sfr_txf0_ar_reg",       "sfrBank.main.coreFifo.txf.0.ar")
  , ("sfr_txf1_ar_reg",       "sfrBank.main.coreFifo.txf.1.ar")
  , ("sfr_txf2_ar_reg",       "sfrBank.main.coreFifo.txf.2.ar")
  , ("sfr_txf3_ar_reg",       "sfrBank.main.coreFifo.txf.3.ar")
  , ("sfr_rxf0_ar_reg",       "sfrBank.main.coreFifo.rxf.0.ar")
  , ("sfr_rxf1_ar_reg",       "sfrBank.main.coreFifo.rxf.1.ar")
  , ("sfr_rxf2_ar_reg",       "sfrBank.main.coreFifo.rxf.2.ar")
  , ("sfr_rxf3_ar_reg",       "sfrBank.main.coreFifo.rxf.3.ar")
  , ("sfr_event_set_ar_reg",  "sfrBank.main.coreFifo.eventSet.ar")
  , ("sfr_event_clr_ar_reg",  "sfrBank.main.coreFifo.eventClr.ar")
  , ("sfr_fifo_clr_ar_reg",   "sfrBank.main.coreFifo.fifoClr.ar") ]

private def mapCdcL2pLeaf (cdcPath : List String) (leaf : String) :
    Except String (List String × Nat × Bool) := do
  let (rawB, b?) := parseRegKeyBit leaf
  let nm := stripRegSuffix rawB
  if nm == "in_a_d" then return (cdcPath ++ ["slow", "in_a_d"], 0, false)
  if nm == "pulse" then return (cdcPath ++ ["fast", "pulse"], b?.getD 0, false)
  .error s!"unmapped cdc_level_to_pulse flop `{leaf}` under {cdcPath}"

private def mapTopLocalFlop (rk : String) (lane : Nat) :
    Except String (List String × Nat × Bool) := do
  -- 1. Main & alias `_ar_reg` wrapper flops (`28` FF)
  if let some (_, qp) := topArSfrTbl.find? (·.1 == rk) then
    return (dotP qp, 0, false)
  if let some rest := stripPrefix? rk "pages_" then
    let p := (rest.take 1).toString
    let suf := (rest.drop 3).toString
    let fld? := match suf with
      | "sfr_txf_alias_ar_reg"       => some "txfAlias.ar"
      | "sfr_rxf_alias_ar_reg"       => some "rxfAlias.ar"
      | "sfr_event_set_alias_ar_reg" => some "eventSetAlias.ar"
      | "sfr_event_clr_alias_ar_reg" => some "eventClrAlias.ar"
      | _ => none
    if let some f := fld? then return (dotP s!"sfrBank.pages.{p}.{f}", 0, false)
  -- 2. 3D top-level per-core 2-stage synchronizers (`host_mem_wdata_sync`, `host_mem_addr_sync`)
  for (arr, fld) in [("host_mem_wdata_sync", "host_mem_wdata_sync"),
                     ("host_mem_addr_sync", "host_mem_addr_sync")] do
    if let some (c, stg, b) := parse3DRegKey? arr rk then
      return (["perCoreGlue", toString c, s!"{fld}{stg}"], b, false)
  -- 3. 2D top-level arrays (including cross-element MB4 banks like `extclk_gpio_aclk`)
  for (arr, base) in
      [ ("fdin_sync",              "sharedAclkGlue.hostSync.fdin_sync")
      , ("fdin_alias_sync",        "sharedAclkGlue.hostSync.fdin_alias_sync")
      , ("host_fifo_event_level",  "sharedAclkGlue.hostSync.host_fifo_event_level")
      , ("host_event_set_alias",   "sharedAclkGlue.hostSync.host_event_set_alias")
      , ("host_event_clr_alias",   "sharedAclkGlue.hostSync.host_event_clr_alias")
      , ("extclk_gpio_aclk",       "sharedAclkGlue.hostSync.extclk_gpio_aclk")
      , ("fdout",                  "pclkGlue.readback.fdout")
      , ("pclk_regfifo_level",     "pclkGlue.readback.pclk_regfifo_level") ] do
    if let some (idx, b) := parse2DRegKey? arr rk lane then
      return (dotP s!"{base}.{idx}", b, false)
  if let some (stg, b) := parse2DRegKey? "a_restart_q" rk lane then
    return (dotP s!"sharedAclkGlue.hostSync.a_restart_q{stg}", b, false)
  if let some (stg, b) := parse2DRegKey? "muxed_events" rk lane then
    return (dotP s!"sharedAclkGlue.dmaReq.muxed_events_{stg}", b, false)
  for (arr, fld) in [ ("core_clk_count",         "core_clk_count")
                    , ("host_mem_wdata",         "host_mem_wdata")
                    , ("host_mem_rdata_capture", "host_mem_rdata_capture") ] do
    if let some (c, b) := parse2DRegKey? arr rk lane then
      return (["perCoreGlue", toString c, fld], b, false)
  for (arr, fld) in [ ("psel_sync",    "psel_sync")
                    , ("pwrite_sync",  "pwrite_sync")
                    , ("penable_sync", "penable_sync") ] do
    if let some (c, stg) := parse2DRegKey? arr rk lane then
      return (["perCoreGlue", toString c, s!"{fld}{stg}"], 0, false)
  -- 4. 1D top-level registers
  let (rawB, b?) := parseRegKeyBit rk
  let nm := stripRegSuffix rawB
  let b := b?.getD 0
  if nm == "sfr_ctrl_self_clear_bits" then
    return (dotP "sfrBank.main.coreFifo.ctrl.selfClearBits", b, false)
  if nm == "aggregated_events" && b ≥ 24 then
    return (dotP "sharedAclkGlue.event.aggregated_events_hi", b - 24, false)
  -- Per-core 4-bit vectors indexed by core `b ∈ 0..3`
  for (rtlNm, fld) in [ ("quantum",           "quantum")
                      , ("extclk_selected_q", "extclk_selected_q")
                      , ("host_mem_wr",       "host_mem_wr")
                      , ("host_mem_wr_stb",   "host_mem_wr_stb")
                      , ("ext_addr",          "ext_addr")
                      , ("mem_valid_d",       "mem_valid_d")
                      , ("dead_cycle",        "dead_cycle")
                      , ("en_sync",           "en_sync") ] do
    if nm == rtlNm then
      return (["perCoreGlue", toString b, fld], 0, false)
  -- Direct 1D SharedAclkGlue & PclkGlue registers
  let tbl1D : List (String × String) :=
    [ ("host_fifo_event_eq_mask", "sharedAclkGlue.hostSync.host_fifo_event_eq_mask")
    , ("host_fifo_event_lt_mask", "sharedAclkGlue.hostSync.host_fifo_event_lt_mask")
    , ("host_fifo_event_gt_mask", "sharedAclkGlue.hostSync.host_fifo_event_gt_mask")
    , ("host_event_set",          "sharedAclkGlue.hostSync.host_event_set")
    , ("host_event_clr",          "sharedAclkGlue.hostSync.host_event_clr")
    , ("a_restart",               "sharedAclkGlue.hostSync.a_restart")
    , ("use_extclk_aclk",         "sharedAclkGlue.hostSync.use_extclk_aclk")
    , ("fifo_to_reset_aclk",      "sharedAclkGlue.hostSync.fifo_to_reset_aclk")
    , ("host_mem_rdata",          "sharedAclkGlue.hostRdata.host_mem_rdata")
    , ("host_event_set_p",        "sharedAclkGlue.event.host_event_set_p")
    , ("host_event_set_valid_p",  "sharedAclkGlue.event.host_event_set_valid_p")
    , ("host_event_clr_p",        "sharedAclkGlue.event.host_event_clr_p")
    , ("host_event_clr_valid_p",  "sharedAclkGlue.event.host_event_clr_valid_p")
    , ("gpio_in_sync0",           "sharedAclkGlue.gpio.gpio_in_sync0")
    , ("gpio_in_sync1",           "sharedAclkGlue.gpio.gpio_in_sync1")
    , ("gpio_out",                "sharedAclkGlue.gpio.gpio_out")
    , ("gpio_dir",                "sharedAclkGlue.gpio.gpio_dir")
    , ("gpio_in_snapped",         "sharedAclkGlue.gpio.gpio_in_snapped")
    , ("dma_owner",               "sharedAclkGlue.dmaArb.dma_owner")
    , ("dma_active",              "sharedAclkGlue.dmaArb.dma_active")
    , ("pclk_event_status",       "pclkGlue.readback.pclk_event_status")
    , ("irq_agg_q",               "pclkGlue.irq.irq_agg_q")
    , ("irq",                     "pclkGlue.irq.irq") ]
  if let some (_, qp) := tbl1D.find? (·.1 == nm) then
    return (dotP qp, b, false)
  .error s!"unmapped top-local flop: `{rk}` (nm=`{nm}`, b={b}, lane={lane})"

/-- Pure declarative resolver mapping one disambiguated BIO flop `(regKey, lane)` to its exact
`(BioBdmaState leafPath, bitIdx, inv)` target. -/
def mapBioFlopKey (rk : String) (lane : Nat) : Except String (List String × Nat × Bool) := do
  match rk.splitOn "/" with
  | [leaf] => mapTopLocalFlop leaf lane
  | head :: rest =>
    -- 1. Four PicoRV32 cores (`4 × 1,202 = 4,808` FF)
    if head.startsWith "mach_" && head.endsWith "__core" then
      return ← mapPicoCoreFlop ((head.drop 5).take 1).toString rest lane
    -- 2. Four pio_dividers (`4 × 26 = 104` FF)
    if head.startsWith "mach_" && head.endsWith "__clk_divider" then
      let j := ((head.drop 5).take 1).toString
      match rest with
      | [leaf] =>
        let (rawB, b?) := parseRegKeyBit leaf
        return (["dividers", j, stripRegSuffix rawB], b?.getD 0, false)
      | _ => .error s!"unexpected divider path: `{rk}`"
    -- 3. Four imem wrappers (`4 × 32 = 128` FF)
    if head.startsWith "mach_" && head.endsWith "__imem" then
      let j := ((head.drop 5).take 1).toString
      match rest with
      | ["rbmux", leaf] =>
        let (rawB, b?) := parseRegKeyBit leaf
        return (["imemWrappers", j, stripRegSuffix rawB], b?.getD 0, false)
      | _ => .error s!"unexpected imem path: `{rk}`"
    -- 4. Four regfifos (`4 × 299 = 1,196` FF)
    if head.startsWith "fifos_" && head.endsWith "__regfifo" then
      let j := ((head.drop 6).take 1).toString
      match rest with
      | [leaf] =>
        if let some (slot, b) := parse2DRegKey? "storage" leaf lane then
          return (["fifos", j, "storage", toString slot], b, false)
        let (rawB, b?) := parseRegKeyBit leaf
        return (["fifos", j, stripRegSuffix rawB], b?.getD 0, false)
      | _ => .error s!"unexpected regfifo path: `{rk}`"
    -- 5. ctl_action_ack_cdc (`9` FF)
    if head == "ctl_action_ack_cdc" then
      match rest with
      | [leaf] =>
        let (rawB, b?) := parseRegKeyBit leaf
        return (["ctlActionAckCdc", stripRegSuffix rawB], b?.getD 0, false)
      | _ => .error s!"unexpected ctl_action_ack_cdc path: `{rk}`"
    -- 6. prv_axil (`5` FF)
    if head == "prv_axil" then
      match rest with
      | [leaf] =>
        let (rawB, b?) := parseRegKeyBit leaf
        let nm0 := stripRegSuffix rawB
        let nm := (stripPrefix? nm0 "genblk1_").getD nm0
        return (["prvAxil", nm], b?.getD 0, false)
      | _ => .error s!"unexpected prv_axil path: `{rk}`"
    -- 7. axil_demux (`619` FF)
    if head == "axil_demux" then return ← mapAxilDemuxFlop rest lane
    -- 8. mem_cdc & peri_cdc (`2 × 330 = 660` FF)
    if head == "mem_cdc" then return ← mapAxilCdcFlop "memCdc" rest lane
    if head == "peri_cdc" then return ← mapAxilCdcFlop "periCdc" rest lane
    -- 9. Three scc_ff aggregators (`24 + 32 + 32 = 88` FF)
    if head == "event_aggregator" || head == "gpio_aggregator" || head == "gpdir_aggregator" then
      match rest with
      | [leaf] =>
        let (_, b?) := parseRegKeyBit leaf
        let base := if head == "event_aggregator" then "sharedAclkGlue.event.event_aggregator.q"
                    else s!"sharedAclkGlue.gpio.{head}.q"
        return (dotP base, b?.getD 0, false)
      | _ => .error s!"unexpected aggregator path: `{rk}`"
    -- 10. 28 cdc_level_to_pulse instances (`112` FF)
    if head == "ctl_action_cdc" || head == "event_set_cdc" ||
       head == "event_clr_cdc" || head == "fifo_clr_cdc" then
      match rest with
      | [leaf] => return ← mapCdcL2pLeaf ["cdcL2pBank", head] leaf
      | _ => .error s!"unexpected cdc_l2p path: `{rk}`"
    for (pfx, fld) in [ ("push_cdc_alias_", "push_alias_cdc")
                      , ("pull_cdc_alias_", "pull_alias_cdc")
                      , ("push_cdc_",       "push_cdc")
                      , ("pull_cdc_",       "pull_cdc") ] do
      if let some r := stripPrefix? head pfx then
        let idx := (stripTrailingUs r)
        match rest with
        | [leaf] => return ← mapCdcL2pLeaf ["cdcL2pBank", fld, idx] leaf
        | _ => .error s!"unexpected cdc_l2p vec path: `{rk}`"
    if let some r := stripPrefix? head "pages_" then
      let p := (r.take 1).toString
      let tail := (r.drop 3).toString
      if tail == "event_set_cdc" || tail == "event_clr_cdc" then
        let fld := if tail == "event_set_cdc" then "event_set_alias_cdc"
                   else "event_clr_alias_cdc"
        match rest with
        | [leaf] => return ← mapCdcL2pLeaf ["cdcL2pBank", fld, p] leaf
        | _ => .error s!"unexpected alias cdc_l2p path: `{rk}`"
      -- Alias SFR instances (`4 × 160 = 640` FF)
      let aliasFld? := match tail with
        | "sfr_flevel_alias_apb_sfr"       => some "flevelAlias"
        | "sfr_txf_alias_apb_sfr"          => some "txfAlias.sfrdatarr"
        | "sfr_rxf_alias_apb_sfr"          => some "rxfAlias.sfrdatarr"
        | "sfr_event_set_alias_apb_sfr"    => some "eventSetAlias.sfrdatarr"
        | "sfr_event_clr_alias_apb_sfr"    => some "eventClrAlias.sfrdatarr"
        | "sfr_event_status_alias_apb_sfr" => some "eventStatusAlias"
        | _ => none
      if let some af := aliasFld? then
        let leaf := rest.getLastD ""
        if let some (_, b) := parse2DRegKey? "sfrdatarr" leaf lane then
          return (dotP s!"sfrBank.pages.{p}.{af}", b, false)
        .error s!"unmapped alias SFR leaf `{leaf}` in `{rk}`"
    -- 11. Main SFR bank (`1,602` hierarchical `apb_sfr2` FFs)
    if head == "sfr_dmareq_map_apb_sfr" || head == "sfr_dmareq_stat_apb_sfr" then
      let fld := if head == "sfr_dmareq_map_apb_sfr" then "dmareqMap" else "dmareqStat"
      let leaf := rest.getLastD ""
      if let some (wIdx, b) := parse2DRegKey? "sfrdatarr" leaf lane then
        return (["sfrBank", "main", "dmaFilter", fld, toString wIdx], b, false)
      .error s!"unmapped dmareq SFR leaf `{leaf}` in `{rk}`"
    if let some qp := mainSfrInstMap.get? head then
      let leaf := rest.getLastD ""
      if let some (_, b) := parse2DRegKey? "sfrdatarr" leaf lane then
        return (dotP qp, b, false)
      .error s!"unmapped main SFR leaf `{leaf}` in `{rk}`"
    .error s!"unmapped BIO flop: `{rk}` (lane={lane})"
  | [] => .error "empty BIO flop key"

/-- Build the complete `11,849`-FF bijective permutation `RMap` for whole-block `bio_bdma`
directly from S1's `ClockTraceReport`, checking strict `11,849/11,849` bijection (`0` unmapped,
`0` duplicates). -/
def buildBio11849RMap (report : ClockTraceReport) : Except String (Array Nat × RMap) := do
  let regKeys := disambiguateBioRegKeys report
  let rptArr := report.flops.toArray
  if rptArr.size != 11849 then
    .error s!"buildBio11849RMap: expected 11849 flops, got {rptArr.size}"
  buildPermFromNetlistFlops BioBdmaState.qtype (Array.range rptArr.size) (fun idx => do
    let (_, lane) := unwrapHarnessFlopInst rptArr[idx]!.instName
    mapBioFlopKey regKeys[idx]! lane) false

/-! ## 3. Complete Whole-Block PI (`1,039` → `2,049`) & PO (`1,297` → `1,499`) Maps -/

/-- Exact PI alignment output for whole-block `bio_bdma`. -/
structure BioPiAlignment where
  /-- Maps each elaborated Impl PI (`0 .. implI - 1`, incl. leading 4 ticks) to its Gold PI
  index in `BioBdmaSiliconWrapIn` (`0 .. 1038`), or `none` if unused/clock/scan/sideband. -/
  implPiToGoldPi : Array (Option Nat)
  /-- Sorted list of functional-mode constant-zero Gold PI indices (`test_se`, `cmatpg`,
  `cmbist`, `sramtrm[2:0]`). -/
  goldPiConsts : List (Nat × Bool)
  /-- Count of distinct live Gold PIs mapped from netlist PIs (`1,033` = `4` ticks + `1,029`). -/
  mappedGoldPiCount : Nat
  /-- Count of unmapped (clock/unused/scan/sideband) netlist PIs (`1,016` out of `2,049`). -/
  unusedImplPiCount : Nat
  deriving Repr

private def bridgeCutPiMap (fld : String) : Option String :=
  match fld with
  | "awready" => some "AWREADY" | "wready" => some "WREADY" | "arready" => some "ARREADY"
  | "b.resp"  => some "BRESP"   | "b.valid" => some "BVALID"
  | "r.data"  => some "RDATA"   | "r.resp"  => some "RRESP"  | "r.valid" => some "RVALID"
  | "htrans"  => some "HTRANS"  | "hburst"  => some "HBURST" | "haddr"   => some "HADDR"
  | "hwrite"  => some "HWRITE"  | "hsize"   => some "HSIZE"  | "hwdata"  => some "HWDATA"
  | _ => none

private def resolveGoldPiTarget (path : List String) (b : Nat) :
    Except String (Option (String × Nat)) :=
  match path with
  | ["test_se"]
  | ["inner", "func", "cmatpg"]
  | ["inner", "func", "cmbist"]
  | ["inner", "func", "sramtrm"] => .ok none
  | ["inner", "ticks", "tick_aclk"]     => .ok (some ("__tick:aclk/posedge", 0))
  | ["inner", "ticks", "tick_pclk"]     => .ok (some ("__tick:pclk/posedge", 0))
  | ["inner", "ticks", "tick_hclk"]     => .ok (some ("__tick:hclk/posedge", 0))
  | ["inner", "ticks", "tick_aclk_neg"] => .ok (some ("__tick:aclk/negedge", 0))
  | ["inner", "func", "reset_n"]        => .ok (some ("reset_n", 0))
  | ["inner", "func", "dmareq"]         => .ok (some ("dmareq", b))
  | ["inner", "func", "bio_gpio_pi"]    => .ok (some (s!"bio_gpio_{b}__pi", 0))
  | ["inner", "func", "rbif_ramtrm", j] => .ok (some (s!"rbif_bioram1kx32_{j}__ramtrm", b))
  | ["inner", "func", "apbs", fld]      => .ok (some (s!"apbs_{fld}", b))
  | ["inner", "func", "apbs_imem", j, fld] => .ok (some (s!"apbs_imem_{j}__{fld}", b))
  | ["inner", "func", "apbs_fifo", j, fld] => .ok (some (s!"apbs_fifo_{j}__{fld}", b))
  | ["inner", "func", "axim_rsp", "b", fld] => .ok (some (s!"axim_b{fld}", b))
  | ["inner", "func", "axim_rsp", "r", fld] => .ok (some (s!"axim_r{fld}", b))
  | ["inner", "func", "axim_rsp", fld]      => .ok (some (s!"axim_{fld}", b))
  | ["inner", "func", "ahbm", fld]          => .ok (some (s!"ahbm_{fld}", b))
  | ["inner", "func", "imem_rb_q", j] =>
      .ok (some (s!"bb_out__u_mach_{j}__imem_gen_RAM_SP_1024_32_m__q", b))
  | ["inner", "func", "bridge_cut", "axiRsp", ch, fld] =>
      match bridgeCutPiMap s!"{ch}.{fld}" with
      | some pin => .ok (some (s!"bb_out__u_peri_axi2ahb__{pin}", b))
      | none => .error s!"unmapped bridge_cut.axiRsp PI: {ch}.{fld}"
  | ["inner", "func", "bridge_cut", "axiRsp", fld] =>
      match bridgeCutPiMap fld with
      | some pin => .ok (some (s!"bb_out__u_peri_axi2ahb__{pin}", b))
      | none => .error s!"unmapped bridge_cut.axiRsp PI: {fld}"
  | ["inner", "func", "bridge_cut", "ahbCmd", fld] =>
      match bridgeCutPiMap fld with
      | some pin => .ok (some (s!"bb_out__u_peri_axi2ahb__{pin}", b))
      | none => .error s!"unmapped bridge_cut.ahbCmd PI: {fld}"
  | _ => .error s!"unmapped BioBdmaSiliconWrapIn leaf: {path}[{b}]"

/-- Build the complete whole-block PI alignment between `BioBdmaSiliconWrapIn` (`1,039` bits) and
S1's elaborated `bio_bdma` (`2,049` bits = `4` ticks + `2,045` ports/cuts). -/
def buildBioPiAlignment (elabBase : ElabNetlist) (domains : Array ClockDomain)
    (piBitKeysMsb : Array (String × Nat)) : Except String BioPiAlignment := do
  let mut idToPort : Std.HashMap NetId String := {}
  for i in [0:min elabBase.piIds.size piBitKeysMsb.size] do
    idToPort := idToPort.insert elabBase.piIds[i]! piBitKeysMsb[i]!.1
  let mut siPiIdx : Std.HashMap (String × Nat) Nat := {}
  for d in [0:domains.size] do
    let dom := domains[d]!
    let clkNm := match dom.rootClock with
      | .net nid => idToPort.getD nid s!"<net:{nid}>"
      | .const b => s!"<const:{b}>"
    siPiIdx := siPiIdx.insert (s!"__tick:{clkNm}/{dom.clkPol.describe}", 0) d
  for i in [0:piBitKeysMsb.size] do
    siPiIdx := siPiIdx.insert piBitKeysMsb[i]! (domains.size + i)
  let totalImplI := domains.size + piBitKeysMsb.size
  let goldPis := flattenLeafBitPathsArr BioBdmaSiliconWrapIn.qtype
  let mut implToGold : Array (Option Nat) := Array.replicate totalImplI none
  let mut piConsts : Array (Nat × Bool) := #[]
  let mut mappedCnt : Nat := 0
  for gIdx in [0:goldPis.size] do
    let (path, b) := goldPis[gIdx]!
    match ← resolveGoldPiTarget path b with
    | none => piConsts := piConsts.push (gIdx, false)
    | some key =>
      let some siIdx := siPiIdx.get? key
        | .error s!"buildBioPiAlignment: silicon PI `{key}` not found (for Gold {path}[{b}])"
      if (implToGold[siIdx]!).isSome then
        .error s!"buildBioPiAlignment: duplicate silicon PI `{key}` (at siIdx={siIdx})"
      implToGold := implToGold.set! siIdx (some gIdx)
      mappedCnt := mappedCnt + 1
  let unusedCnt := implToGold.foldl (fun acc o => if o.isNone then acc + 1 else acc) 0
  .ok
    { implPiToGoldPi := implToGold
    , goldPiConsts := piConsts.toList
    , mappedGoldPiCount := mappedCnt
    , unusedImplPiCount := unusedCnt }

/-- Explicit public-RTL table of all `135` functional constant tie-off inputs on the cut
`peri_axi2ahb` (`CM7AAB_DW_640`) bridge (`bio_bdma.sv:1595-1665`: `WLAST = 1`, all other `18`
AXI/AHB sideband ports = `0`). Checked directly against silicon rather than blanket-excluded! -/
@[expose] def bridgeFuncTieOffTable : List (String × Nat × Bool) :=
  [ ("WLAST",    1,  true)
  , ("AWBURST",  2,  false), ("AWID",    16, false), ("AWLEN",    8, false)
  , ("AWLOCK",   1,  false), ("AWPROT",   3, false), ("AWCACHE",  4, false)
  , ("AWUSER",  16,  false), ("AWSPARSE", 1, false)
  , ("ARBURST",  2,  false), ("ARCACHE",  4, false), ("ARID",    16, false)
  , ("ARLEN",    8,  false), ("ARLOCK",   1, false), ("ARPROT",   3, false)
  , ("ARUSER",  16,  false)
  , ("WUSER",   16,  false), ("EXRESP",   1, false), ("HRUSER",  16, false) ]

/-- Total bit width of `bridgeFuncTieOffTable` (`135` functional tie-off bits). -/
@[expose] def bridgeFuncTieOffBitCount : Nat :=
  bridgeFuncTieOffTable.foldl (fun acc (_, w, _) => acc + w) 0

/-- Kernel-reducible `List Char` prefix test. -/
@[expose] def charsStartsWith (cs pfx : List Char) : Bool :=
  cs.take pfx.length == pfx

/-- Allowlist of non-functional clock/scan/CTS input pins on the cut `peri_axi2ahb` blackbox
(`1` `CLK` + `1` `test_se` + `24` `test_si*` + `5` `clock_opt_cts_func1_*` = `31` pins).
Any other `bb_in__u_peri_axi2ahb__*` pin not in `BioBdmaOut.bridge_cut` or
`bridgeFuncTieOffTable` is rejected as unexpected! -/
@[expose] def isBridgeNonFuncPin (pin : String) : Bool :=
  let cs := pin.toList
  pin == "CLK" || pin == "test_se" ||
  (charsStartsWith cs "test_si".toList && (parseNatChars? (cs.drop 7)).isSome) ||
  charsStartsWith cs "clock_opt_cts_func1_".toList

/-- Expected non-functional `peri_axi2ahb` clock/scan/CTS cut input count (`31`). -/
@[expose] def bioBridgeNonFuncPinCount : Nat := 31

/-- Expected undriven `bio_gpio_{0..31}__pu` top-level output count (`32`). -/
@[expose] def bioGpioPuUndrivenCount : Nat := 32

/-- Expected `bioram1kx32.clk` cut input count (`4`). -/
@[expose] def bioRamClkCutCount : Nat := 4

/-- Expected functional-mode constant-zero Gold PI count (`test_se`, `cmatpg`, `cmbist`,
`sramtrm[2:0]` = `6`). -/
@[expose] def bioFunctionalZeroTieCount : Nat := 6

/-- Exact PO alignment & accounting output for whole-block `bio_bdma`. -/
structure BioPoAlignment where
  /-- Maps each Gold PO (`0 .. 1296`) in `BioBdmaOut` to its Impl PO index (`0 .. 1498`). -/
  goldPoToImplPo : Array (Option Nat)
  /-- Silicon PO port name for each Gold PO (`0 .. 1296`). -/
  poNames : Array String
  /-- Number of connected Gold POs (`1,297`). -/
  mappedGoldPoCount : Nat
  /-- Explicit list of all `135` functional `peri_axi2ahb` constant tie-off cut POs
  `(implPoIdx, pinName, bitIdx, expectedVal)` to verify against silicon! -/
  bridgeFuncTieOffs : Array (Nat × String × Nat × Bool)
  /-- Count of `bio_gpio_*__pu` undriven netlist POs excluded from `BioBdmaOut` (`32`). -/
  excludedGpioPuCount : Nat
  /-- Count of `bioram1kx32.clk` cut POs modeled by clock ticks (`4`). -/
  excludedRamClkCount : Nat
  /-- Count of allowlisted non-functional `peri_axi2ahb` clock/scan/CTS cut POs (`31`). -/
  excludedBridgeNonFuncCount : Nat
  /-- Any unexpected unmapped netlist PO keys (must be `[]`). -/
  unexpectedImplPos : List (String × Nat)
  deriving Repr

/-- Verify all `135` functional `peri_axi2ahb` tie-off cut POs directly on the elaborated raw
netlist `AigerSeq`: returns `(exactConstLitCount, dynamicTieOffs)` and fails closed immediately
if any tie-off is driven to the wrong constant literal! -/
def verifyBridgeTieOffsAiger (gImplRaw : AigerSeq)
    (ties : Array (Nat × String × Nat × Bool)) :
    Except String (Nat × Array (Nat × String × Nat × Bool)) := do
  let mut exactConst := 0
  let mut dynamic : Array (Nat × String × Nat × Bool) := #[]
  for entry in ties do
    let (poIdx, pin, b, expected) := entry
    if poIdx ≥ gImplRaw.outs.size then
      .error s!"verifyBridgeTieOffsAiger: poIdx {poIdx} OOB ({gImplRaw.outs.size}) for {pin}[{b}]"
    let lit := gImplRaw.outs[poIdx]!
    let wantLit : UInt32 := if expected then 1 else 0
    if lit == wantLit then
      exactConst := exactConst + 1
    else if lit == (wantLit ^^^ 1) then
      .error s!"verifyBridgeTieOffsAiger: {pin}[{b}] is constant {!expected}, expected {expected}"
    else
      dynamic := dynamic.push entry
  .ok (exactConst, dynamic)

/-- Build a standalone `135`-output `CEC2` `CecProb` checking every functional `peri_axi2ahb`
tie-off cut PO in `gImplRaw` against its expected constant (`WLAST=1`, other `134` bits `= 0`),
ready for SAT verification via `cecPlanLinkedMod` (`rc = 20` UNSAT). -/
def buildBridgeTieOffCecProb (gImplRaw : AigerSeq)
    (ties : Array (Nat × String × Nat × Bool)) : Except String Cec.Ref.CecProb := do
  if ties.isEmpty then .error "buildBridgeTieOffCecProb: empty tie-off array"
  let nPi := gImplRaw.I + gImplRaw.L
  let mut outs : Array (UInt32 × UInt32) := Array.mkEmpty ties.size
  for (poIdx, pin, b, expected) in ties do
    if poIdx ≥ gImplRaw.outs.size then
      .error s!"buildBridgeTieOffCecProb: poIdx {poIdx} OOB for {pin}[{b}]"
    let wantLit : UInt32 := if expected then 1 else 0
    outs := outs.push (wantLit, gImplRaw.outs[poIdx]!)
  .ok { orig := { A := nPi, nodes := gImplRaw.ands }, outs := outs.toList }

private def bridgeCutPoPin (fld : String) : Option String :=
  match fld with
  | "nSYSRESET" => some "nSYSRESET"
  | "awaddr" => some "AWADDR" | "awsize" => some "AWSIZE" | "awvalid" => some "AWVALID"
  | "wdata"  => some "WDATA"  | "wstrb"  => some "WSTRB"  | "wvalid"  => some "WVALID"
  | "bready" => some "BREADY"
  | "araddr" => some "ARADDR" | "arsize" => some "ARSIZE" | "arvalid" => some "ARVALID"
  | "rready" => some "RREADY"
  | "hready" => some "HREADY" | "hrdata" => some "HRDATA" | "hresp"   => some "HRESP"
  | _ => none

private def resolveGoldPoTarget (path : List String) (b : Nat) :
    Except String (String × Nat) :=
  match path with
  | ["bio_gpio_po"]               => .ok (s!"bio_gpio_{b}__po", 0)
  | ["bio_gpio_oe"]               => .ok (s!"bio_gpio_{b}__oe", 0)
  | ["irq"]                       => .ok ("irq", b)
  | ["apbx", fld]                 => .ok (s!"apbx_{fld}", b)
  | ["apbx_imem", j, fld]         => .ok (s!"apbx_imem_{j}__{fld}", b)
  | ["apbx_fifo", j, fld]         => .ok (s!"apbx_fifo_{j}__{fld}", b)
  | ["axim", "axil", "aw", fld]   => .ok (s!"axim_aw{fld}", b)
  | ["axim", "axil", "w", fld]    => .ok (s!"axim_w{fld}", b)
  | ["axim", "axil", "ar", fld]   => .ok (s!"axim_ar{fld}", b)
  | ["axim", "axil", fld]         => .ok (s!"axim_{fld}", b)
  | ["axim", "sideband", fld]     => .ok (s!"axim_{fld}", b)
  | ["ahbm", "cmd", fld]          => .ok (s!"ahbm_{fld}", b)
  | ["ahbm", fld]                 => .ok (s!"ahbm_{fld}", b)
  | ["rbif_ramrdata", j]          => .ok (s!"rbif_bioram1kx32_{j}__ramrdata", b)
  | ["imem_cmd", j, pin] =>
      .ok (s!"bb_in__u_mach_{j}__imem_gen_RAM_SP_1024_32_m__{pin}", b)
  | ["imem_trim", j, pin] =>
      .ok (s!"bb_in__u_mach_{j}__imem_gen_RAM_SP_1024_32_m__{pin}", b)
  | ["bridge_cut", fld] =>
      match bridgeCutPoPin fld with
      | some pin => .ok (s!"bb_in__u_peri_axi2ahb__{pin}", b)
      | none => .error s!"unmapped bridge_cut PO field: {fld}"
  | _ => .error s!"unmapped BioBdmaOut leaf: {path}[{b}]"

/-- Build the complete whole-block PO alignment between `BioBdmaOut` (`1,297` bits) and S1's
elaborated `bio_bdma` (`1,499` POs = `829` non-scan top POs + `670` cut blackbox inputs). -/
def buildBioPoAlignment (poBitKeysMsb : Array (String × Nat)) : Except String BioPoAlignment := do
  let mut siPoIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:poBitKeysMsb.size] do
    siPoIdx := siPoIdx.insert poBitKeysMsb[i]! i
  let goldPos := flattenLeafBitPathsArr BioBdmaOut.qtype
  let mut goldToImpl : Array (Option Nat) := Array.mkEmpty goldPos.size
  let mut poNames : Array String := Array.mkEmpty goldPos.size
  let mut usedImpl : Std.HashSet Nat := {}
  for j in [0:goldPos.size] do
    let (path, b) := goldPos[j]!
    let key ← resolveGoldPoTarget path b
    let some idx := siPoIdx.get? key
      | .error s!"buildBioPoAlignment: silicon PO `{key}` not found (for Gold {path}[{b}])"
    if usedImpl.contains idx then
      .error s!"buildBioPoAlignment: duplicate silicon PO `{key}` (at idx={idx})"
    usedImpl := usedImpl.insert idx
    goldToImpl := goldToImpl.push (some idx)
    poNames := poNames.push key.1
  -- Explicitly account for every remaining elaborated netlist PO bit (ZERO blanket exclusions!)
  let mut gpioPu := 0
  let mut ramClk := 0
  let mut brNonFunc := 0
  let mut brTies : Array (Nat × String × Nat × Bool) := #[]
  let mut unexp : Array (String × Nat) := #[]
  for i in [0:poBitKeysMsb.size] do
    if usedImpl.contains i then continue
    let (nm, b) := poBitKeysMsb[i]!
    if nm.startsWith "bio_gpio_" && nm.endsWith "__pu" then
      gpioPu := gpioPu + 1
    else if nm.startsWith "bb_in__u_mach_" && nm.endsWith "__clk" then
      ramClk := ramClk + 1
    else if let some pin := stripPrefix? nm "bb_in__u_peri_axi2ahb__" then
      match bridgeFuncTieOffTable.find? (·.1 == pin) with
      | some (_, w, expVal) =>
        if b < w then brTies := brTies.push (i, pin, b, expVal)
        else unexp := unexp.push (nm, b)
      | none =>
        if isBridgeNonFuncPin pin then brNonFunc := brNonFunc + 1
        else unexp := unexp.push (nm, b)
    else
      unexp := unexp.push (nm, b)
  .ok
    { goldPoToImplPo := goldToImpl
    , poNames := poNames
    , mappedGoldPoCount := usedImpl.size
    , bridgeFuncTieOffs := brTies
    , excludedGpioPuCount := gpioPu
    , excludedRamClkCount := ramClk
    , excludedBridgeNonFuncCount := brNonFunc
    , unexpectedImplPos := unexp.toList }

/-! ## 4. Wave-3 Complete `47`-Shard Partition (`37` FF + `10` PO) & Kernel Proofs (`<= std3`) -/

/-- Specification of one Wave-3 FF shard: name, `isMulCut` flag (true only for S9's `256`-FF
`mul_rd_ff_256` cut shard), exact expected flop count, and `BioBdmaState` path prefixes. -/
structure BioFfShardSpec where
  name          : String
  isMulCut      : Bool := false
  expectedFlops : Nat
  goldPaths     : List (List String)
  deriving Repr, DecidableEq, Inhabited

/-- Specification of one Wave-3 PO shard: name, exact expected PO bit count, and `BioBdmaOut`
path prefixes. -/
structure BioPoShardSpec where
  name        : String
  expectedPos : Nat
  goldPaths   : List (List String)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical Wave-3 `37` FF shards (`1` S9 `256`-FF `mul_rd_ff_256` cut shard + `36` non-mul
subsystem shards) partitioning all `11,849` flip-flops of `BioBdmaState` disjointly. -/
@[expose] def bioWave3FfShards : Array BioFfShardSpec :=
  #[ -- S9's exact 4 × 64 = 256 FF multiplier output cut shard
     { name := "mul_rd_ff_256", isMulCut := true, expectedFlops := 256
     , goldPaths := [ ["cores", "0", "pcpi_mul", "rd"], ["cores", "1", "pcpi_mul", "rd"]
                    , ["cores", "2", "pcpi_mul", "rd"], ["cores", "3", "pcpi_mul", "rd"] ] }
     -- Core 0 non-mul_rd (`1,138` FF)
   , { name := "core0_mul_ctrl_69", expectedFlops := 69
     , goldPaths := [ ["cores", "0", "pcpi_mul", "rs1"], ["cores", "0", "pcpi_mul", "rs2"]
                    , ["cores", "0", "pcpi_mul", "active"]
                    , ["cores", "0", "pcpi_mul", "shift_out"] ] }
   , { name := "core0_regs_544", expectedFlops := 544, goldPaths := [["cores", "0", "cpuregs"]] }
   , { name := "core0_mem_dec_262", expectedFlops := 262
     , goldPaths := [["cores", "0", "core", "mem"], ["cores", "0", "core", "dec"]] }
   , { name := "core0_exec_263", expectedFlops := 263
     , goldPaths := [["cores", "0", "core", "exec"]] }
     -- Core 1 non-mul_rd (`1,138` FF)
   , { name := "core1_mul_ctrl_69", expectedFlops := 69
     , goldPaths := [ ["cores", "1", "pcpi_mul", "rs1"], ["cores", "1", "pcpi_mul", "rs2"]
                    , ["cores", "1", "pcpi_mul", "active"]
                    , ["cores", "1", "pcpi_mul", "shift_out"] ] }
   , { name := "core1_regs_544", expectedFlops := 544, goldPaths := [["cores", "1", "cpuregs"]] }
   , { name := "core1_mem_dec_262", expectedFlops := 262
     , goldPaths := [["cores", "1", "core", "mem"], ["cores", "1", "core", "dec"]] }
   , { name := "core1_exec_263", expectedFlops := 263
     , goldPaths := [["cores", "1", "core", "exec"]] }
     -- Core 2 non-mul_rd (`1,138` FF)
   , { name := "core2_mul_ctrl_69", expectedFlops := 69
     , goldPaths := [ ["cores", "2", "pcpi_mul", "rs1"], ["cores", "2", "pcpi_mul", "rs2"]
                    , ["cores", "2", "pcpi_mul", "active"]
                    , ["cores", "2", "pcpi_mul", "shift_out"] ] }
   , { name := "core2_regs_544", expectedFlops := 544, goldPaths := [["cores", "2", "cpuregs"]] }
   , { name := "core2_mem_dec_262", expectedFlops := 262
     , goldPaths := [["cores", "2", "core", "mem"], ["cores", "2", "core", "dec"]] }
   , { name := "core2_exec_263", expectedFlops := 263
     , goldPaths := [["cores", "2", "core", "exec"]] }
     -- Core 3 non-mul_rd (`1,138` FF)
   , { name := "core3_mul_ctrl_69", expectedFlops := 69
     , goldPaths := [ ["cores", "3", "pcpi_mul", "rs1"], ["cores", "3", "pcpi_mul", "rs2"]
                    , ["cores", "3", "pcpi_mul", "active"]
                    , ["cores", "3", "pcpi_mul", "shift_out"] ] }
   , { name := "core3_regs_544", expectedFlops := 544, goldPaths := [["cores", "3", "cpuregs"]] }
   , { name := "core3_mem_dec_262", expectedFlops := 262
     , goldPaths := [["cores", "3", "core", "mem"], ["cores", "3", "core", "dec"]] }
   , { name := "core3_exec_263", expectedFlops := 263
     , goldPaths := [["cores", "3", "core", "exec"]] }
     -- FIFOs, Dividers, Imem wrappers, CDC banks
   , { name := "fifo0_299", expectedFlops := 299, goldPaths := [["fifos", "0"]] }
   , { name := "fifo1_299", expectedFlops := 299, goldPaths := [["fifos", "1"]] }
   , { name := "fifo2_299", expectedFlops := 299, goldPaths := [["fifos", "2"]] }
   , { name := "fifo3_299", expectedFlops := 299, goldPaths := [["fifos", "3"]] }
   , { name := "dividers4_104", expectedFlops := 104, goldPaths := [["dividers"]] }
   , { name := "imem_wrappers4_128", expectedFlops := 128, goldPaths := [["imemWrappers"]] }
   , { name := "cdc_l2p_blinded_121", expectedFlops := 121
     , goldPaths := [["cdcL2pBank"], ["ctlActionAckCdc"]] }
     -- SFR bank (`2,278` FF)
   , { name := "sfr_main_core_fifo_510", expectedFlops := 510
     , goldPaths := [["sfrBank", "main", "coreFifo"]] }
   , { name := "sfr_main_qdiv_io_irq_504", expectedFlops := 504
     , goldPaths := [["sfrBank", "main", "qdivIoIrq"]] }
   , { name := "sfr_main_dma_filter_608", expectedFlops := 608
     , goldPaths := [["sfrBank", "main", "dmaFilter"]] }
   , { name := "sfr_alias_pages4_656", expectedFlops := 656
     , goldPaths := [["sfrBank", "pages"]] }
     -- AXI-Lite fabric (`1,284` FF)
   , { name := "axil_adapter_wr_361", expectedFlops := 361
     , goldPaths := [["prvAxil"], ["axilDemux", "wr"]] }
   , { name := "axil_demux_rd_263", expectedFlops := 263, goldPaths := [["axilDemux", "rd"]] }
   , { name := "axil_mem_cdc_330", expectedFlops := 330, goldPaths := [["memCdc"]] }
   , { name := "axil_peri_cdc_330", expectedFlops := 330, goldPaths := [["periCdc"]] }
     -- Top-level glue (`1,930` FF)
   , { name := "glue_per_core_01_384", expectedFlops := 384
     , goldPaths := [["perCoreGlue", "0"], ["perCoreGlue", "1"]] }
   , { name := "glue_per_core_23_384", expectedFlops := 384
     , goldPaths := [["perCoreGlue", "2"], ["perCoreGlue", "3"]] }
   , { name := "glue_shared_host_sync_592", expectedFlops := 592
     , goldPaths := [["sharedAclkGlue", "hostSync"]] }
   , { name := "glue_shared_ev_gpio_dma_389", expectedFlops := 389
     , goldPaths := [ ["sharedAclkGlue", "dmaReq"], ["sharedAclkGlue", "hostRdata"]
                    , ["sharedAclkGlue", "event"], ["sharedAclkGlue", "gpio"]
                    , ["sharedAclkGlue", "dmaArb"] ] }
   , { name := "glue_pclk_181", expectedFlops := 181, goldPaths := [["pclkGlue"]] } ]

/-- Canonical Wave-3 `10` PO shards partitioning all `1,297` connected `BioBdmaOut` bits
disjointly. -/
@[expose] def bioWave3PoShards : Array BioPoShardSpec :=
  #[ { name := "po_gpio_irq_68", expectedPos := 68
     , goldPaths := [["bio_gpio_po"], ["bio_gpio_oe"], ["irq"]] }
   , { name := "po_apbx_main_34", expectedPos := 34, goldPaths := [["apbx"]] }
   , { name := "po_apbx_imem_136", expectedPos := 136, goldPaths := [["apbx_imem"]] }
   , { name := "po_apbx_fifo_136", expectedPos := 136, goldPaths := [["apbx_fifo"]] }
   , { name := "po_axim_203", expectedPos := 203, goldPaths := [["axim"]] }
   , { name := "po_ahbm_92", expectedPos := 92, goldPaths := [["ahbm"]] }
   , { name := "po_rbif_ramrdata_128", expectedPos := 128, goldPaths := [["rbif_ramrdata"]] }
   , { name := "po_imem_cmd_304", expectedPos := 304, goldPaths := [["imem_cmd"]] }
   , { name := "po_imem_trim_52", expectedPos := 52, goldPaths := [["imem_trim"]] }
   , { name := "po_bridge_cut_144", expectedPos := 144, goldPaths := [["bridge_cut"]] } ]

/-- Kernel-reducible `QType` sub-path `(lsbOffset, width)` resolver matching
`RMapBuilder.pathBitRange` (struct: head HIGH / tail LOW; array: element `0` LOW, using pure
`parseNatChars?` on `List Char`). -/
@[expose] def qtypePathRange? (ty : QType) (path : List String) : Option (Nat × Nat) :=
  match path with
  | [] => some (0, ty.size)
  | seg :: rest =>
    match ty with
    | .struct _ fs =>
      let rec findField : QStruct → Option (Nat × Nat)
        | [] => none
        | (fnm, ft) :: tail =>
          if fnm == seg then
            let base := qstructSize tail
            match qtypePathRange? ft rest with
            | some (subOff, subW) => some (base + subOff, subW)
            | none => none
          else
            findField tail
      findField fs
    | .array elem len =>
      match parseNatChars? seg.toList with
      | some idx =>
        if idx < len then
          let base := idx * elem.size
          match qtypePathRange? elem rest with
          | some (subOff, subW) => some (base + subOff, subW)
          | none => none
        else none
      | none => none
    | .pair a b =>
      if seg == "fst" then
        match qtypePathRange? a rest with
        | some (subOff, subW) => some (b.size + subOff, subW)
        | none => none
      else if seg == "snd" then
        qtypePathRange? b rest
      else none
    | .bits _ | .either _ _ => none

/-- Compute the flat list of `(lo, width)` bit ranges for a list of path prefixes inside `ty`. -/
@[expose] def shardBitRanges? (ty : QType) (paths : List (List String)) :
    Option (List (Nat × Nat)) :=
  paths.mapM (qtypePathRange? ty)

/-- Pure insertion sort on `(lo, width)` intervals by ascending `lo` (kernel-friendly, trivial
`List.Perm` soundness). -/
@[expose] def insertRange (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertRange x ys

/-- Sort a list of `(lo, width)` intervals by ascending `lo`. -/
@[expose] def sortRanges : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertRange x (sortRanges xs)

/-- Check that a sorted list of `(lo, width)` intervals forms a contiguous, strictly positive
partition of `[cursor, totalW)`. -/
@[expose] def checkContiguousRanges (totalW : Nat) : Nat → List (Nat × Nat) → Bool
  | cursor, [] => cursor == totalW
  | cursor, (lo, w) :: rest =>
      (w > 0) && (lo == cursor) && checkContiguousRanges totalW (cursor + w) rest

/-- Verify that a list of `(lo, width)` intervals is strictly pairwise disjoint and partitions
`[0, totalW)` exactly. -/
@[expose] def checkExactIntervalPartition (totalW : Nat) (ranges : List (Nat × Nat)) : Bool :=
  checkContiguousRanges totalW 0 (sortRanges ranges)

/-- Resolve all `37` FF shards into `(shardName, ranges)` verifying each shard's `expectedFlops`. -/
@[expose] def bioFfShardRanges? : Option (List (Nat × Nat)) := do
  let rss ← bioWave3FfShards.toList.mapM fun sh => do
    let rs ← shardBitRanges? BioBdmaState.qtype sh.goldPaths
    let tot := rs.foldl (fun acc r => acc + r.2) 0
    if tot == sh.expectedFlops then some rs else none
  some rss.flatten

/-- Resolve all `10` PO shards into `(shardName, ranges)` verifying each shard's `expectedPos`. -/
@[expose] def bioPoShardRanges? : Option (List (Nat × Nat)) := do
  let rss ← bioWave3PoShards.toList.mapM fun sh => do
    let rs ← shardBitRanges? BioBdmaOut.qtype sh.goldPaths
    let tot := rs.foldl (fun acc r => acc + r.2) 0
    if tot == sh.expectedPos then some rs else none
  some rss.flatten

/-- Verify that every FF shard's paths resolve cleanly, match `expectedFlops`, and that the union
of all `37` FF shards forms an exact pairwise-disjoint partition of `[0, 11849)`. -/
@[expose] def checkBioFfShardPartition : Bool :=
  match bioFfShardRanges? with
  | none => false
  | some rs => checkExactIntervalPartition BioBdmaState.qtype.size rs

/-- Verify that every PO shard's paths resolve cleanly, match `expectedPos`, and that the union
of all `10` PO shards forms an exact pairwise-disjoint partition of `[0, 1297)`. -/
@[expose] def checkBioPoShardPartition : Bool :=
  match bioPoShardRanges? with
  | none => false
  | some rs => checkExactIntervalPartition BioBdmaOut.qtype.size rs

/-- Build runtime `CecShard` arrays for all `37` FF shards and `10` PO shards given a validated
bijective `fullRMap : RMap` (mapping Gold latch ranges to Impl latch indices via
`goldLatchesToImplLatches`). -/
def buildBioWave3CecShards (fullRMap : RMap) :
    Except String (Array CecShard × Array CecShard × CecShard) := do
  let mut nonMulShards : Array CecShard := #[]
  let mut mulShard? : Option CecShard := none
  for sh in bioWave3FfShards do
    let mut gIdxs : Array Nat := #[]
    for p in sh.goldPaths do
      gIdxs := gIdxs ++ (← selectPathRangeIndices BioBdmaState.qtype p)
    if gIdxs.size != sh.expectedFlops then
      .error s!"shard `{sh.name}`: expected {sh.expectedFlops} FFs, got {gIdxs.size}"
    let implIdxs ← goldLatchesToImplLatches fullRMap 11849 gIdxs
    let cecSh : CecShard := { name := sh.name, poIdxs := #[], latchIdxs := implIdxs }
    if sh.isMulCut then mulShard? := some cecSh
    else nonMulShards := nonMulShards.push cecSh
  let some mulShard := mulShard?
    | .error "buildBioWave3CecShards: missing mul_rd_ff_256 cut shard"
  let mut poShards : Array CecShard := #[]
  for sh in bioWave3PoShards do
    let mut pIdxs : Array Nat := #[]
    for p in sh.goldPaths do
      pIdxs := pIdxs ++ (← selectPathRangeIndices BioBdmaOut.qtype p)
    if pIdxs.size != sh.expectedPos then
      .error s!"PO shard `{sh.name}`: expected {sh.expectedPos} POs, got {pIdxs.size}"
    poShards := poShards.push { name := sh.name, poIdxs := pIdxs, latchIdxs := #[] }
  .ok (nonMulShards, poShards, mulShard)

/-! ## 5. Kernel-Checked Shard-Cover, Accounting & Name-Pattern Theorems (`<= std3`) -/

private theorem checkContiguousRanges_covers :
    ∀ (xs : List (Nat × Nat)) (cur totalW : Nat),
      checkContiguousRanges totalW cur xs = true →
      ∀ k, cur ≤ k → k < totalW → ∃ r ∈ xs, r.1 ≤ k ∧ k < r.1 + r.2
  | [], cur, totalW, h, k, hlo, hhi => by
    simp only [checkContiguousRanges, beq_iff_eq] at h; omega
  | (lo, w) :: rest, cur, totalW, h, k, hlo, hhi => by
    simp only [checkContiguousRanges, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hloc⟩, hrest⟩
    by_cases hk : k < cur + w
    · exact ⟨(lo, w), List.mem_cons_self, by omega, by omega⟩
    · obtain ⟨r, hr, h1, h2⟩ :=
        checkContiguousRanges_covers rest (cur + w) totalW hrest k (by omega) hhi
      exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩

private theorem checkContiguousRanges_ge :
    ∀ (xs : List (Nat × Nat)) (cur totalW : Nat),
      checkContiguousRanges totalW cur xs = true →
      ∀ (m : Nat) (hm : m < xs.length), cur ≤ xs[m].1
  | [], _, _, _, _, hm => absurd hm (by simp)
  | (lo, w) :: rest, cur, totalW, h, m, hm => by
    simp only [checkContiguousRanges, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hloc⟩, hrest⟩
    cases m with
    | zero => simp only [List.getElem_cons_zero]; omega
    | succ m' =>
      have hStep := checkContiguousRanges_ge rest (cur + w) totalW hrest m'
        (Nat.lt_of_succ_lt_succ hm)
      simp only [List.getElem_cons_succ]
      omega

private theorem checkContiguousRanges_disjoint :
    ∀ (xs : List (Nat × Nat)) (cur totalW : Nat),
      checkContiguousRanges totalW cur xs = true →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
        xs[i].1 + xs[i].2 ≤ xs[j].1
  | [], _, _, _, _, _, hi, _, _ => absurd hi (by simp)
  | (lo, w) :: rest, cur, totalW, h, i, j, hi, hj, hij => by
    simp only [checkContiguousRanges, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hloc⟩, hrest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have := checkContiguousRanges_ge rest (cur + w) totalW hrest j'
          (Nat.lt_of_succ_lt_succ hj)
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact checkContiguousRanges_disjoint rest (cur + w) totalW hrest
          i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

private theorem insertRange_perm (x : Nat × Nat) :
    ∀ (xs : List (Nat × Nat)), List.Perm (insertRange x xs) (x :: xs)
  | [] => .refl _
  | y :: ys => by
    simp only [insertRange]
    split
    · exact .refl _
    · exact ((insertRange_perm x ys).cons y).trans (.swap x y ys)

/-- Permutation soundness of `sortRanges`: `sortRanges xs` is a permutation of `xs` (hence
preserves exact length and multiplicity — ruling out duplicate unsorted intervals). -/
theorem sortRanges_perm : ∀ (xs : List (Nat × Nat)), List.Perm (sortRanges xs) xs
  | [] => .refl _
  | x :: xs => (insertRange_perm x (sortRanges xs)).trans ((sortRanges_perm xs).cons x)

/-- Semantic coverage, multiset permutation, & pairwise disjointness of
`checkExactIntervalPartition` (`<= std3`): whenever `checkExactIntervalPartition totalW ranges`
is `true`, `sortRanges ranges` is a permutation of `ranges` (no dropped/duplicate unsorted
intervals), every index `k < totalW` lies in some interval `r ∈ ranges`, and all sorted
intervals are strictly non-overlapping. -/
theorem checkExactIntervalPartition_sound {totalW : Nat} {ranges : List (Nat × Nat)}
    (h : checkExactIntervalPartition totalW ranges = true) :
    List.Perm (sortRanges ranges) ranges ∧
    (∀ k < totalW, ∃ r ∈ ranges, r.1 ≤ k ∧ k < r.1 + r.2) ∧
    (∀ (i j : Nat) (hi : i < (sortRanges ranges).length) (hj : j < (sortRanges ranges).length),
      i < j → (sortRanges ranges)[i].1 + (sortRanges ranges)[i].2 ≤ (sortRanges ranges)[j].1) := by
  refine ⟨sortRanges_perm ranges, fun k hk => ?_,
    checkContiguousRanges_disjoint (sortRanges ranges) 0 totalW h⟩
  obtain ⟨r, hrS, h1, h2⟩ := checkContiguousRanges_covers (sortRanges ranges) 0 totalW h k
    (Nat.zero_le k) hk
  exact ⟨r, (sortRanges_perm ranges).subset hrS, h1, h2⟩

/-- **Kernel-Checked Wave-3 FF Shard Partition Theorem (`<= std3`):**
All `37` Wave-3 FF shards (`1` S9 `mul_rd_ff_256` cut shard of exact size `256` + `36` non-mul
shards of exact total `11,593` FF) resolve cleanly into `BioBdmaState` and form an exact
pairwise-disjoint partition of `[0, 11849)`. -/
theorem bioWave3_ff_shards_exact_partition :
    bioWave3FfShards.size = 37 ∧
    (bioWave3FfShards.filter (·.isMulCut)).size = 1 ∧
    (bioWave3FfShards.filter (·.isMulCut)).foldl (fun acc s => acc + s.expectedFlops) 0 = 256 ∧
    (bioWave3FfShards.filter (!·.isMulCut)).foldl (fun acc s => acc + s.expectedFlops) 0 = 11593 ∧
    checkBioFfShardPartition = true := by
  decide

/-- **Semantic `11,849`-FF Coverage, Permutation & Disjointness Corollary (`<= std3`):**
`sortRanges rs` is a permutation of the resolved Wave-3 FF shard ranges `rs`, every flip-flop
index `k < 11849` of `BioBdmaState` is covered by `rs`, and all sorted shard intervals are
strictly pairwise disjoint (ruling out duplicates). -/
theorem bioWave3_ff_shards_cover_and_disjoint :
    ∃ rs, bioFfShardRanges? = some rs ∧
      List.Perm (sortRanges rs) rs ∧
      (∀ k < 11849, ∃ r ∈ rs, r.1 ≤ k ∧ k < r.1 + r.2) ∧
      (∀ (i j : Nat) (hi : i < (sortRanges rs).length) (hj : j < (sortRanges rs).length),
        i < j → (sortRanges rs)[i].1 + (sortRanges rs)[i].2 ≤ (sortRanges rs)[j].1) := by
  have hChk := bioWave3_ff_shards_exact_partition.2.2.2.2
  unfold checkBioFfShardPartition at hChk
  cases hR : bioFfShardRanges? with
  | none => rw [hR] at hChk; exact absurd hChk (by decide)
  | some rs =>
    rw [hR] at hChk
    have hSz : BioBdmaState.qtype.size = 11849 := bioBdmaState_size
    rw [hSz] at hChk
    exact ⟨rs, rfl, checkExactIntervalPartition_sound hChk⟩

/-- **Kernel-Checked Wave-3 PO Shard Partition Theorem (`<= std3`):**
All `10` Wave-3 PO shards resolve cleanly into `BioBdmaOut` and form an exact pairwise-disjoint
partition of `[0, 1297)`. -/
theorem bioWave3_po_shards_exact_partition :
    bioWave3PoShards.size = 10 ∧
    bioWave3PoShards.foldl (fun acc s => acc + s.expectedPos) 0 = 1297 ∧
    checkBioPoShardPartition = true := by
  decide

/-- **Semantic `1,297`-PO Coverage, Permutation & Disjointness Corollary (`<= std3`):**
`sortRanges rs` is a permutation of the resolved Wave-3 PO shard ranges `rs`, every output bit
`k < 1297` of `BioBdmaOut` is covered by `rs`, and all sorted PO shard intervals are strictly
pairwise disjoint (ruling out duplicates). -/
theorem bioWave3_po_shards_cover_and_disjoint :
    ∃ rs, bioPoShardRanges? = some rs ∧
      List.Perm (sortRanges rs) rs ∧
      (∀ k < 1297, ∃ r ∈ rs, r.1 ≤ k ∧ k < r.1 + r.2) ∧
      (∀ (i j : Nat) (hi : i < (sortRanges rs).length) (hj : j < (sortRanges rs).length),
        i < j → (sortRanges rs)[i].1 + (sortRanges rs)[i].2 ≤ (sortRanges rs)[j].1) := by
  have hChk := bioWave3_po_shards_exact_partition.2.2
  unfold checkBioPoShardPartition at hChk
  cases hR : bioPoShardRanges? with
  | none => rw [hR] at hChk; exact absurd hChk (by decide)
  | some rs =>
    rw [hR] at hChk
    have hSz : BioBdmaOut.qtype.size = 1297 := by decide
    rw [hSz] at hChk
    exact ⟨rs, rfl, checkExactIntervalPartition_sound hChk⟩

/-- **Combined Wave-3 `47`-Shard & Cut/Tie-Off Symbolic Accounting (`<= std3`):**
Links all alignment & shard tables symbolically:
- `37` FF shards + `10` PO shards = `47` shards covering `BioBdmaState.qtype.size +
  BioBdmaOut.qtype.size = 13,146` miter outputs,
- `bridgeFuncTieOffTable` covers all `135` functional `peri_axi2ahb` constant tie-offs,
- `BioBdmaOut.qtype.size + bioGpioPuUndrivenCount + bioRamClkCutCount +
  bridgeFuncTieOffBitCount + bioBridgeNonFuncPinCount = 1,499` elaborated netlist POs,
- `BioClockTicks.qtype.size + bioFunctionalZeroTieCount` leaves exact `1,029` live functional/cut
  Gold PIs inside `BioBdmaSiliconWrapIn.qtype.size = 1,039`. -/
theorem bioWave3_total_accounting :
    bioWave3FfShards.size + bioWave3PoShards.size = 47 ∧
    BioBdmaState.qtype.size + BioBdmaOut.qtype.size = 13146 ∧
    bridgeFuncTieOffBitCount = 135 ∧
    BioBdmaOut.qtype.size + bioGpioPuUndrivenCount + bioRamClkCutCount +
      bridgeFuncTieOffBitCount + bioBridgeNonFuncPinCount = 1499 ∧
    BioClockTicks.qtype.size + 1029 + bioFunctionalZeroTieCount =
      BioBdmaSiliconWrapIn.qtype.size ∧
    isBridgeNonFuncPin "CLK" = true ∧
    isBridgeNonFuncPin "test_si12" = true ∧
    bridgeFuncTieOffTable.all (fun r => !isBridgeNonFuncPin r.1) = true := by
  decide

/-- Pure unit sanity checks on ascending/descending multi-bit range decomposition and `QType`
path-range resolution for S9's `4 × 64 = 256` `pcpi_mul.rd` cut flops (`<= std3`). -/
theorem bioWholeBlockAlign_pattern_sanity :
    decompBitsBothAll 5 [23, 21, 19] 4 = [[23, 22, 21, 19], [23, 21, 20, 19]] ∧
    decompBitsBothAll 4 [0, 3] 4 = [[0, 1, 2, 3]] ∧
    decompBitsBothAll 4 [24, 27] 4 = [[24, 25, 26, 27]] ∧
    (qtypePathRange? BioBdmaState.qtype ["cores", "0", "pcpi_mul", "rd"]).map Prod.snd = some 64 ∧
    (qtypePathRange? BioBdmaState.qtype ["cores", "1", "pcpi_mul", "rd"]).map Prod.snd = some 64 ∧
    (qtypePathRange? BioBdmaState.qtype ["cores", "2", "pcpi_mul", "rd"]).map Prod.snd = some 64 ∧
    (qtypePathRange? BioBdmaState.qtype ["cores", "3", "pcpi_mul", "rd"]).map Prod.snd =
      some 64 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
