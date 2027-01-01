/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Bao1xBioNetlist.BioNetlistLocate
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

/-!
# Baochip-1x BIO Gate-Level Netlist Front-End Elaboration (`BioElab`)

Tier-1 front-end driver for `bio-labeled-redacted.v` (`971` modules in file, `69,665` leaf
cells of `130` types under `bio_bdma`, `11,849` FF bits, `22` scan lock-up latches, `535` clock
gates, `4` `bioram1kx32` hard macros, and `1` `CM7AAB_DW_640` blackbox cut `peri_axi2ahb`):

1. **Raw Hierarchical Census (`computeRawBioCensus`):** parses `bio-labeled-redacted.v` via
   `Cec.Netlist.parseDesign` and computes exact module, leaf-cell, FF-bit, latch, ICG, blackbox,
   and syntax-feature counts without expanding composite wrappers.
2. **Design Classification & Flattening (`classifyBioDesign`, `flattenBioTop`,
   `flattenBioSubmodule`):** appends the `12` pure-Lean `bioCompositeWrapperModules` (expanding
   `SDFK*` and `MB2*`/`MB4*` banks into 1-bit primitives), optionally ties undriven submodule
   outputs (tracking every tied bit), and flattens via `Hier.flattenDesign`.
3. **Functional-Mode Harness, Cuts, Clocks & Resets (`buildBioTopHarness`, `elaborateBioTop`):**
   applies the BIO DFT/BIST tie list, maps the post-CTS `hclk` branches, cuts `peri_axi2ahb`
   (`CM7AAB_DW_640`) and the `4` `bioram1kx32` macros via `SiliconAlign.cutBlackboxes`, prunes
   dead scan lockup latches, and elaborates multi-clock `ElabNetlist` + `ClockDomain` audit.
4. **Per-Module Lowering Entry Point (`lowerBioSubmodule`):** lowers any named module from the
   preserved-hierarchy netlist (handling post-CTS clock/ICG ports and DFT ties) into the same
   `ElabNetlist` / `LoweredCircuit` / `LoweredDomainCircuit` / `AigerSeq` representation consumed
   by the main-chip CEC flow.
-/

set_option autoImplicit false

namespace Bao1xBioNetlist.BioElab

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Netlist.Hier
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
open BioNetlistLocate

public section

/-! ## 1. Canonical BIO Top-Module Name & Syntax/Hierarchy Census -/

/-- Exact mangled top-level module name in `bio-labeled-redacted.v`. -/
@[expose] def bioTopModName : String :=
  "bio_bdma_I_rbif_bioram1kx32_rbif_slave_AW_10_DW_32I_bio_gpio_ioif__" ++
  "I_apbs_apbif__PAW_12I_apbx_apbif__PAW_12" ++
  "I_apbs_imem_apbif__PAW_12I_apbx_imem_apbif__PAW_12" ++
  "I_apbs_fifo_apbif__PAW_12I_apbx_fifo_apbif__PAW_12" ++
  "I_axim_axiif__AW_32_DW_32_IDW_6" ++
  "I_ahbm_ahbif_master_AW_32_DW_32_IDW_4_UW_4"

/-- Syntax-feature census collected across all parsed modules in a `VerilogDesign`. -/
structure SyntaxFeatureCensus where
  moduleCount : Nat
  totalAssigns : Nat
  escapedIdentCount : Nat
  unconnectedPinCount : Nat
  constConnCount : Nat
  mb2InstCount : Nat
  mb4InstCount : Nat
  mbDoubleUnderscoreCount : Nat
  mbTripleUnderscoreCount : Nat
  blackboxAttrCount : Nat
  deriving Repr, Inhabited

/-- Exact hierarchical leaf census under a target root module (before wrapper expansion). -/
structure RawBioCensus where
  rootModule : String
  totalModulesInFile : Nat
  uninstantiatedModules : List String
  topPortCount : Nat
  topInputBits : Nat
  topOutputBits : Nat
  leafCellCount : Nat
  distinctLeafCellTypes : Nat
  leafHistogram : Array (String × Nat)
  unknownCellTypes : List String
  unusedLibCellTypes : List String
  ffBits : Nat
  latches : Nat
  clockGates : Nat
  ramMacros : Nat
  bridgeBlackboxes : Nat
  syntaxFeatures : SyntaxFeatureCensus
  deriving Repr, Inhabited

private def isEscapedIdent (s : String) : Bool :=
  s.startsWith "\\"

private partial def countExprFeatures : Expr → Nat × Nat
  | .const _ => (0, 1)
  | .ident s => (if isEscapedIdent s then 1 else 0, 0)
  | .bitSelect s _ => (if isEscapedIdent s then 1 else 0, 0)
  | .partSelect s _ _ => (if isEscapedIdent s then 1 else 0, 0)
  | .concat es =>
    es.foldl (fun (esc, cst) e =>
      let (e1, c1) := countExprFeatures e
      (esc + e1, cst + c1)) (0, 0)

/-- Scan all parsed module definitions in `design` (per-definition, file-wide counts — as
distinct from `RawBioCensus`'s flattened hierarchical counts under `rootModule`) for structural
Verilog syntax features. -/
def collectSyntaxFeatures (design : VerilogDesign) : SyntaxFeatureCensus := Id.run do
  let mut assigns := 0
  let mut escaped := 0
  let mut unconn := 0
  let mut constConns := 0
  let mut mb2 := 0
  let mut mb4 := 0
  let mut mbDouble := 0
  let mut mbTriple := 0
  let mut bbAttr := 0
  for m in design.modules do
    if m.isBlackbox then bbAttr := bbAttr + 1
    if isEscapedIdent m.name then escaped := escaped + 1
    for p in m.ports do
      if isEscapedIdent p then escaped := escaped + 1
    for d in m.decls do
      if isEscapedIdent d.name then escaped := escaped + 1
    assigns := assigns + m.assigns.length
    for a in m.assigns do
      let (e1, c1) := countExprFeatures a.lhs
      let (e2, c2) := countExprFeatures a.rhs
      escaped := escaped + e1 + e2
      constConns := constConns + c1 + c2
    for inst in m.insts do
      if isEscapedIdent inst.cellType then escaped := escaped + 1
      if isEscapedIdent inst.instName then escaped := escaped + 1
      let isMb2 := inst.cellType.startsWith "MB2"
      let isMb4 := inst.cellType.startsWith "MB4"
      if isMb2 then mb2 := mb2 + 1
      if isMb4 then mb4 := mb4 + 1
      if isMb2 || isMb4 then
        if (inst.instName.splitOn "___").length > 1 then
          mbTriple := mbTriple + 1
        else if (inst.instName.splitOn "__").length > 1 then
          mbDouble := mbDouble + 1
      for c in inst.conns do
        if isEscapedIdent c.port then escaped := escaped + 1
        match c.expr with
        | none => unconn := unconn + 1
        | some e =>
          let (e1, c1) := countExprFeatures e
          escaped := escaped + e1
          constConns := constConns + c1
  return
    { moduleCount := design.modules.length
    , totalAssigns := assigns
    , escapedIdentCount := escaped
    , unconnectedPinCount := unconn
    , constConnCount := constConns
    , mb2InstCount := mb2
    , mb4InstCount := mb4
    , mbDoubleUnderscoreCount := mbDouble
    , mbTripleUnderscoreCount := mbTriple
    , blackboxAttrCount := bbAttr }

private structure SubtreeCounts where
  cells : Std.HashMap String Nat := {}
  totalInsts : Nat := 0
  ffBits : Nat := 0
  latches : Nat := 0
  icgs : Nat := 0
  rams : Nat := 0
  bridges : Nat := 0

private def addCounts (a b : SubtreeCounts) : SubtreeCounts :=
  let merged := b.cells.fold (fun acc k v => acc.insert k (acc.getD k 0 + v)) a.cells
  { cells := merged
  , totalInsts := a.totalInsts + b.totalInsts
  , ffBits := a.ffBits + b.ffBits
  , latches := a.latches + b.latches
  , icgs := a.icgs + b.icgs
  , rams := a.rams + b.rams
  , bridges := a.bridges + b.bridges }

private partial def computeSubtreeCounts (modMap : Std.HashMap String NetlistModule)
    (primSet : Std.HashSet String)
    (memo : Std.HashMap String SubtreeCounts) (modName : String) :
    Except String (SubtreeCounts × Std.HashMap String SubtreeCounts) := do
  if let some c := memo.get? modName then
    return (c, memo)
  let some m := modMap.get? modName
    | .error s!"computeSubtreeCounts: module `{modName}` not found"
  let mut curMemo := memo
  let mut acc : SubtreeCounts := {}
  for inst in m.insts do
    if !primSet.contains inst.cellType && modMap.contains inst.cellType then
      let (childC, nextMemo) ← computeSubtreeCounts modMap primSet curMemo inst.cellType
      curMemo := nextMemo
      acc := addCounts acc childC
    else
      let ct := inst.cellType
      let prev := acc.cells.getD ct 0
      acc :=
        { cells := acc.cells.insert ct (prev + 1)
        , totalInsts := acc.totalInsts + 1
        , ffBits := acc.ffBits + bioRawCellFfBits ct
        , latches := acc.latches + (if bioRawCellIsLatch ct then 1 else 0)
        , icgs := acc.icgs + (if bioRawCellIsIcg ct then 1 else 0)
        , rams := acc.rams + (if ct == "bioram1kx32" then 1 else 0)
        , bridges := acc.bridges + (if ct == "CM7AAB_DW_640" then 1 else 0) }
  return (acc, curMemo.insert modName acc)

/-- Compute the exact raw hierarchical leaf census under `rootName` (before wrapper inlining). -/
def computeRawBioCensus (design : VerilogDesign)
    (rootName : String := bioTopModName) : Except String RawBioCensus := do
  let primSet : Std.HashSet String :=
    bioPrimitiveEntries.foldl (fun s (nm, _) => s.insert nm) {}
  let mut modMap : Std.HashMap String NetlistModule := {}
  let mut instCounts : Std.HashMap String Nat := {}
  for m in design.modules do
    if modMap.contains m.name then
      .error s!"duplicate module `{m.name}` in design"
    modMap := modMap.insert m.name m
  for m in design.modules do
    for inst in m.insts do
      if modMap.contains inst.cellType then
        instCounts := instCounts.insert inst.cellType (instCounts.getD inst.cellType 0 + 1)
  let uninst := design.modules.filter (fun m => instCounts.getD m.name 0 == 0) |>.map (·.name)
  let some topMod := modMap.get? rootName
    | .error s!"root module `{rootName}` not found in design"
  let dt := buildDeclTable topMod
  let mut inBits := 0
  let mut outBits := 0
  for p in topMod.ports do
    if let some d := dt.get? p then
      if d.dir == some .input then inBits := inBits + d.width
      else if d.dir == some .output then outBits := outBits + d.width
  let (sub, _) ← computeSubtreeCounts modMap primSet {} rootName
  let histArr := (sub.cells.toList.toArray).qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let knownSet : Std.HashSet String := bioLeafCellNames.foldl (fun s nm => s.insert nm) {}
  let mut unknown : Array String := #[]
  for (ct, _) in histArr do
    if !knownSet.contains ct then unknown := unknown.push ct
  let mut unused : Array String := #[]
  for nm in bioLeafCellNames do
    if !sub.cells.contains nm then unused := unused.push nm
  .ok
    { rootModule := rootName
    , totalModulesInFile := design.modules.length
    , uninstantiatedModules := uninst
    , topPortCount := topMod.ports.length
    , topInputBits := inBits
    , topOutputBits := outBits
    , leafCellCount := sub.totalInsts
    , distinctLeafCellTypes := histArr.size
    , leafHistogram := histArr
    , unknownCellTypes := unknown.toList
    , unusedLibCellTypes := unused.toList
    , ffBits := sub.ffBits
    , latches := sub.latches
    , clockGates := sub.icgs
    , ramMacros := sub.rams
    , bridgeBlackboxes := sub.bridges
    , syntaxFeatures := collectSyntaxFeatures design }

/-! ## 2. Classification, Undriven-Output Inspection & Hierarchical Flattening -/

private partial def collectExprNetBits (dt : NetDeclTable)
    (e : Expr) (acc : Std.HashSet NetBit) : Std.HashSet NetBit :=
  match e with
  | .const _ => acc
  | .bitSelect nm idx => acc.insert { name := nm, bit := idx }
  | .ident nm =>
    match dt.get? nm with
    | some d => d.indices.foldl (fun s b => s.insert { name := nm, bit := b }) acc
    | none => acc.insert { name := nm, bit := 0 }
  | .partSelect nm msb lsb =>
    let lo := min msb lsb
    let hi := max msb lsb
    (List.range (hi - lo + 1)).foldl (fun s k => s.insert { name := nm, bit := lo + k }) acc
  | .concat es => es.foldl (fun s sub => collectExprNetBits dt sub s) acc

/-- Diagnostic count + repair for undriven module output bits (mirroring `LiveWholeChip`).
Returns `(repairedModules, totalUndrivenOutputBits, exampleList)`. -/
def tieUndrivenBioModOutputs (mods : List NetlistModule) :
    List NetlistModule × Nat × List (String × String × Nat) := Id.run do
  let mut outPinsByCell : Std.HashMap String (List String) := {}
  for (nm, k) in bioPrimitiveEntries do
    let pins := match k with
      | .comb c => c.outputs.map Prod.fst
      | .dff d => d.lanes.foldl (fun ps ln =>
          match ln.qnPin with | some qn => ln.qPin :: qn :: ps | none => ln.qPin :: ps) []
      | .icg g => [g.gclkPin]
      | .latch l => match l.qnPin with | some qn => [l.qPin, qn] | none => [l.qPin]
      | .blackbox bb => bb.ports.filter (fun p => p.dir == .output) |>.map (·.name)
    outPinsByCell := outPinsByCell.insert nm pins
  let mut outPortsByMod : Std.HashMap String (Std.HashSet String) := {}
  for m in mods do
    let dt := buildDeclTable m
    let mut s : Std.HashSet String := {}
    for p in m.ports do
      if (dt.get? p).bind (·.dir) == some .output then s := s.insert p
    outPortsByMod := outPortsByMod.insert m.name s
  let mut res : Array NetlistModule := Array.mkEmpty mods.length
  let mut undrivenCount := 0
  let mut examples : Array (String × String × Nat) := #[]
  for m in mods do
    if m.isBlackbox then
      res := res.push m
      continue
    let dt := buildDeclTable m
    let mut driven : Std.HashSet NetBit := {}
    for a in m.assigns do
      driven := collectExprNetBits dt a.lhs driven
    for inst in m.insts do
      match outPinsByCell.get? inst.cellType with
      | some pins =>
        for cn in inst.conns do
          if pins.contains cn.port then
            if let some e := cn.expr then driven := collectExprNetBits dt e driven
      | none =>
        let subOuts := outPortsByMod.getD inst.cellType {}
        for cn in inst.conns do
          if subOuts.contains cn.port then
            if let some e := cn.expr then driven := collectExprNetBits dt e driven
    let mut extraAssigns : Array AssignStmt := #[]
    for p in m.ports do
      if let some d := dt.get? p then
        if d.dir == some .output then
          for b in d.indices do
            if !driven.contains { name := d.name, bit := b } then
              undrivenCount := undrivenCount + 1
              if examples.size < 25 then
                examples := examples.push (m.name, d.name, b)
              let lhs : Expr :=
                if d.range.isSome then .bitSelect d.name b else .ident d.name
              extraAssigns := extraAssigns.push { lhs := lhs, rhs := .const [false] }
    res := res.push { m with assigns := m.assigns ++ extraAssigns.toList }
  return (res.toList, undrivenCount, examples.toList)

/-- Classify every module in `rawDesign ++ bioCompositeWrapperModules` against `bioCellLib`.
Returns `(classifiedDesign, tiedUndrivenOutBits, undrivenExamples)`. -/
def classifyBioDesign (rawDesign : VerilogDesign) (tieUndriven : Bool := true) :
    Except String (Array NetModule × Nat × List (String × String × Nat)) := do
  let combined0 := rawDesign.modules ++ bioCompositeWrapperModules
  let (combined, tiedCnt, examples) :=
    if tieUndriven then tieUndrivenBioModOutputs combined0
    else (combined0, 0, [])
  let cmap : Std.HashMap String CellKind :=
    bioPrimitiveEntries.foldl (fun m (nm, k) => m.insert nm k) {}
  let mut modNames : Std.HashSet String := {}
  for m in combined do
    if modNames.contains m.name then
      .error s!"classifyBioDesign: duplicate module `{m.name}`"
    modNames := modNames.insert m.name
  let mut out : Array NetModule := Array.mkEmpty combined.length
  for hm in combined do
    let mut leaves : Array CellInst := #[]
    let mut subs : Array CellInst := #[]
    let mut classified : Array HierInst := #[]
    for inst in hm.insts do
      match cmap.get? inst.cellType with
      | some k =>
        leaves := leaves.push inst
        classified := classified.push (.leaf inst k)
      | none =>
        if modNames.contains inst.cellType then
          subs := subs.push inst
          classified := classified.push (.submod inst)
        else
          .error s!"classifyBioDesign: unknown cell/submodule `{inst.cellType}` in `{hm.name}` \
(`{inst.instName}`)"
    out := out.push
      { raw := hm
      , leafInsts := leaves.toList
      , subInsts := subs.toList
      , classifiedInsts := classified.toList }
  .ok (out, tiedCnt, examples)

/-- Flatten any named module `modName` from an already-classified BIO design into a flat
`NetlistModule` + `CellLib` using `Hier.flattenDesign`. -/
def flattenBioModule (design : Array NetModule) (modName : String := bioTopModName) :
    Except String (NetlistModule × CellLib) :=
  Hier.flattenDesign design modName bioCellLib {}

/-- Read, SHA-256-verify (when `checkSha = true`), and parse `bio-labeled-redacted.v` via S0's
fail-closed `BioNetlistLocate.readBioNetlist`. -/
def loadAndParseBioNetlist (checkSha : Bool := true) : IO VerilogDesign := do
  let bytes ← BioNetlistLocate.readBioNetlist checkSha
  IO.ofExcept (parseDesign (String.fromUTF8! bytes))

/-- Read `/proc/self/status` `VmHWM` (peak resident set size in KiB) on Linux, if available. -/
def readPeakRssKb : IO (Option Nat) := do
  let p : System.FilePath := "/proc/self/status"
  if !(← p.pathExists) then return none
  let txt ← IO.FS.readFile p
  for line in txt.splitOn "\n" do
    if line.startsWith "VmHWM:" then
      let parts := (line.splitOn " ").filter (fun s => !s.isEmpty)
      for tok in parts.drop 1 do
        if let some n := tok.toNat? then
          return some n
  return none

/-! ## 3. Shared Harness Builder, ICG Driver Rebuild & M3 Whole-Block Analysis -/

/-- Post-CTS top-level clock-tree ports on `bio_bdma` that belong to the merged `hclk` domain. -/
@[expose] def bioTopHclkCtsPorts : List String :=
  [ "clock_opt_cts_func1_ZCTSNET_7"
  , "clock_opt_cts_func1_ctosc_gls_5" ]

/-- Predicate recognizing `rbif_bioram1kx32_*` RAM BIST input ports (excluding `ramtrm` when
`includeRamtrm = false`, since `ramtrm` passes through to `bioram1kx32` trim pins even when
`cmbist = 0`). -/
def isBioRbifBistInput (includeRamtrm : Bool) (p : String) : Bool :=
  p.startsWith "rbif_bioram1kx32_" &&
    (p.endsWith "__ramclk" || p.endsWith "__ramcen" || p.endsWith "__ramaddr" ||
     p.endsWith "__ramwen" || p.endsWith "__ramgwen" || p.endsWith "__ramwdata" ||
     (includeRamtrm && p.endsWith "__ramtrm"))

/-- Configuration for building a functional-mode Verilog harness around a BIO module (either
whole-block `bio_bdma` or an individual submodule). -/
structure SubmoduleHarnessCfg where
  /-- Tie standard DFT inputs (`test_se`, `test_si*`, `ScanCompression_mode_in`,
  `Internal_scan_in`, `cmatpg`, `cmbist`, `cts0`, `cts1`) to constant `0`. -/
  tieDftZero : Bool := true
  /-- Exclude `test_so*` scan outputs (leave open in harness). -/
  dropScanOuts : Bool := true
  /-- Explicit extra input ports to tie to constant `0` (e.g. `sramtrm`, `rbif_*`). -/
  extraZeroTies : List String := []
  /-- Explicit port aliases `(submodPort, harnessPort)` (e.g. post-CTS clock branches). -/
  portAliases : List (String × String) := []
  /-- If `some clkPort`, automatically alias any `clock_opt_cts_func1_*` input port not
  already listed in `portAliases` to `clkPort`. -/
  autoAliasCtsTo? : Option String := none
  /-- Allow multiple `(rootClock, clkPol)` domains (`elaborateModuleMultiClock` +
  `ticksToEnables`); if `false`, enforce strict single clock domain (`elaborateModule`). -/
  multiClock : Bool := false
  /-- Rebuild combinational `Q = CP & (en_active | TE)` ICG output drivers after elaboration
  (default `true` so non-flop ICG sinks such as `bioram1kx32.clk` or submodule outputs preserve
  exact clock gating; setting `false` fails closed if any ICG output reaches a non-flop sink). -/
  rebuildIcg : Bool := true
  deriving Repr, Inhabited

/-- Canonical functional-mode harness configuration for whole-block `bio_bdma`:
- Ties `test_se`, `test_si*` (77), `ScanCompression_mode_in`, `Internal_scan_in`, `cmatpg`,
  `cmbist`, `sramtrm`, and unused `rbif_*` BIST inputs (optionally incl. `ramtrm`) to `0`.
- Maps the `2` post-CTS `hclk` branches (`ZCTSNET_7`, `ctosc_gls_5`) to `hclk` when
  `aliasCtsHclk = true`.
- Leaves all `67` `test_so*` scan outputs unconnected. -/
def bioTopHarnessCfg (rawMod : NetlistModule) (aliasCtsHclk : Bool := true)
    (tieRbifBistInputs : Bool := true) (tieRamtrm : Bool := false) : SubmoduleHarnessCfg :=
  let extraZeros := rawMod.ports.filter fun p =>
    p == "sramtrm" || (tieRbifBistInputs && isBioRbifBistInput tieRamtrm p)
  let aliases :=
    if aliasCtsHclk then bioTopHclkCtsPorts.map (fun p => (p, "hclk")) else []
  { tieDftZero := true
  , dropScanOuts := true
  , extraZeroTies := extraZeros
  , portAliases := aliases
  , autoAliasCtsTo? := none
  , multiClock := true
  , rebuildIcg := true }

/-- Format a Verilog identifier for emission, appending the IEEE 1364-2005 §3.7.1 terminating
whitespace on escaped identifiers (`\... `). -/
private def fmtVerilogIdent (s : String) : String :=
  if s.startsWith "\\" then s ++ " " else s

/-- Build a structural Verilog harness module wrapping `targetMod` under `cfg`.
Validates `portAliases` and `autoAliasCtsTo?` up front so typos, non-input targets, tied-zero
targets, and bit-width mismatches fail closed immediately. -/
def buildModuleHarness (targetMod : NetlistModule) (harnessName : String)
    (cfg : SubmoduleHarnessCfg) : Except String String := do
  let dt := buildDeclTable targetMod
  let mut aliasMap : Std.HashMap String String := {}
  for (src, dst) in cfg.portAliases do
    if aliasMap.contains src then
      .error s!"buildModuleHarness: duplicate portAlias source `{src}` on `{targetMod.name}`"
    aliasMap := aliasMap.insert src dst
  let extraZeroSet : Std.HashSet String :=
    cfg.extraZeroTies.foldl (fun s p => s.insert p) {}
  let isTiedZero (p : String) (d : NetDecl) : Bool :=
    d.dir == some .input && !aliasMap.contains p &&
      ((cfg.tieDftZero && isFunctionalZeroTiePort p) || extraZeroSet.contains p)
  let validateAliasTarget (src : String) (srcDecl : NetDecl) (dst : String) :
      Except String Unit := do
    if srcDecl.dir != some .input then
      .error s!"buildModuleHarness: alias source `{src}` in `{targetMod.name}` is not an input"
    let some dstDecl := dt.get? dst
      | .error s!"buildModuleHarness: alias target `{dst}` (for `{src}`) not found in \
`{targetMod.name}`"
    if dstDecl.dir != some .input then
      .error s!"buildModuleHarness: alias target `{dst}` (for `{src}`) in `{targetMod.name}` \
is not an input port"
    if isTiedZero dst dstDecl then
      .error s!"buildModuleHarness: alias target `{dst}` (for `{src}`) in `{targetMod.name}` \
is tied to constant 0"
    if dstDecl.width != srcDecl.width then
      .error s!"buildModuleHarness: alias width mismatch `{src}` ({srcDecl.width}) -> \
`{dst}` ({dstDecl.width}) in `{targetMod.name}`"
  for (src, dst) in cfg.portAliases do
    let some srcDecl := dt.get? src
      | .error s!"buildModuleHarness: alias source `{src}` not found in `{targetMod.name}`"
    validateAliasTarget src srcDecl dst
  if let some ctsDst := cfg.autoAliasCtsTo? then
    let some dstDecl := dt.get? ctsDst
      | .error s!"buildModuleHarness: autoAliasCtsTo? target `{ctsDst}` not found in \
`{targetMod.name}`"
    if dstDecl.dir != some .input then
      .error s!"buildModuleHarness: autoAliasCtsTo? target `{ctsDst}` in `{targetMod.name}` \
is not an input port"
    if isTiedZero ctsDst dstDecl then
      .error s!"buildModuleHarness: autoAliasCtsTo? target `{ctsDst}` in `{targetMod.name}` \
is tied to constant 0"
    if dstDecl.width != 1 then
      .error s!"buildModuleHarness: autoAliasCtsTo? target `{ctsDst}` in `{targetMod.name}` \
has width {dstDecl.width} != 1"
  let mut hdrPorts : Array String := #[]
  let mut declLines : Array String := #[]
  let mut connItems : Array String := #[]
  for p in targetMod.ports do
    let some d := dt.get? p
      | .error s!"buildModuleHarness: port `{p}` missing declaration in `{targetMod.name}`"
    let rngStr := match d.range with | some r => s!"[{r.msb}:{r.lsb}] " | none => ""
    let pFmt := fmtVerilogIdent p
    if d.dir == some .input && aliasMap.contains p then
      let dst := aliasMap.getD p p
      connItems := connItems.push s!".{pFmt}({fmtVerilogIdent dst})"
    else if cfg.tieDftZero && d.dir == some .input && isFunctionalZeroTiePort p then
      connItems := connItems.push s!".{pFmt}({d.width}'h0)"
    else if d.dir == some .input && extraZeroSet.contains p then
      connItems := connItems.push s!".{pFmt}({d.width}'h0)"
    else if d.dir == some .input && p.startsWith "clock_opt_cts_func1_" &&
        cfg.autoAliasCtsTo?.isSome then
      let dst := cfg.autoAliasCtsTo?.getD p
      if d.width != 1 then
        .error s!"buildModuleHarness: CTS port `{p}` width {d.width} != 1 in `{targetMod.name}`"
      connItems := connItems.push s!".{pFmt}({fmtVerilogIdent dst})"
    else if cfg.dropScanOuts && d.dir == some .output && isScanOutPort p then
      connItems := connItems.push s!".{pFmt}()"
    else
      hdrPorts := hdrPorts.push pFmt
      let dirStr ← match d.dir with
        | some .input => .ok "input"
        | some .output => .ok "output"
        | _ => .error s!"buildModuleHarness: unsupported direction on `{p}`"
      declLines := declLines.push s!"  {dirStr} {rngStr}{pFmt};"
      connItems := connItems.push s!".{pFmt}({pFmt})"
  let verilog :=
    s!"module {fmtVerilogIdent harnessName} ({", ".intercalate hdrPorts.toList});\n" ++
    "\n".intercalate declLines.toList ++ "\n" ++
    s!"  {fmtVerilogIdent targetMod.name} u ({", ".intercalate connItems.toList});\nendmodule\n"
  .ok verilog

/-- Library-driven pin signals extracted for one `.icg` cell instance (respecting `IcgCellSpec`
pin names, enable polarity, optional `tePin`, and general structural pin expressions). -/
private structure BioIcgConn where
  instName : String
  cp : Signal
  en : Signal
  enActive : Bool
  te? : Option Signal
  q : Signal
  deriving Inhabited

private def extractBioIcgConns (m : NetlistModule) (lib : CellLib) :
    Except String (List BioIcgConn) := do
  let decls := buildDeclTable m
  let mut out : Array BioIcgConn := #[]
  for ci in m.insts do
    match lib.lookup ci.cellType with
    | some (.icg spec) =>
      let cp ← requirePortSignal decls ci.instName ci.conns spec.clkPin
      let en ← requirePortSignal decls ci.instName ci.conns spec.enPin
      let te? ← match spec.tePin with
        | some tp => findPortSignal? decls ci.conns tp
        | none => .ok none
      match ← findPortSignal? decls ci.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"extractBioIcgConns: ICG `{ci.instName}` output `.{spec.gclkPin}` cannot be const"
      | some qSig =>
        out := out.push
          { instName := ci.instName, cp := cp, en := en
          , enActive := spec.enPol.activeBool, te? := te?, q := qSig }
    | _ => pure ()
  .ok out.toList

/-- Fail-closed check used when `rebuildIcg = false`: rejects any module where an `.icg` cell's
`gclk` output reaches a module primary output (including cut blackbox inputs `bb_in__*`) or a
flip-flop non-clock pin (`D`/`EN`/`RST`/`SET`/`SE`/`SI`), preventing silent dropping of
`(E | TE)` gating. -/
private def checkNoNonFlopIcgSink (m : NetlistModule) (lib : CellLib)
    (icgs : List BioIcgConn) : Except String Unit := do
  if icgs.isEmpty then return ()
  let decls := buildDeclTable m
  let mut outPortBits : Std.HashSet NetBit := {}
  for p in m.ports do
    if let some d := decls.get? p then
      if d.dir == some .output then
        for b in d.indices do
          outPortBits := outPortBits.insert { name := p, bit := if d.range.isSome then b else 0 }
  let mut fwd : Std.HashMap NetBit (Array NetBit) := {}
  let addEdge (mp : Std.HashMap NetBit (Array NetBit)) (src dst : NetBit) :
      Std.HashMap NetBit (Array NetBit) :=
    mp.insert src (mp.getD src #[] |>.push dst)
  for a in m.assigns do
    let ls ← flattenExpr decls a.lhs
    let rs ← flattenExpr decls a.rhs
    for (l, r) in ls.zip rs do
      if let (.net lnb, .net rnb) := (l, r) then fwd := addEdge fwd rnb lnb
  let mut badSinkBits : Std.HashSet NetBit := outPortBits
  let collectPinBits (conns : List PortConn) (pin : String) : Except String (Array NetBit) := do
    match (conns.find? (·.port == pin)).bind (·.expr) with
    | none => .ok #[]
    | some e =>
      let mut arr : Array NetBit := #[]
      for s in ← flattenExpr decls e do
        if let .net nb := s then arr := arr.push nb
      .ok arr
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.comb spec) =>
      let mut ins : Array NetBit := #[]
      for p in spec.inputs do ins := ins ++ (← collectPinBits inst.conns p)
      let mut outs : Array NetBit := #[]
      for (op, _) in spec.outputs do outs := outs ++ (← collectPinBits inst.conns op)
      for iNb in ins do for oNb in outs do fwd := addEdge fwd iNb oNb
    | some (.latch spec) =>
      let mut ins := (← collectPinBits inst.conns spec.dPin) ++
        (← collectPinBits inst.conns spec.enPin)
      let mut outs := ← collectPinBits inst.conns spec.qPin
      if let some qnp := spec.qnPin then outs := outs ++ (← collectPinBits inst.conns qnp)
      for iNb in ins do for oNb in outs do fwd := addEdge fwd iNb oNb
    | some (.icg spec) =>
      let enBits ← collectPinBits inst.conns spec.enPin
      for nb in enBits do badSinkBits := badSinkBits.insert nb
      if let some tp := spec.tePin then
        for nb in ← collectPinBits inst.conns tp do badSinkBits := badSinkBits.insert nb
      let cpBits ← collectPinBits inst.conns spec.clkPin
      let qBits ← collectPinBits inst.conns spec.gclkPin
      for cNb in cpBits do for qNb in qBits do fwd := addEdge fwd cNb qNb
    | some (.dff spec) =>
      for lane in spec.lanes do
        for nb in ← collectPinBits inst.conns lane.dPin do badSinkBits := badSinkBits.insert nb
        if let some es := lane.en then
          for nb in ← collectPinBits inst.conns es.pin do badSinkBits := badSinkBits.insert nb
        if let some rp := lane.rst.pin then
          for nb in ← collectPinBits inst.conns rp do badSinkBits := badSinkBits.insert nb
        if let some pp := lane.preset.pin then
          for nb in ← collectPinBits inst.conns pp do badSinkBits := badSinkBits.insert nb
        if let some sc := lane.scan then
          for nb in ← collectPinBits inst.conns sc.sePin do badSinkBits := badSinkBits.insert nb
          for nb in ← collectPinBits inst.conns sc.siPin do badSinkBits := badSinkBits.insert nb
    | some (.blackbox spec) =>
      for bp in spec.ports do
        if bp.dir == .input then
          for nb in ← collectPinBits inst.conns bp.name do badSinkBits := badSinkBits.insert nb
    | none => pure ()
  let mut stack : Array NetBit := #[]
  for icg in icgs do
    if let .net qNb := icg.q then stack := stack.push qNb
  let mut visited : Std.HashSet NetBit := {}
  while !stack.isEmpty do
    let nb := stack.back!; stack := stack.pop
    if visited.contains nb then continue
    visited := visited.insert nb
    if badSinkBits.contains nb then
      .error s!"lowerBioSubmodule: ICG gated clock reaches non-flop/output sink \
`{nb.name}[{nb.bit}]` with rebuildIcg=false; set rebuildIcg := true"
    for nxt in fwd.getD nb #[] do
      if !visited.contains nxt then stack := stack.push nxt
  .ok ()

private def injectBioIcgProbes (cutMod : NetlistModule) (icgs : List BioIcgConn) :
    NetlistModule × Nat := Id.run do
  let sigToExpr : Signal → Expr
    | .const b => .const [b]
    | .net nb => .bitSelect nb.name nb.bit
  let mut probePorts : Array String := Array.mkEmpty (4 * icgs.length)
  let mut probeDecls : Array NetDecl := Array.mkEmpty (4 * icgs.length)
  let mut probeAssigns : Array AssignStmt := Array.mkEmpty (4 * icgs.length)
  let mut idx := 0
  for icg in icgs do
    let teSig := icg.te?.getD (.const false)
    for (tag, s) in [("cp", icg.cp), ("e", icg.en), ("te", teSig), ("q", icg.q)] do
      let pname := s!"__bio_icg_probe_{idx}_{tag}"
      probePorts := probePorts.push pname
      probeDecls := probeDecls.push { name := pname, dir := some .output, range := none }
      probeAssigns := probeAssigns.push { lhs := .ident pname, rhs := sigToExpr s }
    idx := idx + 1
  let probeMod : NetlistModule :=
    { cutMod with ports := cutMod.ports ++ probePorts.toList
                , decls := cutMod.decls ++ probeDecls.toList
                , assigns := cutMod.assigns ++ probeAssigns.toList }
  return (probeMod, probePorts.size)

private def remapNetId (remap : Array (Option NetId)) (id : NetId) : Except String NetId :=
  match remap[id]? with
  | some (some nid) => .ok nid
  | _ => .error s!"compactDropNetIds: reference to dropped probe NetId {id}"

private def remapNetSig (remap : Array (Option NetId)) : NetSig → Except String NetSig
  | .const b => .ok (.const b)
  | .net id => do .ok (.net (← remapNetId remap id))

private def remapCombNetExpr (remap : Array (Option NetId)) :
    CombNetExpr → Except String CombNetExpr
  | .const b => .ok (.const b)
  | .net id => do .ok (.net (← remapNetId remap id))
  | .not e => do .ok (.not (← remapCombNetExpr remap e))
  | .and a b => do .ok (.and (← remapCombNetExpr remap a) (← remapCombNetExpr remap b))
  | .or a b => do .ok (.or (← remapCombNetExpr remap a) (← remapCombNetExpr remap b))
  | .xor a b => do .ok (.xor (← remapCombNetExpr remap a) (← remapCombNetExpr remap b))
  | .ite c t f => do
    .ok (.ite (← remapCombNetExpr remap c) (← remapCombNetExpr remap t)
      (← remapCombNetExpr remap f))

/-- Compact `nl` by removing every `NetId` in `dropped` and densely renumbering all surviving
nets to `0 .. newNumNets - 1`, ensuring zero floating probe `NetId`s remain. -/
private def compactDropNetIds (nl : ElabNetlist) (dropped : Std.HashSet NetId) :
    Except String ElabNetlist := do
  let mut remap : Array (Option NetId) := Array.mkEmpty nl.numNets
  let mut nextId : NetId := 0
  for id in [0:nl.numNets] do
    if dropped.contains id then
      remap := remap.push none
    else
      remap := remap.push (some nextId)
      nextId := nextId + 1
  let piIds ← nl.piIds.mapM (remapNetId remap)
  let poSigs ← nl.poSigs.mapM (remapNetSig remap)
  let flops ← nl.flops.mapM fun f => do
    let qId ← remapNetId remap f.qId
    let dSig ← remapNetSig remap f.dSig
    let rootClock ← remapNetSig remap f.rootClock
    let enConds ← f.enConds.mapM fun ec => do
      let enSig ← remapNetSig remap ec.enSig
      let teSig? ← match ec.teSig? with
        | none => .ok none
        | some ts => do .ok (some (← remapNetSig remap ts))
      .ok { ec with enSig := enSig, teSig? := teSig? }
    let rstSig? ← match f.rst.sig? with
      | none => .ok none
      | some rs => do .ok (some (← remapNetSig remap rs))
    let setSig? ← match f.rst.setSig? with
      | none => .ok none
      | some ss => do .ok (some (← remapNetSig remap ss))
    .ok
      { f with
        qId := qId, dSig := dSig, rootClock := rootClock, enConds := enConds
      , rst := { f.rst with sig? := rstSig?, setSig? := setSig? } }
  let drivers ← nl.drivers.mapM fun d => do
    let outId ← remapNetId remap d.outId
    let expr ← remapCombNetExpr remap d.expr
    .ok { outId := outId, expr := expr }
  .ok
    { nl with
      numNets := nextId
    , piIds := piIds
    , poSigs := poSigs
    , flops := flops
    , drivers := drivers }

private def rebuildBioIcgDrivers (nlProbe : ElabNetlist) (icgs : List BioIcgConn)
    (nProbePorts : Nat) : Except String ElabNetlist := do
  let numRealPo := nlProbe.poSigs.size - nProbePorts
  let realPoSigs := nlProbe.poSigs.extract 0 numRealPo
  let probeSigs := nlProbe.poSigs.extract numRealPo nlProbe.poSigs.size
  let mut probeOutIds : Std.HashSet NetId := {}
  for s in probeSigs do for d in s.deps do probeOutIds := probeOutIds.insert d
  let drvByOut : Std.HashMap NetId CombNetDriver :=
    nlProbe.drivers.foldl (fun m d => m.insert d.outId d) {}
  let resolveProbe (pIdx : Nat) : Except String NetSig := do
    match probeSigs[pIdx]? with
    | some (.const b) => .ok (.const b)
    | some (.net id) =>
      match drvByOut.get? id with
      | some d => match d.expr with
        | .const b => .ok (.const b)
        | .net x => .ok (.net x)
        | e => .error s!"rebuildBioIcgDrivers: unexpected probe expr {repr e}"
      | none => .error s!"rebuildBioIcgDrivers: missing probe drv {id}"
    | none => .error s!"rebuildBioIcgDrivers: missing probe sig {pIdx}"
  let icgArr := icgs.toArray
  let mut icgQIds : Std.HashSet NetId := {}
  for k in [:icgArr.size] do
    if let .net qId ← resolveProbe (4 * k + 3) then
      icgQIds := icgQIds.insert qId
  let keptDrvs := nlProbe.drivers.filter fun d =>
    !probeOutIds.contains d.outId && !icgQIds.contains d.outId
  let mut existingOutIds : Std.HashSet NetId := keptDrvs.foldl (fun s d => s.insert d.outId) {}
  let mut extraDrvs : Array CombNetDriver := Array.mkEmpty icgArr.size
  for k in [:icgArr.size] do
    let icg := icgArr[k]!
    let cpNs ← resolveProbe (4 * k + 0)
    let eNs  ← resolveProbe (4 * k + 1)
    let teNs ← resolveProbe (4 * k + 2)
    let qNs  ← resolveProbe (4 * k + 3)
    match qNs with
    | .net qId =>
      if !existingOutIds.contains qId then
        existingOutIds := existingOutIds.insert qId
        let enExpr :=
          let raw := SiliconAlign.netSigToCombExpr eNs
          if icg.enActive then raw else .not raw
        let gateEn :=
          match icg.te? with
          | none => enExpr
          | some _ => CombNetExpr.or enExpr (SiliconAlign.netSigToCombExpr teNs)
        let qExpr := CombNetExpr.and (SiliconAlign.netSigToCombExpr cpNs) gateEn
        extraDrvs := extraDrvs.push { outId := qId, expr := qExpr }
    | _ => pure ()
  let sortedDrvs ← SiliconAlign.topoSortDrivers (keptDrvs ++ extraDrvs.toList)
  let uncompacted : ElabNetlist :=
    { nlProbe with poSigs := realPoSigs, drivers := sortedDrvs }
  compactDropNetIds uncompacted probeOutIds

/-! ## 4. M4 Per-Module Lowering Representation & Entry Point -/

/-- Complete lowered sequential representation of any BIO module (whole-block or submodule),
producing the exact `ElabNetlist`, `ClockTraceReport`, `Aig`, `AigerSeq`, MSB port-bit keys,
and canonical register keys consumed by the main-chip CEC flow. -/
structure LoweredBioModule where
  moduleName : String
  harnessName : String
  multiClock : Bool
  flatMod : NetlistModule
  cutMod : NetlistModule
  cutPorts : List CutBlackboxPort
  elabBase : ElabNetlist
  elabNet : ElabNetlist
  report : ClockTraceReport
  domains : Array ClockDomain
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32
  aigerSeq : AigerSeq
  /-- Primary input bit keys of `elabBase` (MSB-first per Verilog port; excludes prepended
  multi-clock tick PIs — use `aigerPiBitKeysMsb` to index `aigerSeq.I` directly). -/
  piBitKeysMsb : Array (String × Nat)
  /-- Complete primary input bit keys indexing `aigerSeq.I` (`0 .. aigerSeq.I - 1`): when
  `multiClock = true`, prepends `("__tick_0", 0) .. ("__tick_{k-1}", 0)` in front of
  `piBitKeysMsb`; when `multiClock = false`, identical to `piBitKeysMsb`. -/
  aigerPiBitKeysMsb : Array (String × Nat)
  poBitKeysMsb : Array (String × Nat)
  flopRegKeys : Array String

namespace LoweredBioModule

/-- View a single-clock `LoweredBioModule` as a `Cec.Netlist.LoweredCircuit`. -/
def toLoweredCircuit (m : LoweredBioModule) : LoweredCircuit :=
  { elabNet := m.elabNet
  , trace := m.report
  , aig := m.aig
  , nextLits := m.nextLits
  , outLits := m.outLits }

/-- View as a `Cec.Seq.SeqCircuit` (matching `LoweredCircuit.toSeqCircuit`). -/
def toSeqCircuit (m : LoweredBioModule) : SeqCircuit :=
  m.toLoweredCircuit.toSeqCircuit

/-- Number of physical 1-bit flip-flops in the lowered module. -/
def flopCount (m : LoweredBioModule) : Nat := m.elabNet.flops.size

/-- Number of primary input bits (including domain ticks when `multiClock = true`). -/
def piBitCount (m : LoweredBioModule) : Nat := m.elabNet.piIds.size

/-- Number of primary output bits (including cut blackbox inputs). -/
def poBitCount (m : LoweredBioModule) : Nat := m.elabNet.poSigs.size

end LoweredBioModule

/-- Lower any named module `modName` from an already-parsed & classified BIO design under `cfg`
into a `LoweredBioModule` (producing the same `ElabNetlist` + `AigerSeq` representation consumed
by the main-chip CEC pipeline, with `fastCheckElabWf` verified). -/
def lowerBioSubmoduleFromDesign (rawDesign : VerilogDesign) (classified : Array NetModule)
    (modName : String) (cfg : SubmoduleHarnessCfg := {}) : Except String LoweredBioModule := do
  let some rawMod := rawDesign.findModule? modName
    | .error s!"lowerBioSubmodule: module `{modName}` not found in design"
  let harnessName := s!"H_{sanitizeIdent modName}"
  let harnessVerilog ← buildModuleHarness rawMod harnessName cfg
  let designH ← appendHarnessToDesign classified bioCellLib harnessVerilog
  let (flatMod, flatLib) ← Hier.flattenDesign designH harnessName bioCellLib {}
  let (cutMod, cutPorts) ← cutBlackboxes flatMod flatLib
  let icgs ← extractBioIcgConns cutMod flatLib
  let (nlBase, report) ←
    if cfg.rebuildIcg && !icgs.isEmpty then
      let (probeMod, nProbe) := injectBioIcgProbes cutMod icgs
      let (nlProbe, rep) ←
        if cfg.multiClock then elaborateModuleMultiClock probeMod flatLib false
        else elaborateModule probeMod flatLib
      let nlB ← rebuildBioIcgDrivers nlProbe icgs nProbe
      if !SiliconAlign.fastCheckElabWf nlB then
        .error s!"lowerBioSubmodule: fastCheckElabWf failed on nlBase of `{modName}`"
      if !checkAllNetsDrivenFast nlB then
        .error s!"lowerBioSubmodule: checkAllNetsDrivenFast failed on nlBase of `{modName}`"
      .ok (nlB, rep)
    else
      if !cfg.rebuildIcg then
        checkNoNonFlopIcgSink cutMod flatLib icgs
      if cfg.multiClock then elaborateModuleMultiClock cutMod flatLib false
      else elaborateModule cutMod flatLib
  let domains := nlBase.clockDomains
  let nlFinal :=
    if cfg.multiClock then ticksToEnables nlBase domains else nlBase
  if !SiliconAlign.fastCheckElabWf nlFinal then
    .error s!"lowerBioSubmodule: fastCheckElabWf failed on final ElabNetlist of `{modName}`"
  if !checkAllNetsDrivenFast nlFinal then
    .error s!"lowerBioSubmodule: checkAllNetsDrivenFast failed on final ElabNetlist of `{modName}`"
  let (aig, nextLits, outLits) ← lowerElabToAigFast nlFinal
  let lc : LoweredCircuit :=
    { elabNet := nlFinal, trace := report, aig := aig
    , nextLits := nextLits, outLits := outLits }
  let aigerSeq ← lc.toAigerSeq
  let (piKeys, poKeys) := collectPortBitKeysMsb cutMod
  let aigerPiKeys :=
    if cfg.multiClock then
      (Array.ofFn (n := domains.size) fun d => (s!"__tick_{d.val}", 0)) ++ piKeys
    else
      piKeys
  let regKeys := reportRegKeys report
  .ok
    { moduleName := modName
    , harnessName := harnessName
    , multiClock := cfg.multiClock
    , flatMod := flatMod
    , cutMod := cutMod
    , cutPorts := cutPorts
    , elabBase := nlBase
    , elabNet := nlFinal
    , report := report
    , domains := domains
    , aig := aig
    , nextLits := nextLits
    , outLits := outLits
    , aigerSeq := aigerSeq
    , piBitKeysMsb := piKeys
    , aigerPiBitKeysMsb := aigerPiKeys
    , poBitKeysMsb := poKeys
    , flopRegKeys := regKeys }

/-- Convenience single-call M4 entry point: reads & verifies `bio-labeled-redacted.v` via S0's
`BioNetlistLocate`, parses, classifies, and lowers the requested module `modName` under `cfg`. -/
def lowerBioSubmodule (modName : String) (cfg : SubmoduleHarnessCfg := {})
    (checkSha : Bool := true) : IO LoweredBioModule := do
  let rawDesign ← loadAndParseBioNetlist checkSha
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  IO.ofExcept (lowerBioSubmoduleFromDesign rawDesign classified modName cfg)

/-! ## 5. M3 Detailed Clock / ICG / Reset / Cut / Primary-Output Domain Audit -/

/-- Per-output-port summary of driver status and driving clock domain(s) in `bio_bdma`. -/
structure PoDomainSummary where
  portName : String
  width : Nat
  undrivenBits : Nat
  constBits : Nat
  dynamicBits : Nat
  clockDomains : List String
  touchesRamOut : Bool
  touchesBridgeOut : Bool
  touchesPi : Bool
  deriving Repr, Inhabited

/-- Complete M3 audit summary computed directly from the elaborated `bio_bdma` netlist. -/
structure BioM3Report where
  totalFlops : Nat
  domainCounts : Array (String × String × Nat)
  icgHierarchyCounts : Array (String × Nat)
  resetKindCounts : Array (String × Nat)
  resetRootCounts : Array (String × Nat)
  rawSyncClearFlops : Nat
  rawSyncSetFlops : Nat
  bridgeCutPorts : Nat
  bridgeCutInBits : Nat
  bridgeCutOutBits : Nat
  ramCutPorts : Nat
  ramCutInBits : Nat
  ramCutOutBits : Nat
  topUndrivenOutBits : Nat
  topUndrivenOutPorts : List (String × Nat)
  poDomainSummaries : Array PoDomainSummary
  ramClkDrivers : List String
  deriving Repr, Inhabited

private def fmtSig (s : Signal) : String :=
  match s with
  | .const b => s!"<const:{b}>"
  | .net nb => if nb.bit == 0 then nb.name else s!"{nb.name}[{nb.bit}]"

private def incMap (m : Std.HashMap String Nat) (k : String) (d : Nat := 1) :
    Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + d)

private def sortHist (m : Std.HashMap String Nat) : Array (String × Nat) :=
  (m.toList.toArray).qsort fun a b => if a.2 != b.2 then a.2 > b.2 else a.1 < b.1

/-- Compute the complete M3 clock/ICG/reset/cut/PO-domain report directly from an elaborated
whole-block `LoweredBioModule` (`bio_bdma`) and the raw parsed top module. -/
def computeBioM3Report (rawDesign : VerilogDesign) (lowered : LoweredBioModule) :
    Except String BioM3Report := do
  let some rawTop := rawDesign.findModule? bioTopModName
    | .error s!"computeBioM3Report: top module `{bioTopModName}` not found"
  -- 1. Count raw top-level undriven output bits (before tieUndrivenBioModOutputs)
  let mut undrivenByPort : Std.HashMap String Nat := {}
  let mut rawDrivenTop : Std.HashSet NetBit := {}
  let dtTop := buildDeclTable rawTop
  let mut outPinsByCell : Std.HashMap String (List String) := {}
  for (nm, k) in bioPrimitiveEntries do
    let pins := match k with
      | .comb c => c.outputs.map Prod.fst
      | .dff d => d.lanes.foldl (fun ps ln =>
          match ln.qnPin with | some qn => ln.qPin :: qn :: ps | none => ln.qPin :: ps) []
      | .icg g => [g.gclkPin]
      | .latch l => match l.qnPin with | some qn => [l.qPin, qn] | none => [l.qPin]
      | .blackbox bb => bb.ports.filter (fun p => p.dir == .output) |>.map (·.name)
    outPinsByCell := outPinsByCell.insert nm pins
  let mut outPortsByMod : Std.HashMap String (Std.HashSet String) := {}
  for m in rawDesign.modules ++ bioCompositeWrapperModules do
    let dtm := buildDeclTable m
    let mut s : Std.HashSet String := {}
    for p in m.ports do
      if (dtm.get? p).bind (·.dir) == some .output then s := s.insert p
    outPortsByMod := outPortsByMod.insert m.name s
  for a in rawTop.assigns do
    rawDrivenTop := collectExprNetBits dtTop a.lhs rawDrivenTop
  for inst in rawTop.insts do
    match outPinsByCell.get? inst.cellType with
    | some pins =>
      for cn in inst.conns do
        if pins.contains cn.port then
          if let some e := cn.expr then rawDrivenTop := collectExprNetBits dtTop e rawDrivenTop
    | none =>
      let subOuts := outPortsByMod.getD inst.cellType {}
      for cn in inst.conns do
        if subOuts.contains cn.port then
          if let some e := cn.expr then rawDrivenTop := collectExprNetBits dtTop e rawDrivenTop
  for p in rawTop.ports do
    if let some d := dtTop.get? p then
      if d.dir == some .output then
        let mut u := 0
        for b in d.indices do
          if !rawDrivenTop.contains { name := d.name, bit := b } then u := u + 1
        if u > 0 then undrivenByPort := undrivenByPort.insert p u
  let rawTopUndriven := undrivenByPort.fold (fun acc _ n => acc + n) 0
  -- 2. Clock domain, ICG hierarchy, and reset/preset classification across all 11,849 flops
  let mut domMap : Std.HashMap (String × String) Nat := {}
  let mut icgMap : Std.HashMap String Nat := {}
  let mut rstKindMap : Std.HashMap String Nat := {}
  let mut rstRootMap : Std.HashMap String Nat := {}
  let mut rawSyncClear := 0
  let mut rawSyncSet := 0
  -- Track sync-clear/set wrappers by instance path prefix (flattened `/f` from SDFK*)
  let mut sdfkTypes : Std.HashMap String String := {}
  for inst in lowered.flatMod.insts do
    if inst.instName.endsWith "/g" && (inst.cellType == "AN2D" || inst.cellType == "OR2D") then
      let stem := (inst.instName.dropEnd 2).toString
      sdfkTypes := sdfkTypes.insert stem inst.cellType
  for tf in lowered.report.flops do
    let rc := fmtSig tf.rootClock
    let pol := tf.polarity.describe
    domMap := domMap.insert (rc, pol) (domMap.getD (rc, pol) 0 + 1)
    -- Classify ICG chain
    let icgTag :=
      match tf.effEnables.filterMap (·.icgInst) with
      | [] => s!"{rc}/{pol}:ungated"
      | gs =>
        if gs.any (·.contains "mach_0__icg") then
          if gs.length > 1 then "aclk/posedge:mach_0__icg+nested_icg"
          else "aclk/posedge:mach_0__icg"
        else if gs.any (·.contains "mach_1__icg") then
          if gs.length > 1 then "aclk/posedge:mach_1__icg+nested_icg"
          else "aclk/posedge:mach_1__icg"
        else if gs.any (·.contains "mach_2__icg") then
          if gs.length > 1 then "aclk/posedge:mach_2__icg+nested_icg"
          else "aclk/posedge:mach_2__icg"
        else if gs.any (·.contains "mach_3__icg") then
          if gs.length > 1 then "aclk/posedge:mach_3__icg+nested_icg"
          else "aclk/posedge:mach_3__icg"
        else if gs.any (·.contains "__imem/icg") then
          s!"{rc}/{pol}:imem_icg"
        else
          s!"{rc}/{pol}:snps_icg(depth={gs.length})"
    icgMap := incMap icgMap icgTag
    -- Classify reset/preset
    let isSyncWrap := tf.instName.endsWith "/f"
    let wrapStem := if isSyncWrap then (tf.instName.dropEnd 2).toString else ""
    let syncGate? := if isSyncWrap then sdfkTypes.get? wrapStem else none
    match tf.resetKind, tf.presetKind, syncGate? with
    | .async, .none, _ =>
      rstKindMap := incMap rstKindMap "async_clear"
      let rn := match tf.resetNet with
        | some (s, p, _) => s!"async_clear:{fmtSig s}({p.describe})"
        | none => "async_clear:none"
      rstRootMap := incMap rstRootMap rn
    | .none, .async, _ =>
      rstKindMap := incMap rstKindMap "async_set"
      let pn := match tf.presetNet with
        | some (s, p, _) => s!"async_set:{fmtSig s}({p.describe})"
        | none => "async_set:none"
      rstRootMap := incMap rstRootMap pn
    | .none, .none, some "AN2D" =>
      rawSyncClear := rawSyncClear + 1
      rstKindMap := incMap rstKindMap "sync_clear_wrapper(SDFKCN*)"
    | .none, .none, some "OR2D" =>
      rawSyncSet := rawSyncSet + 1
      rstKindMap := incMap rstKindMap "sync_set_wrapper(SDFKSN*)"
    | .none, .none, _ =>
      rstKindMap := incMap rstKindMap "no_reset_or_datapath_sync"
    | rk, pk, _ =>
      rstKindMap := incMap rstKindMap s!"other({rk.describe},{pk.describe})"
  let domArr := (domMap.toList.toArray.map fun ((c, p), n) => (c, p, n)).qsort fun a b =>
    if a.2.2 != b.2.2 then a.2.2 > b.2.2 else a.1 < b.1
  -- 3. Cut counts
  let mut brPorts := 0; let mut brIn := 0; let mut brOut := 0
  let mut rmPorts := 0; let mut rmIn := 0; let mut rmOut := 0
  for cp in lowered.cutPorts do
    if cp.cellType == "CM7AAB_DW_640" then
      brPorts := brPorts + 1
      if cp.origDir == .input then brIn := brIn + cp.width else brOut := brOut + cp.width
    else if cp.cellType == "bioram1kx32" then
      rmPorts := rmPorts + 1
      if cp.origDir == .input then rmIn := rmIn + cp.width else rmOut := rmOut + cp.width
  -- 4. Primary-output driving & clock-domain backward COI census on `lowered.elabBase`
  let nl := lowered.elabBase
  let mut piNameById : Std.HashMap NetId String := {}
  for i in [0:min lowered.piBitKeysMsb.size nl.piIds.size] do
    piNameById := piNameById.insert nl.piIds[i]! (lowered.piBitKeysMsb[i]!).1
  let mut flopDomByQId : Std.HashMap NetId String := {}
  for i in [0:min lowered.report.flops.length nl.flops.size] do
    let tf := lowered.report.flops[i]!
    let ef := nl.flops[i]!
    flopDomByQId := flopDomByQId.insert ef.qId s!"{fmtSig tf.rootClock}/{tf.polarity.describe}"
  -- Forward-propagate domain sets across topologically sorted combinational drivers in O(N)
  -- Tag encoding: 0..domNames.size-1 for clock domains, plus flags for PI / RAM / Bridge
  let mut domTagIdx : Std.HashMap String Nat := {}
  let mut domTagNames : Array String := #[]
  for (c, p, _) in domArr do
    let tag := s!"{c}/{p}"
    domTagIdx := domTagIdx.insert tag domTagNames.size
    domTagNames := domTagNames.push tag
  let piBitFlag := domTagNames.size
  let ramBitFlag := domTagNames.size + 1
  let brBitFlag := domTagNames.size + 2
  -- Constant-aware forward propagation of domain masks across topologically sorted drivers
  let mut netMask : Array Nat := Array.replicate nl.numNets 0
  let mut netConst : Array (Option Bool) := Array.replicate nl.numNets none
  for i in [0:min lowered.piBitKeysMsb.size nl.piIds.size] do
    let nid := nl.piIds[i]!
    let pnm := (lowered.piBitKeysMsb[i]!).1
    let fl :=
      if pnm.startsWith "bb_out__" && pnm.contains "gen_RAM_SP_1024_32_m" then (1 <<< ramBitFlag)
      else if pnm.startsWith "bb_out__" && pnm.contains "peri_axi2ahb" then (1 <<< brBitFlag)
      else (1 <<< piBitFlag)
    if nid < netMask.size then netMask := netMask.set! nid fl
  for i in [0:min lowered.report.flops.length nl.flops.size] do
    let tf := lowered.report.flops[i]!
    let ef := nl.flops[i]!
    let tag := s!"{fmtSig tf.rootClock}/{tf.polarity.describe}"
    if let some idx := domTagIdx.get? tag then
      if ef.qId < netMask.size then netMask := netMask.set! ef.qId (1 <<< idx)
  let rec evalConstMask (cArr : Array (Option Bool)) (mArr : Array Nat) :
      CombNetExpr → Option Bool × Nat
    | .const b => (some b, 0)
    | .net id => (cArr.getD id none, mArr.getD id 0)
    | .not e =>
      let (c, m) := evalConstMask cArr mArr e
      (c.map (!·), if c.isSome then 0 else m)
    | .and a b =>
      let (ca, ma) := evalConstMask cArr mArr a
      let (cb, mb) := evalConstMask cArr mArr b
      match ca, cb with
      | some false, _ | _, some false => (some false, 0)
      | some true, _ => (cb, mb)
      | _, some true => (ca, ma)
      | none, none => (none, ma ||| mb)
    | .or a b =>
      let (ca, ma) := evalConstMask cArr mArr a
      let (cb, mb) := evalConstMask cArr mArr b
      match ca, cb with
      | some true, _ | _, some true => (some true, 0)
      | some false, _ => (cb, mb)
      | _, some false => (ca, ma)
      | none, none => (none, ma ||| mb)
    | .xor a b =>
      let (ca, ma) := evalConstMask cArr mArr a
      let (cb, mb) := evalConstMask cArr mArr b
      match ca, cb with
      | some va, some vb => (some (va ^^ vb), 0)
      | some _, none => (none, mb)
      | none, some _ => (none, ma)
      | none, none => (none, ma ||| mb)
    | .ite cond t f =>
      let (cc, mc) := evalConstMask cArr mArr cond
      match cc with
      | some true => evalConstMask cArr mArr t
      | some false => evalConstMask cArr mArr f
      | none =>
        let (ct, mt) := evalConstMask cArr mArr t
        let (cf, mf) := evalConstMask cArr mArr f
        match ct, cf with
        | some vt, some vf => if vt == vf then (some vt, 0) else (none, mc)
        | _, _ => (none, mc ||| mt ||| mf)
  for d in nl.drivers do
    let (cv, m) := evalConstMask netConst netMask d.expr
    if d.outId < netMask.size then
      netConst := netConst.set! d.outId cv
      netMask := netMask.set! d.outId m
  -- Group PO bits by port name (excluding synthesized `bb_in__*` cut ports for top PO census)
  let mut poPortOrder : Array String := #[]
  let mut poPortBits : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  for i in [0:min lowered.poBitKeysMsb.size nl.poSigs.size] do
    let (pnm, _) := lowered.poBitKeysMsb[i]!
    if pnm.startsWith "bb_in__" then continue
    if !poPortBits.contains pnm then poPortOrder := poPortOrder.push pnm
    let (w, cCnt, dCnt, msk) := poPortBits.getD pnm (0, 0, 0, 0)
    match nl.poSigs[i]! with
    | .const _ => poPortBits := poPortBits.insert pnm (w + 1, cCnt + 1, dCnt, msk)
    | .net nid =>
      let nm := netMask.getD nid 0
      if nm == 0 then
        poPortBits := poPortBits.insert pnm (w + 1, cCnt + 1, dCnt, msk)
      else
        poPortBits := poPortBits.insert pnm (w + 1, cCnt, dCnt + 1, msk ||| nm)
  let mut poSummaries : Array PoDomainSummary := #[]
  for pnm in poPortOrder do
    let (w, cCnt, dCnt, msk) := poPortBits.getD pnm (0, 0, 0, 0)
    let uCnt := undrivenByPort.getD pnm 0
    let mut doms : List String := []
    for k in [0:domTagNames.size] do
      if msk.testBit k then doms := doms ++ [domTagNames[k]!]
    poSummaries := poSummaries.push
      { portName := pnm
      , width := w
      , undrivenBits := uCnt
      , constBits := cCnt - uCnt
      , dynamicBits := dCnt
      , clockDomains := doms
      , touchesRamOut := msk.testBit ramBitFlag
      , touchesBridgeOut := msk.testBit brBitFlag
      , touchesPi := msk.testBit piBitFlag }
  -- 5. Inspect the 4 RAM `bioram1kx32.clk` cut PO cones (`bb_in__*__clk`)
  let mut ramClks : Array String := #[]
  for i in [0:min lowered.poBitKeysMsb.size nl.poSigs.size] do
    let (pnm, _) := lowered.poBitKeysMsb[i]!
    if pnm.startsWith "bb_in__" && pnm.contains "gen_RAM_SP_1024_32_m" && pnm.endsWith "__clk" then
      let msk := match nl.poSigs[i]! with | .const _ => 0 | .net nid => netMask.getD nid 0
      let mut doms : List String := []
      for k in [0:domTagNames.size] do
        if msk.testBit k then doms := doms ++ [domTagNames[k]!]
      ramClks := ramClks.push
        s!"{pnm}: pi={msk.testBit piBitFlag}, doms={doms}"
  .ok
    { totalFlops := lowered.report.flops.length
    , domainCounts := domArr
    , icgHierarchyCounts := sortHist icgMap
    , resetKindCounts := sortHist rstKindMap
    , resetRootCounts := sortHist rstRootMap
    , rawSyncClearFlops := rawSyncClear
    , rawSyncSetFlops := rawSyncSet
    , bridgeCutPorts := brPorts
    , bridgeCutInBits := brIn
    , bridgeCutOutBits := brOut
    , ramCutPorts := rmPorts
    , ramCutInBits := rmIn
    , ramCutOutBits := rmOut
    , topUndrivenOutBits := rawTopUndriven
    , topUndrivenOutPorts := (undrivenByPort.toList.toArray.qsort (·.1 < ·.1)).toList
    , poDomainSummaries := poSummaries
    , ramClkDrivers := ramClks.toList }

end

end Bao1xBioNetlist.BioElab
