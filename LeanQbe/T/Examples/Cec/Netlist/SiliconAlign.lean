/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge

@[expose] public section

/-!
# Chip-Agnostic Silicon Netlist & AIGER Alignment Infrastructure
  (`LeanQbe.T.Examples.Cec.Netlist.SiliconAlign`)

Reusable, chip-agnostic netlist harnessing, blackbox cutting, ICG extraction, bijective `RMap`
verification, AIGER PI/PO remapping, active-COI slicing, and named PO sharding primitives:

1. **Functional-Mode Port Classifiers & Flop-Wrapper Unwrapping:** `isFunctionalZeroTiePort`,
   `isTopAlwaysOnBranchPort`, `isScanOutPort`, `isClockNameHeuristic`, `stripSuffix?`,
   `stripPrefix?`, `unwrapFlopInst`, `unwrapHarnessFlopInst`, `trailingNums`, `decompBits`,
   `regKey`, `reportRegKeys`.
2. **Blackbox Cutting & Top-Level Harness Construction:** `CutBlackboxPort`, `sanitizeIdent`,
   `pruneDeadScanLockups`, `cutBlackboxes`, `TopHarnessResult`, `buildTopHarness`,
   `appendHarnessToDesign`.
3. **ICG Driver Extraction & Elaboration Audit Records:** `IcgConnSigs`, `extractIcgConns`,
   `topoSortDrivers`, `collectPortBitKeysMsb`, `ClockDomainAuditEntry`, `FullChipIcgElab`, plus
   convenience re-exports of `fastCheckElabWf` and `netSigToCombExpr`.
4. **Bijective Permutation `RMap` Verification & Inversion:** `checkBijectivePermRMap`,
   `verifyBijectivePermRMap`, `invertBijectivePermRMap`, `goldLatchesToImplLatches`.
5. **AIGER PI/PO Remapping, Active-COI Slicing & Named PO Shards:** `applyGoldPiAliases`,
   `remapImplAigerToGoldIo`, `SlicedShardPair`, `slicePairCoi`, `slicePairCoiComb`,
   `slicePairPoCoi`, `slicePairPoCoiByMask`, `slicePairPoCoiByName`, `slicePairConstLatches`,
   `CecShardMode`, `CecShard`, `buildPoShard`, `buildPoShardByName`, `buildNamedPoShards`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge

/-- Convenience re-export of `Quartz.Backend.fastCheckElabWf`. -/
abbrev fastCheckElabWf := @LeanQbe.T.Examples.Quartz.Backend.fastCheckElabWf

/-- Convenience re-export of `Cec.Netlist.netSigToCombExpr`. -/
abbrev netSigToCombExpr := @LeanQbe.T.Examples.Cec.Netlist.netSigToCombExpr

/-! ## 1. Functional-Mode Port Classifiers & Flop-Wrapper Unwrapping -/

/-- Standard DFT/scan/ATPG/BIST ports tied to constant `0` in functional mode. -/
def isFunctionalZeroTiePort (p : String) : Bool :=
  p == "test_se" ||
  p == "cmatpg" || p == "CMATPG" || p == "cmsatpg" ||
  p == "cmbist" || p == "CMBIST" || p == "cmsbist" ||
  p == "test_si" || p.startsWith "test_si" ||
  p == "Internal_scan_in" || p.startsWith "Internal_scan_in" ||
  p == "ScanCompression_mode_in" || p.startsWith "ScanCompression_mode_in" ||
  p == "cts0" || p == "cts1"

/-- Predicate recognizing caller-specified top-level post-CTS always-on branch ports. -/
def isTopAlwaysOnBranchPort (isTop : Bool) (p : String)
    (alwaysOnPorts : List String := []) : Bool :=
  isTop && alwaysOnPorts.contains p

/-- DFT scan-chain tap outputs (`test_so*`), left unconnected in functional harnesses. -/
def isScanOutPort (p : String) : Bool :=
  p == "test_so" || p.startsWith "test_so"

/-- Fallback clock-port heuristic used only for 0-flop combinational pass-through modules. -/
def isClockNameHeuristic (p : String) : Bool :=
  p == "clk" || p == "aclk" || p == "C" || p == "io_jtag_tck" || p == "jtag_tck" ||
  p.startsWith "clock_opt_cts"

/-- Strip a trailing suffix `suf` from `s` if present. -/
def stripSuffix? (s suf : String) : Option String :=
  if s.endsWith suf then
    let cs := s.toList
    let scs := suf.toList
    some (String.ofList (cs.take (cs.length - scs.length)))
  else
    none

/-- Strip a leading prefix `pfx` from `s` if present. -/
def stripPrefix? (s pfx : String) : Option String :=
  if s.startsWith pfx then
    some (String.ofList (s.toList.drop pfx.toList.length))
  else
    none

/-- Unwrap inlined composite-wrapper suffixes (`/u1/f`, `/u1..4`, `/f`) back to
`(origFlopInst, laneIdx)`. -/
def unwrapFlopInst (fpath : String) : String × Nat :=
  let rules : List (String × Nat) :=
    [ ("/u1/f", 0), ("/u2/f", 1), ("/u3/f", 2), ("/u4/f", 3)
    , ("/u1", 0), ("/u2", 1), ("/u3", 2), ("/u4", 3), ("/f", 0) ]
  let rec go : List (String × Nat) → String × Nat
    | [] => (fpath, 0)
    | (suf, idx) :: rest =>
      match stripSuffix? fpath suf with
      | some b => (b, idx)
      | none => go rest
  go rules

/-- Strip a leading harness wrapper prefix `"u/"` before `unwrapFlopInst`. -/
def unwrapHarnessFlopInst (fpath : String) : String × Nat :=
  let s := (stripPrefix? fpath "u/").getD fpath
  unwrapFlopInst s

/-- Extract trailing `_<num>_` segments from a synthesized multi-bit register instance name. -/
def trailingNums (name : String) : String × List Nat := Id.run do
  let cs := name.toList.reverse
  let mut rest := cs
  let mut nums : List Nat := []
  let mut go := true
  while go do
    match rest with
    | '_' :: tl =>
      let digs := tl.takeWhile Char.isDigit
      let after := tl.dropWhile Char.isDigit
      if digs.isEmpty then go := false
      else
        match after with
        | '_' :: _ =>
          nums := (digs.reverse.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0) :: nums
          rest := after
        | _ => go := false
    | _ => go := false
  return (String.ofList rest.reverse, nums)

/-- Decompose trailing Synopsys DC multi-bit register index tokens into `n` individual bit indices
(handling descending `[hi:lo]` ranges as well as single indices). -/
def decompBits : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, [], n => if n == 0 then some [] else none
  | fuel + 1, a :: rest, n =>
    let single : Option (List Nat) :=
      if n ≥ 1 then (decompBits fuel rest (n - 1)).map (a :: ·) else none
    match rest with
    | b :: rest2 =>
      let cnt := a - b + 1
      let ranged : Option (List Nat) :=
        if a > b && cnt ≤ n then
          (decompBits fuel rest2 (n - cnt)).map (((List.range cnt).map (a - ·)) ++ ·)
        else none
      match ranged with
      | some r => some r
      | none => single
    | [] => single

/-- Reconstruct canonical RTL register bit name (e.g. `grant_reg_reg[2]`, `inner_Q_reg`,
or `foo_reg_0_3_1_` lane 1 → `foo_reg[3]`). -/
def regKey (inst : String) (lane nLanes : Nat) : String :=
  let (base, nums) := trailingNums inst
  match decompBits (nums.length + 2) nums nLanes with
  | some bits => s!"{base}[{bits.getD lane 0}]"
  | none => if nums.isEmpty && nLanes == 1 then inst else s!"{inst}#{lane}"

/-- Compute canonical RTL register keys for every flop in a `ClockTraceReport`. -/
def reportRegKeys (report : ClockTraceReport) : Array String :=
  let unwrapped := report.flops.toArray.map (fun tf => unwrapHarnessFlopInst tf.instName)
  let laneCount : Std.HashMap String Nat := unwrapped.foldl (fun acc (orig, ln) =>
    acc.insert orig (max (acc.getD orig 0) (ln + 1))) {}
  unwrapped.map fun (orig, ln) =>
    regKey orig ln (laneCount.getD orig 1)

/-! ## 2. Blackbox Cutting, Dead-Latch Pruning & Harness Construction -/

/-- Metadata for one explicit cut port synthesized by `cutBlackboxes`. -/
structure CutBlackboxPort where
  instName : String
  cellType : String
  pinName : String
  origDir : PortDir
  exposedPort : String
  exposedDir : PortDir
  width : Nat
  deriving Repr, Inhabited, DecidableEq

/-- Replace non-alphanumeric characters in an instance path with `'_'` for synthesized ports. -/
def sanitizeIdent (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'

/-- Fail-closed functional-mode pruner for DFT scan-chain lockup latches: computes the exact
backward cone of influence of all functional primary outputs, flop functional pins (`CLK`, `D`,
`EN`, `RST`, `SET`, `SE`, plus `SI` whenever `SE` is not provably constant-inactive), ICG pins, and
blackbox inputs. A `.latch` instance is replaced by a constant tie (`Q := 0`, `QN := 1`) only when
none of its outputs appear in the functional COI. -/
def pruneDeadScanLockups (m : NetlistModule) (lib : CellLib) : Except String NetlistModule := do
  let hasLatch := m.insts.any fun inst =>
    match lib.lookup inst.cellType with | some (.latch _) => true | _ => false
  if !hasLatch then return m
  let decls ← validateModuleDecls m
  let drvMap ← buildTraceDriverMap m lib
  let fuel := drvMap.size + 2
  let mut combDeps : Std.HashMap NetBit (Array NetBit) := {}
  let addDeps (mp : Std.HashMap NetBit (Array NetBit)) (outNb : NetBit) (inNbs : Array NetBit) :
      Std.HashMap NetBit (Array NetBit) :=
    mp.insert outNb (mp.getD outNb #[] ++ inNbs)
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    for (l, r) in lhsSigs.zip rhsSigs do
      if let (.net lnb, .net rnb) := (l, r) then
        combDeps := addDeps combDeps lnb #[rnb]
  let mut roots : Array NetBit := #[]
  for p in m.ports do
    if !isScanOutPort p then
      if let some d := decls.get? p then
        if d.dir == some .output then
          for b in d.indices do
            roots := roots.push { name := p, bit := if d.range.isSome then b else 0 }
  let pushPin (arr : Array NetBit) (conns : List PortConn) (pin : String) :
      Except String (Array NetBit) := do
    match (conns.find? (·.port == pin)).bind (·.expr) with
    | none => pure arr
    | some e =>
      let mut out := arr
      for s in ← flattenExpr decls e do
        if let .net nb := s then out := out.push nb
      pure out
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.comb spec) =>
      let mut inNbs : Array NetBit := #[]
      for inPin in spec.inputs do
        inNbs ← pushPin inNbs inst.conns inPin
      for (outPin, _) in spec.outputs do
        if let some (some e) := (inst.conns.find? (·.port == outPin)).map (·.expr) then
          for s in ← flattenExpr decls e do
            if let .net onb := s then
              combDeps := addDeps combDeps onb inNbs
    | some (.latch spec) =>
      let mut inNbs : Array NetBit := #[]
      inNbs ← pushPin inNbs inst.conns spec.dPin
      inNbs ← pushPin inNbs inst.conns spec.enPin
      for outPin in [spec.qPin] ++ spec.qnPin.toList do
        if let some (some e) := (inst.conns.find? (·.port == outPin)).map (·.expr) then
          for s in ← flattenExpr decls e do
            if let .net onb := s then
              combDeps := addDeps combDeps onb inNbs
    | some (.dff spec) =>
      roots ← pushPin roots inst.conns spec.clkPin
      for lane in spec.lanes do
        roots ← pushPin roots inst.conns lane.dPin
        if let some es := lane.en then roots ← pushPin roots inst.conns es.pin
        if let some rp := lane.rst.pin then roots ← pushPin roots inst.conns rp
        if let some pp := lane.preset.pin then roots ← pushPin roots inst.conns pp
        if let some sc := lane.scan then
          roots ← pushPin roots inst.conns sc.sePin
          let seInactive ←
            match ← findPortSignal? decls inst.conns sc.sePin with
            | some seSig =>
              match traceResetSignalFast drvMap fuel {} seSig sc.sePol with
              | .ok orig =>
                match orig.rootReset with
                | .const b => pure (!orig.pol.isActive b)
                | .net _ => pure false
              | .error _ => pure false
            | none => pure false
          if !seInactive then
            roots ← pushPin roots inst.conns sc.siPin
    | some (.icg spec) =>
      roots ← pushPin roots inst.conns spec.clkPin
      roots ← pushPin roots inst.conns spec.enPin
      if let some tp := spec.tePin then roots ← pushPin roots inst.conns tp
    | some (.blackbox spec) =>
      for bp in spec.ports do
        if bp.dir == .input then
          roots ← pushPin roots inst.conns bp.name
    | none => pure ()
  let mut live : Std.HashSet NetBit := {}
  let mut stack := roots
  while !stack.isEmpty do
    let nb := stack.back!
    stack := stack.pop
    if !live.contains nb then
      live := live.insert nb
      for dep in combDeps.getD nb #[] do
        if !live.contains dep then
          stack := stack.push dep
  let mut keptInsts : Array CellInst := Array.mkEmpty m.insts.length
  let mut extraAssigns : Array AssignStmt := #[]
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.latch spec) =>
      let mut outNbs : Array (NetBit × Bool) := #[]
      if let some (some e) := (inst.conns.find? (·.port == spec.qPin)).map (·.expr) then
        for s in ← flattenExpr decls e do
          if let .net nb := s then outNbs := outNbs.push (nb, false)
      if let some qnPin := spec.qnPin then
        if let some (some e) := (inst.conns.find? (·.port == qnPin)).map (·.expr) then
          for s in ← flattenExpr decls e do
            if let .net nb := s then outNbs := outNbs.push (nb, true)
      if outNbs.any (fun (nb, _) => live.contains nb) then
        keptInsts := keptInsts.push inst
      else
        for (nb, val) in outNbs do
          let lhsE : Expr :=
            match decls.get? nb.name with
            | some d => if d.range.isSome then .bitSelect nb.name nb.bit else .ident nb.name
            | none => .bitSelect nb.name nb.bit
          extraAssigns := extraAssigns.push { lhs := lhsE, rhs := .const [val] }
    | _ =>
      keptInsts := keptInsts.push inst
  if extraAssigns.isEmpty && keptInsts.size == m.insts.length then
    return m
  return { m with insts := keptInsts.toList, assigns := m.assigns ++ extraAssigns.toList }

/-- Cut all `.blackbox` instances in `flatMod` (according to `flatLib`) into explicit module ports:
- Blackbox outputs (`dir == .output`) become module **input** ports driving the connected nets.
- Blackbox inputs (`dir == .input`) become module **output** ports driven by the blackbox input
  expressions, preserving 100% of address/data/enable cones as compare points (`allowBlackboxOracle
  = false`). -/
def cutBlackboxes (flatMod : NetlistModule) (flatLib : CellLib) :
    Except String (NetlistModule × List CutBlackboxPort) := do
  let decls := buildDeclTable flatMod
  let mut keptInsts : Array CellInst := Array.mkEmpty flatMod.insts.length
  let mut extraPorts : Array String := #[]
  let mut extraDecls : Array NetDecl := #[]
  let mut extraAssigns : Array AssignStmt := #[]
  let mut cutMeta : Array CutBlackboxPort := #[]
  for inst in flatMod.insts do
    match flatLib.lookup inst.cellType with
    | some (.blackbox spec) =>
      let sanInst := sanitizeIdent inst.instName
      for bp in spec.ports do
        if bp.width == 0 then
          pure ()
        else
          let pfx := if bp.dir == .output then "bb_out" else "bb_in"
          let expDir : PortDir := if bp.dir == .output then .input else .output
          let expName := s!"{pfx}__{sanInst}__{bp.name}"
          let rng : Option BitRange :=
            if bp.width > 1 then some { msb := bp.width - 1, lsb := 0 } else none
          extraPorts := extraPorts.push expName
          extraDecls := extraDecls.push { dir := some expDir, range := rng, name := expName }
          cutMeta := cutMeta.push
            { instName := inst.instName, cellType := inst.cellType, pinName := bp.name
            , origDir := bp.dir, exposedPort := expName, exposedDir := expDir, width := bp.width }
          let connExpr? := (inst.conns.find? (·.port == bp.name)).bind (·.expr)
          if bp.dir == .output then
            match connExpr? with
            | none => pure ()
            | some e =>
              let sigs ← flattenExpr decls e
              if sigs.length != bp.width then
                .error (s!"blackbox `{inst.instName}` output `.{bp.name}` " ++
                  s!"width {sigs.length} != {bp.width}")
              for k in [0:bp.width] do
                match sigs[k]? with
                | some (.net nb) =>
                  let lhsE : Expr :=
                    match decls.get? nb.name with
                    | some d => if d.range.isSome then .bitSelect nb.name nb.bit else .ident nb.name
                    | none => .bitSelect nb.name nb.bit
                  let rhsE : Expr :=
                    if bp.width > 1 then .bitSelect expName (bp.width - 1 - k) else .ident expName
                  extraAssigns := extraAssigns.push { lhs := lhsE, rhs := rhsE }
                | some (.const _) =>
                  .error s!"blackbox `{inst.instName}` output `.{bp.name}` cannot drive constant"
                | none => pure ()
          else
            let rhsE : Expr :=
              match connExpr? with
              | some e => e
              | none => .const (List.replicate bp.width false)
            extraAssigns := extraAssigns.push { lhs := .ident expName, rhs := rhsE }
    | _ =>
      keptInsts := keptInsts.push inst
  let cutMod0 : NetlistModule :=
    { flatMod with
      ports := flatMod.ports ++ extraPorts.toList
      decls := flatMod.decls ++ extraDecls.toList
      assigns := flatMod.assigns ++ extraAssigns.toList
      insts := keptInsts.toList }
  let cutMod ← pruneDeadScanLockups cutMod0 flatLib
  .ok (cutMod, cutMeta.toList)

/-- Top-level functional-mode harness metadata synthesized by `buildTopHarness`. -/
structure TopHarnessResult where
  harnessName : String
  harnessVerilog : String
  tiedZeroPorts : Array String
  alwaysOnTiedPorts : Array String
  unconnectedScanOuts : Array String
  exposedInputPorts : Array String
  exposedOutputPorts : Array String
  deriving Repr, Inhabited

/-- Build a functional-mode Verilog wrapper harness around `topModName` in `rawDesign`, tying
standard DFT/scan inputs to `0`, binding any `alwaysOnPorts` to `alwaysOnClock`, leaving scan-out
taps unconnected, and exposing all remaining inputs and outputs. -/
def buildTopHarness (rawDesign : VerilogDesign) (topModName harnessName : String)
    (alwaysOnPorts : List String := []) (alwaysOnClock : String := "always_on") :
    Except String TopHarnessResult := do
  let some rawMod := rawDesign.findModule? topModName
    | .error s!"top module `{topModName}` not found in rawDesign"
  let dt := buildDeclTable rawMod
  let mut hdrPorts : Array String := #[]
  let mut declLines : Array String := #[]
  let mut connItems : Array String := #[]
  let mut tiedZero : Array String := #[]
  let mut aonTied : Array String := #[]
  let mut scanOuts : Array String := #[]
  let mut expIns : Array String := #[]
  let mut expOuts : Array String := #[]
  for p in rawMod.ports do
    let some d := dt.get? p
      | .error s!"port `{p}` of `{topModName}` missing declaration"
    let rngStr := match d.range with
      | some r => s!"[{r.msb}:{r.lsb}] "
      | none => ""
    if isFunctionalZeroTiePort p then
      connItems := connItems.push s!".{p}({d.width}'h0)"
      tiedZero := tiedZero.push p
    else if isTopAlwaysOnBranchPort true p alwaysOnPorts then
      connItems := connItems.push s!".{p}({alwaysOnClock})"
      aonTied := aonTied.push p
    else if isScanOutPort p then
      connItems := connItems.push s!".{p}()"
      scanOuts := scanOuts.push p
    else
      hdrPorts := hdrPorts.push p
      let dirStr ← match d.dir with
        | some .input =>
          expIns := expIns.push p
          .ok "input"
        | some .output =>
          expOuts := expOuts.push p
          .ok "output"
        | _ => .error s!"unsupported port direction on `{topModName}.{p}`"
      declLines := declLines.push s!"  {dirStr} {rngStr}{p};"
      connItems := connItems.push s!".{p}({p})"
  let verilog :=
    s!"module {harnessName} ({", ".intercalate hdrPorts.toList});\n" ++
    "\n".intercalate declLines.toList ++ "\n" ++
    s!"  {topModName} u ({", ".intercalate connItems.toList});\n" ++
    "endmodule\n"
  .ok {
    harnessName := harnessName
    harnessVerilog := verilog
    tiedZeroPorts := tiedZero
    alwaysOnTiedPorts := aonTied
    unconnectedScanOuts := scanOuts
    exposedInputPorts := expIns
    exposedOutputPorts := expOuts
  }

/-- Parse tiny harness Verilog modules and append them onto an already-parsed
`Array Hier.NetModule` (avoiding re-parsing the full gate-level netlist). -/
def appendHarnessToDesign (baseDesign : Array Hier.NetModule) (lib : CellLib)
    (harnessSrc : String) : Except String (Array Hier.NetModule) := do
  let hParsed ← parseDesign harnessSrc
  let mut modNames : Std.HashSet String := {}
  for m in baseDesign do
    modNames := modNames.insert m.name
  for hm in hParsed.modules do
    modNames := modNames.insert hm.name
  let mut out := baseDesign
  for hm in hParsed.modules do
    let mut leaves : Array CellInst := #[]
    let mut subs : Array CellInst := #[]
    let mut classified : Array Hier.HierInst := #[]
    for inst in hm.insts do
      match lib.lookup inst.cellType with
      | some k =>
        leaves := leaves.push inst
        classified := classified.push (.leaf inst k)
      | none =>
        if modNames.contains inst.cellType then
          subs := subs.push inst
          classified := classified.push (.submod inst)
        else
          .error s!"unknown cell/submodule `{inst.cellType}` in harness `{hm.name}`"
    out := out.push
      { raw := hm
      , leafInsts := leaves.toList
      , subInsts := subs.toList
      , classifiedInsts := classified.toList }
  .ok out

/-! ## 3. ICG Driver Extraction, Topological Sort & Elaboration Audit Records -/

/-- Pin signals (`CP`, `E`, `TE`, `Q`) of one integrated clock-gating (ICG) cell instance. -/
structure IcgConnSigs where
  CP : Signal
  E  : Signal
  TE : Signal
  Q  : Signal

/-- Extract pin connections of all `CKLNQ*` integrated clock-gating cells in `m`. -/
def extractIcgConns (m : NetlistModule) : Except String (List IcgConnSigs) := do
  let declMap : Std.HashMap String NetDecl := m.decls.foldl (fun mp d => mp.insert d.name d) {}
  let resolvePin (ci : CellInst) (pin : String) : Except String Signal := do
    let some c := ci.conns.find? (·.port == pin) | .error s!"ICG {ci.instName} missing pin {pin}"
    match c.expr with
    | none => .ok (.const false)
    | some (.bitSelect nm bit) => .ok (.net { name := nm, bit := bit })
    | some (.ident nm) =>
      let bit := match declMap.get? nm with | some d => (d.range.map (·.lsb)).getD 0 | none => 0
      .ok (.net { name := nm, bit := bit })
    | some (.const [v]) => .ok (.const v)
    | some e => .error s!"ICG {ci.instName} pin {pin} unsupported expr {repr e}"
  let mut res : List IcgConnSigs := []
  for ci in m.insts do
    if ci.cellType.startsWith "CKLNQ" then
      res := res ++ [{ CP := ← resolvePin ci "CP", E := ← resolvePin ci "E"
                     , TE := ← resolvePin ci "TE", Q := ← resolvePin ci "Q" }]
  .ok res

/-- Kahn topological sort over a list of combinational net drivers (`CombNetDriver`), rejecting
combinational cycles. -/
def topoSortDrivers (ds : List CombNetDriver) : Except String (List CombNetDriver) := do
  let drvMap : Std.HashMap NetId CombNetDriver := ds.foldl (fun m d => m.insert d.outId d) {}
  let mut indeg : Std.HashMap NetId Nat := {}
  let mut revEdges : Std.HashMap NetId (List NetId) := {}
  for d in ds do indeg := indeg.insert d.outId 0
  for d in ds do
    let mut seenDeps : Std.HashSet NetId := {}
    let mut cnt := 0
    for dep in d.expr.deps do
      if dep != d.outId && drvMap.contains dep && !seenDeps.contains dep then
        seenDeps := seenDeps.insert dep
        cnt := cnt + 1
        revEdges := revEdges.insert dep (d.outId :: (revEdges.getD dep []))
    indeg := indeg.insert d.outId cnt
  let mut q : List NetId := []
  for d in ds do
    if indeg.getD d.outId 0 == 0 then q := d.outId :: q
  let mut out : List CombNetDriver := []
  while !q.isEmpty do
    let cur := q.head!
    q := q.tail!
    if let some d := drvMap.get? cur then out := d :: out
    for nxt in revEdges.getD cur [] do
      let c := indeg.getD nxt 0 - 1
      indeg := indeg.insert nxt c
      if c == 0 then q := nxt :: q
  if out.length != ds.length then .error s!"topoSortDrivers cycle: {out.length}/{ds.length}"
  .ok out.reverse

/-- Collect all `(portName, bitIdx)` keys of `m`'s input and output ports in MSB-first declaration
order, matching `collectModulePorts`. -/
def collectPortBitKeysMsb (m : NetlistModule) :
    (Array (String × Nat) × Array (String × Nat)) := Id.run do
  let dt := buildDeclTable m
  let mut ins : Array (String × Nat) := #[]
  let mut outs : Array (String × Nat) := #[]
  for p in m.ports do
    if let some d := dt.get? p then
      if d.dir == some .input then
        for b in d.indices do ins := ins.push (p, if d.range.isSome then b else 0)
      else if d.dir == some .output then
        for b in d.indices do outs := outs.push (p, if d.range.isSome then b else 0)
  return (ins, outs)

/-- One audited clock-domain summary row produced during multi-clock netlist elaboration. -/
structure ClockDomainAuditEntry where
  domainIdx : Nat
  clockRoot : String
  polarity : String
  elabCount : Nat
  expectedCount : Nat := 0
  exactMatch : Bool := true
  deriving Repr, Inhabited

/-- Elaborated whole-chip multi-clock netlist bundle with cut blackbox ports and domain audit. -/
structure FullChipIcgElab where
  nlTicks          : ElabNetlist
  report           : ClockTraceReport
  domains          : Array ClockDomain
  cutSramPorts     : List CutBlackboxPort
  piBitKeysMsb     : Array (String × Nat)
  poBitKeysMsb     : Array (String × Nat)
  domainAudit      : Array ClockDomainAuditEntry

/-! ## 4. Bijective Permutation `RMap` Verification & Inversion -/

/-- Strictly check that `rm` defines a 1-to-1 signed bijection on `numFlops` registers:
- `rm.entries.size == numFlops`,
- every entry is `.goldBit idx _` with `idx < numFlops` (no `.free`, no `.constVal`),
- every Gold latch index `0 .. numFlops - 1` is mapped to by **exactly one** Impl latch. -/
def checkBijectivePermRMap (rm : RMap) (numFlops : Nat) : Bool := Id.run do
  if rm.entries.size != numFlops then
    return false
  let mut seen : Array Bool := Array.replicate numFlops false
  for i in [0:numFlops] do
    match rm.entries.getD i .free with
    | .goldBit idx _ =>
      if idx >= numFlops then
        return false
      if seen[idx]! then
        return false
      seen := seen.set! idx true
    | .constVal _ => return false
    | .free => return false
  return seen.all id

/-- Detailed diagnostic version of `checkBijectivePermRMap`, returning `.ok (numFlops, invCount)`
where `invCount` is the number of inverted (`inv = true`) entries, or an exact error naming the
first violating entry. -/
def verifyBijectivePermRMap (rm : RMap) (numFlops : Nat) (allowInv : Bool := true) :
    Except String (Nat × Nat) := do
  if rm.entries.size != numFlops then
    .error s!"RMap length mismatch: rm.entries.size={rm.entries.size} != numFlops={numFlops}"
  let mut seenBy : Array (Option Nat) := Array.replicate numFlops none
  let mut invCount : Nat := 0
  for i in [0:numFlops] do
    match rm.entries.getD i .free with
    | .goldBit idx inv =>
      if idx >= numFlops then
        .error s!"RMap entry[{i}] targets out-of-range goldBit {idx} >= {numFlops}"
      if inv && !allowInv then
        .error s!"RMap entry[{i}] has inv=true on goldBit {idx} with allowInv=false"
      if inv then
        invCount := invCount + 1
      match seenBy[idx]! with
      | some prev =>
        .error s!"RMap not injective: impl latches {prev} and {i} both map to goldBit {idx}"
      | none =>
        seenBy := seenBy.set! idx (some i)
    | .constVal v =>
      .error s!"RMap not bijective: entry[{i}] is .constVal {v} (expected .goldBit)"
    | .free =>
      .error s!"RMap not bijective: entry[{i}] is .free (expected .goldBit)"
  for gIdx in [0:numFlops] do
    if seenBy[gIdx]!.isNone then
      .error s!"RMap not surjective: goldBit {gIdx} has no mapped impl latch"
  .ok (numFlops, invCount)

/-- Invert a bijective permutation `RMap`: returns `invArr` of size `numFlops` such that
`invArr[goldIdx] = (implIdx, inv)` iff `rm.entries[implIdx] = .goldBit goldIdx inv`. -/
def invertBijectivePermRMap (rm : RMap) (numFlops : Nat) :
    Except String (Array (Nat × Bool)) := do
  let _ ← verifyBijectivePermRMap rm numFlops true
  let mut invArr : Array (Nat × Bool) := Array.replicate numFlops (0, false)
  for implIdx in [0:numFlops] do
    match rm.entries.getD implIdx .free with
    | .goldBit goldIdx inv =>
      invArr := invArr.set! goldIdx (implIdx, inv)
    | _ => .error s!"internal error: non-goldBit entry at {implIdx} after bijective check"
  .ok invArr

/-- Translate Gold state bit indices into Impl latch indices via a bijective `RMap`. -/
def goldLatchesToImplLatches (rm : RMap) (numFlops : Nat) (goldIdxs : Array Nat) :
    Except String (Array Nat) := do
  let invArr ← invertBijectivePermRMap rm numFlops
  let mut out : Array Nat := Array.mkEmpty goldIdxs.size
  for gIdx in goldIdxs do
    if gIdx >= numFlops then
      .error s!"goldLatchesToImplLatches: gold index {gIdx} >= {numFlops}"
    out := out.push (invArr[gIdx]!).1
  .ok out

/-! ## 5. AIGER PI/PO Remapping, Active-COI Slicing & Named PO Sharding -/

/-- Remap shared Gold PI aliases (mapping redundant PI indices to their canonical PI index) inside
a Gold `AigerSeq`. -/
def applyGoldPiAliases (g : AigerSeq) (aliases : Std.HashMap Nat Nat) : AigerSeq := Id.run do
  if aliases.isEmpty then return g
  let nI := g.I
  let mapLit (lit : UInt32) : UInt32 :=
    let v := (lit >>> 1).toNat
    if v ≥ 1 && v ≤ nI then
      match aliases.get? (v - 1) with
      | some tgt => UInt32.ofNat ((2 * (tgt + 1)) ||| (lit.toNat &&& 1))
      | none => lit
    else lit
  let newAnds := g.ands.map fun (a, b) =>
    let a' := mapLit a; let b' := mapLit b
    if a' ≤ b' then (a', b') else (b', a')
  { g with
    latchNext := g.latchNext.map mapLit
    outs := g.outs.map mapLit
    ands := newAnds }

/-- Remap an implementation `AigerSeq`'s PIs and POs to match Gold's exact `I` and `O` numbering,
rejecting any active cone that touches an unmapped PI. -/
def remapImplAigerToGoldIo (gImplRaw : AigerSeq) (goldI goldO : Nat)
    (implPiToGoldPi : Array (Option Nat)) (goldPoToImplPo : Array (Option Nat))
    (piNames : Array (String × Nat)) (numTicks : Nat) : Except String AigerSeq := do
  let nI := gImplRaw.I; let nL := gImplRaw.L
  if implPiToGoldPi.size != nI then .error s!"PI size mismatch {implPiToGoldPi.size} != {nI}"
  if goldPoToImplPo.size != goldO then .error s!"PO size mismatch {goldPoToImplPo.size} != {goldO}"
  let mut roots : Array UInt32 := Array.mkEmpty (nL + goldO)
  for l in gImplRaw.latchNext do roots := roots.push l
  for optPo in goldPoToImplPo do
    if let some poIdx := optPo then roots := roots.push (gImplRaw.outs.getD poIdx 0)
  let mut visited : Std.HashSet Nat := {}
  let mut andOrder : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := Array.mkEmpty (roots.size * 2)
  for lit in roots do
    let v := (lit >>> 1).toNat
    if v != 0 then stack := stack.push (v, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!; stack := stack.pop
    if v == 0 then continue
    if expanded then
      if v > nI + nL then andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if implPiToGoldPi[piIdx]!.isNone then
          let nm :=
            if piIdx < numTicks then s!"tick#{piIdx}"
            else s!"{piNames.getD (piIdx - numTicks) ("?", 0)}"
          .error s!"active silicon COI touches unmapped PI #{piIdx} ({nm})"
      else if v > nI + nL then
        let aIdx := v - (nI + nL + 1)
        let (aLit, bLit) := gImplRaw.ands.getD aIdx (0, 0)
        stack := stack.push (v, true)
        let vb := (bLit >>> 1).toNat; let va := (aLit >>> 1).toNat
        if vb != 0 && !visited.contains vb then stack := stack.push (vb, false)
        if va != 0 && !visited.contains va then stack := stack.push (va, false)
  let mut varLit : Std.HashMap Nat Nat := {}
  varLit := varLit.insert 0 0
  for p in [0:nI] do
    if let some gp := implPiToGoldPi[p]! then varLit := varLit.insert (p + 1) (2 * (gp + 1))
  for u in [0:nL] do varLit := varLit.insert (nI + 1 + u) (2 * (goldI + 1 + u))
  let evalLit (mp : Std.HashMap Nat Nat) (oldLit : UInt32) : Nat :=
    let base := mp.getD (oldLit >>> 1).toNat 0
    if (oldLit &&& 1) == 1 then base ^^^ 1 else base
  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  let mut strash : Std.HashMap (UInt32 × UInt32) Nat := {}
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := gImplRaw.ands.getD aIdx (0, 0)
    let la := evalLit varLit aOld; let lb := evalLit varLit bOld
    let mut resLit : Nat := 0
    if la == 0 || lb == 0 || la == (lb ^^^ 1) then resLit := 0
    else if la == 1 then resLit := lb
    else if lb == 1 || la == lb then resLit := la
    else
      let lo := if la ≤ lb then la else lb; let hi := if la ≤ lb then lb else la
      let key : UInt32 × UInt32 := (UInt32.ofNat lo, UInt32.ofNat hi)
      match strash.get? key with
      | some hit => resLit := hit
      | none =>
        let freshLit := 2 * (goldI + nL + 1 + newAnds.size)
        newAnds := newAnds.push key; strash := strash.insert key freshLit; resLit := freshLit
    varLit := varLit.insert oldV resLit
  let newLatchNext := gImplRaw.latchNext.map fun l => UInt32.ofNat (evalLit varLit l)
  let newOuts := goldPoToImplPo.map fun optPo =>
    match optPo with
    | some poIdx => UInt32.ofNat (evalLit varLit (gImplRaw.outs.getD poIdx 0))
    | none => 0
  .ok { I := goldI, L := nL, O := goldO, A := newAnds.size
      , latchNext := newLatchNext, latchReset := Array.replicate nL .undef, outs := newOuts
      , ands := newAnds }

/-- Result of slicing a shard's active COI out of a full `(gGold, gImpl, rm)` pair. -/
structure SlicedShardPair where
  gGold : AigerSeq
  gImpl : AigerSeq
  rm : RMap
  latchCount : Nat
  poCount : Nat
  comparePoints : Nat
  usedCombFallback : Bool
  deriving Repr

/-- Key identifying a shared primary input in a sliced COI shard. -/
inductive SharedPiKey where
  | origPi (piIdx : Nat)
  | goldLatch (gIdx : Nat)
  | freeImplLatch (uIdx : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Deduplicate an `Array Nat` while preserving first-seen order. -/
def dedupNatArray (xs : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := Array.mkEmpty xs.size
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

/-- Iterative post-order DFS over `src : AigerSeq` collecting only reachable non-const PIs,
reachable latches, and reachable AND gates (in topological post-order) from `rootLits`. -/
def collectActiveCoi (src : AigerSeq) (constPis : Std.HashMap Nat Bool)
    (rootLits : Array UInt32) : (Array Nat × Array Nat × Array Nat) := Id.run do
  let nI := src.I; let nL := src.L
  let mut visited : Std.HashSet Nat := {}
  let mut usedPis : Array Nat := #[]
  let mut usedLatches : Array Nat := #[]
  let mut andOrder : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := Array.mkEmpty (rootLits.size * 2)
  for lit in rootLits do
    let v := (lit >>> 1).toNat
    if v != 0 then stack := stack.push (v, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!; stack := stack.pop
    if v == 0 then continue
    if expanded then
      if v > nI + nL then andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if !constPis.contains piIdx then usedPis := usedPis.push piIdx
      else if v ≤ nI + nL then
        usedLatches := usedLatches.push (v - (nI + 1))
      else
        let aIdx := v - (nI + nL + 1)
        let (aLit, bLit) := src.ands.getD aIdx (0, 0)
        stack := stack.push (v, true)
        let vb := (bLit >>> 1).toNat; let va := (aLit >>> 1).toNat
        if vb != 0 && !visited.contains vb then stack := stack.push (vb, false)
        if va != 0 && !visited.contains va then stack := stack.push (va, false)
  return (usedPis, usedLatches, andOrder)

/-- Evaluate an old AIGER literal under a remapped variable-to-literal table. -/
def evalRemappedLit (varLit : Std.HashMap Nat Nat) (oldLit : UInt32) : Nat :=
  let v := (oldLit >>> 1).toNat
  let base := varLit.getD v 0
  if (oldLit &&& 1) == 1 then base ^^^ 1 else base

/-- Rebuild a structurally-hashed, constant-folded sub-AIG over `andOrder` with canonical
`(lo, hi)` (`lo ≤ hi`) AND operand ordering satisfying `AigerSeq.Wf`. -/
def rebuildAndsStrashed (src : AigerSeq) (newI newL : Nat)
    (initVarLit : Std.HashMap Nat Nat) (andOrder : Array Nat) :
    (Std.HashMap Nat Nat × Array (UInt32 × UInt32)) := Id.run do
  let nI := src.I; let nL := src.L
  let mut varLit := initVarLit
  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  let mut strash : Std.HashMap (UInt32 × UInt32) Nat := {}
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := src.ands.getD aIdx (0, 0)
    let la := evalRemappedLit varLit aOld; let lb := evalRemappedLit varLit bOld
    let mut resLit : Nat := 0
    if la == 0 || lb == 0 || la == (lb ^^^ 1) then resLit := 0
    else if la == 1 then resLit := lb
    else if lb == 1 || la == lb then resLit := la
    else
      let lo := if la ≤ lb then la else lb; let hi := if la ≤ lb then lb else la
      let key : UInt32 × UInt32 := (UInt32.ofNat lo, UInt32.ofNat hi)
      match strash.get? key with
      | some hitLit => resLit := hitLit
      | none =>
        let freshLit := 2 * (newI + newL + 1 + newAnds.size)
        newAnds := newAnds.push key; strash := strash.insert key freshLit; resLit := freshLit
    varLit := varLit.insert oldV resLit
  return (varLit, newAnds)

/-- Insert a shared PI key into `(arr, mp)` if not already present. -/
def addSharedPiKey (key : SharedPiKey)
    (arr : Array SharedPiKey) (mp : Std.HashMap SharedPiKey Nat) :
    Array SharedPiKey × Std.HashMap SharedPiKey Nat :=
  if mp.contains key then (arr, mp) else (arr.push key, mp.insert key arr.size)

/-- Slice the active COI of `(latchIdxs, poIdxs)` out of `(gGold, gImpl, rm)` into a pure
combinational miter pair (`L = 0`, `O = ownedImpl.size + selPos.size`, `rm.entries = #[]`),
promoting every referenced PI and state latch into the unified shared PI space (with `rm`
inversions and `rm.piConsts` / `.constVal` constant-folded). -/
def slicePairCoiComb (gGold gImpl : AigerSeq) (rm : RMap)
    (latchIdxs poIdxs : Array Nat) : Except String SlicedShardPair := do
  if gGold.I != gImpl.I then
    .error s!"slicePairCoiComb: PI mismatch gGold.I={gGold.I} vs gImpl.I={gImpl.I}"
  if gGold.O != gImpl.O then
    .error s!"slicePairCoiComb: PO mismatch gGold.O={gGold.O} vs gImpl.O={gImpl.O}"
  if !checkRMapWf rm gGold.I gGold.L gImpl.L then
    .error s!"slicePairCoiComb: checkRMapWf failed (I={gGold.I}, L0={gGold.L}, L1={gImpl.L})"
  let ownedImpl := dedupNatArray latchIdxs
  let selPos := dedupNatArray poIdxs
  if ownedImpl.isEmpty && selPos.isEmpty then
    .error "slicePairCoiComb: empty shard (both latchIdxs and poIdxs are empty)"
  let mut ownedGold : Array Nat := #[]
  let mut ownedGoldSet : Std.HashSet Nat := {}
  for u in ownedImpl do
    if u >= gImpl.L then .error s!"slicePairCoiComb: latch index {u} >= gImpl.L={gImpl.L}"
    match rm.entries.getD u .free with
    | .goldBit gIdx _ =>
      if !ownedGoldSet.contains gIdx then
        ownedGoldSet := ownedGoldSet.insert gIdx; ownedGold := ownedGold.push gIdx
    | .constVal _ => pure ()
    | .free => .error s!"slicePairCoiComb: requested impl latch {u} is .free in RMap"
  for j in selPos do
    if j >= gImpl.O then .error s!"slicePairCoiComb: PO index {j} >= gImpl.O={gImpl.O}"
  let mut constPis : Std.HashMap Nat Bool := {}
  for (p, b) in rm.piConsts do constPis := constPis.insert p b
  let mut goldRoots : Array UInt32 := Array.mkEmpty (ownedGold.size + selPos.size)
  for gIdx in ownedGold do goldRoots := goldRoots.push (gGold.latchNext.getD gIdx 0)
  for j in selPos do goldRoots := goldRoots.push (gGold.outs.getD j 0)
  let mut implRoots : Array UInt32 := Array.mkEmpty (ownedImpl.size + selPos.size)
  for u in ownedImpl do implRoots := implRoots.push (gImpl.latchNext.getD u 0)
  for j in selPos do implRoots := implRoots.push (gImpl.outs.getD j 0)
  let (goldPis, goldLatches, goldAndOrder) := collectActiveCoi gGold constPis goldRoots
  let (implPis, implLatches, implAndOrder) := collectActiveCoi gImpl constPis implRoots
  let mut sharedPis : Array SharedPiKey := #[]
  let mut sharedPiPos : Std.HashMap SharedPiKey Nat := {}
  for p in goldPis do
    let (a, m) := addSharedPiKey (.origPi p) sharedPis sharedPiPos; sharedPis := a; sharedPiPos := m
  for p in implPis do
    let (a, m) := addSharedPiKey (.origPi p) sharedPis sharedPiPos; sharedPis := a; sharedPiPos := m
  for gIdx in goldLatches do
    let (a, m) := addSharedPiKey (.goldLatch gIdx) sharedPis sharedPiPos
    sharedPis := a; sharedPiPos := m
  for u in implLatches do
    match rm.entries.getD u .free with
    | .goldBit gIdx _ =>
      let (a, m) := addSharedPiKey (.goldLatch gIdx) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    | .free =>
      let (a, m) := addSharedPiKey (.freeImplLatch u) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    | .constVal _ => pure ()
  let newI := sharedPis.size
  let totalO := ownedImpl.size + selPos.size
  let mut goldVarLit : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  for (p, b) in rm.piConsts do goldVarLit := goldVarLit.insert (p + 1) (if b then 1 else 0)
  for slot in [0:sharedPis.size] do
    let lit := 2 * (slot + 1)
    match sharedPis[slot]! with
    | .origPi p => goldVarLit := goldVarLit.insert (p + 1) lit
    | .goldLatch gIdx => goldVarLit := goldVarLit.insert (gGold.I + 1 + gIdx) lit
    | .freeImplLatch _ => pure ()
  let (goldVarLit2, goldNewAnds) := rebuildAndsStrashed gGold newI 0 goldVarLit goldAndOrder
  let mut implVarLit : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  for (p, b) in rm.piConsts do implVarLit := implVarLit.insert (p + 1) (if b then 1 else 0)
  for slot in [0:sharedPis.size] do
    let lit := 2 * (slot + 1)
    match sharedPis[slot]! with
    | .origPi p => implVarLit := implVarLit.insert (p + 1) lit
    | .freeImplLatch u => implVarLit := implVarLit.insert (gImpl.I + 1 + u) lit
    | .goldLatch _ => pure ()
  for u in implLatches do
    match rm.entries.getD u .free with
    | .constVal b => implVarLit := implVarLit.insert (gImpl.I + 1 + u) (if b then 1 else 0)
    | .goldBit gIdx inv =>
      let slot := sharedPiPos.get! (.goldLatch gIdx)
      implVarLit :=
        implVarLit.insert (gImpl.I + 1 + u) ((2 * (slot + 1)) ^^^ (if inv then 1 else 0))
    | .free => pure ()
  let (implVarLit2, implNewAnds) := rebuildAndsStrashed gImpl newI 0 implVarLit implAndOrder
  let mut goldOuts : Array UInt32 := Array.mkEmpty totalO
  let mut implOuts : Array UInt32 := Array.mkEmpty totalO
  for u in ownedImpl do
    let gLit : Nat :=
      match rm.entries.getD u .free with
      | .goldBit gIdx inv =>
        (evalRemappedLit goldVarLit2 (gGold.latchNext.getD gIdx 0)) ^^^ (if inv then 1 else 0)
      | .constVal b => if b then 1 else 0
      | .free => 0
    goldOuts := goldOuts.push (UInt32.ofNat gLit)
    implOuts :=
      implOuts.push (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.latchNext.getD u 0)))
  for j in selPos do
    goldOuts := goldOuts.push (UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.outs.getD j 0)))
    implOuts := implOuts.push (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.outs.getD j 0)))
  let gGoldShard : AigerSeq :=
    { I := newI, L := 0, O := totalO, A := goldNewAnds.size
    , latchNext := #[], latchReset := #[], outs := goldOuts, ands := goldNewAnds }
  let gImplShard : AigerSeq :=
    { I := newI, L := 0, O := totalO, A := implNewAnds.size
    , latchNext := #[], latchReset := #[], outs := implOuts, ands := implNewAnds }
  return {
    gGold := gGoldShard, gImpl := gImplShard, rm := { entries := #[], piConsts := [] }
    latchCount := ownedImpl.size, poCount := selPos.size, comparePoints := totalO
    usedCombFallback := true
  }

/-- Slice ONLY the active cone-of-influence of `(latchIdxs, poIdxs)` out of `(gGold, gImpl, rm)`.
Emits a sequential `(gGoldShard, gImplShard, rmShard)` pair whenever `rm` has no non-bijective
alias on `latchIdxs`, falling back to `slicePairCoiComb` otherwise. -/
def slicePairCoi (gGold gImpl : AigerSeq) (rm : RMap)
    (latchIdxs poIdxs : Array Nat) : Except String SlicedShardPair := do
  if gGold.I != gImpl.I then
    .error s!"slicePairCoi: PI mismatch gGold.I={gGold.I} vs gImpl.I={gImpl.I}"
  if gGold.O != gImpl.O then
    .error s!"slicePairCoi: PO mismatch gGold.O={gGold.O} vs gImpl.O={gImpl.O}"
  if !checkRMapWf rm gGold.I gGold.L gImpl.L then
    .error s!"slicePairCoi: checkRMapWf failed (I={gGold.I}, L0={gGold.L}, L1={gImpl.L})"
  let ownedImpl := dedupNatArray latchIdxs
  let selPos := dedupNatArray poIdxs
  if ownedImpl.isEmpty && selPos.isEmpty then
    .error "slicePairCoi: empty shard (both latchIdxs and poIdxs are empty)"
  let mut ownedImplPos : Std.HashMap Nat Nat := {}
  let mut ownedGold : Array Nat := #[]
  let mut ownedGoldPos : Std.HashMap Nat Nat := {}
  for k in [0:ownedImpl.size] do
    let u := ownedImpl[k]!
    if u >= gImpl.L then .error s!"slicePairCoi: latch index {u} >= gImpl.L={gImpl.L}"
    ownedImplPos := ownedImplPos.insert u k
    match rm.entries.getD u .free with
    | .goldBit gIdx _ =>
      if !ownedGoldPos.contains gIdx then
        ownedGoldPos := ownedGoldPos.insert gIdx ownedGold.size
        ownedGold := ownedGold.push gIdx
    | .constVal _ => pure ()
    | .free => .error s!"slicePairCoi: requested impl latch {u} is .free in RMap"
  for j in selPos do
    if j >= gImpl.O then .error s!"slicePairCoi: PO index {j} >= gImpl.O={gImpl.O}"
  let mut constPis : Std.HashMap Nat Bool := {}
  for (p, b) in rm.piConsts do constPis := constPis.insert p b
  let mut goldRoots : Array UInt32 := Array.mkEmpty (ownedGold.size + selPos.size)
  for gIdx in ownedGold do goldRoots := goldRoots.push (gGold.latchNext.getD gIdx 0)
  for j in selPos do goldRoots := goldRoots.push (gGold.outs.getD j 0)
  let mut implRoots : Array UInt32 := Array.mkEmpty (ownedImpl.size + selPos.size)
  for u in ownedImpl do implRoots := implRoots.push (gImpl.latchNext.getD u 0)
  for j in selPos do implRoots := implRoots.push (gImpl.outs.getD j 0)
  let (goldPis, goldLatches, goldAndOrder) := collectActiveCoi gGold constPis goldRoots
  let (implPis, implLatches, implAndOrder) := collectActiveCoi gImpl constPis implRoots
  let mut hasNonBijAlias := false
  for u in implLatches do
    if !ownedImplPos.contains u then
      match rm.entries.getD u .free with
      | .goldBit gIdx _ => if ownedGoldPos.contains gIdx then hasNonBijAlias := true
      | _ => pure ()
  if hasNonBijAlias then
    return ← slicePairCoiComb gGold gImpl rm latchIdxs poIdxs
  let mut sharedPis : Array SharedPiKey := #[]
  let mut sharedPiPos : Std.HashMap SharedPiKey Nat := {}
  for p in goldPis do
    let (a, m) := addSharedPiKey (.origPi p) sharedPis sharedPiPos; sharedPis := a; sharedPiPos := m
  for p in implPis do
    let (a, m) := addSharedPiKey (.origPi p) sharedPis sharedPiPos; sharedPis := a; sharedPiPos := m
  for gIdx in goldLatches do
    if !ownedGoldPos.contains gIdx then
      let (a, m) := addSharedPiKey (.goldLatch gIdx) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
  for u in implLatches do
    if !ownedImplPos.contains u then
      match rm.entries.getD u .free with
      | .goldBit gIdx _ =>
        let (a, m) := addSharedPiKey (.goldLatch gIdx) sharedPis sharedPiPos
        sharedPis := a; sharedPiPos := m
      | .free =>
        let (a, m) := addSharedPiKey (.freeImplLatch u) sharedPis sharedPiPos
        sharedPis := a; sharedPiPos := m
      | .constVal _ => pure ()
  let newI := sharedPis.size; let newL0 := ownedGold.size
  let newL1 := ownedImpl.size; let newO := selPos.size
  let mut goldVarLit : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  for (p, b) in rm.piConsts do goldVarLit := goldVarLit.insert (p + 1) (if b then 1 else 0)
  for slot in [0:sharedPis.size] do
    let lit := 2 * (slot + 1)
    match sharedPis[slot]! with
    | .origPi p => goldVarLit := goldVarLit.insert (p + 1) lit
    | .goldLatch gIdx => goldVarLit := goldVarLit.insert (gGold.I + 1 + gIdx) lit
    | .freeImplLatch _ => pure ()
  for k in [0:newL0] do
    goldVarLit := goldVarLit.insert (gGold.I + 1 + ownedGold[k]!) (2 * (newI + 1 + k))
  let (goldVarLit2, goldNewAnds) := rebuildAndsStrashed gGold newI newL0 goldVarLit goldAndOrder
  let goldLatchNext := ownedGold.map fun gIdx =>
    UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.latchNext.getD gIdx 0))
  let goldOuts := selPos.map fun j =>
    UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.outs.getD j 0))
  let mut implVarLit : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  for (p, b) in rm.piConsts do implVarLit := implVarLit.insert (p + 1) (if b then 1 else 0)
  for slot in [0:sharedPis.size] do
    let lit := 2 * (slot + 1)
    match sharedPis[slot]! with
    | .origPi p => implVarLit := implVarLit.insert (p + 1) lit
    | .freeImplLatch u => implVarLit := implVarLit.insert (gImpl.I + 1 + u) lit
    | .goldLatch _ => pure ()
  for k in [0:newL1] do
    implVarLit := implVarLit.insert (gImpl.I + 1 + ownedImpl[k]!) (2 * (newI + 1 + k))
  for u in implLatches do
    if !ownedImplPos.contains u then
      match rm.entries.getD u .free with
      | .constVal b => implVarLit := implVarLit.insert (gImpl.I + 1 + u) (if b then 1 else 0)
      | .goldBit gIdx inv =>
        let slot := sharedPiPos.get! (.goldLatch gIdx)
        implVarLit :=
          implVarLit.insert (gImpl.I + 1 + u) ((2 * (slot + 1)) ^^^ (if inv then 1 else 0))
      | .free => pure ()
  let (implVarLit2, implNewAnds) := rebuildAndsStrashed gImpl newI newL1 implVarLit implAndOrder
  let implLatchNext := ownedImpl.map fun u =>
    UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.latchNext.getD u 0))
  let implOuts := selPos.map fun j =>
    UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.outs.getD j 0))
  let mut rmEntries : Array RMapEntry := Array.mkEmpty newL1
  for u in ownedImpl do
    match rm.entries.getD u .free with
    | .goldBit gIdx inv => rmEntries := rmEntries.push (.goldBit (ownedGoldPos.get! gIdx) inv)
    | .constVal b => rmEntries := rmEntries.push (.constVal b)
    | .free => .error s!"internal error: unexpected .free on owned impl latch {u}"
  let gGoldShard : AigerSeq :=
    { I := newI, L := newL0, O := newO, A := goldNewAnds.size
    , latchNext := goldLatchNext, latchReset := Array.replicate newL0 .undef
    , outs := goldOuts, ands := goldNewAnds }
  let gImplShard : AigerSeq :=
    { I := newI, L := newL1, O := newO, A := implNewAnds.size
    , latchNext := implLatchNext, latchReset := Array.replicate newL1 .undef
    , outs := implOuts, ands := implNewAnds }
  let rmShard : RMap := { entries := rmEntries, piConsts := [] }
  if !checkRMapWf rmShard gGoldShard.I gGoldShard.L gImplShard.L then
    .error "slicePairCoi: internal checkRMapWf failed on sliced shard"
  return {
    gGold := gGoldShard, gImpl := gImplShard, rm := rmShard
    latchCount := newL1, poCount := newO, comparePoints := newL1 + newO
    usedCombFallback := false
  }

/-- Slice ONLY the active COI of primary outputs `poIdxs` out of `(gGold, gImpl, rm)`. -/
def slicePairPoCoi (gGold gImpl : AigerSeq) (rm : RMap) (poIdxs : Array Nat) :
    Except String SlicedShardPair :=
  slicePairCoi gGold gImpl rm #[] poIdxs

/-- Slice ONLY the active COI of primary outputs selected by a Boolean mask `poMask`. -/
def slicePairPoCoiByMask (gGold gImpl : AigerSeq) (rm : RMap) (poMask : Array Bool) :
    Except String SlicedShardPair := do
  let mut idxs : Array Nat := #[]
  for j in [0:min gImpl.O poMask.size] do
    if poMask[j]! then idxs := idxs.push j
  if idxs.isEmpty then .error "slicePairPoCoiByMask: mask selected 0 primary outputs"
  slicePairPoCoi gGold gImpl rm idxs

/-- Slice ONLY the active COI of primary outputs whose names in `poNames` satisfy `pred`. -/
def slicePairPoCoiByName (gGold gImpl : AigerSeq) (rm : RMap)
    (poNames : Array String) (pred : String → Bool) : Except String SlicedShardPair := do
  if poNames.size != gImpl.O then
    .error s!"slicePairPoCoiByName: poNames.size={poNames.size} != gImpl.O={gImpl.O}"
  let mut idxs : Array Nat := #[]
  for j in [0:poNames.size] do
    if pred poNames[j]! then idxs := idxs.push j
  if idxs.isEmpty then .error "slicePairPoCoiByName: predicate matched 0 primary outputs"
  slicePairPoCoi gGold gImpl rm idxs

/-- Constant-fold selected PIs and Gold latches (mapped to Impl latches via bijective `rm`) in both
`gGold` and `gImpl`, then slice the active COI of `implLatchIdxs` via `slicePairCoi`. -/
def slicePairConstLatches (gGold gImpl : AigerSeq) (rm : RMap)
    (implLatchIdxs : Array Nat)
    (constPis : List (Nat × Bool)) (constGoldLatches : List (Nat × Bool)) :
    Except String (AigerSeq × AigerSeq × RMap) := do
  let invArr ← invertBijectivePermRMap rm gImpl.L
  let foldAiger (src : AigerSeq) (cPis : Std.HashMap Nat Bool) (cLats : Std.HashMap Nat Bool)
      : AigerSeq := Id.run do
    let nI := src.I; let nL := src.L
    let mut varLit : Array UInt32 := Array.mkEmpty (nI + nL + src.A + 1)
    varLit := varLit.push 0
    for i in [0:nI] do
      match cPis.get? i with
      | some b => varLit := varLit.push (if b then 1 else 0)
      | none   => varLit := varLit.push (UInt32.ofNat (2 * (i + 1)))
    for l in [0:nL] do
      match cLats.get? l with
      | some b => varLit := varLit.push (if b then 1 else 0)
      | none   => varLit := varLit.push (UInt32.ofNat (2 * (nI + 1 + l)))
    let eval (vl : Array UInt32) (lit : UInt32) : UInt32 :=
      let base := vl[(lit >>> 1).toNat]!
      if (lit &&& 1) == 1 then base ^^^ 1 else base
    let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty src.A
    for (aOld, bOld) in src.ands do
      let la := eval varLit aOld; let lb := eval varLit bOld
      let mut res : UInt32 := 0
      if la == 0 || lb == 0 || la == (lb ^^^ 1) then res := 0
      else if la == 1 then res := lb
      else if lb == 1 || la == lb then res := la
      else
        let id := UInt32.ofNat (2 * (nI + nL + 1 + newAnds.size))
        let lo := if la ≤ lb then la else lb; let hi := if la ≤ lb then lb else la
        newAnds := newAnds.push (lo, hi)
        res := id
      varLit := varLit.push res
    { src with
      A := newAnds.size, latchNext := src.latchNext.map (eval varLit)
      outs := src.outs.map (eval varLit), ands := newAnds }
  let mut cPiMap : Std.HashMap Nat Bool := {}
  for (p, b) in rm.piConsts ++ constPis do cPiMap := cPiMap.insert p b
  let mut cGoldMap : Std.HashMap Nat Bool := {}
  let mut cImplMap : Std.HashMap Nat Bool := {}
  for (gL, b) in constGoldLatches do
    let (iL, inv) := invArr[gL]!
    cGoldMap := cGoldMap.insert gL b
    cImplMap := cImplMap.insert iL (if inv then !b else b)
  let gG' := foldAiger gGold cPiMap cGoldMap
  let gI' := foldAiger gImpl cPiMap cImplMap
  let rm0 : RMap := { rm with piConsts := [] }
  let sp ← slicePairCoi gG' gI' rm0 implLatchIdxs #[]
  return (sp.gGold, sp.gImpl, sp.rm)

/-- Pure verification mode selected for a CEC shard. -/
inductive CecShardMode where
  /-- Verified front-door binary AIGER+RMAP1 sequential miter check (`FDP1` / `cecFd`). -/
  | cecFd
  /-- Algebraic multiplier / arithmetic cut check via ARiSCA (`arisca`). -/
  | arisca
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for a `CecShardMode`. -/
def CecShardMode.label : CecShardMode → String
  | .cecFd => "cecFd"
  | .arisca => "arisca"

/-- Specification of one named COI shard (latch subset, PO subset, and solver mode). -/
structure CecShard where
  name : String
  latchIdxs : Array Nat := #[]
  poIdxs : Array Nat := #[]
  mode : CecShardMode := .cecFd
  notes : String := ""
  deriving Repr, Inhabited

/-- Construct a PO-only `CecShard` (`latchIdxs := #[]`). -/
def buildPoShard (name : String) (poIdxs : Array Nat)
    (mode : CecShardMode := .cecFd) (notes : String := "") : CecShard :=
  { name := name, latchIdxs := #[], poIdxs := poIdxs, mode := mode, notes := notes }

/-- Construct a PO-only `CecShard` selecting all PO indices whose name in `poNames` satisfies
`pred` (rejecting empty matches to prevent silent zero-output shards). -/
def buildPoShardByName (name : String) (poNames : Array String) (pred : String → Bool)
    (mode : CecShardMode := .cecFd) (notes : String := "") : Except String CecShard := do
  let mut idxs : Array Nat := #[]
  for j in [0:poNames.size] do
    if pred poNames[j]! then idxs := idxs.push j
  if idxs.isEmpty then
    .error s!"buildPoShardByName `{name}`: predicate matched 0 outputs out of {poNames.size}"
  .ok (buildPoShard name idxs mode notes)

/-- Partition `poNames` into named PO-only `CecShard`s (`(shardName, pred, notes)`), returning
`(shards, uncoveredPoIdxs)` so callers can assert `uncoveredPoIdxs.isEmpty` for 100% PO coverage. -/
def buildNamedPoShards (poNames : Array String)
    (groups : Array (String × (String → Bool) × String))
    (mode : CecShardMode := .cecFd) : Except String (Array CecShard × Array Nat) := do
  let mut covered : Array Bool := Array.replicate poNames.size false
  let mut shards : Array CecShard := Array.mkEmpty groups.size
  for (nm, pred, notes) in groups do
    let sh ← buildPoShardByName nm poNames pred mode notes
    for j in sh.poIdxs do covered := covered.set! j true
    shards := shards.push sh
  let mut uncovered : Array Nat := #[]
  for j in [0:poNames.size] do
    if !covered[j]! then uncovered := uncovered.push j
  .ok (shards, uncovered)

end LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

end
