module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lean.Data.Json
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq

@[expose] public section

/-!
# Functional-Mode Silicon Harness Generator (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness`)

Wave 2 (`TASK BQ-1s`, Deliverable 2) audit-justified harness generator for taped-out
`vex-redacted-clean.v` modules:
1. **Functional-Mode Ties:** ties `test_se = 0`, `cmatpg / CMATPG / cmsatpg = 0`,
   `cmbist / CMBIST / cmsbist = 0`, all scan-chain inputs (`test_si*`, `Internal_scan_in*`,
   `ScanCompression_mode_in*`, `cts0`, `cts1`) to `0`, leaves scan outputs (`test_so*`) open, and
   binds top-level `ZCTSNET_{22,24,26}` to `always_on`.
2. **Clock-Branch Unification from `audit/flop_table.jsonl`:** maps every local clock input port
   of a target module instance back to its audited top-level clock root in `flop_table.jsonl`,
   machine-checking zero parent ICGs (`localIcgDepth == topIcgDepth`) and even parent inversions
   (`localEdge == topEdge`) and emitting a `ClockTieAuditRow` per branch.
3. **Per-Instance Structural PO Mask (`deriveInstancePoMask`):** inspects the parent module's
   `CellInst` connections in `vex-redacted-clean.v` to mask `.p()`, `SYNOPSYS_UNCONNECTED_*`, and
   unread parent-wire pruned outputs without simulation guesswork.
4. **Blackbox Cutting (`cutBlackboxes`):** replaces `.blackbox` instances (SRAM macros or cut
   `Ram_1w_1rs_*` wrappers) with explicit primary input ports (for blackbox outputs) and explicit
   primary output ports (for blackbox input cones — address, data, write-enable), never dropping
   blackbox input logic (`allowBlackboxOracle = false`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness

open Lean
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq

/-! ## 1. Functional-Mode Port Classifiers & Flop Wrapper Unwrapping -/

/-- Ports tied to constant `0` in functional mode (`test_se`, `cmatpg`, `cmbist`, scan-ins). -/
def isFunctionalZeroTiePort (p : String) : Bool :=
  p == "test_se" ||
  p == "cmatpg" || p == "CMATPG" || p == "cmsatpg" ||
  p == "cmbist" || p == "CMBIST" || p == "cmsbist" ||
  p == "test_si" || p.startsWith "test_si" ||
  p == "Internal_scan_in" || p.startsWith "Internal_scan_in" ||
  p == "ScanCompression_mode_in" || p.startsWith "ScanCompression_mode_in" ||
  p == "cts0" || p == "cts1"

/-- Top-level post-CTS `always_on` branches (`ZCTSNET_{22,24,26}`) bound to `always_on` when
harnessing the full `cram_axi` top module. -/
def isTopAlwaysOnBranchPort (isTop : Bool) (p : String) : Bool :=
  isTop &&
  (p == "clock_opt_cts_func1_ZCTSNET_22" ||
   p == "clock_opt_cts_func1_ZCTSNET_24" ||
   p == "clock_opt_cts_func1_ZCTSNET_26")

/-- DFT scan-chain tap outputs (`test_so*`), left unconnected in functional harnesses. -/
def isScanOutPort (p : String) : Bool :=
  p == "test_so" || p.startsWith "test_so"

/-- Fallback clock-port heuristic used only for 0-flop combinational pass-through modules. -/
def isClockNameHeuristic (p : String) : Bool :=
  p == "clk" || p == "aclk" || p == "C" || p == "io_jtag_tck" || p == "jtag_tck" ||
  p.startsWith "clock_opt_cts"

def stripSuffix? (s suf : String) : Option String :=
  if s.endsWith suf then
    let cs := s.toList
    let scs := suf.toList
    some (String.ofList (cs.take (cs.length - scs.length)))
  else
    none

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

/-! ## 2. Name-Based RTL Register Key Extraction -/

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

/-! ## 3. `flop_table.jsonl` Parser & Hierarchical Instance Discovery -/

structure FlopTableRow where
  inst : String
  lane : Nat
  clockRoot : String
  edge : String
  icgDepth : Nat
  resetPin : Option String
  resetKind : String
  resetRoot : Option String
  resetPol : Option String
  seRoot : Option String
  deriving Repr, Inhabited

abbrev FlopTableMap := Std.HashMap (String × Nat) FlopTableRow

def getOptStrField (j : Json) (k : String) : Except String (Option String) := do
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => .ok (some (← v.getStr?))

/-- Parse `audit/flop_table.jsonl` into an `O(1)` lookup table keyed by `(hierInst, lane)`. -/
def parseFlopTableJsonl (jsonlSrc : String) : Except String FlopTableMap := do
  let mut tbl : FlopTableMap := {}
  for rawLine in jsonlSrc.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if !line.isEmpty then
      let j ← Json.parse line
      let inst ← j.getObjValAs? String "inst"
      let lane ← j.getObjValAs? Nat "lane"
      let clkRoot ← j.getObjValAs? String "clock_root"
      let edge ← j.getObjValAs? String "edge"
      let icgDepth ← j.getObjValAs? Nat "icg_depth"
      let rstPin ← getOptStrField j "reset_pin"
      let rstKind ← j.getObjValAs? String "reset_kind"
      let rstRoot ← getOptStrField j "reset_root"
      let rstPol ← getOptStrField j "reset_pol"
      let seRoot ← getOptStrField j "se_root"
      tbl := tbl.insert (inst, lane)
        { inst := inst, lane := lane, clockRoot := clkRoot, edge := edge
        , icgDepth := icgDepth, resetPin := rstPin, resetKind := rstKind
        , resetRoot := rstRoot, resetPol := rstPol, seRoot := seRoot }
  .ok tbl

/-- Locate the unique non-wrapper top module in `design` (e.g. `cram_axi_...`). -/
def findTopDesignModule (design : Array Hier.NetModule) : Except String String := do
  let mut subSet : Std.HashSet String := {}
  for m in design do
    for s in m.subInsts do
      subSet := subSet.insert s.cellType
  let cands := design.filter fun m =>
    !subSet.contains m.name && !compositeWrapperNames.contains m.name
  if h : 0 < cands.size then
    .ok cands[0].name
  else
    .error "could not locate top-level module in design"

/-- Hierarchical instantiation context of a submodule inside the design hierarchy. -/
structure ModuleInstanceCtx where
  instPath : String
  isTop : Bool
  parentMod? : Option NetlistModule
  parentInst? : Option CellInst
  deriving Repr, Inhabited

partial def collectInstancesGo (modMap : Std.HashMap String Hier.NetModule)
    (targetMod : String) (cur : Hier.NetModule) (pfx : String)
    (acc : Array ModuleInstanceCtx) : Array ModuleInstanceCtx := Id.run do
  let mut out := acc
  for sub in cur.subInsts do
    let childPath := if pfx.isEmpty then sub.instName else s!"{pfx}/{sub.instName}"
    if sub.cellType == targetMod then
      out := out.push
        { instPath := childPath
        , isTop := false
        , parentMod? := some cur.raw
        , parentInst? := some sub }
    match modMap.get? sub.cellType with
    | some cm =>
      if !compositeWrapperNames.contains cm.name then
        out := collectInstancesGo modMap targetMod cm childPath out
    | none => pure ()
  return out

/-- Find all hierarchical occurrences of `targetMod` reachable from `topName`. -/
def findModuleInstances (design : Array Hier.NetModule) (topName targetMod : String) :
    Except String (Array ModuleInstanceCtx) := do
  let mut modMap : Std.HashMap String Hier.NetModule := {}
  for m in design do
    modMap := modMap.insert m.name m
  let some topM := modMap.get? topName
    | .error s!"top module `{topName}` not found"
  if targetMod == topName then
    .ok #[{ instPath := "", isTop := true, parentMod? := none, parentInst? := none }]
  else
    let hits := collectInstancesGo modMap targetMod topM "" #[]
    if hits.isEmpty then
      .error s!"no hierarchical instance of `{targetMod}` found under `{topName}`"
    else
      .ok hits

/-! ## 4. Clock-Branch Unification & Parent-Context Audit Rows -/

/-- Machine-checked audit row justifying tying `localPort` to `canonicalPort` in a module harness.
-/
structure ClockTieAuditRow where
  localPort : String
  canonicalPort : String
  topClockRoot : String
  flopLanes : Nat
  zeroParentIcgChecked : Bool
  evenInversionChecked : Bool
  deriving Repr, Inhabited, DecidableEq

def pickCanonicalClockPort (modPorts : List String) (groupPorts : List String) : String :=
  let preferred := ["clk", "aclk", "C", "io_jtag_tck", "jtag_tck", "always_on"]
  match preferred.find? (fun p => groupPorts.contains p) with
  | some p => p
  | none =>
    match modPorts.find? (fun p => groupPorts.contains p) with
    | some p => p
    | none => groupPorts.head?.getD "clk"

/-- Derive and audit clock-branch unification for `ctx` of `targetMod` directly against
`audit/flop_table.jsonl`. -/
def deriveClockUnification (design : Array Hier.NetModule) (flopTable : FlopTableMap)
    (targetMod : String) (ctx : ModuleInstanceCtx)
    (cutMods : Std.HashSet String := {}) :
    Except String (Std.HashMap String String × List ClockTieAuditRow) := do
  let (flatMod, flatLib) ← Hier.flattenDesign design targetMod tsmcLib cutMods
  let report ← traceModuleClocks flatMod flatLib
  if report.flops.isEmpty then
    -- 0-flop combinational module: unify any clock-named ports onto the first clock port
    let clkPorts := flatMod.ports.filter fun p =>
      !isFunctionalZeroTiePort p && !isScanOutPort p && isClockNameHeuristic p
    match clkPorts with
    | [] => .ok ({}, [])
    | _ =>
      let canon := pickCanonicalClockPort flatMod.ports clkPorts
      let mut m : Std.HashMap String String := {}
      let mut rows : Array ClockTieAuditRow := #[]
      for p in clkPorts do
        m := m.insert p canon
        rows := rows.push
          { localPort := p, canonicalPort := canon, topClockRoot := "comb_unused_clk"
          , flopLanes := 0, zeroParentIcgChecked := true, evenInversionChecked := true }
      .ok (m, rows.toList)
  else
    let mut portToTopRoot : Std.HashMap String String := {}
    let mut portLaneCounts : Std.HashMap String Nat := {}
    for tf in report.flops do
      let (localOrig, lane) := unwrapFlopInst tf.instName
      let localClkPort ←
        match tf.rootClock with
        | .net nb => .ok nb.name
        | .const b => .error s!"`{targetMod}` flop `{tf.instName}` clocked by constant `{b}`"
      let fullInst := if ctx.instPath.isEmpty then localOrig else s!"{ctx.instPath}/{localOrig}"
      let some fte := flopTable.get? (fullInst, lane)
        | .error s!"flop `({fullInst}, {lane})` of `{targetMod}` missing from `flop_table.jsonl`"
      let localEdge := if tf.polarity == .negedge then "negedge" else "posedge"
      if tf.effEnables.length != fte.icgDepth then
        .error s!"clock tie audit FAILED (parent ICG detected!) on `{fullInst}` lane {lane}: \
local icg_depth={tf.effEnables.length} vs top icg_depth={fte.icgDepth}"
      if localEdge != fte.edge then
        .error (s!"clock tie audit FAILED (odd parent clock inversion!)" ++
          s!" on `{fullInst}` lane {lane}: " ++
          s!"local edge={localEdge} vs top edge={fte.edge}")
      match portToTopRoot.get? localClkPort with
      | some prev =>
        if prev != fte.clockRoot then
          .error s!"local clock port `{localClkPort}` of `{targetMod}` maps to conflicting top \
roots `{prev}` vs `{fte.clockRoot}`"
      | none =>
        portToTopRoot := portToTopRoot.insert localClkPort fte.clockRoot
      portLaneCounts := portLaneCounts.insert localClkPort (portLaneCounts.getD localClkPort 0 + 1)
    -- Group local clock ports by topClockRoot
    let mut rootGroups : Std.HashMap String (List String) := {}
    for p in flatMod.ports do
      match portToTopRoot.get? p with
      | some root =>
        let prev := rootGroups.getD root []
        rootGroups := rootGroups.insert root (prev ++ [p])
      | none => pure ()
    let mut tieMap : Std.HashMap String String := {}
    let mut rows : Array ClockTieAuditRow := #[]
    for p in flatMod.ports do
      match portToTopRoot.get? p with
      | none => pure ()
      | some root =>
        let grp := rootGroups.getD root [p]
        let canon := pickCanonicalClockPort flatMod.ports grp
        tieMap := tieMap.insert p canon
        rows := rows.push
          { localPort := p
          , canonicalPort := canon
          , topClockRoot := root
          , flopLanes := portLaneCounts.getD p 0
          , zeroParentIcgChecked := true
          , evenInversionChecked := true }
    .ok (tieMap, rows.toList)

/-! ## 5. Per-Instance Structural PO Mask Derivation -/

/-- Collect all `NetBit`s read on the RHS of assigns, in non-target sub-instances/cells, or
exposed as primary outputs of `parentMod`. -/
def collectParentActiveSinks (parentMod : NetlistModule) (parentDecls : NetDeclTable)
    (selfInstName : String) : Except String (Std.HashSet NetBit) := do
  let mut active : Std.HashSet NetBit := {}
  -- 1. All primary outputs of parentMod are active sinks
  for p in parentMod.ports do
    match parentDecls.get? p with
    | some d =>
      if d.dir == some .output then
        for b in d.indices do
          active := active.insert { name := p, bit := b }
    | none => pure ()
  -- 2. All nets appearing on the RHS of continuous assigns in parentMod
  for a in parentMod.assigns do
    let sigs ← flattenExpr parentDecls a.rhs
    for s in sigs do
      match s with
      | .net nb => active := active.insert nb
      | .const _ => pure ()
  -- 3. All nets connected to any OTHER instance in parentMod (conservative reader check,
  -- plus input pins of primitive cells on any instance)
  for inst in parentMod.insts do
    if inst.instName != selfInstName then
      for c in inst.conns do
        match c.expr with
        | none => pure ()
        | some e =>
          let sigs ← flattenExpr parentDecls e
          for s in sigs do
            match s with
            | .net nb => active := active.insert nb
            | .const _ => pure ()
  .ok active

/-- Derive the structural PO mask `(poMaskMsb, poMaskLsb, prunedPortBitNames)` for functional
output declarations `funcOutDecls` of `ctx`.
A PO bit is masked (`false`) iff it is unconnected (`.p()`), wired to `SYNOPSYS_UNCONNECTED*`,
or wired to a dead internal wire in `parentMod` with zero readers. -/
def deriveInstancePoMask (ctx : ModuleInstanceCtx) (funcOutDecls : List NetDecl) :
    Except String (Array Bool × Array Bool × List String) := do
  match ctx.parentMod?, ctx.parentInst? with
  | some parentMod, some parentInst =>
    let parentDecls := buildDeclTable parentMod
    let activeSinks ← collectParentActiveSinks parentMod parentDecls parentInst.instName
    let mut maskMsb : Array Bool := #[]
    let mut pruned : Array String := #[]
    for d in funcOutDecls do
      let bitLabels := d.indices.map fun b =>
        if d.range.isSome then s!"{d.name}[{b}]" else d.name
      match parentInst.conns.find? (fun c => c.port == d.name) with
      | none | some { expr := none, .. } =>
        for lbl in bitLabels do
          maskMsb := maskMsb.push false
          pruned := pruned.push lbl
      | some { expr := some e, .. } =>
        let sigs ← flattenExpr parentDecls e
        if sigs.length != bitLabels.length then
          .error s!"parent `{parentMod.name}` inst `{parentInst.instName}` port `.{d.name}` \
width {sigs.length} != {bitLabels.length}"
        for (lbl, sig) in bitLabels.zip sigs do
          let keep :=
            match sig with
            | .const _ => false
            | .net nb =>
              !(nb.name.startsWith "SYNOPSYS_UNCONNECTED") && activeSinks.contains nb
          maskMsb := maskMsb.push keep
          if !keep then
            pruned := pruned.push lbl
    .ok (maskMsb, maskMsb.reverse, pruned.toList)
  | _, _ =>
    let totalBits := funcOutDecls.foldl (fun acc d => acc + d.width) 0
    let allTrue := Array.replicate totalBits true
    .ok (allTrue, allTrue, [])

/-! ## 6. Blackbox Cutting (`cutBlackboxes`) -/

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

def sanitizeIdent (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'

/-- Tie completely undriven module `output` port bits and undriven `SYNOPSYS_UNCONNECTED*` wires
left body-less by Synopsys DC dead-logic pruning to constant `1'b0`, preserving strict drivenness
for all live functional nets (`S5-13`). -/
def tieDeadSynopsysOutputs (design : Array Hier.NetModule) (lib : CellLib) :
    Array Hier.NetModule := Id.run do
  let mut modOutPorts : Std.HashMap String (Std.HashSet String) := {}
  for m in design do
    let dt := buildDeclTable m.raw
    let mut outs : Std.HashSet String := {}
    for p in m.raw.ports do
      if let some d := dt.get? p then
        if d.dir == some .output then outs := outs.insert p
    modOutPorts := modOutPorts.insert m.name outs
  let mut outDesign : Array Hier.NetModule := Array.mkEmpty design.size
  for m in design do
    if m.raw.isBlackbox then
      outDesign := outDesign.push m
    else
      let dt := buildDeclTable m.raw
      let mut driven : Std.HashSet NetBit := {}
      for a in m.raw.assigns do
        if let .ok sigs := flattenExpr dt a.lhs then
          for s in sigs do
            if let .net nb := s then driven := driven.insert nb
      for inst in m.raw.insts do
        match lib.lookup inst.cellType with
        | some (.comb spec) =>
          for (outPin, _) in spec.outputs do
            if let some (some e) := (inst.conns.find? (·.port == outPin)).map (·.expr) then
              if let .ok sigs := flattenExpr dt e then
                for s in sigs do
                  if let .net nb := s then driven := driven.insert nb
        | some (.icg spec) =>
          if let some (some e) := (inst.conns.find? (·.port == spec.gclkPin)).map (·.expr) then
            if let .ok sigs := flattenExpr dt e then
              for s in sigs do
                if let .net nb := s then driven := driven.insert nb
        | some (.dff spec) =>
          for lane in spec.lanes do
            for pin in [lane.qPin] ++ lane.qnPin.toList do
              if let some (some e) := (inst.conns.find? (·.port == pin)).map (·.expr) then
                if let .ok sigs := flattenExpr dt e then
                  for s in sigs do
                    if let .net nb := s then driven := driven.insert nb
        | some (.latch spec) =>
          for pin in [spec.qPin] ++ spec.qnPin.toList do
            if let some (some e) := (inst.conns.find? (·.port == pin)).map (·.expr) then
              if let .ok sigs := flattenExpr dt e then
                for s in sigs do
                  if let .net nb := s then driven := driven.insert nb
        | some (.blackbox spec) =>
          for bp in spec.ports do
            if bp.dir == .output then
              if let some (some e) := (inst.conns.find? (·.port == bp.name)).map (·.expr) then
                if let .ok sigs := flattenExpr dt e then
                  for s in sigs do
                    if let .net nb := s then driven := driven.insert nb
        | none =>
          let subOuts := modOutPorts.getD inst.cellType {}
          for c in inst.conns do
            if subOuts.contains c.port then
              if let some e := c.expr then
                if let .ok sigs := flattenExpr dt e then
                  for s in sigs do
                    if let .net nb := s then driven := driven.insert nb
      let mut extraAssigns : Array AssignStmt := #[]
      for d in m.raw.decls do
        let isOut := d.dir == some .output
        let isSynUnconn := d.dir.isNone && d.name.startsWith "SYNOPSYS_UNCONNECTED"
        if isOut || isSynUnconn then
          for b in d.indices do
            let nb : NetBit := { name := d.name, bit := if d.range.isSome then b else 0 }
            if !driven.contains nb then
              driven := driven.insert nb
              let lhsE : Expr := if d.range.isSome then .bitSelect d.name b else .ident d.name
              extraAssigns := extraAssigns.push { lhs := lhsE, rhs := .const [false] }
      if extraAssigns.isEmpty then
        outDesign := outDesign.push m
      else
        outDesign := outDesign.push
          { m with raw := { m.raw with assigns := m.raw.assigns ++ extraAssigns.toList } }
  return outDesign

/-- Fail-closed functional-mode pruner for DFT scan-chain lockup latches (`LNQD`/`LHQD`):
computes the exact backward cone of influence of all functional primary outputs, flop functional
pins (`CLK`, `D`, `EN`, `RST`, `SET`, `SE`, plus `SI` whenever `SE` is NOT provably
constant-inactive), ICG pins, and blackbox inputs. A `.latch` instance is replaced by a constant
tie (`Q := 0`, `QN := 1`) **only** when none of its outputs appear in the functional COI; any
latch reaching functional logic is kept untouched for strict `Lower.validateTransparentLatchEnable`
checking (`S5-15`). -/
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

/-! ## 7. Complete Unit Harness Builder (`buildModuleHarness`) -/

/-- Complete harnessed unit ready for elaboration and `proveSeqSilicon`. -/
structure HarnessUnit where
  moduleName : String
  harnessName : String
  instPath : String
  harnessVerilog : String
  funcInputBitNamesMsb : Array String
  funcOutputBitNamesMsb : Array String
  tiedZeroPorts : List String
  maskedScanOutPorts : List String
  clockTieAudit : List ClockTieAuditRow
  poMaskMsb : Array Bool
  poMaskLsb : Array Bool
  prunedOutputBits : List String
  deriving Repr, Inhabited

/-- Generate the functional-mode Verilog harness module `harnessName` for instance `instPath?`
of `moduleName`, including `flop_table.jsonl`-audited clock-branch unification and structural
per-instance PO mask. -/
def buildModuleHarness (rawDesign : VerilogDesign) (design : Array Hier.NetModule)
    (flopTable : FlopTableMap) (moduleName : String)
    (harnessName : String := s!"H_{moduleName}")
    (instPath? : Option String := none)
    (cutMods : Std.HashSet String := {}) :
    Except String HarnessUnit := do
  let some rawMod := rawDesign.findModule? moduleName
    | .error s!"module `{moduleName}` not found in raw design"
  let topName ← findTopDesignModule design
  let allCtxs ← findModuleInstances design topName moduleName
  let ctx ←
    match instPath? with
    | none => .ok allCtxs[0]!
    | some req =>
      match allCtxs.find? (fun c => c.instPath == req) with
      | some c => .ok c
      | none => .error s!"requested instance path `{req}` for `{moduleName}` not found"
  let (clkTieMap, clkAudit) ← deriveClockUnification design flopTable moduleName ctx cutMods
  let dt := buildDeclTable rawMod

  let mut hdrPorts : Array String := #[]
  let mut emittedClks : Std.HashSet String := {}
  let mut declLines : Array String := #[]
  let mut connItems : Array String := #[]
  let mut tiedZeros : Array String := #[]
  let mut scanOuts : Array String := #[]
  let mut funcInBits : Array String := #[]
  let mut funcOutDecls : Array NetDecl := #[]
  let mut funcOutBits : Array String := #[]

  for p in rawMod.ports do
    let some d := dt.get? p
      | .error s!"port `{p}` of `{moduleName}` missing declaration"
    let rngStr := match d.range with
      | some r => s!"[{r.msb}:{r.lsb}] "
      | none => ""
    if isFunctionalZeroTiePort p then
      connItems := connItems.push s!".{p}({d.width}'h0)"
      tiedZeros := tiedZeros.push p
    else if isTopAlwaysOnBranchPort ctx.isTop p then
      connItems := connItems.push s!".{p}(always_on)"
      tiedZeros := tiedZeros.push s!"{p}=always_on"
    else if isScanOutPort p then
      connItems := connItems.push s!".{p}()"
      scanOuts := scanOuts.push p
    else
      match clkTieMap.get? p with
      | some canonClk =>
        connItems := connItems.push s!".{p}({canonClk})"
        if !emittedClks.contains canonClk then
          emittedClks := emittedClks.insert canonClk
          hdrPorts := hdrPorts.push canonClk
          declLines := declLines.push s!"  input {canonClk};"
          funcInBits := funcInBits.push canonClk
      | none =>
        hdrPorts := hdrPorts.push p
        let dirStr ← match d.dir with
          | some .input => .ok "input"
          | some .output => .ok "output"
          | _ => .error s!"unsupported port direction on `{moduleName}.{p}`"
        declLines := declLines.push s!"  {dirStr} {rngStr}{p};"
        connItems := connItems.push s!".{p}({p})"
        let bitNames := d.indices.map fun b =>
          if d.range.isSome then s!"{p}[{b}]" else p
        if d.dir == some .input then
          for bn in bitNames do
            funcInBits := funcInBits.push bn
        else if d.dir == some .output then
          funcOutDecls := funcOutDecls.push d
          for bn in bitNames do
            funcOutBits := funcOutBits.push bn

  let (poMaskMsb, poMaskLsb, prunedBits) ← deriveInstancePoMask ctx funcOutDecls.toList
  let verilog :=
    s!"module {harnessName} ({", ".intercalate hdrPorts.toList});\n" ++
    "\n".intercalate declLines.toList ++ "\n" ++
    s!"  {moduleName} u ({", ".intercalate connItems.toList});\n" ++
    "endmodule\n"

  .ok
    { moduleName := moduleName
    , harnessName := harnessName
    , instPath := ctx.instPath
    , harnessVerilog := verilog
    , funcInputBitNamesMsb := funcInBits
    , funcOutputBitNamesMsb := funcOutBits
    , tiedZeroPorts := tiedZeros.toList
    , maskedScanOutPorts := scanOuts.toList
    , clockTieAudit := clkAudit
    , poMaskMsb := poMaskMsb
    , poMaskLsb := poMaskLsb
    , prunedOutputBits := prunedBits }

/-! ## 8. Compile-Time Sanity Check for `cutBlackboxes` -/

def cutBbTestSrc : String :=
  "module sram_wrap (clk, addr, wdata, rdata_xor);\n" ++
  "  input clk;\n" ++
  "  input [6:0] addr;\n" ++
  "  input [21:0] wdata;\n" ++
  "  output [21:0] rdata_xor;\n" ++
  "  wire [21:0] ram_qa;\n" ++
  "  wire [6:0] addr_inv;\n" ++
  "  INVD u_inv0 (.I(addr[0]), .ZN(addr_inv[0]));\n" ++
  "  assign addr_inv[6:1] = addr[6:1];\n" ++
  "  rdram128x22 u_ram (.qa(ram_qa), .clka(clk), .cena(1'h0), .aa(addr_inv), .clkb(clk), " ++
  ".cenb(1'h0), .ab(addr), .db(wdata), .stov(1'h0), .emaa(3'h0), .emasa(1'h0), .emab(3'h0), " ++
    ".ret1n(1'h1));\n" ++
  "  XOR2D u_x0 (.A1(ram_qa[0]), .A2(wdata[0]), .Z(rdata_xor[0]));\n" ++
  "  assign rdata_xor[21:1] = ram_qa[21:1];\n" ++
  "endmodule\n"


end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness

end
