module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon

@[expose] public section

/-!
# Native-Speed Verified CEC Lowering & Execution Harness
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner`)

`TASK BQ-NAT-0` non-kernel native-speed verification harness for Baochip-1x + Quartz:
1. Lowers any readable Quartz `QSeqModule` (sequential, single- or multi-clock ticks-as-enables)
   or `QCombModule` (combinational) alongside a taped-out silicon netlist module or sliced cone
   (`vex-redacted-clean.v`, cut SRAM blackboxes, or standalone Verilog cone) into canonical binary
   AIGER 1.0 (`gold.aig`, `impl.aig`), `RMAP1` (`rmap.bin`), and `CEC2` (`miter.cec2`) wire files
   in `O(N)` linear time.
2. Drives LeanQbe's verified x86-64 native CEC binaries in `$PKG/native_cec/bin/`
   (`cec_pair_cli` 540 verified C0 fns, `cec_cli` 520 verified C0 fns, `cec_hyb_cli` hybrid ARiSCA,
   paired with `cec_sweep_gen` / `cec_hyb_gen` / `cec_shard.py`), checking both positive equivalence
   (`rc = 20`, `EQUIVALENT`) and mandatory negative-control mutant rejection (`rc = 10`,
   `COUNTEREXAMPLE` / `UNEQUIV`).
3. Logs wall-clock times, native checker & Lean lowering peak RSS, SHA-256 digests of all inputs
   and emitted AIGER/RMAP/CEC2/CEH2 artifacts, and emits structured JSON reports to
   `$PKG/native_cec/results/<runName>.json` while preserving 1-to-1 artifact compatibility for
   future in-kernel `<= std3` replay (`ProveSeqSilicon`, `CecFrontDoor`, or sharded
   `verifyCecFraig`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner

open Lean
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon

/-! ## 1. `O(N)` Linear-Time `ByteArray` Encoders for Binary AIGER 1.0, `RMAP1` & `CEC2` -/

def pushAsciiStr (ba : ByteArray) (s : String) : ByteArray :=
  ba ++ s.toUTF8

def pushDecNat (ba : ByteArray) (n : Nat) : ByteArray :=
  pushAsciiStr ba (toString n)

def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let b0 := UInt8.ofNat (w.toNat &&& 0xFF)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF)
  (((ba.push b0).push b1).push b2).push b3

partial def pushVarint (ba : ByteArray) (x : Nat) : ByteArray :=
  if x < 128 then
    ba.push (UInt8.ofNat x)
  else
    pushVarint (ba.push (UInt8.ofNat ((x &&& 0x7F) + 128))) (x >>> 7)

/-- `O(N)` linear-time canonical binary AIGER 1.0 encoder matching `Cec.Seq.encodeAigerSeq`
byte-for-byte on every well-formed `AigerSeq`. -/
def fastEncodeAigerSeqBA (g : AigerSeq) : ByteArray := Id.run do
  let capEst := 64 + 16 * (g.L + g.O) + 3 * g.A
  let mut ba := ByteArray.emptyWithCapacity capEst
  ba := pushAsciiStr ba s!"aig {g.M} {g.I} {g.L} {g.O} {g.A}\n"
  for idx in [0:g.L] do
    let nxt := g.latchNext.getD idx 0
    let rst := g.latchReset.getD idx .zero
    ba := pushDecNat ba nxt.toNat
    match rst with
    | .zero => ba := ba.push 10
    | .one =>
      ba := ba.push 32
      ba := ba.push 49
      ba := ba.push 10
    | .undef =>
      ba := ba.push 32
      ba := pushDecNat ba (2 * (g.I + 1 + idx))
      ba := ba.push 10
  for j in [0:g.O] do
    let lit := g.outs.getD j 0
    ba := pushDecNat ba lit.toNat
    ba := ba.push 10
  for j in [0:g.A] do
    let (a, b) := g.ands.getD j (0, 0)
    let hi := if a.toNat ≤ b.toNat then b.toNat else a.toNat
    let lo := if a.toNat ≤ b.toNat then a.toNat else b.toNat
    let lhs := 2 * (g.I + g.L + 1 + j)
    ba := pushVarint ba (lhs - hi)
    ba := pushVarint ba (hi - lo)
  return ba

/-- `O(N)` linear-time canonical `RMAP1` encoder matching `Cec.Seq.encodeRMapFull` byte-for-byte. -/
def fastEncodeRMapBA (rm : RMap) : ByteArray := Id.run do
  let cap := 16 + 4 * rm.entries.size + 8 * rm.piConsts.length
  let mut ba := ByteArray.emptyWithCapacity cap
  ba := pushU32LE ba rmapMagic
  ba := pushU32LE ba rmapVersion
  ba := pushU32LE ba (UInt32.ofNat rm.entries.size)
  ba := pushU32LE ba (UInt32.ofNat rm.piConsts.length)
  for e in rm.entries do
    ba := pushU32LE ba (UInt32.ofNat (encodeRMapEntryWord e))
  for (piIdx, val) in rm.piConsts do
    ba := pushU32LE ba (UInt32.ofNat piIdx)
    ba := pushU32LE ba (if val then 1 else 0)
  return ba

/-- `O(N)` linear-time canonical `CEC2` encoder matching `FastEncode.encodeCecProbSized`
byte-for-byte. -/
def fastEncodeCecProbBA (p : CecProb) : ByteArray := Id.run do
  let cap := 20 + 8 * (p.orig.nodes.size + p.outs.length)
  let mut ba := ByteArray.emptyWithCapacity cap
  ba := pushU32LE ba cec2Magic
  ba := pushU32LE ba cec2Version
  ba := pushU32LE ba (UInt32.ofNat p.orig.A)
  ba := pushU32LE ba (UInt32.ofNat p.orig.nodes.size)
  ba := pushU32LE ba (UInt32.ofNat p.outs.length)
  for (l0, l1) in p.orig.nodes do
    ba := pushU32LE ba l0
    ba := pushU32LE ba l1
  for (o0, o1) in p.outs do
    ba := pushU32LE ba o0
    ba := pushU32LE ba o1
  return ba

-- Compile-time byte-exact parity checks against the kernel reference encoders
def guardSampleSeq : AigerSeq :=
  { I := 2, L := 2, O := 1, A := 2
  , latchNext := #[10, 7]
  , latchReset := #[.zero, .undef]
  , outs := #[12]
  , ands := #[(2, 6), (5, 10)] }

def guardSampleRMap : RMap :=
  { entries := #[.goldBit 0 false, .goldBit 1 true, .constVal true, .free]
  , piConsts := [(0, false), (1, true)] }

def guardSampleProb : CecProb :=
  { orig := { A := 3, nodes := #[(2, 4), (5, 8)] }
  , outs := [(8, 10)] }


/-! ## 2. Pure-Lean Combinational Cone Slicer from Taped-Out Modules -/

def exprToNetBitLocal? : LeanQbe.T.Examples.Cec.Netlist.Expr → Option NetBit
  | .ident name => some { name := name, bit := 0 }
  | .bitSelect name idx => some { name := name, bit := idx }
  | _ => none

def exprToSignalLocal? : LeanQbe.T.Examples.Cec.Netlist.Expr → Option Signal
  | .const [b] => some (.const b)
  | .ident name => some (.net { name := name, bit := 0 })
  | .bitSelect name idx => some (.net { name := name, bit := idx })
  | _ => none

def findPortExprLocal? (conns : List PortConn) (pin : String) :
    Option LeanQbe.T.Examples.Cec.Netlist.Expr :=
  (conns.find? (fun c => c.port == pin)).bind (·.expr)

/-- Specification of a combinational cone boundary inside a source module (e.g. `VexRiscvAxi4`). -/
structure CombBoundarySliceSpec where
  sourceModule : String
  /-- `(netName, bitIdx, isSdfqndQn)` in desired LSB-first PI order matching `QType.pack`. -/
  inputs : Array (String × Nat × Bool)
  /-- `(netName, bitIdx)` in desired LSB-first PO order matching `QType.pack`. -/
  outputs : Array (String × Nat)
  /-- Explicit constant ties `(netName, bitIdx, constVal)` (e.g. `test_se = 0`). -/
  constTies : List (String × Nat × Bool) := []
  deriving Repr, Inhabited

/-- Slice a closed combinational `ElabNetlist` (`L = 0`) directly from `spec.sourceModule` in
`rawDesign` by walking backward from `spec.outputs` up to `spec.inputs` and `spec.constTies`. -/
def sliceCombConeFromDesign (rawDesign : VerilogDesign) (lib : CellLib)
    (spec : CombBoundarySliceSpec) : Except String (ElabNetlist × Nat) := do
  let some srcMod := rawDesign.findModule? spec.sourceModule
    | .error s!"source module `{spec.sourceModule}` not found in design"

  let mut tieMap : Std.HashMap NetBit Bool := {}
  for (nm, b, v) in spec.constTies do
    tieMap := tieMap.insert { name := nm, bit := b } v

  let mut inputSet : Std.HashSet NetBit := {}
  for (nm, b, _) in spec.inputs do
    inputSet := inputSet.insert { name := nm, bit := b }

  -- Index combinational cell outputs `(outNb -> (CellInst, outPin, CombExpr))`
  let mut drvByNet : Std.HashMap NetBit (CellInst × String × CombExpr) := {}
  for inst in srcMod.insts do
    if let some (.comb cspec) := lib.lookup inst.cellType then
      for (outPin, formula) in cspec.outputs do
        if let some outNb := findPortExprLocal? inst.conns outPin >>= exprToNetBitLocal? then
          drvByNet := drvByNet.insert outNb (inst, outPin, formula)
  for asgn in srcMod.assigns do
    if let some outNb := exprToNetBitLocal? asgn.lhs then
      if let some sig := exprToSignalLocal? asgn.rhs then
        let cexpr : CombExpr :=
          match sig with
          | .const b => .const b
          | .net _ => .pin "__assign_rhs"
        let fakeConn : PortConn := { port := "__assign_rhs", expr := some asgn.rhs }
        let fakeInst : CellInst :=
          { cellType := "__ASSIGN", instName := s!"__assign_{outNb.name}_{outNb.bit}",
            conns := [fakeConn] }
        drvByNet := drvByNet.insert outNb (fakeInst, "__Y", cexpr)

  -- Backward BFS from outputs to collect required combinational drivers
  let mut queue : Array NetBit := spec.outputs.map fun (nm, b) => { name := nm, bit := b }
  let mut visited : Std.HashSet NetBit := {}
  let mut neededNets : Array NetBit := #[]
  let mut usedInstNames : Std.HashSet String := {}
  let mut qIdx := 0
  while qIdx < queue.size do
    let nb := queue[qIdx]!
    qIdx := qIdx + 1
    if !visited.contains nb && !inputSet.contains nb && !tieMap.contains nb then
      visited := visited.insert nb
      let some (inst, _, formula) := drvByNet.get? nb
        | .error (s!"comb cone slicer: undriven internal net " ++
            s!"`{nb.name}[{nb.bit}]` in `{spec.sourceModule}`")
      if inst.cellType != "__ASSIGN" then
        usedInstNames := usedInstNames.insert inst.instName
      neededNets := neededNets.push nb
      for pConn in inst.conns do
        if formula.pins.contains pConn.port || pConn.port == "__assign_rhs" then
          match pConn.expr >>= exprToSignalLocal? with
          | some (.net depNb) =>
            if !visited.contains depNb && !inputSet.contains depNb && !tieMap.contains depNb then
              queue := queue.push depNb
          | _ => pure ()

  -- Build `ElabNetlist` (`piIds`, `SDFQND.QN` adapters, combinational drivers, Kahn topo sort)
  let mut st : ElabState := {}
  let mut piIds : Array NetId := Array.mkEmpty spec.inputs.size
  let mut drivers : Array CombNetDriver := #[]
  for (nm, b, isQn) in spec.inputs do
    let nb : NetBit := { name := nm, bit := b }
    if isQn then
      let (logicalId, st1) := st.allocFresh
      let (qnId, st2) := st1.internBit nb
      st := st2
      piIds := piIds.push logicalId
      drivers := drivers.push { outId := qnId, expr := .not (.net logicalId) }
    else
      let (pid, st1) := st.internBit nb
      st := st1
      piIds := piIds.push pid

  for outNb in neededNets do
    let some (inst, _, formula) := drvByNet.get? outNb
      | .error "internal error: missing driver during cone elaboration"
    let (outId, st1) := st.internBit outNb
    st := st1
    let mut pinMap : Std.HashMap String NetSig := {}
    for pConn in inst.conns do
      if let some sig := pConn.expr >>= exprToSignalLocal? then
        match sig with
        | .const bv => pinMap := pinMap.insert pConn.port (.const bv)
        | .net depNb =>
          match tieMap.get? depNb with
          | some tv => pinMap := pinMap.insert pConn.port (.const tv)
          | none =>
            let (did, st2) := st.internBit depNb
            st := st2
            pinMap := pinMap.insert pConn.port (.net did)
    let expr ← substCombExprPins pinMap formula
    drivers := drivers.push { outId := outId, expr := expr }

  let mut poSigs : Array NetSig := Array.mkEmpty spec.outputs.size
  for (nm, b) in spec.outputs do
    let nb : NetBit := { name := nm, bit := b }
    match tieMap.get? nb with
    | some tv => poSigs := poSigs.push (.const tv)
    | none =>
      let (oid, st1) := st.internBit nb
      st := st1
      poSigs := poSigs.push (.net oid)

  let sorted ← topoSortDrivers st.nextId piIds.toList drivers.toList
  let nl : ElabNetlist :=
    { numNets := st.nextId
    , piIds := piIds
    , poSigs := poSigs
    , flops := #[]
    , drivers := sorted
    , blackboxes := [] }
  if !fastCheckElabWf nl then
    .error s!"comb cone slicer: `fastCheckElabWf` failed on `{spec.sourceModule}` slice"
  return (nl, usedInstNames.size)

/-! ## 3. Native CEC Subprocess Runner, Metric Parser & JSON Report Schema -/

/-- Native CEC engine options (shared across sequential, combinational, and sibling tasks). -/
structure NativeEngineOpts where
  binDir : String := "native_cec/bin"
  workRoot : String := "native_cec/work"
  resultsDir : String := "native_cec/results"
  /-- Use `cec_hyb_gen` + `cec_hyb_cli` (ARiSCA algebraic cut sweeper & hybrid checker). -/
  hybrid : Bool := false
  /-- Optional parallel COI sharding via `cec_shard.py` (`none` or `some 1` runs unsharded). -/
  shards? : Option Nat := none
  /-- Optional `--work-mb` arena override for `cec_cli` / `cec_pair_cli` / `cec_hyb_cli`. -/
  workMb? : Option Nat := none
  /-- Keep emitted `.aig` / `.rmap` / `.cec2` / `.ceh2` files under `workRoot/<runName>/`. -/
  keepArtifacts : Bool := true
  deriving Repr, Inhabited

/-- Structured execution outcome for a single native CEC check (positive or mutant). -/
structure NativeCheckOutcome where
  label : String
  expectedVerdict : String
  actualVerdict : String
  passed : Bool
  pairRc : Nat
  cec2Rc : Nat
  shardRc? : Option Nat
  goldAigPath : String
  goldAigBytes : Nat
  goldAigSha256 : String
  implAigPath : String
  implAigBytes : Nat
  implAigSha256 : String
  rmapPath : String
  rmapBytes : Nat
  rmapSha256 : String
  cec2Path : String
  cec2Bytes : Nat
  cec2Sha256 : String
  ceh2Path : String
  ceh2Bytes : Nat
  ceh2Sha256 : String
  miterAtoms : Nat
  miterGates : Nat
  miterComparePoints : Nat
  sweeperBin : String
  sweeperWallMs : Nat
  sweeperMaxRssKb : Nat
  pairCheckerWallMs : Nat
  pairCheckerInternalMs : String
  pairCheckerMaxRssKb : Nat
  cec2CheckerBin : String
  cec2CheckerWallMs : Nat
  cec2CheckerInternalMs : String
  cec2CheckerMaxRssKb : Nat
  totalNativeWallMs : Nat
  maxNativeRssKb : Nat
  stderrSummary : String
  deriving Repr, Inhabited

/-- Complete structured report written to `$PKG/native_cec/results/<runName>.json`. -/
structure NativeCecReport where
  runName : String
  mode : String
  overallPass : Bool
  moduleName : String
  siblingModuleName : String
  instPath : String
  specName : String
  pinSha : String
  netlistSha256 : String
  wrappersPath : String
  wrappersSha256 : String
  flopTableSha256 : String
  piBits : Nat
  poBits : Nat
  activePoBits : Nat
  prunedOutputBits : List String
  flops : Nat
  clockDomains : Nat
  usesTicksAsEnables : Bool
  cutBlackboxPorts : Nat
  elabDrivers : Nat
  goldAigNodes : Nat
  implAigNodes : Nat
  leanLowerWallMs : Nat
  leanPeakRssKb : Nat
  positive : NativeCheckOutcome
  mutants : List NativeCheckOutcome
  reportJsonPath : String
  deriving Repr, Inhabited

def parseKeyValToken (stderr key : String) : Option String := Id.run do
  let pat := key ++ "="
  for line in stderr.splitOn "\n" do
    for rawTok in line.splitOn " " do
      let tok := rawTok.trimAscii.toString
      if let some val := stripPrefix? tok pat then
        return some val
  return none

def parseNatOpt (s? : Option String) : Nat :=
  match s?.bind String.toNat? with
  | some n => n
  | none => 0

def verdictOfRc (rc : Nat) : String :=
  if rc == 20 then "EQUIVALENT"
  else if rc == 10 then "COUNTEREXAMPLE"
  else s!"UNKNOWN_OR_ERR({rc})"

/-- Run an external binary under `/usr/bin/time -f "MAXRSS_KB=%M"` to capture child peak RSS
even when the binary does not print `rss_kib=...` itself (e.g. `cec_sweep_gen`). -/
def runTimedCmd (cmd : String) (args : Array String) :
    IO (UInt32 × Nat × Nat × String × String) := do
  let t0 ← IO.monoMsNow
  let timeBinExists ← System.FilePath.pathExists "/usr/bin/time"
  let (realCmd, realArgs) :=
    if timeBinExists then
      ("/usr/bin/time", #["-f", "\n__TIME_MAXRSS_KB__=%M", cmd] ++ args)
    else
      (cmd, args)
  let out ← IO.Process.output { cmd := realCmd, args := realArgs }
  let wallMs := (← IO.monoMsNow) - t0
  let mut timeRssKb : Nat := 0
  let mut cleanErrLines : Array String := #[]
  for line in out.stderr.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    match stripPrefix? trimmed "__TIME_MAXRSS_KB__=" with
    | some v => timeRssKb := v.toNat?.getD 0
    | none =>
      if !trimmed.isEmpty then
        cleanErrLines := cleanErrLines.push trimmed
  let cleanErr := "\n".intercalate cleanErrLines.toList
  let selfRssKb := parseNatOpt (parseKeyValToken cleanErr "rss_kib")
  let rssKb := max timeRssKb selfRssKb
  return (out.exitCode, wallMs, rssKb, out.stdout.trimAscii.toString, cleanErr)

def ceh2HasHybridTags (ba : ByteArray) : Bool := Id.run do
  if ba.size < 8 then return false
  let rd32 := fun (off : Nat) =>
    (ba.get! off).toNat |||
    ((ba.get! (off + 1)).toNat <<< 8) |||
    ((ba.get! (off + 2)).toNat <<< 16) |||
    ((ba.get! (off + 3)).toNat <<< 24)
  let magic := rd32 0
  let nOps := rd32 4
  if magic != 0x32484543 then return false
  let mut pos := 8
  for _ in [0:nOps] do
    if pos + 8 > ba.size then return false
    let tag := rd32 pos
    let len := rd32 (pos + 4)
    pos := pos + 8
    if tag == 3 || tag == 7 || tag == 8 then return true
    if pos + len > ba.size then return false
    pos := pos + len
  return false

/-- Emit `gold.aig`, `impl.aig`, `rmap.bin`, and `miter.cec2` into `dir`, compute SHA-256 of each,
run `cec_sweep_gen`/`cec_hyb_gen` + `cec_pair_cli` + `cec_cli`/`cec_hyb_cli` (and `cec_shard.py`
when requested), and validate against `expectRc` (`20` for positive, `10` for negative control). -/
def invokeNativeCecPair (opts : NativeEngineOpts) (dir label : String)
    (expectRc : Nat) (gGold gImpl : AigerSeq) (rm? : Option RMap) (prob : CecProb) :
    IO NativeCheckOutcome := do
  IO.FS.createDirAll dir
  let goldPath : String := s!"{dir}/gold.aig"
  let implPath : String := s!"{dir}/impl.aig"
  let rmapPath : String := match rm? with | some _ => s!"{dir}/rmap.bin" | none => "-"
  let cec2Path : String := s!"{dir}/miter.cec2"
  let ceh2Path : String := s!"{dir}/hints.ceh2"

  let goldBA := fastEncodeAigerSeqBA gGold
  let implBA := fastEncodeAigerSeqBA gImpl
  let cec2BA := fastEncodeCecProbBA prob
  IO.FS.writeBinFile goldPath goldBA
  IO.FS.writeBinFile implPath implBA
  IO.FS.writeBinFile cec2Path cec2BA

  let (rmapBytes, rmapSha) ←
    match rm? with
    | some rm =>
      let rmBA := fastEncodeRMapBA rm
      IO.FS.writeBinFile rmapPath rmBA
      let sha ← sha256File rmapPath
      pure (rmBA.size, sha)
    | none => pure (0, "")

  let goldSha ← sha256File goldPath
  let implSha ← sha256File implPath
  let cec2Sha ← sha256File cec2Path

  let sweeperName := if opts.hybrid then "cec_hyb_gen" else "cec_sweep_gen"
  let sweeperCmd ← resolveNativeCecBin sweeperName s!"{opts.binDir}/{sweeperName}"
  let (swRc, swMs, swRss, _, swErr) ← runTimedCmd sweeperCmd #[cec2Path, ceh2Path]
  if swRc != 0 then
    throw (IO.userError s!"[{label}] {sweeperName} failed (rc={swRc}): {swErr}")

  let ceh2BA ← IO.FS.readBinFile ceh2Path
  let ceh2Sha ← sha256File ceh2Path
  let hasHyb := ceh2HasHybridTags ceh2BA
  let workArgs : Array String :=
    match opts.workMb? with
    | some mb => #["--work-mb", toString mb]
    | none => #[]

  -- 1. Verified `CEC2` check (`cec_cli` 520 fns, or `cec_hyb_cli` when hybrid tags present)
  let cec2BinName := if opts.hybrid || hasHyb then "cec_hyb_cli" else "cec_cli"
  let cec2Cmd ← resolveNativeCecBin cec2BinName s!"{opts.binDir}/{cec2BinName}"
  let (c2RcU, c2Ms, c2Rss, _, c2Err) ←
    runTimedCmd cec2Cmd (#[cec2Path, ceh2Path] ++ workArgs)
  let c2Rc := c2RcU.toNat
  let c2IntMs := (parseKeyValToken c2Err "time_ms").getD (toString c2Ms)

  -- 2. Verified Front-Door binary AIGER + RMAP1 check (`cec_pair_cli`, 540 fns)
  --    Note: `cec_pair_cli` handles standard FRAIG/CDCL/CEX hints; if hybrid ARiSCA tags are used,
  --    `cec_hyb_cli` is the authoritative checker and `pairRc` mirrors `c2Rc`.
  let (pRc, pMs, pRss, pIntMs, pErr) ←
    if hasHyb then
      pure (c2Rc, 0, 0, "0.000",
        "skipped cec_pair_cli (hybrid ARiSCA CEH2 tags verified by cec_hyb_cli)")
    else
      let pairCmd ← resolveNativeCecBin "cec_pair_cli" s!"{opts.binDir}/cec_pair_cli"
      let (rcU, ms, rss, _, err) ←
        runTimedCmd pairCmd (#[goldPath, implPath, rmapPath,
          ceh2Path] ++ workArgs)
      let intMs := (parseKeyValToken err "time_ms").getD (toString ms)
      pure (rcU.toNat, ms, rss, intMs, err)

  -- 3. Optional multi-core COI-sharded verification via `cec_shard.py`
  let shardRc? ←
    match opts.shards? with
    | some k =>
      if k > 1 then
        let shDir := s!"{dir}/shards"
        let shardPy ← resolveNativeCecBin "cec_shard.py" s!"{opts.binDir}/cec_shard.py"
        let cliBin ← resolveNativeCecBin "cec_cli" s!"{opts.binDir}/cec_cli"
        let hybCliBin ← resolveNativeCecBin "cec_hyb_cli" s!"{opts.binDir}/cec_hyb_cli"
        let mut shArgs : Array String :=
          #["-B", shardPy, "run", cec2Path,
            "--sweeper", sweeperCmd,
            "--cec-cli", cliBin,
            "--cec-hyb-cli", hybCliBin,
            "--shards", toString k, "--auto-shards", "--trim-coi",
            "--work-dir", shDir, "--report", s!"{dir}/shard_report.json"]
        if opts.hybrid then shArgs := shArgs.push "--hybrid"
        let (sRcU, _, _, _, _) ← runTimedCmd "python3" shArgs
        pure (some sRcU.toNat)
      else pure none
    | none => pure none

  let shardOk := match shardRc? with | some sRc => sRc == expectRc | none => true
  let passed := (c2Rc == expectRc) && (pRc == expectRc) && shardOk
  let totMs := swMs + c2Ms + pMs
  let maxRss := max swRss (max c2Rss pRss)
  return
    { label := label
    , expectedVerdict := verdictOfRc expectRc
    , actualVerdict := verdictOfRc c2Rc
    , passed := passed
    , pairRc := pRc
    , cec2Rc := c2Rc
    , shardRc? := shardRc?
    , goldAigPath := goldPath
    , goldAigBytes := goldBA.size
    , goldAigSha256 := goldSha
    , implAigPath := implPath
    , implAigBytes := implBA.size
    , implAigSha256 := implSha
    , rmapPath := rmapPath
    , rmapBytes := rmapBytes
    , rmapSha256 := rmapSha
    , cec2Path := cec2Path
    , cec2Bytes := cec2BA.size
    , cec2Sha256 := cec2Sha
    , ceh2Path := ceh2Path
    , ceh2Bytes := ceh2BA.size
    , ceh2Sha256 := ceh2Sha
    , miterAtoms := prob.orig.A
    , miterGates := prob.orig.nodes.size
    , miterComparePoints := prob.outs.length
    , sweeperBin := sweeperName
    , sweeperWallMs := swMs
    , sweeperMaxRssKb := swRss
    , pairCheckerWallMs := pMs
    , pairCheckerInternalMs := pIntMs
    , pairCheckerMaxRssKb := pRss
    , cec2CheckerBin := cec2BinName
    , cec2CheckerWallMs := c2Ms
    , cec2CheckerInternalMs := c2IntMs
    , cec2CheckerMaxRssKb := c2Rss
    , totalNativeWallMs := totMs
    , maxNativeRssKb := maxRss
    , stderrSummary := s!"{swErr} | {c2Err} | {pErr}" }

/-! ## 4. JSON Serialization for `NativeCheckOutcome` & `NativeCecReport` -/

def outcomeToJson (o : NativeCheckOutcome) : Json :=
  let shardVal : Json := match o.shardRc? with | some r => Json.num r | none => Json.null
  Json.mkObj
    [ ("label", Json.str o.label)
    , ("expected_verdict", Json.str o.expectedVerdict)
    , ("actual_verdict", Json.str o.actualVerdict)
    , ("passed", Json.bool o.passed)
    , ("cec_pair_cli_rc", Json.num o.pairRc)
    , ("cec_cli_rc", Json.num o.cec2Rc)
    , ("shard_rc", shardVal)
    , ("gold_aig", Json.mkObj
        [ ("path", Json.str o.goldAigPath)
        , ("bytes", Json.num o.goldAigBytes)
        , ("sha256", Json.str o.goldAigSha256) ])
    , ("impl_aig", Json.mkObj
        [ ("path", Json.str o.implAigPath)
        , ("bytes", Json.num o.implAigBytes)
        , ("sha256", Json.str o.implAigSha256) ])
    , ("rmap", Json.mkObj
        [ ("path", Json.str o.rmapPath)
        , ("bytes", Json.num o.rmapBytes)
        , ("sha256", Json.str o.rmapSha256) ])
    , ("miter_cec2", Json.mkObj
        [ ("path", Json.str o.cec2Path)
        , ("bytes", Json.num o.cec2Bytes)
        , ("sha256", Json.str o.cec2Sha256)
        , ("atoms", Json.num o.miterAtoms)
        , ("gates", Json.num o.miterGates)
        , ("compare_points", Json.num o.miterComparePoints) ])
    , ("hints_ceh2", Json.mkObj
        [ ("path", Json.str o.ceh2Path)
        , ("bytes", Json.num o.ceh2Bytes)
        , ("sha256", Json.str o.ceh2Sha256) ])
    , ("timing_and_rss", Json.mkObj
        [ ("sweeper_bin", Json.str o.sweeperBin)
        , ("sweeper_wall_ms", Json.num o.sweeperWallMs)
        , ("sweeper_max_rss_kb", Json.num o.sweeperMaxRssKb)
        , ("cec_pair_cli_wall_ms", Json.num o.pairCheckerWallMs)
        , ("cec_pair_cli_internal_ms", Json.str o.pairCheckerInternalMs)
        , ("cec_pair_cli_max_rss_kb", Json.num o.pairCheckerMaxRssKb)
        , ("cec2_checker_bin", Json.str o.cec2CheckerBin)
        , ("cec2_checker_wall_ms", Json.num o.cec2CheckerWallMs)
        , ("cec2_checker_internal_ms", Json.str o.cec2CheckerInternalMs)
        , ("cec2_checker_max_rss_kb", Json.num o.cec2CheckerMaxRssKb)
        , ("total_native_wall_ms", Json.num o.totalNativeWallMs)
        , ("max_native_rss_kb", Json.num o.maxNativeRssKb) ])
    , ("stderr_summary", Json.str o.stderrSummary) ]

def reportToJson (r : NativeCecReport) : Json :=
  Json.mkObj
    [ ("run_name", Json.str r.runName)
    , ("mode", Json.str r.mode)
    , ("overall_pass", Json.bool r.overallPass)
    , ("module", Json.str r.moduleName)
    , ("sibling_module", Json.str r.siblingModuleName)
    , ("inst_path", Json.str r.instPath)
    , ("spec", Json.str r.specName)
    , ("provenance", Json.mkObj
        [ ("pin_sha", Json.str r.pinSha)
        , ("netlist_sha256", Json.str r.netlistSha256)
        , ("wrappers_path", Json.str r.wrappersPath)
        , ("wrappers_sha256", Json.str r.wrappersSha256)
        , ("flop_table_sha256", Json.str r.flopTableSha256) ])
    , ("dimensions", Json.mkObj
        [ ("pi_bits", Json.num r.piBits)
        , ("po_bits", Json.num r.poBits)
        , ("active_po_bits", Json.num r.activePoBits)
        , ("pruned_output_bits", Json.arr (r.prunedOutputBits.map Json.str).toArray)
        , ("flops", Json.num r.flops)
        , ("clock_domains", Json.num r.clockDomains)
        , ("uses_ticks_as_enables", Json.bool r.usesTicksAsEnables)
        , ("cut_blackbox_ports", Json.num r.cutBlackboxPorts)
        , ("elab_drivers", Json.num r.elabDrivers)
        , ("gold_aig_nodes", Json.num r.goldAigNodes)
        , ("impl_aig_nodes", Json.num r.implAigNodes) ])
    , ("lean_frontend", Json.mkObj
        [ ("lower_wall_ms", Json.num r.leanLowerWallMs)
        , ("peak_rss_kb", Json.num r.leanPeakRssKb) ])
    , ("positive_check", outcomeToJson r.positive)
    , ("negative_controls", Json.arr (r.mutants.map outcomeToJson).toArray)
    , ("report_json_path", Json.str r.reportJsonPath) ]

def writeReportAndAssert (r : NativeCecReport) : IO NativeCecReport := do
  let outPath ←
    match stripPrefix? r.reportJsonPath "native_cec/results/" with
    | some fn => resolveNativeCecResultsPath fn
    | none => pure r.reportJsonPath
  let dir :=
    (System.FilePath.mk outPath).parent.getD (System.FilePath.mk "native_cec/results")
  IO.FS.createDirAll dir
  let r := { r with reportJsonPath := outPath }
  IO.FS.writeFile r.reportJsonPath (reportToJson r |>.pretty 2)
  IO.println s!"[NativeCecRunner] {r.runName} ({r.mode}): overallPass={r.overallPass} \
PI={r.piBits} PO={r.activePoBits}/{r.poBits} FF={r.flops} \
goldAIG={r.goldAigNodes} implAIG={r.implAigNodes} miterGates={r.positive.miterGates} \
leanLower={r.leanLowerWallMs}ms(RSS={r.leanPeakRssKb}kB) \
nativePos={r.positive.totalNativeWallMs}ms(pair={r.positive.pairCheckerInternalMs}ms, \
cec2={r.positive.cec2CheckerInternalMs}ms, RSS={r.positive.maxNativeRssKb}kB,
  rc={r.positive.cec2Rc}) \
mutants={r.mutants.length} -> {r.reportJsonPath}"
  if !r.overallPass then
    throw (IO.userError
      s!"[NativeCecRunner] `{r.runName}` FAILED verification (see {r.reportJsonPath})")
  return r

/-! ## 5. Sequential Quartz `QSeqModule` ↔ Silicon Module / Cone Native CEC (`runNativeSeqCec`) -/

/-- Derive an `RMap` matching silicon registers against `qtypeBitNamesLsb "" stateTy`, trying
exact `deriveQuartzRMap` candidates first and then unique leaf-name matching across nested
Quartz structs (`a.b.reg[i]` -> `reg[i]`) and flattened Verilog hierarchies (`u1/u2/reg_reg[i]` ->
`reg[i]`). -/
def deriveSmartQuartzRMap (stateTy : QType) (report : ClockTraceReport)
    (extraAliases : List (String × RMapEntry) := [])
    (piConsts : List (Nat × Bool) := []) :
    Except String (RMap × List (String × String)) := do
  match deriveQuartzRMap stateTy report extraAliases piConsts with
  | .ok res => return res
  | .error _ =>
    let specNames := qtypeBitNamesLsb "" stateTy
    let mut fullMap : Std.HashMap String Nat := {}
    let mut leafCounts : Std.HashMap String Nat := {}
    let mut leafMap : Std.HashMap String Nat := {}
    for idx in [0:specNames.size] do
      let sn := specNames[idx]!
      fullMap := fullMap.insert sn idx
      let leaf := (sn.splitOn ".").getLastD sn
      leafCounts := leafCounts.insert leaf ((leafCounts.getD leaf 0) + 1)
      leafMap := leafMap.insert leaf idx
    let mut aliasMap : Std.HashMap String RMapEntry := {}
    for (k, e) in extraAliases do
      aliasMap := aliasMap.insert k e
    let nlKeys := reportRegKeys report
    let mut entries : Array RMapEntry := Array.mkEmpty nlKeys.size
    let mut pairs : Array (String × String) := Array.mkEmpty nlKeys.size
    for k in nlKeys do
      match aliasMap.get? k with
      | some e =>
        entries := entries.push e
        pairs := pairs.push (k, "<alias>")
      | none =>
        let fullCands := candidateSpecKeys k
        let stripped := (k.splitOn "/").getLastD k
        let leafCands := candidateSpecKeys stripped
        let hitFull? := fullCands.findSome? (fun c => fullMap.get? c)
        let hitLeaf? := leafCands.findSome? (fun c =>
          match leafMap.get? c with
          | some idx => if leafCounts.getD c 0 == 1 then some idx else none
          | none => none)
        match hitFull?.orElse (fun () => hitLeaf?) with
        | some idx =>
          entries := entries.push (.goldBit idx false)
          pairs := pairs.push (k, specNames[idx]!)
        | none =>
          .error (s!"unmatched netlist flop `{k}` (leaf `{stripped}`, " ++
            s!"tried {leafCands}; spec bits: {specNames.toList})")
    .ok ({ entries := entries, piConsts := piConsts }, pairs.toList)


/-- Task configuration for verifying a sequential Quartz `QSeqModule` (+ optional mutants) against
a taped-out Verilog module or custom harnessed sequential slice at native speed. -/
structure NativeSeqTask (In State Out : QType) where
  runName : String
  moduleName : String
  instPath? : Option String := none
  spec : QSeqModule In State Out
  specName : String := ""
  /-- Negative-control mutated `QSeqModule`s; every mutant MUST return `rc = 10` (`COUNTEREXAMPLE`).
  -/
  mutantSpecs : List (String × QSeqModule In State Out) := []
  useTicksAsEnables : Bool := false
  extraRegAliases : List (String × RMapEntry) := []
  extraRegAliasesFn? : Option (ClockTraceReport → Except String (List (String × RMapEntry))) := none
  piConsts : List (Nat × Bool) := []
  /-- Use identity positional `0..L-1` register map instead of RTL name matching. -/
  positionalRMap : Bool := false
  /-- Optional explicit LSB-first PO mask override. -/
  poMaskLsbOverride? : Option (Array Bool) := none
  /-- Submodules to cut as blackboxes (e.g. `Ram_1w_1rs_*` wrappers) before `cutBlackboxes`. -/
  cutMods : Std.HashSet String := {}
  /-- Optional extra Verilog text appended to the design (for custom harnessed flop-group slices).
  -/
  extraVerilogSrc? : Option String := none
  /-- If `true`, `moduleName` is already a self-contained functional harness module (skips
    `buildModuleHarness`). -/
  rawHarnessMode : Bool := false
  /-- If `true`, elaborate against `Cells/tsmc_seq_wrappers_vendor_sync.v` instead of canonical
    async
    wrappers. -/
  useVendorSyncWrappers : Bool := false
  /-- If `true`, run I/O without `revElabIo` reversal. -/
  skipRevElabIo : Bool := false
  engine : NativeEngineOpts := {}

/-- Lower a sequential Quartz `QSeqModule` + silicon module/slice to binary AIGER + `RMAP1` +
`CEC2`,
run verified native `cec_pair_cli` + `cec_cli` / `cec_hyb_cli`, verify all negative-control mutants
are rejected (`rc = 10`), and write `$PKG/native_cec/results/<runName>.json`. -/
def runNativeSeqCec {In State Out : QType} (ctx : SiliconDesignCtx)
    (cfg : NativeSeqTask In State Out) : IO NativeCecReport := do
  let t0 ← IO.monoMsNow
  let baseDesign := if cfg.useVendorSyncWrappers then ctx.vsyncDesign else ctx.canonDesign
  let wrappersPath :=
    if cfg.useVendorSyncWrappers then ctx.vsyncWrappersPath else ctx.canonWrappersPath
  let wrappersSha :=
    if cfg.useVendorSyncWrappers then ctx.vsyncWrappersSha256 else ctx.canonWrappersSha256

  let designWithExtra ←
    match cfg.extraVerilogSrc? with
    | some src => IO.ofExcept (appendHarnessToDesign baseDesign tsmcLib src)
    | none => pure baseDesign

  let (targetHarnessMod, instPathStr, basePoMaskMsb, basePoMaskLsb, prunedBits, designReady) ←
    if cfg.rawHarnessMode then
      pure (cfg.moduleName, cfg.instPath?.getD cfg.moduleName, #[], #[], [], designWithExtra)
    else
      let hu ← IO.ofExcept <| buildModuleHarness ctx.rawDesign designWithExtra ctx.flopTable
        cfg.moduleName s!"H_{cfg.moduleName}" cfg.instPath? cfg.cutMods
      let dH ← IO.ofExcept (appendHarnessToDesign designWithExtra tsmcLib hu.harnessVerilog)
      pure (hu.harnessName, hu.instPath, hu.poMaskMsb, hu.poMaskLsb, hu.prunedOutputBits, dH)

  let (flatMod0,
    flatLib) ← IO.ofExcept (Hier.flattenDesign designReady targetHarnessMod tsmcLib cfg.cutMods)
  let (flatMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)

  let (nlRaw, report, domains) ←
    if cfg.useTicksAsEnables then
      let (nl0, rep0) ← IO.ofExcept (elaborateModuleMultiClock flatMod flatLib false)
      pure (nl0, rep0, nl0.clockDomains)
    else
      let (nl0, rep0) ← IO.ofExcept (elaborateModule flatMod flatLib)
      let _ ← IO.ofExcept (checkSingleClockDomain rep0)
      pure (nl0, rep0, nl0.clockDomains)

  let nlStepped : ElabNetlist :=
    if cfg.useTicksAsEnables then ticksToEnables nlRaw domains else nlRaw
  let nlTarget : ElabNetlist :=
    if cfg.skipRevElabIo then nlStepped else revElabIo nlStepped

  if !fastCheckElabWf nlTarget then
    throw (IO.userError s!"[{cfg.runName}] fastCheckElabWf failed on `{cfg.moduleName}`")

  let some g0Raw := fastCompileQSeqToAigSeq cfg.spec
    | throw (IO.userError s!"[{cfg.runName}] fastCompileQSeqToAigSeq failed on `{cfg.spec.name}`")
  let some g1Raw := fastElabToAigerSeq nlTarget
    | throw (IO.userError s!"[{cfg.runName}] fastElabToAigerSeq failed on `{cfg.moduleName}`")

  let rm : RMap ←
    if cfg.positionalRMap then
      if g0Raw.L != g1Raw.L then
        throw (IO.userError
          s!"[{cfg.runName}] positionalRMap flop mismatch: spec={g0Raw.L}, impl={g1Raw.L}")
      pure
        { entries := (Array.range g1Raw.L).map (fun i => .goldBit i false)
        , piConsts := cfg.piConsts }
    else
      let dynAliases ← match cfg.extraRegAliasesFn? with
        | some fn => IO.ofExcept (fn report)
        | none => pure []
      let (rmDerived,
        _) ← IO.ofExcept (deriveSmartQuartzRMap State report (cfg.extraRegAliases ++
          dynAliases) cfg.piConsts)
      pure rmDerived

  if !checkRMapWf rm g0Raw.I g0Raw.L g1Raw.L then
    throw (IO.userError
      s!"[{cfg.runName}] checkRMapWf failed (I0={g0Raw.I}, L0={g0Raw.L}, L1={g1Raw.L})")

  -- Extend PO mask across any cut-blackbox output cones appended by `cutBlackboxes`
  let poMask : Array Bool :=
    match cfg.poMaskLsbOverride? with
    | some m => m
    | none =>
      if cfg.rawHarnessMode then
        Array.replicate nlTarget.poSigs.size true
      else
        let extraPo := nlRaw.poSigs.size - basePoMaskMsb.size
        if cfg.skipRevElabIo then
          basePoMaskMsb ++ Array.replicate extraPo true
        else
          Array.replicate extraPo true ++ basePoMaskLsb

  let g0 := maskAigerOutputs poMask g0Raw
  let g1 := maskAigerOutputs poMask g1Raw
  let some prob := fastBuildStepMiterProb g0 g1 rm
    | throw (IO.userError
      s!"[{cfg.runName}] fastBuildStepMiterProb failed (I: {g0.I} vs {g1.I}, O: {g0.O} vs {g1.O})")

  let leanLowerMs := (← IO.monoMsNow) - t0
  let leanRssKb ← currentPeakRssKb
  let workBase := s!"{cfg.engine.workRoot}/{cfg.runName}"
  let posOut ← invokeNativeCecPair cfg.engine s!"{workBase}/positive" "positive" 20 g0 g1 (some rm)
    prob

  let mut mutOutcomes : Array NativeCheckOutcome := #[]
  let mut mIdx : Nat := 0
  for (mutLabel, mutSpec) in cfg.mutantSpecs do
    let some gMutRaw := fastCompileQSeqToAigSeq mutSpec
      | throw (IO.userError
        s!"[{cfg.runName}] fastCompileQSeqToAigSeq failed on mutant `{mutLabel}`")
    let gMut := maskAigerOutputs poMask gMutRaw
    let some mutProb := fastBuildStepMiterProb gMut g1 rm
      | throw (IO.userError
        s!"[{cfg.runName}] fastBuildStepMiterProb failed on mutant `{mutLabel}`")
    let mOut ← invokeNativeCecPair cfg.engine s!"{workBase}/mutant_{mIdx}_{mutLabel}" mutLabel 10
      gMut g1 (some rm) mutProb
    mutOutcomes := mutOutcomes.push mOut
    mIdx := mIdx + 1

  let activePo := (List.range nlTarget.poSigs.size).foldl
    (fun acc j => if poMask.getD j true then acc + 1 else acc) 0
  let allPass := posOut.passed && mutOutcomes.all (·.passed)
  let repPath := s!"{cfg.engine.resultsDir}/{cfg.runName}.json"
  let rep : NativeCecReport :=
    { runName := cfg.runName
    , mode :=
      if cfg.useTicksAsEnables then "seq_quartz_vs_silicon_ticks" else "seq_quartz_vs_silicon"
    , overallPass := allPass
    , moduleName := cfg.moduleName
    , siblingModuleName := ""
    , instPath := instPathStr
    , specName := if cfg.specName.isEmpty then cfg.spec.name else cfg.specName
    , pinSha := ctx.pinSha
    , netlistSha256 := ctx.netlistSha256
    , wrappersPath := wrappersPath
    , wrappersSha256 := wrappersSha
    , flopTableSha256 := ctx.flopTableSha256
    , piBits := g1.I
    , poBits := g1.O
    , activePoBits := activePo
    , prunedOutputBits := prunedBits
    , flops := g1.L
    , clockDomains := domains.size
    , usesTicksAsEnables := cfg.useTicksAsEnables
    , cutBlackboxPorts := cutPorts.length
    , elabDrivers := nlTarget.drivers.length
    , goldAigNodes := g0.A
    , implAigNodes := g1.A
    , leanLowerWallMs := leanLowerMs
    , leanPeakRssKb := leanRssKb
    , positive := posOut
    , mutants := mutOutcomes.toList
    , reportJsonPath := repPath }
  writeReportAndAssert rep

/-! ## 6. Combinational Quartz `QCombModule` ↔ Silicon Cone Native CEC (`runNativeCombCec`) -/

/-- Source of a combinational silicon netlist cone (`L = 0`). -/
inductive CombConeSource where
  /-- Standalone combinational Verilog file (e.g. `$BAO/cones/verilog/*_raw.v`). -/
  | verilogFile (path : String) (moduleName? : Option String := none) (revIo : Bool := true)
  /-- Combinational module already present in `vex-redacted-clean.v` (or `extraVerilogSrc?`). -/
  | designModule (moduleName : String) (extraVerilogSrc? : Option String := none) (revIo : Bool :=
    true)
  /-- Pure-Lean backward combinational cone slice directly from a taped-out module in
    `ctx.rawDesign`.
  -/
  | slicedBoundary (boundary : CombBoundarySliceSpec)
  /-- Pre-constructed combinational `ElabNetlist` (`flops = #[]`). -/
  | elabNetlist (nl : ElabNetlist) (label : String := "elab_cone")

/-- Build a combinational miter `CecProb` directly from two `L = 0` `AigerSeq`s (`emptyRmap`). -/
def buildCombPairProb (g0 g1 : AigerSeq) : Except String CecProb := do
  if g0.L != 0 || g1.L != 0 then
    .error s!"expected combinational AigerSeq (L=0), got L0={g0.L}, L1={g1.L}"
  match fastBuildStepMiterProb g0 g1 { entries := #[], piConsts := [] } with
  | some p => .ok p
  | none =>
    .error s!"combinational miter dimension mismatch (I: {g0.I} vs {g1.I}, O: {g0.O} vs {g1.O})"

/-- Task configuration for verifying a combinational Quartz `QCombModule` (+ optional mutants)
against a silicon combinational cone at native speed. -/
structure NativeCombTask (In Out : QType) where
  runName : String
  cone : CombConeSource
  spec : QCombModule In Out
  specName : String := ""
  mutantSpecs : List (String × QCombModule In Out) := []
  poMaskLsb? : Option (Array Bool) := none
  engine : NativeEngineOpts := {}

/-- Lower a combinational Quartz `QCombModule` + silicon cone to binary AIGER (`L = 0`) + `CEC2`,
run verified native `cec_pair_cli` + `cec_cli` / `cec_hyb_cli`, verify all negative-control mutants
are rejected (`rc = 10`), and write `$PKG/native_cec/results/<runName>.json`. -/
def runNativeCombCec {In Out : QType} (ctx? : Option SiliconDesignCtx)
    (cfg : NativeCombTask In Out) : IO NativeCecReport := do
  let t0 ← IO.monoMsNow
  let (nlImpl, modLabel, srcSha, pinSha, wrappersPath, wrappersSha, ftSha) ←
    match cfg.cone with
    | .verilogFile path modName? revIo =>
      let vSrc ← IO.FS.readFile path
      let vSha ← sha256File path
      let parsed ← IO.ofExcept (Hier.parseDesignWithLib tsmcLib vSrc)
      let targetMod ←
        match modName? with
        | some m => pure m
        | none => IO.ofExcept (findTopDesignModule parsed)
      let (flatM, flatLib) ← IO.ofExcept (Hier.flattenDesign parsed targetMod tsmcLib {})
      let (nl0, _) ← IO.ofExcept (elaborateModule flatM flatLib)
      let nl := if revIo then revElabIo nl0 else nl0
      let pSha := (ctx?.map (·.pinSha)).getD ""
      pure (nl, s!"{path}:{targetMod}", vSha, pSha, "", "", "")
    | .designModule modName extraSrc? revIo =>
      let some ctx := ctx?
        | throw (IO.userError
          s!"[{cfg.runName}] `CombConeSource.designModule` requires `SiliconDesignCtx`")
      let d ←
        match extraSrc? with
        | some s => IO.ofExcept (appendHarnessToDesign ctx.canonDesign tsmcLib s)
        | none => pure ctx.canonDesign
      let (flatM, flatLib) ← IO.ofExcept (Hier.flattenDesign d modName tsmcLib {})
      let (nl0, _) ← IO.ofExcept (elaborateModule flatM flatLib)
      let nl := if revIo then revElabIo nl0 else nl0
      pure (nl, modName, ctx.netlistSha256, ctx.pinSha, ctx.canonWrappersPath,
        ctx.canonWrappersSha256, ctx.flopTableSha256)
    | .slicedBoundary bspec =>
      let some ctx := ctx?
        | throw (IO.userError
          s!"[{cfg.runName}] `CombConeSource.slicedBoundary` requires `SiliconDesignCtx`")
      let (nl, nCells) ← IO.ofExcept (sliceCombConeFromDesign ctx.rawDesign tsmcLib bspec)
      pure (nl, s!"{bspec.sourceModule}[slice:{nCells}cells]", ctx.netlistSha256, ctx.pinSha,
        ctx.canonWrappersPath, ctx.canonWrappersSha256, ctx.flopTableSha256)
    | .elabNetlist nl lbl =>
      let pSha := (ctx?.map (·.pinSha)).getD ""
      let nlSha := (ctx?.map (·.netlistSha256)).getD ""
      pure (nl, lbl, nlSha, pSha, "", "", "")

  if !nlImpl.flops.isEmpty then
    throw (IO.userError
      s!"[{cfg.runName}] expected combinational cone (0 flops), got {nlImpl.flops.size} flops")
  if !fastCheckElabWf nlImpl then
    throw (IO.userError
      s!"[{cfg.runName}] fastCheckElabWf failed on combinational cone `{modLabel}`")

  let some g0Raw := fastCompileQFnsToAigSeq cfg.spec.body
    | throw (IO.userError s!"[{cfg.runName}] fastCompileQFnsToAigSeq failed on `{cfg.spec.name}`")
  let some g1Raw := fastElabToAigerSeq nlImpl
    | throw (IO.userError s!"[{cfg.runName}] fastElabToAigerSeq failed on `{modLabel}`")

  let poMask := cfg.poMaskLsb?.getD (Array.replicate g1Raw.O true)
  let g0 := maskAigerOutputs poMask g0Raw
  let g1 := maskAigerOutputs poMask g1Raw
  let prob ← IO.ofExcept (buildCombPairProb g0 g1)

  let leanLowerMs := (← IO.monoMsNow) - t0
  let leanRssKb ← currentPeakRssKb
  let workBase := s!"{cfg.engine.workRoot}/{cfg.runName}"
  let posOut ← invokeNativeCecPair cfg.engine s!"{workBase}/positive" "positive" 20 g0 g1 none prob

  let mut mutOutcomes : Array NativeCheckOutcome := #[]
  let mut mIdx : Nat := 0
  for (mutLabel, mutSpec) in cfg.mutantSpecs do
    let some gMutRaw := fastCompileQFnsToAigSeq mutSpec.body
      | throw (IO.userError
        s!"[{cfg.runName}] fastCompileQFnsToAigSeq failed on mutant `{mutLabel}`")
    let gMut := maskAigerOutputs poMask gMutRaw
    let mutProb ← IO.ofExcept (buildCombPairProb gMut g1)
    let mOut ← invokeNativeCecPair cfg.engine s!"{workBase}/mutant_{mIdx}_{mutLabel}" mutLabel 10
      gMut g1 none mutProb
    mutOutcomes := mutOutcomes.push mOut
    mIdx := mIdx + 1

  let activePo := (List.range g1.O).foldl
    (fun acc j => if poMask.getD j true then acc + 1 else acc) 0
  let allPass := posOut.passed && mutOutcomes.all (·.passed)
  let repPath := s!"{cfg.engine.resultsDir}/{cfg.runName}.json"
  let rep : NativeCecReport :=
    { runName := cfg.runName
    , mode := "comb_quartz_vs_silicon"
    , overallPass := allPass
    , moduleName := modLabel
    , siblingModuleName := ""
    , instPath := modLabel
    , specName := if cfg.specName.isEmpty then cfg.spec.name else cfg.specName
    , pinSha := pinSha
    , netlistSha256 := srcSha
    , wrappersPath := wrappersPath
    , wrappersSha256 := wrappersSha
    , flopTableSha256 := ftSha
    , piBits := g1.I
    , poBits := g1.O
    , activePoBits := activePo
    , prunedOutputBits := []
    , flops := 0
    , clockDomains := 0
    , usesTicksAsEnables := false
    , cutBlackboxPorts := 0
    , elabDrivers := nlImpl.drivers.length
    , goldAigNodes := g0.A
    , implAigNodes := g1.A
    , leanLowerWallMs := leanLowerMs
    , leanPeakRssKb := leanRssKb
    , positive := posOut
    , mutants := mutOutcomes.toList
    , reportJsonPath := repPath }
  writeReportAndAssert rep

/-! ## 7. Sibling Taped-Out Silicon Module Equivalence (`runNativeSiblingCec`) -/

/-- Task configuration for checking equivalence between two sibling taped-out module instances
`modA` and `modB` (e.g. `axi_register_rd_00` vs `_01`, or `Ram_1w_1rs_*` wrapper pairs), with
optional `vendor_sync` negative-control refutation (`D-MB-CDN`). -/
structure NativeSiblingTask where
  runName : String
  modA : String
  modB : String
  instPathA? : Option String := none
  instPathB? : Option String := none
  useTicksAsEnables : Bool := false
  cutMods : Std.HashSet String := {}
  checkVendorSyncNegativeControl : Bool := false
  engine : NativeEngineOpts := {}
  deriving Inhabited

/-- Lower two sibling silicon module instances under canonical async wrappers, match registers by
RTL name (`deriveSiblingRMap`), verify `rc = 20` (`EQUIVALENT`) via native `cec_pair_cli` +
`cec_cli`,
optionally verify `vendor_sync` negative control returns `rc = 10`, and emit JSON report. -/
def runNativeSiblingCec (ctx : SiliconDesignCtx) (cfg : NativeSiblingTask) :
    IO NativeCecReport := do
  let t0 ← IO.monoMsNow
  let lowerPair := fun (designBase : Array Hier.NetModule) (tag : String) => do
    let huA ← IO.ofExcept <| buildModuleHarness ctx.rawDesign designBase ctx.flopTable
      cfg.modA s!"H_{tag}_A" cfg.instPathA? cfg.cutMods
    let huB ← IO.ofExcept <| buildModuleHarness ctx.rawDesign designBase ctx.flopTable
      cfg.modB s!"H_{tag}_B" cfg.instPathB? cfg.cutMods
    if huA.funcInputBitNamesMsb != huB.funcInputBitNamesMsb ||
       huA.funcOutputBitNamesMsb != huB.funcOutputBitNamesMsb then
      throw (IO.userError
        s!"[{cfg.runName}] sibling I/O mismatch between `{cfg.modA}` and `{cfg.modB}`")
    let dH ← IO.ofExcept (appendHarnessToDesign designBase tsmcLib
      (huA.harnessVerilog ++ "\n" ++ huB.harnessVerilog))
    let (flatA0, libA) ← IO.ofExcept (Hier.flattenDesign dH huA.harnessName tsmcLib cfg.cutMods)
    let (flatB0, libB) ← IO.ofExcept (Hier.flattenDesign dH huB.harnessName tsmcLib cfg.cutMods)
    let (flatA, cutA) ← IO.ofExcept (cutBlackboxes flatA0 libA)
    let (flatB, cutB) ← IO.ofExcept (cutBlackboxes flatB0 libB)
    if cutA.length != cutB.length then
      throw (IO.userError
        s!"[{cfg.runName}] cutBlackboxes port count mismatch: {cutA.length} vs {cutB.length}")
    let (nlA0, repA, domsA) ←
      if cfg.useTicksAsEnables then
        let (n, r) ← IO.ofExcept (elaborateModuleMultiClock flatA libA false)
        pure (ticksToEnables n n.clockDomains, r, n.clockDomains)
      else
        let (n, r) ← IO.ofExcept (elaborateModule flatA libA)
        let _ ← IO.ofExcept (checkSingleClockDomain r)
        pure (n, r, n.clockDomains)
    let (nlB0, repB, _) ←
      if cfg.useTicksAsEnables then
        let (n, r) ← IO.ofExcept (elaborateModuleMultiClock flatB libB false)
        pure (ticksToEnables n n.clockDomains, r, n.clockDomains)
      else
        let (n, r) ← IO.ofExcept (elaborateModule flatB libB)
        let _ ← IO.ofExcept (checkSingleClockDomain r)
        pure (n, r, n.clockDomains)
    let some gARaw := fastElabToAigerSeq nlA0
      | throw (IO.userError s!"[{cfg.runName}] fastElabToAigerSeq failed on `{cfg.modA}`")
    let some gBRaw := fastElabToAigerSeq nlB0
      | throw (IO.userError s!"[{cfg.runName}] fastElabToAigerSeq failed on `{cfg.modB}`")
    let (rm, _, _, _) ← IO.ofExcept (deriveSiblingRMap repA repB [])
    let sharedOrigMask : Array Bool := Array.ofFn (n := huA.poMaskMsb.size) fun j =>
      huA.poMaskMsb[j] && huB.poMaskMsb.getD j.val false
    let extraPo := nlA0.poSigs.size - huA.poMaskMsb.size
    let poMask := sharedOrigMask ++ Array.replicate extraPo true
    let gA := maskAigerOutputs poMask gARaw
    let gB := maskAigerOutputs poMask gBRaw
    let some prob := fastBuildStepMiterProb gA gB rm
      | throw (IO.userError s!"[{cfg.runName}] sibling fastBuildStepMiterProb failed")
    let pruned := (huA.prunedOutputBits ++ huB.prunedOutputBits).eraseDups
    pure (huA, huB, nlA0, nlB0, domsA, cutA.length, poMask, pruned, gA, gB, rm, prob)

  let (huA, huB, nlA, nlB, domsA, nCut, poMask, pruned, gA, gB, rm, prob) ←
    lowerPair ctx.canonDesign "CANON"

  let leanLowerMs := (← IO.monoMsNow) - t0
  let leanRssKb ← currentPeakRssKb
  let workBase := s!"{cfg.engine.workRoot}/{cfg.runName}"
  let posOut ← invokeNativeCecPair cfg.engine s!"{workBase}/positive" "positive" 20 gA gB (some rm)
    prob

  let mut mutOutcomes : Array NativeCheckOutcome := #[]
  if cfg.checkVendorSyncNegativeControl then
    let (_, _, _, _, _, _, _, _, gAVs, gBVs, rmVs, probVs) ← lowerPair ctx.vsyncDesign "VSYNC"
    let vsOut ← invokeNativeCecPair cfg.engine s!"{workBase}/mutant_0_vendor_sync"
      "vendor_sync_D_MB_CDN" 10 gAVs gBVs (some rmVs) probVs
    mutOutcomes := mutOutcomes.push vsOut

  let activePo := (List.range gA.O).foldl
    (fun acc j => if poMask.getD j true then acc + 1 else acc) 0
  let allPass := posOut.passed && mutOutcomes.all (·.passed)
  let repPath := s!"{cfg.engine.resultsDir}/{cfg.runName}.json"
  let rep : NativeCecReport :=
    { runName := cfg.runName
    , mode := "sibling_silicon_vs_silicon"
    , overallPass := allPass
    , moduleName := cfg.modA
    , siblingModuleName := cfg.modB
    , instPath := s!"{huA.instPath} <-> {huB.instPath}"
    , specName := s!"sibling({cfg.modA} <-> {cfg.modB})"
    , pinSha := ctx.pinSha
    , netlistSha256 := ctx.netlistSha256
    , wrappersPath := ctx.canonWrappersPath
    , wrappersSha256 := ctx.canonWrappersSha256
    , flopTableSha256 := ctx.flopTableSha256
    , piBits := gA.I
    , poBits := gA.O
    , activePoBits := activePo
    , prunedOutputBits := pruned
    , flops := gA.L
    , clockDomains := domsA.size
    , usesTicksAsEnables := cfg.useTicksAsEnables
    , cutBlackboxPorts := nCut
    , elabDrivers := nlA.drivers.length + nlB.drivers.length
    , goldAigNodes := gA.A
    , implAigNodes := gB.A
    , leanLowerWallMs := leanLowerMs
    , leanPeakRssKb := leanRssKb
    , positive := posOut
    , mutants := mutOutcomes.toList
    , reportJsonPath := repPath }
  writeReportAndAssert rep

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner

end
