module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness

@[expose] public section

/-!
# `proveSeqSilicon` Meta Verification Driver
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon`)

Wave 2 (`TASK BQ-1s`, Deliverable 3) meta driver turning taped-out `vex-redacted-clean.v` module
instances + readable `Quartz` `QSeqModule` specs (or sibling module pairs) into kernel-checked
`<= std3` `TraceEquiv` theorems (and `¬ StepMiterHolds` negative-control refutation theorems):
1. Generates audit-justified functional-mode Verilog harnesses
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness`) with
   `flop_table.jsonl` clock-branch unification and structural parent-context PO masks.
2. Flattens and elaborates to `ElabNetlist` (`tsmcLib` + `Cells/tsmc_seq_wrappers.v`), quoting the
   full `ElabNetlist` (including all `ElabFlop` metadata) as chunked kernel expressions.
3. Discharges `fastCheckElabWf`, `fastElabToAigerSeq`, `checkRMapWf` (on the name-derived register
   map), `fastBuildStepMiterProb`, and `verifyCecFraig` by direct kernel `Eq.refl true` proofs.
4. Emits a closed `<= std3` `TraceEquiv` theorem declaration and an in-environment `SeqProvenance`
   declaration recording SHA-256 input digests, harness Verilog, clock-tie audit rows, PO mask,
   explicit register correspondence, miter/FRAIG metrics, kernel check wall time, and peak RSS.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon

open Lean Meta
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

/-! ## 1. Provenance Record (`SeqProvenance`) & Design Context Loader -/

/-- Trust-ledger provenance record emitted alongside every `proveSeqSilicon` theorem. -/
structure SeqProvenance where
  theoremName : String
  kind : String
  moduleName : String
  siblingModuleName : String
  instPath : String
  siblingInstPath : String
  specName : String
  pinSha : String
  netlistSha256 : String
  wrappersPath : String
  wrappersSha256 : String
  flopTableSha256 : String
  harnessVerilog : String
  tiedZeroPorts : List String
  maskedScanOutPorts : List String
  clockTieAudit : List ClockTieAuditRow
  totalPiBits : Nat
  totalPoBits : Nat
  activePoBits : Nat
  prunedOutputBits : List String
  totalFlops : Nat
  clockDomains : Nat
  usesTicksAsEnables : Bool
  regMapPairs : List (String × String)
  elabDrivers : Nat
  netlistAigNodes : Nat
  miterAtoms : Nat
  miterGates : Nat
  miterComparePoints : Nat
  fraigSteps : Nat
  fraigEquivSatSteps : Nat
  metaPrepMs : Nat
  kernelCheckMs : Nat
  peakRssKb : Nat
  deriving Repr, Inhabited

/-- Shared pre-parsed silicon design context (loaded once across a batch of theorems). -/
structure SiliconDesignCtx where
  pinSha : String
  netlistPath : String
  netlistSrc : String
  netlistSha256 : String
  canonWrappersPath : String
  canonWrappersSrc : String
  canonWrappersSha256 : String
  vsyncWrappersPath : String
  vsyncWrappersSrc : String
  vsyncWrappersSha256 : String
  flopTablePath : String
  flopTableSha256 : String
  rawDesign : VerilogDesign
  canonDesign : Array Hier.NetModule
  vsyncDesign : Array Hier.NetModule
  flopTable : FlopTableMap

/-- Parse only tiny harness Verilog modules and append them onto an already-parsed `Array
Hier.NetModule`
(avoiding re-parsing the 373k-line full chip netlist on every theorem). -/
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

def sha256File (path : String) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[path] }
  if out.exitCode != 0 then
    throw (IO.userError s!"sha256sum failed on `{path}`: {out.stderr}")
  match out.stdout.splitOn " " with
  | h :: _ => pure h.trimAscii.toString
  | [] => throw (IO.userError s!"unexpected sha256sum output on `{path}`")

def currentPeakRssKb : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for line in s.splitOn "\n" do
    if line.startsWith "VmHWM:" then
      let digits := line.toList.filter Char.isDigit
      if !digits.isEmpty then
        return digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  return 0

def defaultCanonWrappersPath : String :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v"

def defaultVsyncWrappersPath : String :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v"

def trimTrailingSlash (s : String) : String :=
  if s.endsWith "/" && s.length > 1 then (s.dropEnd 1).toString else s

def firstExistingPath (cands : List String) : IO (Option String) := do
  for p in cands do
    if !p.isEmpty then
      if ← System.FilePath.pathExists p then
        return some p
  return none

def baoNetlistEnvBase : IO (Option String) := do
  match ← IO.getEnv "BAOCHIP_NETLIST_DIR" with
  | some d =>
    let t := trimTrailingSlash d.trimAscii.toString
    pure (if t.isEmpty then none else some t)
  | none => pure none

def resolveNetlistPath (override : String := "") : IO String := do
  let mut cands : Array String := #[]
  if !override.isEmpty then cands := cands.push override
  if let some dir ← baoNetlistEnvBase then
    if dir.endsWith ".v" then cands := cands.push dir
    cands := cands.push s!"{dir}/vex-redacted-clean.v"
  cands := cands.push "vex-redacted-clean.v"
  cands := cands.push "../vex-sim/lib/netlist/vex-redacted-clean.v"
  cands := cands.push "/tmp/bao1x_netlist/vex-redacted-clean.v"
  if let some hit ← firstExistingPath cands.toList then
    return hit
  if let some dir ← baoNetlistEnvBase then
    return if dir.endsWith ".v" then dir else s!"{dir}/vex-redacted-clean.v"
  return if !override.isEmpty then override else "../vex-sim/lib/netlist/vex-redacted-clean.v"

def resolveWrappersPath (override : String := "") (vendorSync : Bool := false) : IO String := do
  let repoDefault := if vendorSync then defaultVsyncWrappersPath else defaultCanonWrappersPath
  let legacyDefault :=
    if vendorSync then "Cells/tsmc_seq_wrappers_vendor_sync.v" else "Cells/tsmc_seq_wrappers.v"
  let mut cands : Array String := #[]
  if !override.isEmpty then cands := cands.push override
  cands := cands.push repoDefault
  cands := cands.push legacyDefault
  if let some hit ← firstExistingPath cands.toList then
    return hit
  return if !override.isEmpty then override else repoDefault

def resolveFlopTablePath (override : String := "") : IO String := do
  let mut cands : Array String := #[]
  if !override.isEmpty then cands := cands.push override
  if let some p ← IO.getEnv "BAOCHIP_FLOP_TABLE" then
    cands := cands.push p.trimAscii.toString
  if let some d ← IO.getEnv "BAOCHIP_AUDIT_DIR" then
    cands := cands.push s!"{trimTrailingSlash d.trimAscii.toString}/flop_table.jsonl"
  if let some dir ← baoNetlistEnvBase then
    let base := if dir.endsWith ".v" then
      ((System.FilePath.mk dir).parent.map (·.toString)).getD dir else dir
    cands := cands.push s!"{base}/flop_table.jsonl"
    cands := cands.push s!"{base}/audit/flop_table.jsonl"
    cands := cands.push s!"{base}/../audit/flop_table.jsonl"
    cands := cands.push s!"{base}/../../../lean_proof_q/audit/flop_table.jsonl"
  cands := cands.push "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/audit/flop_table.jsonl"
  cands := cands.push "audit/flop_table.jsonl"
  cands := cands.push "../lean_proof_q/audit/flop_table.jsonl"
  if let some hit ← firstExistingPath cands.toList then
    return hit
  return if !override.isEmpty then override else "audit/flop_table.jsonl"

def resolvePinJsonPath? (override : String := "") : IO (Option String) := do
  let mut cands : Array String := #[]
  if !override.isEmpty then cands := cands.push override
  if let some p ← IO.getEnv "BAOCHIP_PIN_JSON" then
    cands := cands.push p.trimAscii.toString
  if let some dir ← baoNetlistEnvBase then
    let base := if dir.endsWith ".v" then
      ((System.FilePath.mk dir).parent.map (·.toString)).getD dir else dir
    cands := cands.push s!"{base}/PIN.json"
    cands := cands.push s!"{base}/../../../lean_proof_q/PIN.json"
  cands := cands.push "PIN.json"
  cands := cands.push "../lean_proof_q/PIN.json"
  firstExistingPath cands.toList

def resolveNativeCecBin (binName : String) (override : String := "") : IO String := do
  let mut cands : Array String := #[]
  if !override.isEmpty then cands := cands.push override
  if let some d ← IO.getEnv "BAOCHIP_NATIVE_CEC_BIN_DIR" then
    cands := cands.push s!"{trimTrailingSlash d.trimAscii.toString}/{binName}"
  cands := cands.push s!"./native_cec/bin/{binName}"
  cands := cands.push s!"../lean_proof_q/native_cec/ram_bin/{binName}"
  cands := cands.push s!"../lean_proof_q/native_cec/bin/{binName}"
  if let some dir ← baoNetlistEnvBase then
    let base := if dir.endsWith ".v" then
      ((System.FilePath.mk dir).parent.map (·.toString)).getD dir else dir
    cands := cands.push s!"{base}/../../../lean_proof_q/native_cec/ram_bin/{binName}"
    cands := cands.push s!"{base}/../../../lean_proof_q/native_cec/bin/{binName}"
    cands := cands.push s!"{base}/../../../baochip_quartz/native_cec/bin/{binName}"
  if let some hit ← firstExistingPath cands.toList then
    return hit
  return if !override.isEmpty then override else s!"./native_cec/bin/{binName}"

def resolveNativeCecResultsDir (defaultDir : String := "native_cec/results") : IO String := do
  match ← IO.getEnv "BAOCHIP_RESULTS_DIR" with
  | some d =>
    let t := trimTrailingSlash d.trimAscii.toString
    pure (if t.isEmpty then defaultDir else t)
  | none => pure defaultDir

def resolveNativeCecResultsPath (fileName : String)
    (defaultDir : String := "native_cec/results") : IO String := do
  let dir ← resolveNativeCecResultsDir defaultDir
  return s!"{dir}/{fileName}"

def loadSiliconDesignCtx
    (netlistPath : String := "")
    (canonWrappersPath : String := defaultCanonWrappersPath)
    (vsyncWrappersPath : String := defaultVsyncWrappersPath)
    (flopTablePath : String := "")
    (pinJsonPath : String := "") : IO SiliconDesignCtx := do
  let netlistPath ← resolveNetlistPath netlistPath
  let canonWrappersPath ← resolveWrappersPath canonWrappersPath false
  let vsyncWrappersPath ← resolveWrappersPath vsyncWrappersPath true
  let flopTablePath ← resolveFlopTablePath flopTablePath
  let pinSha ← match ← resolvePinJsonPath? pinJsonPath with
    | some pp =>
      let pinTxt ← IO.FS.readFile pp
      let pinJson ← IO.ofExcept (Json.parse pinTxt)
      IO.ofExcept (pinJson.getObjValAs? String "pin")
    | none => pure "unpinned"
  let nlSha ← sha256File netlistPath
  let cwSha ← sha256File canonWrappersPath
  let vwSha ← sha256File vsyncWrappersPath
  let ftSha ← sha256File flopTablePath
  let nlSrc ← IO.FS.readFile netlistPath
  let cwSrc ← IO.FS.readFile canonWrappersPath
  let vwSrc ← IO.FS.readFile vsyncWrappersPath
  let ftSrc ← IO.FS.readFile flopTablePath
  let rawDesign ← IO.ofExcept (parseDesign nlSrc)
  let cwParsed ← IO.ofExcept (parseDesign cwSrc)
  let vwParsed ← IO.ofExcept (parseDesign vwSrc)
  let classifyModules := fun (mods : List NetlistModule) => do
    let mut modNames : Std.HashSet String := {}
    for m in mods do modNames := modNames.insert m.name
    let mut out : Array Hier.NetModule := Array.mkEmpty mods.length
    for hm in mods do
      let mut leaves : Array CellInst := #[]
      let mut subs : Array CellInst := #[]
      let mut classified : Array Hier.HierInst := #[]
      for inst in hm.insts do
        match tsmcLib.lookup inst.cellType with
        | some k =>
          leaves := leaves.push inst
          classified := classified.push (.leaf inst k)
        | none =>
          if modNames.contains inst.cellType then
            subs := subs.push inst
            classified := classified.push (.submod inst)
          else
            .error s!"unknown cell/submodule `{inst.cellType}` in `{hm.name}`"
      out := out.push
        { raw := hm
        , leafInsts := leaves.toList
        , subInsts := subs.toList
        , classifiedInsts := classified.toList }
    .ok out
  let canonDesign0 ← IO.ofExcept (classifyModules (rawDesign.modules ++ cwParsed.modules))
  let vsyncDesign0 ← IO.ofExcept (classifyModules (rawDesign.modules ++ vwParsed.modules))
  let canonDesign := tieDeadSynopsysOutputs canonDesign0 tsmcLib
  let vsyncDesign := tieDeadSynopsysOutputs vsyncDesign0 tsmcLib
  let flopTable ← IO.ofExcept (parseFlopTableJsonl ftSrc)
  return
    { pinSha := pinSha
    , netlistPath := netlistPath
    , netlistSrc := nlSrc
    , netlistSha256 := nlSha
    , canonWrappersPath := canonWrappersPath
    , canonWrappersSrc := cwSrc
    , canonWrappersSha256 := cwSha
    , vsyncWrappersPath := vsyncWrappersPath
    , vsyncWrappersSrc := vwSrc
    , vsyncWrappersSha256 := vwSha
    , flopTablePath := flopTablePath
    , flopTableSha256 := ftSha
    , rawDesign := rawDesign
    , canonDesign := canonDesign
    , vsyncDesign := vsyncDesign
    , flopTable := flopTable }

/-! ## 2. Name-Derived Register Mapping (`QType` ↔ `ClockTraceReport` & Sibling ↔ Sibling) -/

mutual
  /-- LSB-first bit names for `t : QType` aligned index-for-index with `qtypeToBits t`. -/
  def qtypeBitNamesLsb (pfx : String) : QType → Array String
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
    | .struct _ fs =>
      qstructBitNamesLsb pfx fs
    | .array elem len =>
      (Array.range len).foldl (fun acc i =>
        acc ++ qtypeBitNamesLsb s!"{pfx}[{i}]" elem) #[]

  /-- Struct fields pack head-high / tail-low, so LSB-first order traverses `fs` from tail to head.
  -/
  def qstructBitNamesLsb (pfx : String) : QStruct → Array String
    | [] => #[]
    | (fnm, ft) :: rest =>
      let childPfx := if pfx.isEmpty then fnm else s!"{pfx}.{fnm}"
      qstructBitNamesLsb pfx rest ++ qtypeBitNamesLsb childPfx ft
end

partial def stripTrailingUnderscores (s : String) : String :=
  match stripSuffix? s "_" with
  | some s' => if s'.isEmpty then s else stripTrailingUnderscores s'
  | none => s

partial def collectRegStripBases (s : String) (acc : List String := []) : List String :=
  let s0 := stripTrailingUnderscores s
  let acc' := if acc.contains s0 then acc else acc ++ [s0]
  match stripSuffix? s0 "_reg" with
  | some s' =>
    let s1 := stripTrailingUnderscores s'
    if s1.isEmpty then acc' else collectRegStripBases s1 acc'
  | none => acc'

def parseBracketBit? (k : String) : String × Option Nat :=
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

/-- Candidate normalized spec bit names for a netlist register key such as
`grant_encoded_reg_reg_[0]`, `mask_reg_reg_[2]`, or `inner_Q_reg`. -/
def candidateSpecKeys (nlRegKey : String) : List String :=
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

/-- Derive a verified `RMap` matching every silicon flop in `report` by name against
`qtypeBitNamesLsb "" stateTy` (plus optional explicit overrides `extraAliases`), refusing any
unexplained unmatched flop! -/
def deriveQuartzRMap (stateTy : QType) (report : ClockTraceReport)
    (extraAliases : List (String × RMapEntry) := [])
    (piConsts : List (Nat × Bool) := []) :
    Except String (RMap × List (String × String)) := do
  let specNames := qtypeBitNamesLsb "" stateTy
  let mut specIdxMap : Std.HashMap String Nat := {}
  for idx in [0:specNames.size] do
    specIdxMap := specIdxMap.insert specNames[idx]! idx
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
      let desc := match e with
        | .goldBit idx false => specNames.getD idx s!"gold#{idx}"
        | .goldBit idx true => "~" ++ specNames.getD idx s!"gold#{idx}"
        | .constVal b => if b then "1'b1" else "1'b0"
        | .free => "<free>"
      pairs := pairs.push (k, desc)
    | none =>
      let cands := candidateSpecKeys k
      match cands.findSome? (fun c => (specIdxMap.get? c).map (c, ·)) with
      | some (_, idx) =>
        entries := entries.push (.goldBit idx false)
        pairs := pairs.push (k, specNames[idx]!)
      | none =>
        .error s!"unmatched netlist flop `{k}` (tried {cands}; spec bits: {specNames.toList})"
  .ok ({ entries := entries, piConsts := piConsts }, pairs.toList)

/-- Derive a verified `RMap` matching two sibling silicon instances' flops by exact RTL register
name (`keysA` vs `keysB`), preserving both instances' native elaboration flop ordering. -/
def deriveSiblingRMap (reportA reportB : ClockTraceReport)
    (piConsts : List (Nat × Bool) := []) :
    Except String (RMap × Array String × Array String × List (String × String)) := do
  let keysA := reportRegKeys reportA
  let keysB := reportRegKeys reportB
  if keysA.size != keysB.size then
    .error s!"sibling flop count mismatch: {keysA.size} vs {keysB.size}"
  let mut idxMapA : Std.HashMap String Nat := {}
  for i in [0:keysA.size] do
    let k := keysA[i]!
    if idxMapA.contains k then
      .error s!"duplicate register key `{k}` in sibling A"
    idxMapA := idxMapA.insert k i
  let mut entries : Array RMapEntry := Array.mkEmpty keysB.size
  let mut pairs : Array (String × String) := Array.mkEmpty keysB.size
  for j in [0:keysB.size] do
    let k := keysB[j]!
    let some idxA := idxMapA.get? k
      | .error s!"sibling B register `{k}` not found in sibling A"
    entries := entries.push (.goldBit idxA false)
    pairs := pairs.push (s!"B[{j}]:{k}", s!"A[{idxA}]:{k}")
  .ok ({ entries := entries, piConsts := piConsts }, keysA, keysB, pairs.toList)


end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon

end
