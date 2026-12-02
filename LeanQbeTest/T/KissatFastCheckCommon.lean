module

public import LeanQbe.T.CompileGuard
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Main
public import LeanQbe.T.MainFlat
public import LeanQbe.T.RegaFlat
public import LeanQbe.T.Spill
import Std.Data.HashSet

/-!
# Shared Non-Kernel Dual-Arch Fast Preflight Pipeline (`KissatFastCheckCommon`)

Runs the fast `TFlat` compilation, register allocation, stack-bound, ABI, and linking-metadata
checks across a whole `Module` in parallel `Task.spawn` workers without invoking kernel reduction,
`*Lemmas*`, or `Build/*`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T

open LeanQbe.T

/-- Configuration for `runFastModuleGuard` and `compileFastModule`. -/
structure FastCheckConfig where
  label : String
  isa : Isa
  lt : LegalTarget
  mod : Module
  policy : InlinePolicy
  dirSize : isa.Directive → Nat
  dirLabel : isa.Directive → Option Sym
  maxBound : Nat := 2048
  jobs : Nat := 4
  nX : Nat := 0
  entryFn? : Option String := some "kissat_solve_bytes"

/-- Per-function lowered payload returned by parallel compilation workers. -/
structure CompiledFastFn (I : Isa) where
  name : Sym
  sig : SigEntry
  hints : I.Hints
  ext : Rega.Ext
  dirs : List I.Directive
  labels : List Sym
  dirCount : Nat
  byteCount : Nat

/-- Whole-module compiled output and timing telemetry from `compileFastModule`. -/
structure FastModuleOut (I : Isa) where
  fnNames : List Sym
  fns : List (CompiledFastFn I)
  maxUsedBound : Nat
  totalBytes : Nat
  totalDirs : Nat
  inlMs : Nat
  compileMs : Nat
  totalMs : Nat

private def compileFlatOne (I : Isa) (lt : LegalTarget)
    (dirSize : I.Directive → Nat) (dirLabel : I.Directive → Option Sym)
    (f : Fn) : Except String (CompiledFastFn I) := do
  let tf : TFlatFn := { name := f.name, as := f.as, rs := f.rs, body := reifyFunc f.body }
  if !tf.wfCheck then
    throw s!"{tf.name}: TFlat wfCheck failed"
  let ef := earlyOptFlat tf
  if !ef.supportsSource lt then
    throw s!"{ef.name}: unsupported source construct for target"
  let mf := midStageFlat lt ef
  if !mf.wfCheck then
    throw s!"{mf.name}: post-midStage wfCheck failed"
  let ext := TFlat.ext mf.body
  let hints := Spill.hints I mf.toFn
  let dirs ←
    match Rega.lowerFlatFn I hints ext mf with
    | .ok c => .ok (I.postPair c)
    | .error e => .error s!"{mf.name}: {e}"
  let labels := dirs.filterMap dirLabel
  let byteCount := dirs.foldl (fun acc d => acc + dirSize d) 0
  let sig : SigEntry := (mf.name, mf.as, mf.rs)
  return {
    name := mf.name
    sig := sig
    hints := hints
    ext := ext
    dirs := dirs
    labels := labels
    dirCount := dirs.length
    byteCount := byteCount
  }

private def compileFlatList (I : Isa) (lt : LegalTarget)
    (dirSize : I.Directive → Nat) (dirLabel : I.Directive → Option Sym)
    (inlFns : List Fn) : Except String (List (CompiledFastFn I)) :=
  -- Callees-first modules place heavy callers last; spawn in reverse so worker threads start
  -- heavy functions at t=0 rather than serializing behind trailing small helpers.
  let revTasks := inlFns.reverse.map fun f =>
    Task.spawn fun () => compileFlatOne I lt dirSize dirLabel f
  revTasks.reverse.mapM (·.get)

private def firstDup? (ss : List String) : Option String := Id.run do
  let mut seen : Std.HashSet String := {}
  for s in ss do
    if seen.contains s then
      return some s
    seen := seen.insert s
  return none

private def checkModuleSymbols (label : String) (M : Module)
    (fnNames labels : List Sym) (entryFn? : Option String) : Except String Unit := do
  for nm in fnNames do
    if !fnNameOk nm then
      throw s!"{label}: illegal function name '{nm}'"
  for ex in M.exits do
    if !fnNameOk ex then
      throw s!"{label}: illegal exit name '{ex}'"
  for ext in M.externs do
    if !fnNameOk ext.name then
      throw s!"{label}: illegal extern name '{ext.name}'"
  let topSyms := fnNames ++ M.exits ++ M.externs.map Extern.name
  if let some dup := firstDup? topSyms then
    throw s!"{label}: duplicate top-level symbol '{dup}'"
  if let some dup := firstDup? (labels ++ M.exits) then
    throw s!"{label}: duplicate emitted assembly label '{dup}'"
  match entryFn? with
  | none => .ok ()
  | some entry =>
    if fnNames.contains entry then .ok ()
    else throw s!"{label}: missing entry function '{entry}'"

private def checkBoundsSeq (cfg : FastCheckConfig)
    (compiled : List (CompiledFastFn cfg.isa)) : Except String Nat := do
  let ext0 : List (SigEntry × Nat) :=
    cfg.mod.externs.map fun ex => ((ex.name, ex.as, ex.rs), 0)
  let mut bounds : List (SigEntry × Nat) := ext0
  let mut maxUsed : Nat := 0
  for cf in compiled do
    match checkAndBoundExt cfg.isa cfg.isa.frame.raBytes cfg.mod.exits cfg.nX bounds
        cf.hints cf.ext with
    | none =>
      throw s!"{cfg.label}: {cf.name}: stack or call bound check failed"
    | some b =>
      if b > cfg.maxBound then
        throw s!"{cfg.label}: {cf.name}: maxBound exceeded ({b} > {cfg.maxBound})"
      maxUsed := Nat.max maxUsed b
      bounds := (cf.sig, b) :: bounds
  return maxUsed

private def checkExternSigs (label : String) (lt : LegalTarget)
    (externs : List Extern) : Except String Unit := do
  for ex in externs do
    if !(lt.legalSig ex.as == ex.as && lt.legalSig ex.rs == ex.rs) then
      throw s!"{label}: {ex.name}: illegal extern signature"

/-- Compile and verify a module using parallel `TFlat` compilation and sequential metadata
checks. Throws `IO.userError` on the first failing invariant. -/
def compileFastModule (cfg : FastCheckConfig) : IO (FastModuleOut cfg.isa) := do
  let tStart ← IO.monoMsNow
  if !cfg.mod.checkAcyclic then
    throw (IO.userError s!"{cfg.label}: call graph is not acyclic")
  match CompileGuard.checkLegalSigAllPure cfg.lt cfg.mod.fns with
  | some bad =>
    throw (IO.userError s!"{cfg.label}: illegal signature in: {String.intercalate ", " bad}")
  | none => pure ()
  match checkExternSigs cfg.label cfg.lt cfg.mod.externs with
  | .error e => throw (IO.userError e)
  | .ok () => pure ()
  let tInl0 ← IO.monoMsNow
  let plan := policyToInlPlan cfg.policy cfg.mod
  let inlFns := inlineFnsPlan plan cfg.mod.fns cfg.mod.fns
  match CompileGuard.checkLegalSigAllPure cfg.lt inlFns with
  | some bad =>
    throw (IO.userError
      s!"{cfg.label}: post-inline illegal signature in: {String.intercalate ", " bad}")
  | none => pure ()
  let tInl1 ← IO.monoMsNow
  let tComp0 ← IO.monoMsNow
  let compiled ←
    match compileFlatList cfg.isa cfg.lt cfg.dirSize cfg.dirLabel inlFns with
    | .error msg => throw (IO.userError s!"{cfg.label}: {msg}")
    | .ok out => pure out
  let tComp1 ← IO.monoMsNow
  let fnNames := compiled.map (·.name)
  let allLabels := compiled.foldr (fun cf acc => cf.labels ++ acc) []
  match checkModuleSymbols cfg.label cfg.mod fnNames allLabels cfg.entryFn? with
  | .error msg => throw (IO.userError msg)
  | .ok () => pure ()
  let maxUsed ←
    match checkBoundsSeq cfg compiled with
    | .error msg => throw (IO.userError msg)
    | .ok b => pure b
  let exitBytes := cfg.mod.exits.foldl
    (fun acc s => acc + cfg.dirSize (cfg.isa.frame.label s)) 0
  let totalBytes := compiled.foldl (fun acc cf => acc + cf.byteCount) exitBytes
  if totalBytes >= 2 ^ 64 then
    throw (IO.userError s!"{cfg.label}: totalBytes exceeded 2^64 ({totalBytes})")
  let totalDirs :=
    compiled.foldl (fun acc cf => acc + cf.dirCount) cfg.mod.exits.length
  let tEnd ← IO.monoMsNow
  return {
    fnNames := fnNames
    fns := compiled
    maxUsedBound := maxUsed
    totalBytes := totalBytes
    totalDirs := totalDirs
    inlMs := tInl1 - tInl0
    compileMs := tComp1 - tComp0
    totalMs := tEnd - tStart
  }

/-- Run `compileFastModule` and print crisp per-arch telemetry for preflight gating. -/
def runFastModuleGuard (cfg : FastCheckConfig) : IO Unit := do
  let out ← compileFastModule cfg
  IO.println s!"{cfg.label}: OK ({out.fns.length} fns, max_bound={out.maxUsedBound} B, \
    dirs={out.totalDirs}, bytes={out.totalBytes}, inl={out.inlMs}ms, \
    compile={out.compileMs}ms, total={out.totalMs}ms)"

end LeanQbeTest.T

end
