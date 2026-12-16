/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainGen
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainHints
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.InterpVM
public import LeanQbe.T.Native.VerifiedImage

/-!
# Arch-Free Compiled PHOAS-to-Native JIT Compiler Core (`LeanQbe.T.Native.QbePhoasJitBridge`)

Pure, arch-free, non-meta (`0` `Lean` imports, `0` `Amd64`/`Arm64`, `0` `LeanQbeNative`,
`0` `@[extern]`, `0` `unsafe`, `0` custom axioms) compiler driver invoked by
`LeanQbe.T.Amd64.Native.QbePhoasJitBridge`:

1. Computes a universe-0 `ModuleSummary` directly from a PHOAS `LeanQbe.T.Module` via compiled
   `FlatModule.ofModule` (zero kernel `whnf`).
2. Validates the target entry signature (`rs = [i64]`, `as.length ≤ 6`, all `i64` arguments) and
   per-function `TFlatFn.wfCheck`.
3. Collects `CallTable`s, computes `Spill.hints`, and lowers through `compileModuleFlatTables`
   (provably matching `compileModuleTables`) or `compileModuleGen` (when indirect calls are
   present), failing closed on any compiler, stack-bound, or ABI check error.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native.QbePhoasJitBridge

open LeanQbe.T
open LeanQbe.T.Native

/-- Signature metadata extracted from the target entry function in `FlatModule`. -/
structure FnSigInfo where
  /-- Number of `i64` arguments (`≤ 6`). -/
  arity : Nat
  /-- True iff signature is the canonical 3-`ByteArray` ABI `(i64)^6 → [i64]`. -/
  is3ByteArray : Bool
  deriving Repr, BEq, Inhabited

/-- Universe-0 compiled summary of a PHOAS `LeanQbe.T.Module` after `FlatModule.ofModule`. -/
structure ModuleSummary where
  fm : FlatModule
  externsEmpty : Bool
  exits : List Sym
  rodataEmpty : Bool
  deriving Inhabited

/-- Compute a `Type 0` `ModuleSummary` directly from a PHOAS `Module` via compiled
`FlatModule.ofModule`. -/
def ModuleSummary.ofModule (M : Module) : ModuleSummary where
  fm := FlatModule.ofModule M
  externsEmpty := M.externs.isEmpty
  exits := M.exits
  rodataEmpty := M.rodata.isEmpty

/-- Inspect `fm` for `fnName`, requiring `rs = [i64]`, `as.length ≤ 6`, and all `i64` params. -/
def checkEntrySig (fm : FlatModule) (fnName : String) : Except String FnSigInfo := do
  let some idx := fm.index[fnName]?
    | throw s!"phoas-jit: entry function '{fnName}' not found in module"
  let some fn := fm.fns[idx]?
    | throw s!"phoas-jit: corrupt function index for '{fnName}'"
  if fn.name != fnName then
    throw s!"phoas-jit: function index name mismatch for '{fnName}'"
  if fn.rs != [i64] then
    throw s!"phoas-jit: entry '{fnName}' must return [i64]"
  if fn.as.length > 6 then
    throw s!"phoas-jit: entry '{fnName}' has {fn.as.length} > 6 arguments"
  if !fn.as.all (· == i64) then
    throw s!"phoas-jit: entry '{fnName}' has non-i64 argument type"
  pure { arity := fn.as.length, is3ByteArray := fn.as.length == 6 }

/-- Deduplicate all `CallTable`s referenced across `fns`, failing closed on name collisions. -/
def collectCallTablesFlat (fns : List TFlatFn) : Except String (List CallTable) := do
  let mut acc : List CallTable := []
  for f in fns do
    for tbl in TFlat.tables f.body do
      match acc.find? (·.name == tbl.name) with
      | none => acc := acc ++ [tbl]
      | some prev =>
        if prev != tbl then
          throw s!"phoas-jit: conflicting call table definitions for '{tbl.name}'"
  pure acc

/-- Map a compact C-ABI opt-level byte (`0 = o0`, `1 = o1`, `_ = o2`) to `OptConfig`. -/
def optConfigOfU8 : UInt8 → OptConfig
  | 0 => OptConfig.o0
  | 1 => OptConfig.o1
  | _ => OptConfig.o2

/-- Compile a `ModuleSummary` (produced by compiled `FlatModule.ofModule`) through `Spill.hints`
and LeanQbe's verified compiler (`compileModuleFlatWithCfgTables` / `compileModuleGen`) targeting
`(I, lt, raBytes)`. Defaults to `OptConfig.o0` for fast JIT compilation (>500x faster than `-O2`
on large modules like `lratBytesModule`). -/
def compileSummaryToDirs (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ms : ModuleSummary) (fnName : String) (cfg : OptConfig := OptConfig.o0) :
    Except String (List I.Directive × List (Sym × Nat) × FnSigInfo) := do
  if !ms.externsEmpty then
    throw "phoas-jit: external functions are not supported in standalone JIT"
  if !ms.rodataEmpty then
    throw "phoas-jit: rodata sections are not supported in standalone JIT"
  let fm := ms.fm
  let sigInfo ← checkEntrySig fm fnName
  let flatFns0 := fm.fns.toList
  if flatFns0.isEmpty then
    throw "phoas-jit: empty module"
  for f in flatFns0 do
    if !f.wfCheck then
      throw s!"phoas-jit: flat wfCheck failed for '{f.name}'"
  let hasRegAbi (f : TFlatFn) : Bool :=
    (I.assignArgs (lt.legalSig f.as)).isSome && (I.assignRets (lt.legalSig f.rs)).isSome
  let flatFns :=
    if flatFns0.all hasRegAbi then flatFns0
    else
      let badNames := flatFns0.filterMap fun f =>
        if f.name != fnName && !hasRegAbi f then some f.name else none
      if badNames.isEmpty then flatFns0
      else
        let fns0 := flatFns0.map TFlatFn.toFn
        let plan : InlPlan := fns0.map fun f => (f.name, badNames)
        let kept := (inlineFnsPlan plan [] fns0).filter fun f => !badNames.contains f.name
        kept.map fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
  let tables ← collectCallTablesFlat flatFns
  let earlyFns := flatFns.map (earlyOptFlatWith cfg)
  let allSupported := earlyFns.all (·.supportsSourceTables lt)
  let (dirs, bounds) ←
    if allSupported then
      let hints := earlyFns.map fun ef =>
        Spill.hints I (midStageFlatCoreTables cfg lt none none ef).toFn
      compileModuleFlatWithCfgTables cfg I lt raBytes [] ms.exits 0 tables flatFns hints
    else
      let fns := flatFns.map TFlatFn.toFn
      let hints := fns.map (Spill.hints I)
      let ctx := CompileCtx.roInd tables [] (fns.map Fn.name) maxNativeStack
      compileModuleGen ctx I lt raBytes [] ms.exits 0 fns hints
  let fnNames := flatFns.map TFlatFn.name
  if !checkCompileGenResult I.frame.label (fun _ => true) (.ok (dirs, bounds))
      fnNames ms.exits tables maxNativeStack then
    throw "phoas-jit: checkCompileGenResult failed (names/bounds/stack ceiling)"
  pure (dirs ++ ms.exits.map I.frame.label, bounds, sigInfo)

/-- Convenience wrapper compiling a PHOAS `Module` via compiled `FlatModule.ofModule`. -/
def compileModuleToDirs (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (M : Module) (fnName : String) (cfg : OptConfig := OptConfig.o0) :
    Except String (List I.Directive × List (Sym × Nat) × FnSigInfo) :=
  compileSummaryToDirs I lt raBytes (ModuleSummary.ofModule M) fnName cfg

end LeanQbe.T.Native.QbePhoasJitBridge

end
