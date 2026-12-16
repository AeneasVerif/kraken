/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import Lean.Compiler.Options
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.QbePhoasJitBridge

/-!
# Arch-Free `Std3Guard` Gate & IR Environment Preparer (`QbePhoasJitBridgeElab`)

Pure, safe (`0` `unsafe`, `0` `evalConst`, `0` `@[extern]`, `0` custom axioms, `0` `Amd64`/`Arm64`,
`0` `LeanQbeNative`) meta-phase gate invoked by `test/lean_kernel/lk_phoas_jit_bridge.cpp`:

1. Verifies `trustLevel ∈ {0, 1024, 1025}`, monomorphicity, and kernel `isDefEq` of `modConst`'s
   type against `LeanQbe.T.Module`.
2. Gates `modConst` on `<= std3` + `0` user `@[extern]`/`@[implemented_by]`/`@[csimp]` /
   `unsafe`/`partial`/`opaque` via `Std3GuardElab` (cached per `(ImportStamp, modConst)`).
3. Ensures compiled IR for `modConst` is available in the returned `Environment` (direct fast path,
   cached `isMeta := true` IR reload with `ConstantInfo` identity check for non-`meta` imports, or
   temporary `Lean.compileDecls` for local uncompiled definitions) so C++ `lean_eval_const` can
   materialize `modConst : Module` with zero kernel `whnf`.
-/

set_option autoImplicit false

public meta section

namespace LeanQbe.T.Native.QbePhoasJitBridge

open Lean Std
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard

/-- In-process cache of imported `<= std3`-verified `(ImportStamp, modConst)` pairs. -/
private initialize std3VerifiedCache : Mutex (Std.HashMap (ImportStamp × Name) Unit) ←
  Mutex.new {}

/-- In-process cache of `isMeta := true` environments loaded for non-`meta` imported modules. -/
private initialize irEnvCache : Mutex (Std.HashMap (List System.FilePath × Name) Environment) ←
  Mutex.new {}

private def ensureSearchPathInit : IO Unit := do
  if (← searchPathRef.get).isEmpty then
    initSearchPath (← findSysroot)

private def getOrLoadIrEnv (modName : Name) : IO (Except String Environment) := do
  ensureSearchPathInit
  let sp ← searchPathRef.get
  let key := (sp, modName)
  if let some cached ← irEnvCache.atomically (return (← get)[key]?) then
    return .ok cached
  try
    let imp : Import := {
      module := modName
      importAll := true
      isExported := false
      isMeta := true
    }
    let irEnv ← importModules #[imp] {} (level := .private) (loadExts := true)
    irEnvCache.atomically <| modify (·.insert key irEnv)
    return .ok irEnv
  catch e =>
    return .error s!"phoas-jit: failed to load IR for module '{modName}': {e}"

private def constantInfosMatch (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
    a.value? true == b.value? true

private def collectLocalDefnSccs (pe : Environment) (root : Name) : Array (Array Name) := Id.run do
  let ke := pe.checked.get
  let mut visited : Std.HashSet Name := {}
  let mut order : Array (Array Name) := #[]
  let mut stk : Array (Name × Bool) := #[(root, false)]
  while !stk.isEmpty do
    let (nm, done) := stk.back!
    stk := stk.pop
    if done then
      if let some (.defnInfo dv) := ke.find? nm then
        let scc := dv.all.toArray
        if !scc.any (fun c => (IR.findEnvDecl pe c).isSome) then
          order := order.push scc
      continue
    if visited.contains nm then continue
    if (pe.getModuleIdxFor? nm).isSome then continue
    visited := visited.insert nm
    if let some (.defnInfo dv) := ke.find? nm then
      for c in dv.all do
        visited := visited.insert c
      stk := stk.push (nm, true)
      for c in dv.all do
        if let some ci := ke.find? c then
          for dep in ci.type.getUsedConstants do
            if !visited.contains dep && (pe.getModuleIdxFor? dep).isNone then
              stk := stk.push (dep, false)
          if let some v := ci.value? true then
            for dep in v.getUsedConstants do
              if !visited.contains dep && (pe.getModuleIdxFor? dep).isNone then
                stk := stk.push (dep, false)
  order

private def compileLocalSccs (pe : Environment) (modConst : Name) :
    IO (Except String Environment) := do
  let sccs := collectLocalDefnSccs pe modConst
  if sccs.isEmpty then
    return .ok pe
  let opts := Elab.async.set (Lean.Compiler.compiler.postponeCompile.set {} false) false
  let ctx : Core.Context := {
    fileName := "<phoas-jit-compile>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
  }
  let state : Core.State := { env := pe }
  try
    let (_, st') ← (do
      for scc in sccs do
        Lean.compileDecls scc (logErrors := false)).toIO ctx state
    return .ok st'.env
  catch e =>
    return .error s!"phoas-jit: local IR compile failed for '{modConst}': {e}"

/-- Gate `modConst` on `<= std3` + `0` user `@[extern]`/`@[implemented_by]`/`@[csimp]` via
`Std3GuardElab`, verify its type is defeq to `LeanQbe.T.Module`, and return `(irEnv, flags)` where
`irEnv` carries compiled IR for `modConst` and `flags` bit 1 (`2`) marks an imported clean
`ImportStamp` entry. -/
def gateAndPrepareIrEnv (env : Environment) (modConst : Name) :
    IO (Except String (Environment × Nat)) := do
  let pe := env.setExporting false
  let tl := pe.header.trustLevel
  if tl != 0 && tl != 1024 && tl != 1025 then
    return .error s!"phoas-jit: unexpected environment trustLevel ({tl})"
  let ke := pe.checked.get
  let some ci := ke.find? modConst
    | return .error s!"phoas-jit: unknown module constant '{modConst}'"
  if !ci.levelParams.isEmpty then
    return .error s!"phoas-jit: module constant '{modConst}' must be monomorphic"
  match Kernel.isDefEq pe {} ci.type (mkConst ``LeanQbe.T.Module) with
  | .ok true => pure ()
  | .ok false =>
    return .error s!"phoas-jit: constant '{modConst}' does not have type LeanQbe.T.Module"
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    return .error s!"phoas-jit: type check error for '{modConst}': {msg}"
  ensureSearchPathInit
  let isImported := (pe.getModuleIdxFor? modConst).isSome
  let stamp? ← if isImported then importStamp? pe else pure none
  let mut alreadyGated := false
  if let some st := stamp? then
    alreadyGated ← std3VerifiedCache.atomically (return (← get).contains (st, modConst))
  let mut gateFlags : Nat := 0
  if !alreadyGated then
    let ctx : Core.Context := {
      fileName := "<phoas-jit-std3>"
      fileMap := default
      options := {}
      maxHeartbeats := 0
    }
    let state : Core.State := { env := pe }
    try
      let _ ← (Std3Guard.checkDeclStd3 modConst {}).toIO ctx state
    catch e =>
      return .error s!"phoas-jit: std3 guard rejected '{modConst}': {e}"
    if let some st := stamp? then
      if (← importStamp? pe) == some st then
        std3VerifiedCache.atomically <| modify (·.insert (st, modConst) ())
        gateFlags := 2
  else
    gateFlags := 2
  if (IR.findEnvDecl pe modConst).isSome then
    return .ok (pe, gateFlags)
  if let some mIdx := pe.getModuleIdxFor? modConst then
    if let some modName := pe.header.moduleNames[mIdx.toNat]? then
      match ← getOrLoadIrEnv modName with
      | .error loadErr => return .error loadErr
      | .ok irEnv =>
        match irEnv.checked.get.find? modConst with
        | some irCi =>
          if !constantInfosMatch ci irCi then
            return .error s!"phoas-jit: on-disk IR module '{modName}' diverges from env"
          return .ok (irEnv, gateFlags)
        | none =>
          return .error s!"phoas-jit: constant '{modConst}' missing in IR module '{modName}'"
    else
      return .error s!"phoas-jit: invalid module index for '{modConst}'"
  else
    match ← compileLocalSccs pe modConst with
    | .ok compiledEnv => return .ok (compiledEnv, gateFlags)
    | .error err => return .error err

/-- Return the number of `(ImportStamp, Name)` entries cached as `<= std3`-verified. -/
def std3CacheSize : IO Nat :=
  std3VerifiedCache.atomically (return (← get).size)

end LeanQbe.T.Native.QbePhoasJitBridge

end
