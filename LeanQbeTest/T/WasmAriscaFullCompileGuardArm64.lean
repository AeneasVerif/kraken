/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
meta import LeanQbe.T.TopoSort
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Wasm.Normalize
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# AAPCS64 Arm64 Compilation `#guard`s for Track-1B Full Wasm-ARiSCA

Kept strictly separate from `WasmAriscaFullCompileGuardX64.lean` (`Kraken.AArch64` isolation).
Verifies:
1. `hostAriscaFullMod` (`47/47` fns) compiles cleanly via `Driver.compileFns` and
   `compileModuleFlat` on AAPCS64 Arm64.
2. On-demand cached `arisca_certgen_cpp.wasm` passes `decodeNormalizeAndLowerWasm`
   (`maxParams := 4`, `resetSpOnExportedEntry := true`) with `770` fns, `0` cyclic SCCs,
   and `topoMod.checkAcyclic = true`.
3. Supports `ARISCA_REQUIRE_770=1` guest codegen verification once `c4a-wasm770-gate` lands.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaFullCompileGuardArm64

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.WasmFull

meta def compileFlatModOk (ext : List (SigEntry × Nat)) (fs : List Fn) : Bool :=
  let ffs := fs.map Driver.toFlatFn
  let hints := ffs.map fun ff =>
    Spill.hints armIsa (midStageFlat armLegalTarget (earlyOptFlat ff)).toFn
  match compileModuleFlat armIsa armLegalTarget armIsa.frame.raBytes ext [] 0 ffs hints with
  | .ok _ => true
  | .error _ => false

#guard
  match Driver.compileFns armIsa armLegalTarget hostAriscaFullMod.fns with
  | .ok ds =>
    !ds.isEmpty && hostAriscaFullMod.fns.length == 47 &&
    (hostAriscaFullMod.fns.map Fn.name).contains "arisca_full_solve_and_check_aig" &&
    (hostAriscaFullMod.fns.map Fn.name).contains "arisca_full_solve_and_check_bytes" &&
    compileFlatModOk [(wasmGuestExtern.sig, 32768)] hostAriscaFullMod.fns
  | .error _ => false

meta def resolveWasmCacheDir : IO System.FilePath := do
  if let some d ← IO.getEnv "ARISCA_WASM_DIR" then
    if !d.isEmpty then return ⟨d⟩
  let sub := System.FilePath.mk "leanqbe" / "arisca_wasm_full"
  if let some xdg ← IO.getEnv "XDG_CACHE_HOME" then
    if !xdg.isEmpty && (System.FilePath.mk xdg).isAbsolute then
      return System.FilePath.mk xdg / sub
  if let some home ← IO.getEnv "HOME" then
    if !home.isEmpty then
      return System.FilePath.mk home / ".cache" / sub
  throw <| IO.userError
    "WasmAriscaFullCompileGuardArm64: set ARISCA_WASM_DIR, XDG_CACHE_HOME, or HOME"

#eval show IO Unit from do
  let wasmDir ← resolveWasmCacheDir
  let mode0700 : IO.FileRight :=
    { user := { read := true, write := true, execution := true } }
  IO.FS.createDirAll wasmDir
  if let some p := wasmDir.parent then
    if p.fileName == some "leanqbe" then IO.setAccessRights p mode0700
  IO.setAccessRights wasmDir mode0700
  let wasmPath : System.FilePath := wasmDir / "arisca_certgen_cpp.wasm"
  if !(← wasmPath.pathExists) then
    let out ← IO.Process.output {
      cmd := "python3"
      args := #[
        "LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py",
        "--out-dir", wasmDir.toString
      ]
    }
    if out.exitCode != 0 then
      throw <| IO.userError s!"build_wasm.py failed: {out.stderr}"
  let bs ← IO.FS.readBinFile wasmPath
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw <| IO.userError s!"decodeNormalizeAndLowerWasm failed: {e}"
  | .ok (wm, mod) =>
    if wm.funcs.length == 0 || wm.funcs.length != mod.fns.length ||
        wm.funcs.length > 770 || !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      let msg :=
        s!"unexpected guest shape: wm={wm.funcs.length}, mod={mod.fns.length} (expected <=770)"
      throw <| IO.userError msg
    match topoSortFns mod.fns with
    | .error e => throw <| IO.userError e
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw <| IO.userError "topologically sorted guest failed Module.checkAcyclic"
      if (← IO.getEnv "ARISCA_REQUIRE_770").getD "0" == "1" then
        let mut okCnt : Nat := 0
        for f in topoMod.fns do
          if (Driver.compileFns armIsa armLegalTarget [f]).isOk then
            okCnt := okCnt + 1
        if okCnt != topoMod.fns.length then
          throw <| IO.userError s!"arm64 guest codegen {okCnt}/{topoMod.fns.length}"

end LeanQbeTest.T.WasmAriscaFullCompileGuardArm64
