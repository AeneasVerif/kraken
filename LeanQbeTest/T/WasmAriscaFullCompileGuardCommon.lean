/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# Shared Arch-Free Wasm-ARiSCA Cache, Lowering, & Acyclicity Harness

Target-neutral (`0` Amd64/Arm64/Kraken imports, `[L5]`/`[M3]`/`[M6]` clean private-import)
host-module shape check, cache-directory resolver, on-demand `arisca_certgen_cpp.wasm` builder,
and `decodeNormalizeAndLowerWasm` + `topoSortFns` + `checkAcyclic` verifier shared by
`WasmAriscaFullCompileGuardX64` and `WasmAriscaFullCompileGuardArm64`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.WasmAriscaFullCompileGuardCommon

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca.WasmFull

def hostAriscaShapeOk : Bool :=
  hostAriscaFullMod.fns.length == 47 &&
    (hostAriscaFullMod.fns.map Fn.name).contains "arisca_full_solve_and_check_aig" &&
    (hostAriscaFullMod.fns.map Fn.name).contains "arisca_full_solve_and_check_bytes"

def resolveWasmCacheDir (caller : String) : IO System.FilePath := do
  if let some d ← IO.getEnv "ARISCA_WASM_DIR" then
    if !d.isEmpty then return ⟨d⟩
  let sub := System.FilePath.mk "leanqbe" / "arisca_wasm_full"
  if let some xdg ← IO.getEnv "XDG_CACHE_HOME" then
    if !xdg.isEmpty && (System.FilePath.mk xdg).isAbsolute then
      return System.FilePath.mk xdg / sub
  if let some home ← IO.getEnv "HOME" then
    if !home.isEmpty then
      return System.FilePath.mk home / ".cache" / sub
  throw <| IO.userError s!"{caller}: set ARISCA_WASM_DIR, XDG_CACHE_HOME, or HOME"

private def crosstoolBin : String :=
  "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"

def verifyCachedAriscaGuest (caller : String) : IO (Option ByteArray) := do
  let wasmDir ← resolveWasmCacheDir caller
  let mode0700 : IO.FileRight :=
    { user := { read := true, write := true, execution := true } }
  IO.FS.createDirAll wasmDir
  if let some p := wasmDir.parent then
    if p.fileName == some "leanqbe" then IO.setAccessRights p mode0700
  IO.setAccessRights wasmDir mode0700
  let wasmPath : System.FilePath := wasmDir / "arisca_certgen_cpp.wasm"
  if !(← wasmPath.pathExists) then
    let curPath := (← IO.getEnv "PATH").getD ""
    let augPath := if curPath.isEmpty then crosstoolBin else s!"{curPath}:{crosstoolBin}"
    let stageDir := wasmDir / s!"stage_{caller}_{← IO.monoNanosNow}"
    IO.FS.createDirAll stageDir
    try
      let out ← IO.Process.output {
        cmd := "python3"
        args := #[
          "LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py",
          "--out-dir", stageDir.toString
        ]
        env := #[("PATH", some augPath)]
      }
      if out.exitCode != 0 then
        throw <| IO.userError s!"build_wasm.py failed: {out.stderr}"
      IO.FS.rename (stageDir / "arisca_certgen_cpp.wasm") wasmPath
    finally
      try IO.FS.removeDirAll stageDir catch _ => pure ()
  let bs ← IO.FS.readBinFile wasmPath
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw <| IO.userError s!"decodeNormalizeAndLowerWasm failed: {e}"
  | .ok (wm, mod) =>
    if wm.funcs.length == 0 || wm.funcs.length != mod.fns.length ||
        wm.funcs.length > 770 || !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw <| IO.userError
        s!"unexpected guest shape: wm={wm.funcs.length}, mod={mod.fns.length} (expected <=770)"
    match topoSortFns mod.fns with
    | .error e => throw <| IO.userError e
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw <| IO.userError "topologically sorted guest failed Module.checkAcyclic"
      if (← IO.getEnv "ARISCA_REQUIRE_770").getD "0" == "1" then
        return some bs
      return none

end LeanQbeTest.T.WasmAriscaFullCompileGuardCommon
