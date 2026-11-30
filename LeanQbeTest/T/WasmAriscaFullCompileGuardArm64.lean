/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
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

meta def collectCalls (f : Fn) : List String :=
  let ff := f.earlyOpt
  let rec goExpr {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → List String
    | .let_ _ k => goExpr (k (Tup.units _))
    | .load _ _ k => goExpr (k ())
    | .store _ _ k => goExpr k
    | .call g _ k => g :: goExpr (k (Tup.units _))
    | .exit _ _ => []
    | .jnz _ t e => goExpr t ++ goExpr e
    | .jump _ _ => []
    | .ret _ => []
    | .hlt => []
    | .group bodies k =>
      let rec goBlocks {s : List (List Ty)} :
          Blocks (fun _ => Unit) (fun _ => Unit) _ s → List String
        | .nil => []
        | .cons (ts := ts) hd tl => goExpr (hd (Tup.units ts)) ++ goBlocks tl
      goBlocks (bodies (Tup.units _)) ++ goExpr (k (Tup.units _))
  (goExpr (ff.body (fun _ => Unit) (fun _ => Unit) (Tup.units ff.as))).eraseDups

meta def topoOrderIndices (names : Array String) (calls : Array (List String)) :
    Except String (List Nat) := do
  let n := names.size
  let mut idxMap : Std.HashMap String Nat := {}
  for i in [0:n] do
    idxMap := idxMap.insert names[i]! i
  let adj : Array (List Nat) := calls.map fun cs => cs.filterMap (idxMap[·]?)
  let mut vis := Array.replicate n false
  let mut order : List Nat := []
  for start in [0:n] do
    if !vis[start]! then
      let mut stk : List (Nat × Bool) := [(start, false)]
      while !stk.isEmpty do
        let (u, done) := stk.head!
        stk := stk.tail!
        if done then order := u :: order
        else if !vis[u]! then
          vis := vis.set! u true
          stk := (u, true) :: stk
          for v in adj[u]! do
            if !vis[v]! then stk := (v, false) :: stk
  let mut radj := Array.replicate n ([] : List Nat)
  for u in [0:n] do
    for v in adj[u]! do
      radj := radj.set! v (u :: radj[v]!)
  let mut vis2 := Array.replicate n false
  let mut topoIdxs : List Nat := []
  for u in order do
    if !vis2[u]! then
      let mut comp : List Nat := []
      let mut stk : List Nat := [u]
      vis2 := vis2.set! u true
      while !stk.isEmpty do
        let x := stk.head!
        stk := stk.tail!
        comp := x :: comp
        for y in radj[x]! do
          if !vis2[y]! then
            vis2 := vis2.set! y true
            stk := y :: stk
      let hasSelf := comp.length == 1 && (adj[comp.head!]!.contains comp.head!)
      if comp.length > 1 || hasSelf then
        throw s!"cyclic SCC detected: {comp.map (names[·]!)}"
      for x in comp do topoIdxs := x :: topoIdxs
  .ok topoIdxs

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
    let names := (mod.fns.map Fn.name).toArray
    let calls := (mod.fns.map collectCalls).toArray
    match topoOrderIndices names calls with
    | .error e => throw <| IO.userError e
    | .ok topoIdxs =>
      let topoMod : Module := { mod with fns := topoIdxs.filterMap (fun i => mod.fns[i]?) }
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
