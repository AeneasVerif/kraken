/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.WasmAriscaBVCore
public import Lean
public import LeanQbe.T.Driver
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.PrintATTAlign
public import Kraken.X64.Syntax
public import LeanQbe.T.Wasm.Normalize
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import Kraken.X64.Syntax
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Wasm.Normalize
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import Std.Sync.Mutex

/-!
# Cached-`dlopen` ARiSCA FFI Helper & Zero-Kernel-Bloat Proof Witness (`WasmAriscaBVFfi`)

Manages a persistent pipe connection to `arisca_full_helper_v1` (compiled on demand from
`LeanQbeTest/T/WasmAriscaFullFfi.c` into `$ARISCA_WASM_DIR`), dispatching to Track 1B
`$ARISCA_WASM_DIR/libarisca_wasm_full.so` (synthesized on demand via `WasmGuestFull/build_wasm.py`
and LeanQbe Wasm normalization + x86-64 lowering). Defines `_prog_def` (`hints := .abbrev`, no
`compileDecl`) and mints closed per-goal axioms referencing `_prog_def` for `O(1)` kernel
`isDefEq`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaBVFfi

open Lean
open Lean.Meta
open LeanQbeTest.T.WasmAriscaBVCore

meta section

private structure ServeProc where
  soPath : String
  child  : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }

initialize gServeMutex : Std.Mutex (Option ServeProc) ← Std.Mutex.new none

private def ariscaCacheSubdir : System.FilePath :=
  System.FilePath.mk "leanqbe" / "arisca_wasm_full"

private def mode0700 : IO.FileRight :=
  { user := { read := true, write := true, execution := true } }

private def resolveDefaultAriscaDir : IO System.FilePath := do
  if let some xdg ← IO.getEnv "XDG_CACHE_HOME" then
    if !xdg.isEmpty && (System.FilePath.mk xdg).isAbsolute then
      return System.FilePath.mk xdg / ariscaCacheSubdir
  if let some home ← IO.getEnv "HOME" then
    if !home.isEmpty then
      return System.FilePath.mk home / ".cache" / ariscaCacheSubdir
  throw <| IO.userError
    "arisca_wasm_decide: cannot resolve private cache dir (set ARISCA_WASM_DIR or HOME)"

private def ariscaDir : IO System.FilePath := do
  match ← IO.getEnv "ARISCA_WASM_DIR" with
  | some d =>
    if d.isEmpty then resolveDefaultAriscaDir
    else return System.FilePath.mk d
  | none => resolveDefaultAriscaDir

private def ensurePrivateCacheDir (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  if let some parent := dir.parent then
    if parent.fileName == some "leanqbe" then
      IO.setAccessRights parent mode0700
  IO.setAccessRights dir mode0700

private def collectCalls (f : LeanQbe.T.Fn) : List String :=
  let rec goExpr {rs : List LeanQbe.T.Ty} :
      LeanQbe.T.Expr (fun _ => Unit) (fun _ => Unit) rs → List String
    | .let_ _ k => goExpr (k (LeanQbe.T.Tup.units _))
    | .load _ _ k => goExpr (k ())
    | .store _ _ k => goExpr k
    | .call g _ k => g :: goExpr (k (LeanQbe.T.Tup.units _))
    | .exit _ _ => []
    | .jnz _ t e => goExpr t ++ goExpr e
    | .jump _ _ => []
    | .ret _ => []
    | .hlt => []
    | .group bodies k =>
      let rec goBlocks {s : List (List LeanQbe.T.Ty)} :
          LeanQbe.T.Blocks (fun _ => Unit) (fun _ => Unit) _ s → List String
        | .nil => []
        | .cons (ts := ts) hd tl =>
          goExpr (hd (LeanQbe.T.Tup.units ts)) ++ goBlocks tl
      goBlocks (bodies (LeanQbe.T.Tup.units _)) ++ goExpr (k (LeanQbe.T.Tup.units _))
  (goExpr (f.body (fun _ => Unit) (fun _ => Unit) (LeanQbe.T.Tup.units f.as))).eraseDups

private def topoOrderIndices (names : Array String) (calls : Array (List String)) :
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

private def emitModAsmParallel (fns : List LeanQbe.T.Fn) : IO String := do
  let tasks := fns.map fun f => Task.spawn fun () =>
    match LeanQbe.T.Driver.compileFnFlat
        LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget f with
    | .error e => Except.error e
    | .ok ds => Except.ok (LeanQbe.T.Amd64.toATTAligned ds)
  let mut parts : Array String := #[]
  for t in tasks do
    match t.get with
    | .error e => throw <| IO.userError s!"module fn compile failed: {e}"
    | .ok s => if !s.isEmpty then parts := parts.push s
  let hdr := ".text\n" ++ String.join (fns.map fun f => s!".globl {f.name}\n")
  return hdr ++ String.intercalate "\n" parts.toList ++
    "\n.section .note.GNU-stack,\"\",@progbits\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command `{cmd}` exited {out.exitCode}: {out.stderr}\n{out.stdout}"
  return out.stdout

private def nsToMs (t0 t1 : Nat) : Float :=
  Float.ofNat (t1 - t0) / 1000000.0

private def findRepoFile (rel : String) : IO System.FilePath := do
  let p1 : System.FilePath := rel
  if ← p1.pathExists then return p1
  if let some root ← IO.getEnv "LEANQBE_ROOT" then
    let p2 := System.FilePath.mk root / rel
    if ← p2.pathExists then return p2
  throw <| IO.userError s!"WasmAriscaBVFfi: cannot find `{rel}`"

private def ensureFullWasm (dir : System.FilePath) (tag : String) : IO System.FilePath := do
  let wasmPath := dir / "arisca_certgen_cpp.wasm"
  if !(← wasmPath.pathExists) then
    let buildPy ← findRepoFile "LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py"
    let tmpDir := dir / s!"wasm_build_{tag}"
    IO.FS.createDirAll tmpDir
    try
      let _ ← runCmdChecked "python3" #[buildPy.toString, "--out-dir", tmpDir.toString]
      IO.FS.rename (tmpDir / "arisca_certgen_cpp.wasm") wasmPath
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()
  return wasmPath

private def ensureFullSo (dir : System.FilePath) : IO System.FilePath := do
  let soPath := dir / "libarisca_wasm_full.so"
  if !(← soPath.pathExists) then
    let tag := s!"{← IO.monoNanosNow}"
    let wasmPath ← ensureFullWasm dir tag
    let guestPath := dir / s!"guest_full_{tag}.s"
    let hostPath := dir / s!"host_full_{tag}.s"
    let soTmp := dir / s!"libarisca_wasm_full_{tag}.so"
    let bs ← IO.FS.readBinFile wasmPath
    let cfg : LeanQbe.T.Wasm.WNormConfig :=
      { maxParams := 4, resetSpOnExportedEntry := true }
    let guestAsm ← match LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs with
      | .error e => throw <| IO.userError s!"arisca_certgen_cpp.wasm decode failed: {e}"
      | .ok (_, qm) =>
        let names := (qm.fns.map LeanQbe.T.Fn.name).toArray
        let calls := (qm.fns.map collectCalls).toArray
        let topoIdxs ← match topoOrderIndices names calls with
          | .error e => throw <| IO.userError s!"arisca_certgen_cpp.wasm topo sort failed: {e}"
          | .ok idxs => pure idxs
        let topoFns := topoIdxs.filterMap (fun i => qm.fns[i]?)
        emitModAsmParallel topoFns
    let hostAsm ← emitModAsmParallel LeanQbe.T.Examples.Arisca.WasmFull.hostAriscaFullMod.fns
    IO.FS.writeFile guestPath guestAsm
    IO.FS.writeFile hostPath hostAsm
    let _ ← runCmdChecked "cc"
      #["-shared", "-fPIC", "-Wl,-z,noexecstack",
        guestPath.toString, hostPath.toString, "-o", soTmp.toString]
    IO.FS.rename soTmp soPath
    try IO.FS.removeFile guestPath catch _ => pure ()
    try IO.FS.removeFile hostPath catch _ => pure ()
  return soPath

private def ensureSolverAndHelper : IO (System.FilePath × System.FilePath × Float) := do
  let dir ← ariscaDir
  ensurePrivateCacheDir dir
  let tSo0 ← IO.monoNanosNow
  let soPath ← ensureFullSo dir
  let tSo1 ← IO.monoNanosNow
  let helperPath := dir / "arisca_full_helper_v1"
  if !(← helperPath.pathExists) then
    let cSrc ← findRepoFile "LeanQbeTest/T/WasmAriscaFullFfi.c"
    let tag := s!"{← IO.monoNanosNow}"
    let tmpBin := dir / s!"arisca_full_helper_v1_{tag}"
    let _ ← runCmdChecked "cc"
      #["-O3", "-Wall", "-Wextra", "-Werror", cSrc.toString, "-ldl", "-o", tmpBin.toString]
    IO.FS.rename tmpBin helperPath
  return (soPath, helperPath, nsToMs tSo0 tSo1)

private def pushU64LE (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ba
  let mut v := n
  for _ in [0:8] do
    out := out.push (v % 256).toUInt8
    v := v / 256
  return out

private def readU64LE (ba : ByteArray) (off : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut mul : Nat := 1
  for i in [0:8] do
    acc := acc + ba[off + i]!.toNat * mul
    mul := mul * 256
  return acc

private def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let chunk ← h.read (n - out.size).toUSize
    if chunk.isEmpty then
      throw <| IO.userError s!"arisca_full_helper EOF after {out.size}/{n} bytes"
    out := out ++ chunk
  return out

private def queryServeOnce (sp : ServeProc) (aigBytes : ByteArray) (fuel : Nat) :
    IO (Nat × Nat) := do
  let hdr := pushU64LE (pushU64LE (ByteArray.emptyWithCapacity 16) aigBytes.size) fuel
  sp.child.stdin.write hdr
  sp.child.stdin.write aigBytes
  sp.child.stdin.flush
  let resp ← readExact sp.child.stdout 16
  return (readU64LE resp 0, readU64LE resp 8)

private def spawnServe (helperPath soPath : System.FilePath) : IO ServeProc := do
  let child ← IO.Process.spawn {
    cmd := helperPath.toString
    args := #["--serve", soPath.toString]
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }
  return { soPath := soPath.toString, child := child }

public section

/-- Profile statistics returned by live Wasm+ARiSCA execution. -/
structure FfiRunStats where
  rc       : Nat
  soMs     : Float
  runnerMs : Float
  solveMs  : Float

/-- Sealed witness attesting that `_leanqbe.arisca_wasm.ax_N` was minted for `progName`. -/
structure AriscaUnsatWitness where
  private mk ::
  progName : Name
  axName   : Name

/-- Execute binary AIGER bytes against cached `arisca_full_helper_v1 --serve`, retrying respawn
once if the helper pipe closed unexpectedly. -/
def runLiveAiger (aigBytes : ByteArray) (fuelOverride : Nat := 0) : IO FfiRunStats := do
  let tRun0 ← IO.monoNanosNow
  let (soMs, rc, solveNs) ← gServeMutex.atomically do
    let (soPath, helperPath, soMs) ← ensureSolverAndHelper
    let cur ← get
    let sp ← match cur with
      | some s =>
        if s.soPath == soPath.toString then pure s
        else
          try let _ ← s.child.takeStdin; pure () catch _ => pure ()
          spawnServe helperPath soPath
      | none => spawnServe helperPath soPath
    set (some sp)
    let (rc, solveNs) ←
      try
        queryServeOnce sp aigBytes fuelOverride
      catch _ =>
        let sp2 ← spawnServe helperPath soPath
        set (some sp2)
        queryServeOnce sp2 aigBytes fuelOverride
    pure (soMs, rc, solveNs)
  let tRun1 ← IO.monoNanosNow
  if rc != 20 then
    throw <| IO.userError s!"arisca_wasm_decide live Wasm+ARiSCA check failed (rc={rc})"
  return {
    rc := rc
    soMs := soMs
    runnerMs := nsToMs tRun0 tRun1
    solveMs := Float.ofNat solveNs / 1000000.0
  }

/-- Emit a closed `.abbrev` `BVDagProg` definition (without `compileDecl`), run live Wasm+ARiSCA,
and mint the per-goal closed axiom over `(mkConst progName)` for `O(1)` kernel `isDefEq`. -/
def solveAndMintWitness (progExpr : Expr) (aigBytes : ByteArray) :
    MetaM (AriscaUnsatWitness × FfiRunStats) := do
  let stats ← runLiveAiger aigBytes
  let progName ← Lean.mkAuxDeclName `_leanqbe.arisca_wasm.prog
  let axName ← Lean.mkAuxDeclName `_leanqbe.arisca_wasm.ax
  if progExpr.hasFVar || progExpr.hasMVar then
    throwError m!"arisca_wasm_decide: internal error, open prog `{progExpr}`"
  Lean.addDecl <| .defnDecl {
    name := progName
    levelParams := []
    type := mkConst ``BVDagProg
    value := progExpr
    hints := .abbrev
    safety := .safe
  }
  let pConst := mkConst progName
  let bd ← mkAppM ``blastBVDag #[pConst]
  let gLit ← mkAppM ``Prod.fst #[bd]
  let outsPair ← mkAppM ``Prod.snd #[bd]
  let outs ← mkAppM ``List.append
    #[← mkAppM ``Prod.fst #[outsPair], ← mkAppM ``Prod.snd #[outsPair]]
  let arAig ← mkAppM
    ``LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge.ariscaAigOfBitblast #[gLit, outs]
  let bvTwo := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit 2)
  let propTy ← mkAppM ``LeanQbe.T.Examples.Arisca.Spec.ariscaCircuitProp #[bvTwo, arAig]
  if propTy.hasFVar || propTy.hasMVar then
    throwError m!"arisca_wasm_decide: internal error, non-closed axiom type `{propTy}`"
  Lean.addDecl <| .axiomDecl {
    name := axName
    levelParams := []
    type := propTy
    isUnsafe := false
  }
  return ({ progName := progName, axName := axName }, stats)

end

end

end LeanQbeTest.T.WasmAriscaBVFfi
