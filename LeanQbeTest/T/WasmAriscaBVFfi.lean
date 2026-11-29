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
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
public import LeanQbe.T.Examples.Arisca.WasmPilot.Module
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import Kraken.X64.Syntax
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module
meta import Std.Sync.Mutex

/-!
# Cached-`dlopen` ARiSCA FFI Helper & Zero-Kernel-Bloat Proof Witness (`WasmAriscaBVFfi`)

Manages a persistent pipe connection to `arisca_full_helper_v1` (compiled on demand from
`LeanQbeTest/T/WasmAriscaFullFfi.c` into `$ARISCA_WASM_DIR`), dispatching to Track 1B
`$ARISCA_WASM_DIR/libarisca_wasm_full.so` when present and cleanly falling back to Track 1A
`libwasm_arisca_valid.so`. Defines `_prog_def` (`hints := .abbrev`, no `compileDecl`) and mints
closed per-goal axioms referencing `_prog_def` for `O(1)` kernel `isDefEq`.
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

private def ariscaDir : IO System.FilePath := do
  match ← IO.getEnv "ARISCA_WASM_DIR" with
  | some d =>
    if d.isEmpty then return "/tmp/leanqbe_wasm_arisca_pilot"
    else return System.FilePath.mk d
  | none => return "/tmp/leanqbe_wasm_arisca_pilot"

private def emitModAsm (fns : List LeanQbe.T.Fn) : Except String String :=
  match LeanQbe.T.Driver.compileFns
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget fns with
  | .error e => .error e
  | .ok code =>
    .ok (".text\n" ++ String.join (fns.map fun f => s!".globl {f.name}\n") ++
      LeanQbe.T.Amd64.toATTAligned code ++ "\n.section .note.GNU-stack,\"\",@progbits\n")

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command `{cmd}` exited {out.exitCode}: {out.stderr}\n{out.stdout}"
  return out.stdout

private def nsToMs (t0 t1 : Nat) : Float :=
  Float.ofNat (t1 - t0) / 1000000.0

private def ensurePilotSo (dir : System.FilePath) : IO System.FilePath := do
  let soPath := dir / "libwasm_arisca_valid.so"
  if !(← soPath.pathExists) then
    let tag := s!"{← IO.monoNanosNow}"
    let guestPath := dir / s!"valid_guest_{tag}.s"
    let hostPath := dir / s!"host_arisca_{tag}.s"
    let soTmp := dir / s!"libwasm_arisca_valid_{tag}.so"
    let vgAsm ← match LeanQbe.T.Wasm.decodeAndLowerWasm
        LeanQbe.T.Examples.Arisca.WasmPilot.validGuestWasmBytes with
      | .error e => throw <| IO.userError s!"validGuest decode failed: {e}"
      | .ok (_, vgQm) =>
        match emitModAsm vgQm.fns with
        | .ok s => pure s
        | .error e => throw <| IO.userError s!"validGuest compile failed: {e}"
    let hostAsm ← match emitModAsm LeanQbe.T.Examples.Arisca.WasmPilot.hostAriscaMod.fns with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"hostAriscaMod compile failed: {e}"
    IO.FS.writeFile guestPath vgAsm
    IO.FS.writeFile hostPath hostAsm
    let _ ← runCmdChecked "cc"
      #["-shared", "-O2", guestPath.toString, hostPath.toString, "-o", soTmp.toString]
    IO.FS.rename soTmp soPath
    try IO.FS.removeFile guestPath catch _ => pure ()
    try IO.FS.removeFile hostPath catch _ => pure ()
  return soPath

private def findHelperCSrc : IO System.FilePath := do
  let p1 : System.FilePath := "LeanQbeTest/T/WasmAriscaFullFfi.c"
  if ← p1.pathExists then return p1
  if let some root ← IO.getEnv "LEANQBE_ROOT" then
    let p2 := System.FilePath.mk root / "LeanQbeTest/T/WasmAriscaFullFfi.c"
    if ← p2.pathExists then return p2
  throw <| IO.userError
    "WasmAriscaBVFfi: cannot find `LeanQbeTest/T/WasmAriscaFullFfi.c`"

private def ensureSolverAndHelper : IO (System.FilePath × System.FilePath × Float) := do
  let dir ← ariscaDir
  IO.FS.createDirAll dir
  let tSo0 ← IO.monoNanosNow
  let fullSo := dir / "libarisca_wasm_full.so"
  let soPath ←
    if ← fullSo.pathExists then pure fullSo
    else ensurePilotSo dir
  let tSo1 ← IO.monoNanosNow
  let helperPath := dir / "arisca_full_helper_v1"
  if !(← helperPath.pathExists) then
    let cSrc ← findHelperCSrc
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
    ``LeanQbe.T.Examples.Arisca.Proof.ariscaAigOfBitblast #[gLit, outs]
  let bvTwo := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit 2)
  let propTy ← mkAppM ``LeanQbe.T.Examples.Arisca.Proof.ariscaCircuitProp #[bvTwo, arAig]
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
