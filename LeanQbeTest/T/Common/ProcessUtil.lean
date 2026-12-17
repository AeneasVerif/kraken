/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.Logic.Mem
public import LeanQbeTest.T.Common.StrUtil
meta import Kraken.Mem
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Arch-Free Test Subprocess, Temp-Dir, C-Hex, & Memory Helpers (`Common.ProcessUtil`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports) subprocess execution (`runCmdChecked`,
`runCmdTrimmed`, `runCmdTimeout`, `runCmdCheckedMeta`, `runCmdTimeoutMeta`), PID+nanosecond
temporary-directory lifecycle (`withTempDir`), host Clang/include discovery (`findClangAndInc`),
C99 byte-array formatting (`formatHexArray`), substring checks (`strHas`, `errHas`), and
zero-initialized `Mem 64` regions (`zeroMemRegion`).
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.ProcessUtil

open LeanQbe.T LeanQbeTest.T.Common.StrUtil

export LeanQbeTest.T.Common.StrUtil (isErr assertEqIO)

@[expose] def strHas (hay needle : String) : Bool := strContains hay needle

@[expose] def errHas {ε α : Type} [ToString ε] (res : Except ε α) (needle : String) : Bool :=
  errContains res needle

@[expose] def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

def runCmdChecked (exe : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args, env := extraEnv }
  if out.exitCode != 0 then
    throw (IO.userError
      s!"{exe} failed (exit {out.exitCode}):\nstdout:\n{out.stdout}\nstderr:\n{out.stderr}")
  pure out.stdout

def runCmdTrimmed (exe : String) (args : Array String) : IO String := do
  return (← runCmdChecked exe args).trimAscii.toString

def runCmdTimeout (timeoutSec : Nat) (args : List String) : IO String :=
  runCmdChecked "timeout" (#[toString timeoutSec] ++ args.toArray)

meta def runCmdCheckedMeta (exe : String) (args : Array String) : Lean.MetaM String := do
  let res ← IO.Process.output { cmd := exe, args := args }
  if res.exitCode != 0 then
    Lean.throwError
      m!"cmd failed ({res.exitCode}): {exe} {args.toList}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

meta def runCmdTimeoutMeta (timeoutSec : Nat) (args : List String) : Lean.MetaM String :=
  runCmdCheckedMeta "timeout" (#[toString timeoutSec] ++ args.toArray)

def withTempDir {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m] {α : Type}
    (tag : String) (body : System.FilePath → m α) : m α := do
  let pid ← (IO.Process.getPID : IO _)
  let stamp ← (IO.monoNanosNow : IO _)
  let dir : System.FilePath := s!"/tmp/{tag}_{pid}_{stamp}"
  (IO.FS.createDirAll dir : IO _)
  try body dir
  finally (try IO.FS.removeDirAll dir catch _ => pure () : IO Unit)

def findClangAndInc : IO (String × String) := do
  let appClang := (← IO.appDir) / "clang"
  let clangCmd := if (← appClang.pathExists) then appClang.toString else "clang"
  let gccInc ← runCmdTrimmed "cc" #["--print-file-name=include"]
  pure (clangCmd, gccInc)

def formatHexArray (name : String) (bs : ByteArray) : String := Id.run do
  let mut out := s!"static const uint8_t {name}[{bs.size}] = \{\n  "
  for i in [:bs.size] do
    let v := bs[i]!.toNat
    out := out ++ s!"0x{Nat.digitChar (v / 16)}{Nat.digitChar (v % 16)}"
    if i + 1 < bs.size then
      out := out ++ (if (i + 1) % 12 == 0 then ",\n  " else ", ")
  return out ++ "\n};\n"

/-- Fail elaboration if any X64 / Amd64 / Arm64 / AArch64 module is transitively imported. -/
def assertNoArchImports (tag : String) : Lean.CoreM Unit := do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    Lean.throwError m!"{tag} leaked arch imports: {arch.toList}"

end LeanQbeTest.T.Common.ProcessUtil
