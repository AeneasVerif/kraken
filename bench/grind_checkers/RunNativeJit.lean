/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.ExecJit

/-!
# `RunNativeJit`: Manifest-Driven W^X x86-64 JIT Runner via `Common.ExecJit`

Loads `lia_x64.bin` + `lia_x64.off` via `LeanQbe.Native.Code.load .x86_64` into
`Exec.CompiledProgram` and times `measureProgBestMs` across all cases in `manifest.txt`.
-/

set_option autoImplicit false

open LeanQbe.T.Exec Common.ExecJit

public def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "/tmp/cutsat_bench"
  let codeBytes ← IO.FS.readBinFile (dir / "lia_x64.bin")
  let offStr := (← IO.FS.readFile (dir / "lia_x64.off")).trimAscii.toString
  let some entryOff := offStr.toNat?
    | throw (IO.userError s!"invalid entry offset '{offStr}'")
  let code ← LeanQbe.Native.Code.load .x86_64 codeBytes
  let prog := codeToCompiledProgram code "lia_check_bytes" entryOff
  let manifest ← IO.FS.readFile (dir / "manifest.txt")
  IO.println "CASE\tJIT_MS"
  for line in manifest.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let parts := s.splitOn " "
    let name := parts[0]!
    let workBytes := parts[1]!.toNat!
    let prob ← IO.FS.readBinFile (dir / s!"{name}.prob")
    let cert ← IO.FS.readBinFile (dir / s!"{name}.cert")
    let bestMs ← measureProgBestMs prog "lia_check_bytes"
      (NativeAbi.buf2Work workBytes) #[prob, cert] 50 1 1
    IO.println s!"{name}\t{bestMs}"
  return 0
