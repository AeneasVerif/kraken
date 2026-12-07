/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeNative

/-!
Loads LeanQbe's compiled x86-64 `lia_check_bytes` machine code image (`lia_x64.bin` + `lia_x64.off`)
via `LeanQbe.Native.Code.load .x86_64` (actual W^X mmap RX JIT!) and times `code.run` across all
benchmark cases in `manifest.txt` (best of 50 runs, asserting `rc == 1`).
-/

open LeanQbe.Native

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "/tmp/cutsat_bench"
  let codeBytes ← IO.FS.readBinFile (dir / "lia_x64.bin")
  let offStr := (← IO.FS.readFile (dir / "lia_x64.off")).trimAscii.toString
  let some entryOff := offStr.toNat?
    | throw (IO.userError s!"invalid entry offset '{offStr}'")
  let code ← Code.load .x86_64 codeBytes
  let manifest ← IO.FS.readFile (dir / "manifest.txt")
  IO.println "CASE\tJIT_MS"
  for line in manifest.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let parts := s.splitOn " "
    let name := parts[0]!
    let workBytes := (parts[1]!).toNat!
    let prob ← IO.FS.readBinFile (dir / s!"{name}.prob")
    let cert ← IO.FS.readBinFile (dir / s!"{name}.cert")
    let bufs : Array Buf := #[⟨prob, 0⟩, ⟨cert, 0⟩, ⟨.empty, workBytes⟩]
    let callArgs : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let mut bestNs : Nat := 1000000000000
    for _ in [0:50] do
      let t0 ← IO.monoNanosNow
      let res ← code.run entryOff bufs callArgs
      let t1 ← IO.monoNanosNow
      unless res.rc == 1 do
        throw (IO.userError s!"LeanQbeNative JIT rejected {name}: rc={res.rc}")
      let dt := t1 - t0
      if dt < bestNs then bestNs := dt
    IO.println s!"{name}\t{bestNs.toFloat / 1e6}"
  return 0
