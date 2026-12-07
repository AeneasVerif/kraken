/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule

/-!
Compiled native Lean executable timing verified fuel-free `FastInterp` (`runFastInterpRc` on
`liaCheck_verified6 hc`) across all benchmark cases in `manifest.txt` (best of 50 runs, asserting
`rc == 1`).
-/

open LeanQbe.T LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Cutsat

public def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "/tmp/cutsat_bench"
  let t0c ← IO.monoNanosNow
  let hc : { P : Prog // FastInterp.compile liaModule = .ok P } ←
    match h : FastInterp.compile liaModule with
    | .ok P => pure ⟨P, h⟩
    | .error e => throw (IO.userError s!"FastInterp.compile failed: {reprStr e}")
  let V := liaCheck_verified6 hc.2
  let t1c ← IO.monoNanosNow
  IO.eprintln s!"[fi-native] compiled liaModule bytecode in {(t1c - t0c).toFloat / 1e6}ms"
  let manifest ← IO.FS.readFile (dir / "manifest.txt")
  IO.println "CASE\tFI_MS"
  for line in manifest.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let parts := s.splitOn " "
    let name := parts[0]!
    let workBytes := (parts[1]!).toNat!
    let prob ← IO.FS.readBinFile (dir / s!"{name}.prob")
    let cert ← IO.FS.readBinFile (dir / s!"{name}.cert")
    let mut bestNs : Nat := 1000000000000
    for _ in [0:50] do
      let t0 ← IO.monoNanosNow
      let rc : UInt64 :=
        if h1 : prob.data.toList.length < 2 ^ 60 then
          if h2 : cert.data.toList.length < 2 ^ 60 then
            if h3 : workBytes < 2 ^ 60 then
              if hFit : prob.size + cert.size + workBytes < USize.size then
                runFastInterpRc V prob cert workBytes ⟨h1, h2, h3⟩ hFit
              else 98
            else 97
          else 96
        else 95
      let t1 ← IO.monoNanosNow
      unless rc == 1 do
        throw (IO.userError s!"FastInterp rejected {name}: rc={rc}")
      let dt := t1 - t0
      if dt < bestNs then bestNs := dt
    IO.println s!"{name}\t{bestNs.toFloat / 1e6}"
  return 0
