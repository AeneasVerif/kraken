/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbe.T.Main
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core

/-! # Offline x64 Oracle Generator for ARiSCA Hints + `WasmFull` + `ArtSolver` -/

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.SegCertOracle
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

private def writeIfChanged (path content : String) : IO Unit := do
  let same ← try pure ((← IO.FS.readFile path) == content) catch _ => pure false
  if !same then IO.FS.writeFile path content

def main (_args : List String) : IO Unit := do
  let ariscaDir := "LeanQbe/T/Examples/Arisca/Build/Oracle/Amd64"
  let artDir := "LeanQbe/T/Examples/Bitblast/Build/Oracle/Amd64"
  IO.FS.createDirAll ariscaDir
  IO.FS.createDirAll artDir
  let toFlat : Fn → TFlatFn := fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
  let fmt {α} [Repr α] (x : α) := (reprArg x).pretty
  let (ariscaSrc, ariscaExt, ariscaRows) ← renderArchOracleLean x64Isa fmt fmt fmt
    x64LegalTarget "LeanQbe.T.Amd64.Isa" "LeanQbe.T.Amd64" "x64Isa"
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints" [] [] 0 2048 (ariscaFns.map toFlat)
  writeIfChanged s!"{ariscaDir}/Hints.lean" ariscaSrc
  let maxB := ariscaRows.foldl (fun m r => max m r.2.1) 0
  let maxD := ariscaRows.foldl (fun m r => max m r.2.2) 0
  IO.println s!"x64 Arisca Hints: {ariscaRows.length} fns, maxBound={maxB}, maxDirs={maxD}"
  let wfExt0 := (wasmGuestExtern.sig, 30720) :: ariscaExt
  let (wfSrc, wfExt, wfRows) ← renderArchOracleLean x64Isa fmt fmt fmt
    x64LegalTarget "LeanQbe.T.Amd64.Isa" "LeanQbe.T.Amd64" "x64Isa"
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull" wfExt0 [] 0 32768
    (fullHostFns.map toFlat)
  writeIfChanged s!"{ariscaDir}/WasmFull.lean" wfSrc
  for (nm, bnd, dirs) in wfRows do
    IO.println s!"x64 WasmFull: {nm} bound={bnd} dirs={dirs}"
  let wfAigExt := wfExt.filter (fun p => p.1.1 == "arisca_full_solve_and_check_aig")
  let ext0 := wfAigExt ++ LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core.allExt
  let (artSrc, _, artRows) ← renderArchOracleLean x64Isa fmt fmt fmt
    x64LegalTarget "LeanQbe.T.Amd64.Isa" "LeanQbe.T.Amd64" "x64Isa"
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art" ext0 [] 0 32768
    (bvAriscaModule.fns.map toFlat)
  writeIfChanged s!"{artDir}/Art.lean" artSrc
  for (nm, bnd, dirs) in artRows do
    IO.println s!"x64 Art: {nm} bound={bnd} dirs={dirs}"
