/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# Arch-Neutral Kissat Build Oracle CLI (`scripts/KissatOracle.lean`)

Runnable directly via `lake env lean --run scripts/KissatOracle.lean <out-dir>`:
runs `policyToInlPlan` over all 41 subsystems of `Src.Full` using `Src.InlPolicy.kissatInlPolicy`
(exact `selectCandsForCaller` parity) and writes:
  - `<out-dir>/manifest.json` (for `scripts/gen_build_segs.py --manifest`)
  - `<out-dir>/Oracle/<S>.lean` (`plan : InlPlan`)
  - `<out-dir>/Inl/<S>/Exports.lean` (narrow `TFlatFn` export leaves)
-/

open LeanQbeTest.T.SegCertOracle
open LeanQbeTest.T.KissatOracleSegs

private def kissatSegs : List SegInput :=
  kissatSegSpecs.map fun (nm, sm, fs) => { name := nm, srcMod := sm, fns := fs }

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := args.headD ".lake/kissat-oracle"
  let baseNs := "LeanQbe.T.Examples.Kissat.Build"
  let (_, infos) := computeSegPlans
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy kissatSegs
  IO.FS.createDirAll (outDir / "Oracle")
  for info in infos do
    let planSrc := renderPlanOracleLean s!"{baseNs}.Oracle.{info.seg.name}" info.plan
    IO.FS.writeFile (outDir / "Oracle" / s!"{info.seg.name}.lean") planSrc
    if !info.exportNames.isEmpty then
      let expFlats := info.inlinedFlats.filter fun tf => info.exportNames.contains tf.name
      let expDir := outDir / "Inl" / info.seg.name
      IO.FS.createDirAll expDir
      let expSrc := renderExportsLean s!"{baseNs}.Inl.{info.seg.name}.Exports" expFlats
      IO.FS.writeFile (expDir / "Exports.lean") expSrc
  let mfJson := formatManifestJson baseNs "LeanQbe.T.Examples.Kissat.Src.Full" "kissatModule" infos
  IO.FS.writeFile (outDir / "manifest.json") mfJson
  let totalExp := infos.foldl (fun a i => a + i.exportNames.length) 0
  IO.println s!"KissatOracle: wrote {infos.length} plans, {totalExp} exports -> {outDir}"
