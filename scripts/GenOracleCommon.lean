/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.SegCertCrossOracle
import LeanQbeTest.T.DetRelocOracle
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# Arch-Neutral Build & `DetReloc` Oracle Backend (`scripts/GenOracleCommon.lean`)

Zero `Kraken.{X64,AArch64}` and zero `Kissat.Build.*` imports so `kissat` plans/exports and
`kissat-detreloc` shards regenerate cleanly even when `Build/*` is unbuilt or mid-refactor.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbeTest.T.SegCertOracle

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println "Usage: lake env lean --run scripts/GenOracleCommon.lean <target> [<out-path>]"
    return
  let target :: rest := args
    | do IO.println "Usage: lake env lean --run scripts/GenOracleCommon.lean <target> [<out-path>]"
  match target with
  | "kissat-plans" =>
    let outDir : System.FilePath := rest.headD ".lake/kissat-oracle"
    let baseNs := "LeanQbe.T.Examples.Kissat.Build"
    let segs := LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, sm, fs) =>
      { name := nm, srcMod := sm, fns := fs }
    let (_, infos) := computeSegPlans
      LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy segs
    IO.FS.createDirAll (outDir / "Oracle")
    for info in infos do
      let planSrc := renderPlanOracleLean s!"{baseNs}.Oracle.{info.seg.name}" info.plan
      writeIfChanged (outDir / "Oracle" / s!"{info.seg.name}.lean") planSrc
      if !info.exportNames.isEmpty then
        let expFlats := info.inlinedFlats.filter fun tf => info.exportNames.contains tf.name
        let expDir := outDir / "Inl" / info.seg.name
        IO.FS.createDirAll expDir
        let expSrc := renderExportsLean s!"{baseNs}.Inl.{info.seg.name}.Exports" expFlats
        writeIfChanged (expDir / "Exports.lean") expSrc
    let mfJson :=
      formatManifestJson baseNs "LeanQbe.T.Examples.Kissat.Src.Full" "kissatModule" infos
    writeIfChanged (outDir / "manifest.json") mfJson
    let totalExp := infos.foldl (fun a i => a + i.exportNames.length) 0
    IO.println s!"KissatOracle: wrote {infos.length} plans, {totalExp} exports -> {outDir}"
  | "kissat-finalize" =>
    let segsAll := LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, sm, fs) =>
      { name := nm, srcMod := sm, fns := fs }
    let (segs, restArgs) := filterKissatSegs rest segsAll
    let nonFlagArgs := restArgs.filter fun a => !a.startsWith "--"
    let outDir : System.FilePath := nonFlagArgs.headD ".lake/kissat-oracle"
    finalizeKissatCrossFromSegs outDir
      LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy segs
  | "kissat-detreloc" =>
    let outDir : System.FilePath := rest.headD "LeanQbe/T/Examples/Kissat/DetReloc"
    let segs := LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, _, fs) => (nm, fs)
    LeanQbeTest.T.DetRelocOracle.runKissatDetRelocOracle segs outDir
  | other => throw (IO.userError s!"unknown common target '{other}'")
