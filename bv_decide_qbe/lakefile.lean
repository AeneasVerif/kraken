import Lake
open Lake DSL System

package bv_decide_qbe where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
  enableArtifactCache := true
  restoreAllArtifacts := true

require LeanQbe from ".."
require leanqbe_attest from "../attest"
require tier1 from "../tier1"

lean_lib EmitCommon where
  srcDir := "c"
  roots := #[`EmitCommon]

private def hostArch : String :=
  if System.Platform.target.startsWith "aarch64" || System.Platform.target.startsWith "arm64" then
    "arm64"
  else
    "x64"

private def bvdqNativeHostDir : FilePath :=
  let override := run_io (IO.getEnv "LEANQBE_NATIVE_HOST")
  if override == some "none" then
    "host/none"
  else if override == some "x64" || override == some "x86_64" then
    "host/x64"
  else if override == some "arm64" || override == some "aarch64" then
    "host/arm64"
  else
    let t := System.Platform.target
    let isLinux := !System.Platform.isOSX && !System.Platform.isWindows &&
      (t.splitOn "linux").length > 1
    if !isLinux || t.startsWith "aarch64_be" then
      "host/none"
    else if t.startsWith "x86_64" then
      "host/x64"
    else if t.startsWith "aarch64" || t.startsWith "arm64" then
      "host/arm64"
    else
      "host/none"

/-- Select `Tier1.Host.{Cec,AriscaCheck,AriscaWasm}{X64,Arm64}` when `BVDQ_WITH_ORACLE=1` or
`WITH_ORACLE=1` (matching `scripts/tier1_check.sh --with-oracle`), else `"host/none"` so
`LeanQbe.Attest.runExec` dispatches via verified `.interp` realizations. -/
private def bvdqHostDir : FilePath :=
  let bvdqOracle := run_io (IO.getEnv "BVDQ_WITH_ORACLE")
  let tier1Oracle := run_io (IO.getEnv "WITH_ORACLE")
  if bvdqOracle == some "1" || tier1Oracle == some "1" then
    bvdqNativeHostDir
  else
    "host/none"

private def fetchModuleTransTrace (ctx : String) (modName : Lean.Name) : FetchM (Job Unit) := do
  let some mod ← findModule? modName
    | error s!"{ctx}: module '{modName}' not found in workspace"
  (← mod.metaExportInfo.fetch).mapM (sync := true) fun info => do
    addTrace info.allArtsTrace
    addTrace info.allTransTrace

private def kissatOracleSubsystems : Array String := #[
  "Float64", "Dimacs", "Limits", "Arena", "Watch", "Heap", "Backtrack", "Clause",
  "Tiers", "Bump", "Internal", "PropSearch", "Parse", "Collect", "Compact", "Reduce",
  "Deduce", "Minimize", "Learn", "Analyze", "Decide", "Restart", "Extend", "Lucky",
  "Vivify", "Backbone", "Transitive", "Substitute", "Dense", "Congruence", "Kitten", "Sweep",
  "Forward", "Gates", "Definition", "Eliminate", "Factor", "Reorder", "Probe", "Walk", "Search"
]

private def kissatArchMods (arch : String) : Array Lean.Name :=
  let archSeg := if arch == "arm64" then "Arm64" else "Amd64"
  let kHints := kissatOracleSubsystems.map fun s =>
    s!"LeanQbe.T.Examples.Kissat.Build.Oracle.{archSeg}.{s}".toName
  kHints ++ #[
    s!"LeanQbe.T.Examples.Bitblast.Build.Oracle.{archSeg}.Core".toName,
    s!"LeanQbe.T.Examples.Bitblast.Build.Oracle.{archSeg}.KEntry".toName,
    s!"LeanQbe.T.{archSeg}.Isa".toName,
    s!"LeanQbe.T.{archSeg}.AsmV2.ElfLower".toName
  ]

private def emitObjTarget (pkg : NPackage __name__) (ctx targetName outName : String)
    (baseMods : Array Lean.Name) : FetchM (Job FilePath) := do
  let arch := hostArch
  let scriptName := if arch == "arm64" then "EmitArm64.lean" else "EmitX64.lean"
  let needMods := baseMods ++ kissatArchMods arch
  let modJobs ← needMods.mapM (fetchModuleTransTrace ctx)
  let commonJob ← inputTextFile (pkg.dir / "c" / "EmitCommon.lean")
  let scriptJob ← inputTextFile (pkg.dir / "c" / scriptName)
  let depJob := (Job.mixArray modJobs).zipWith (fun _ _ => ())
    (Job.mixArray #[commonJob, scriptJob])
  let outFile := pkg.buildDir / "c" / outName
  depJob.mapM fun _ => do
    addPlatformTrace
    addPureTrace arch "arch"
    let art ← buildArtifactUnlessUpToDate outFile (build := do
      let lean ← getLeanInstall
      let leanPath ← getAugmentedLeanPath
      createParentDirs outFile
      proc {
        cmd := lean.lean.toString
        args := #[ "--run"
                 , (pkg.dir / "c" / scriptName).toString
                 , "--target", targetName
                 , "--mode", "obj"
                 , outFile.toString ]
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (ext := "o") (restore := true)
    return art.path

target kissat_obj (pkg : NPackage __name__) : FilePath :=
  emitObjTarget pkg "kissat_obj" "kissat" "kissat_solver.o"
    #[ `LeanQbe.T.Main
     , `LeanQbe.T.Examples.Kissat.Src.Full
     , `LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
     , `LeanQbe.T.Examples.Bitblast.Src.Split
     , `EmitCommon ]

target libkissat_qbe_static (pkg : NPackage __name__) : FilePath := do
  let objJob ← kissat_obj.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "kissat_qbe"
  buildStaticLib libFile #[objJob]

target libkissat_qbe : Dynlib := do
  let staticJob ← libkissat_qbe_static.fetch
  let dynJob ← buildLeanSharedLibOfStatic staticJob
  dynJob.mapM fun path => return { path, name := "kissat_qbe" }

lean_lib BvDecideQbeFFIUtil where
  roots := #[]
  globs := #[`BvDecideQbe.FFIUtil]
  precompileModules := true

lean_lib BvDecideQbeInterp where
  roots := #[]
  globs := #[`BvDecideQbe.InterpFast]
  precompileModules := true

lean_lib BvDecideQbeSyntax where
  roots := #[]
  globs := #[
    `BvDecideQbe.Config,
    `BvDecideQbe.NormalizeTheorems,
    `BvDecideQbe.Syntax
  ]

lean_lib BvDecideQbeNative where
  roots := #[]
  globs := #[
    `BvDecideQbe.FFI,
    `BvDecideQbe.Encode,
    `BvDecideQbe.CecEncode,
    `BvDecideQbe.CecHints,
    `BvDecideQbe.Counterexample,
    `BvDecideQbe.NormalizeRules,
    `BvDecideQbe.Normalize.AC,
    `BvDecideQbe.Prover,
    `BvDecideQbe.Cegar,
    `BvDecideQbe.CutCore,
    `BvDecideQbe.Cut,
    `BvDecideQbe.TacticImpl
  ]
  precompileModules := true
  moreLinkLibs := #[libkissat_qbe]

target bvdq_native_shared (pkg : NPackage __name__) : Dynlib := do
  let some lib := pkg.findLeanLib? `BvDecideQbeNative
    | error "bvdq_native_shared: library 'BvDecideQbeNative' not found"
  lib.shared.fetch

lean_lib BvDecideQbePlugin where
  roots := #[`BvDecideQbePlugin]
  precompileModules := true
  moreLinkLibs := #[libkissat_qbe, bvdq_native_shared]

@[default_target]
lean_lib BvDecideQbe where
  roots := #[]
  globs := #[
    `BvDecideQbe,
    `BvDecideQbe.FastParse,
    `BvDecideQbe.Tactic,
    `BvDecideQbe.FFIProof
  ]

lean_lib BvDecideQbeHost where
  srcDir := bvdqHostDir
  roots := #[`BvDecideQbeHost]

lean_lib BvDecideQbeAriscaRunExec where
  roots := #[]
  globs := #[
    `BvDecideQbe.FastCecBlastCore,
    `BvDecideQbe.FastCecBlast,
    `BvDecideQbe.AriscaRunExecBridge,
    `BvDecideQbe.AriscaCheckInterp,
    `BvDecideQbe.CecInterp,
    Glob.submodules `BvDecideQbe.CecInterp,
    `BvDecideQbe.CecFFI,
    `BvDecideQbe.AriscaRunExec,
    `BvDecideQbe.AriscaFFI
  ]

lean_lib BvDecideQbeTest where
  roots := #[]
  globs := #[Glob.submodules `BvDecideQbeTest]

lean_exe bvdq_smoke where
  root := `BvDecideQbeTest.FfiTest
