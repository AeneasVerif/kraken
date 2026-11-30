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

private def hostArch : String :=
  if System.Platform.target.startsWith "aarch64" || System.Platform.target.startsWith "arm64" then
    "arm64"
  else
    "x64"

target kissat_asm (pkg : NPackage __name__) : FilePath := do
  let arch := hostArch
  let needMods : Array Lean.Name :=
    #[ `LeanQbe.T.Main ] ++ if arch == "arm64" then
       #[ `LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
        , `LeanQbe.T.Arm64.Isa
        , `Kraken.AArch64.Print ]
     else
       #[ `LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
        , `LeanQbe.T.Amd64.Isa
        , `LeanQbe.T.Amd64.PrintATTAlign ]
  let modJobs ← needMods.mapM fun modName => do
    let some mod ← findModule? modName
      | error s!"kissat_asm: module '{modName}' not found in workspace"
    mod.olean.fetch
  let scriptJob ← inputTextFile (pkg.dir / "c" / "emit_asm.lean")
  let archScriptJob ← inputTextFile (pkg.dir / "c" / s!"emit_asm_{arch}.lean")
  let depJob := Job.collectArray (modJobs ++ #[scriptJob, archScriptJob])
  let outFile := pkg.buildDir / "c" / "kissat_solver.s"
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
                 , (pkg.dir / "c" / "emit_asm.lean").toString
                 , "--arch", arch
                 , "--dir", (pkg.dir / "c").toString
                 , outFile.toString ]
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (text := true) (ext := "s") (restore := true)
    return art.path

target kissat_asm_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← kissat_asm.fetch
  let oFile := pkg.buildDir / "c" / "kissat_solver.o"
  buildO oFile srcJob #[] #["-fPIC"] "cc"

target kissat_ffi_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "kissat_ffi.c")
  let oFile := pkg.buildDir / "c" / "kissat_ffi.o"
  let lean ← getLeanInstall
  buildO oFile srcJob #[]
    #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-I", lean.includeDir.toString] "cc"

target libkissat_qbe_static (pkg : NPackage __name__) : FilePath := do
  let asmO ← kissat_asm_o.fetch
  let ffiO ← kissat_ffi_o.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "kissat_qbe"
  buildStaticLib libFile #[asmO, ffiO]

target libkissat_qbe : Dynlib := do
  let staticJob ← libkissat_qbe_static.fetch
  let dynJob ← buildLeanSharedLibOfStatic staticJob
  dynJob.mapM fun path => return { path, name := "kissat_qbe" }

target arisca_asm (pkg : NPackage __name__) : FilePath := do
  let arch := hostArch
  let needMods : Array Lean.Name := #[ `LeanQbe.T.Main ] ++ if arch == "arm64" then
      #[ `LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData, `LeanQbe.T.Arm64.Isa,
         `Kraken.AArch64.Print ]
    else
      #[ `LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData, `LeanQbe.T.Amd64.Isa,
         `LeanQbe.T.Amd64.PrintATTAlign ]
  let modJobs ← needMods.mapM fun modName => do
    let some mod ← findModule? modName | error s!"arisca_asm: module '{modName}' not found"
    mod.olean.fetch
  let depJob := Job.collectArray <| modJobs ++ #[
    ← inputTextFile (pkg.dir / "c" / "emit_arisca_asm.lean"),
    ← inputTextFile (pkg.dir / "c" / s!"emit_arisca_asm_{arch}.lean")]
  let outFile := pkg.buildDir / "c" / "arisca_checker.s"
  depJob.mapM fun _ => do
    addPlatformTrace
    addPureTrace arch "arch"
    let art ← buildArtifactUnlessUpToDate outFile (build := do
      let lean ← getLeanInstall; let leanPath ← getAugmentedLeanPath; createParentDirs outFile
      proc {
        cmd := lean.lean.toString
        args := #[ "--run", (pkg.dir / "c" / "emit_arisca_asm.lean").toString,
                   "--arch", arch, "--dir", (pkg.dir / "c").toString, outFile.toString ]
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (text := true) (ext := "s") (restore := true)
    return art.path

target arisca_asm_o (pkg : NPackage __name__) : FilePath := do
  buildO (pkg.buildDir / "c" / "arisca_checker.o") (← arisca_asm.fetch) #[] #["-fPIC"] "cc"

target arisca_ffi_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "arisca_ffi.c")
  let lean ← getLeanInstall
  buildO (pkg.buildDir / "c" / "arisca_ffi.o") srcJob #[]
    #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-I", lean.includeDir.toString] "cc"

target libarisca_qbe_static (pkg : NPackage __name__) : FilePath := do
  buildStaticLib (pkg.sharedLibDir / nameToStaticLib "arisca_qbe")
    #[← arisca_asm_o.fetch, ← arisca_ffi_o.fetch]

target libarisca_qbe : Dynlib := do
  (← buildLeanSharedLibOfStatic (← libarisca_qbe_static.fetch)).mapM fun path =>
    return { path, name := "arisca_qbe" }

target tactic_plugin_init_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "tactic_plugin_init.c")
  let oFile := pkg.buildDir / "c" / "tactic_plugin_init.o"
  let lean ← getLeanInstall
  buildO oFile srcJob #[]
    #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-I", lean.includeDir.toString] "cc"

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
  moreLinkObjs := #[tactic_plugin_init_o]
  moreLinkLibs := #[libkissat_qbe, bvdq_native_shared]

@[default_target]
lean_lib BvDecideQbe where
  roots := #[]
  globs := #[
    `BvDecideQbe,
    `BvDecideQbe.Tactic,
    `BvDecideQbe.FFIProof
  ]

lean_lib BvDecideQbeJit where
  roots := #[]
  globs := #[`BvDecideQbe.JitRaw]
  precompileModules := true

lean_lib BvDecideQbeJitApi where
  roots := #[]
  globs := #[
    `BvDecideQbe.JitRuntime,
    `BvDecideQbe.JitSolvers
  ]

lean_lib BvDecideQbeTest where
  roots := #[]
  globs := #[Glob.submodules `BvDecideQbeTest]

lean_exe jit_e2e_test where
  root := `BvDecideQbeTest.JitE2ETest
