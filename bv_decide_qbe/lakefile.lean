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

private def buildPureAr (pkg : Package) (libFile : FilePath)
    (members : Array (String × Job FilePath)) : FetchM (Job FilePath) := do
  let some arMod ← findModule? `LeanQbe.T.Asm.Ar
    | error "buildPureAr: module 'LeanQbe.T.Asm.Ar' not found in workspace"
  let arModJob ← arMod.olean.fetch
  let scriptJob ← inputTextFile (pkg.dir / "c" / "pack_ar.lean")
  let objJobs := members.map Prod.snd
  let names := members.map Prod.fst
  let depJob := Job.collectArray (#[arModJob, scriptJob] ++ objJobs)
  depJob.mapM fun paths => do
    addPlatformTrace
    addPureTrace names "ar_members"
    let objPaths := paths.extract 2 paths.size
    let art ← buildArtifactUnlessUpToDate libFile (build := do
      let lean ← getLeanInstall
      let leanPath ← getAugmentedLeanPath
      createParentDirs libFile
      let mut args : Array String :=
        #["--run", (pkg.dir / "c" / "pack_ar.lean").toString, libFile.toString]
      for i in [:names.size] do
        args := args.push s!"{names[i]!}={objPaths[i]!}"
      proc {
        cmd := lean.lean.toString
        args := args
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (ext := "a") (restore := true)
    return art.path

target kissat_obj (pkg : NPackage __name__) : FilePath := do
  let arch := hostArch
  let needMods : Array Lean.Name :=
    #[ `LeanQbe.T.Main ] ++ if arch == "arm64" then
       #[ `LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
        , `LeanQbe.T.Arm64.Isa
        , `LeanQbe.T.Arm64.Asm.Lower
        , `LeanQbe.T.Arm64.Asm.EmitElf ]
     else
       #[ `LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
        , `LeanQbe.T.Amd64.Isa
        , `LeanQbe.T.Amd64.Asm.Lower
        , `LeanQbe.T.Amd64.Asm.EmitElf ]
  let modJobs ← needMods.mapM fun modName => do
    let some mod ← findModule? modName
      | error s!"kissat_obj: module '{modName}' not found in workspace"
    mod.olean.fetch
  let scriptJob ← inputTextFile (pkg.dir / "c" / "emit_obj.lean")
  let archScriptJob ← inputTextFile (pkg.dir / "c" / s!"emit_obj_{arch}.lean")
  let depJob := Job.collectArray (modJobs ++ #[scriptJob, archScriptJob])
  let outFile := pkg.buildDir / "c" / "kissat_solver.o"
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
                 , (pkg.dir / "c" / "emit_obj.lean").toString
                 , "--arch", arch
                 , "--dir", (pkg.dir / "c").toString
                 , outFile.toString ]
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (ext := "o") (restore := true)
    return art.path

target kissat_ffi_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "kissat_ffi.c")
  let oFile := pkg.buildDir / "c" / "kissat_ffi.o"
  buildLeanO oFile srcJob #[]
    #["-O2", "-fPIC", "-DLEAN_EXPORTING", "-Wall", "-Wextra", "-Werror"]

target libkissat_qbe_static (pkg : NPackage __name__) : FilePath := do
  let objJob ← kissat_obj.fetch
  let ffiJob ← kissat_ffi_o.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "kissat_qbe"
  buildPureAr pkg.toPackage libFile #[("kissat_solver.o", objJob), ("kissat_ffi.o", ffiJob)]

target libkissat_qbe : Dynlib := do
  let staticJob ← libkissat_qbe_static.fetch
  let dynJob ← buildLeanSharedLibOfStatic staticJob
  dynJob.mapM fun path => return { path, name := "kissat_qbe" }

target arisca_obj (pkg : NPackage __name__) : FilePath := do
  let arch := hostArch
  let needMods : Array Lean.Name := #[ `LeanQbe.T.Main ] ++ if arch == "arm64" then
      #[ `LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
       , `LeanQbe.T.Arm64.Isa
       , `LeanQbe.T.Arm64.Asm.Lower
       , `LeanQbe.T.Arm64.Asm.EmitElf ]
    else
      #[ `LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData
       , `LeanQbe.T.Amd64.Isa
       , `LeanQbe.T.Amd64.Asm.Lower
       , `LeanQbe.T.Amd64.Asm.EmitElf ]
  let modJobs ← needMods.mapM fun modName => do
    let some mod ← findModule? modName | error s!"arisca_obj: module '{modName}' not found"
    mod.olean.fetch
  let depJob := Job.collectArray <| modJobs ++ #[
    ← inputTextFile (pkg.dir / "c" / "emit_arisca_obj.lean"),
    ← inputTextFile (pkg.dir / "c" / s!"emit_arisca_obj_{arch}.lean")]
  let outFile := pkg.buildDir / "c" / "arisca_chk.o"
  depJob.mapM fun _ => do
    addPlatformTrace
    addPureTrace arch "arch"
    let art ← buildArtifactUnlessUpToDate outFile (build := do
      let lean ← getLeanInstall; let leanPath ← getAugmentedLeanPath; createParentDirs outFile
      proc {
        cmd := lean.lean.toString
        args := #[ "--run", (pkg.dir / "c" / "emit_arisca_obj.lean").toString,
                   "--arch", arch, "--dir", (pkg.dir / "c").toString, outFile.toString ]
        env := #[("LEAN_PATH", leanPath.toString)]
      }) (ext := "o") (restore := true)
    return art.path

target arisca_ffi_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "arisca_ffi.c")
  buildLeanO (pkg.buildDir / "c" / "arisca_ffi.o") srcJob #[]
    #["-O2", "-fPIC", "-DLEAN_EXPORTING", "-Wall", "-Wextra", "-Werror"]

target libarisca_qbe_static (pkg : NPackage __name__) : FilePath := do
  let objJob ← arisca_obj.fetch
  let ffiJob ← arisca_ffi_o.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "arisca_qbe"
  buildPureAr pkg.toPackage libFile #[("arisca_chk.o", objJob), ("arisca_ffi.o", ffiJob)]

target libarisca_qbe : Dynlib := do
  (← buildLeanSharedLibOfStatic (← libarisca_qbe_static.fetch)).mapM fun path =>
    return { path, name := "arisca_qbe" }

target tactic_plugin_init_o (pkg : NPackage __name__) : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "c" / "tactic_plugin_init.c")
  let oFile := pkg.buildDir / "c" / "tactic_plugin_init.o"
  buildLeanO oFile srcJob #[]
    #["-O2", "-fPIC", "-DLEAN_EXPORTING", "-Wall", "-Wextra", "-Werror"]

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

lean_exe bvdq_smoke where
  root := `BvDecideQbeTest.FfiTest
