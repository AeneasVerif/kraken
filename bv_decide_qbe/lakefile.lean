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

private def fetchModuleTransTrace (ctx : String) (modName : Lean.Name) : FetchM (Job Unit) := do
  let some mod ← findModule? modName
    | error s!"{ctx}: module '{modName}' not found in workspace"
  (← mod.metaExportInfo.fetch).mapM (sync := true) fun info => do
    addTrace info.allArtsTrace
    addTrace info.allTransTrace

private def archCoreMods (arch : String) (dataMod : String) : Array Lean.Name :=
  let archSeg := if arch == "arm64" then "Arm64" else "Amd64"
  #[ (dataMod.replace "{ARCH}" archSeg).toName
   , s!"LeanQbe.T.{archSeg}.Isa".toName
   , s!"LeanQbe.T.{archSeg}.AsmV2.ElfLower".toName ]

private def emitObjTarget (pkg : NPackage __name__) (ctx targetName outName : String)
    (baseMods : Array Lean.Name) (archDataMod : String) : FetchM (Job FilePath) := do
  let arch := hostArch
  let scriptName := if arch == "arm64" then "EmitArm64.lean" else "EmitX64.lean"
  let needMods := baseMods ++ archCoreMods arch archDataMod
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
    #[`LeanQbe.T.Main, `EmitCommon]
    "LeanQbe.T.Examples.Bitblast.Build.{ARCH}.KEmitData"

target libkissat_qbe_static (pkg : NPackage __name__) : FilePath := do
  let objJob ← kissat_obj.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "kissat_qbe"
  buildStaticLib libFile #[objJob]

target libkissat_qbe : Dynlib := do
  let staticJob ← libkissat_qbe_static.fetch
  let dynJob ← buildLeanSharedLibOfStatic staticJob
  dynJob.mapM fun path => return { path, name := "kissat_qbe" }

target arisca_obj (pkg : NPackage __name__) : FilePath :=
  emitObjTarget pkg "arisca_obj" "arisca" "arisca_host.o"
    #[`LeanQbe.T.Main, `LeanQbe.T.Examples.Arisca.WasmFull.Module, `EmitCommon]
    "LeanQbe.T.Examples.Bitblast.Build.{ARCH}.AEmitData"

private def wasmGuestRelFiles : Array FilePath := #[
  "build_wasm.py",
  "src" / "art_emit.cpp", "src" / "art_emit.hpp",
  "src" / "circuit.cpp", "src" / "circuit.hpp",
  "src" / "io.hpp",
  "src" / "poly.cpp", "src" / "poly.hpp",
  "src" / "reduce.cpp", "src" / "reduce.hpp",
  "src" / "reduce_driver.hpp",
  "src" / "safe_annotations.hpp",
  "src" / "solve_driver.cpp",
  "wasm_shim" / "freestanding_stl.hpp", "wasm_shim" / "wasm_entry.cpp",
  "wasm_shim" / "include" / "algorithm", "wasm_shim" / "include" / "array",
  "wasm_shim" / "include" / "cstddef", "wasm_shim" / "include" / "cstdint",
  "wasm_shim" / "include" / "initializer_list", "wasm_shim" / "include" / "limits",
  "wasm_shim" / "include" / "new", "wasm_shim" / "include" / "optional",
  "wasm_shim" / "include" / "span", "wasm_shim" / "include" / "type_traits",
  "wasm_shim" / "include" / "utility", "wasm_shim" / "include" / "vector"
]

target arisca_guest_wasm (pkg : NPackage __name__) : FilePath := do
  let guestDir := pkg.dir / ".." / "LeanQbe" / "T" / "Examples" / "Arisca" / "WasmGuestFull"
  let srcJobs ← wasmGuestRelFiles.mapM fun rel => inputTextFile (guestDir / rel)
  let depJob := Job.collectArray srcJobs
  let outDir := pkg.buildDir / "c"
  let outFile := outDir / "arisca_certgen_cpp.wasm"
  depJob.mapM fun _ => do
    addPureTrace "arisca_guest_wasm_v1" "wasm_build"
    let art ← buildArtifactUnlessUpToDate outFile (build := do
      createParentDirs outFile
      proc {
        cmd := "python3"
        args := #[ "-B", (guestDir / "build_wasm.py").toString,
                   "--out-dir", outDir.toString ]
      }) (ext := "wasm") (restore := true)
    return art.path

target arisca_guest_obj (pkg : NPackage __name__) : FilePath :=
  emitObjTarget pkg "arisca_guest_obj" "arisca_guest" "arisca_guest.o"
    #[ `LeanQbe.T.Driver, `LeanQbe.T.TopoSort, `LeanQbe.T.Wasm.Pipeline
     , `LeanQbe.T.Examples.Arisca.Build.GuestEmit, `EmitCommon ]
    "LeanQbe.T.Examples.Arisca.Build.Oracle.{ARCH}.WasmGuestHints"

target libarisca_qbe_static (pkg : NPackage __name__) : FilePath := do
  let hostJob ← arisca_obj.fetch
  let guestJob ← arisca_guest_obj.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "arisca_qbe"
  buildStaticLib libFile #[hostJob, guestJob]

target libarisca_qbe : Dynlib := do
  let symFlags := if System.Platform.isOSX then #[] else #["-Wl,-Bsymbolic"]
  (← buildLeanSharedLibOfStatic (← libarisca_qbe_static.fetch) #[] symFlags).mapM fun path =>
    return { path, name := "arisca_qbe" }

lean_lib BvDecideQbeFFIUtil where
  roots := #[]
  globs := #[`BvDecideQbe.FFIUtil]
  precompileModules := true

lean_lib BvDecideQbeArisca where
  roots := #[]
  globs := #[`BvDecideQbe.AriscaFFI]
  precompileModules := true
  moreLinkLibs := #[libarisca_qbe]

target bvdq_arisca_shared (pkg : NPackage __name__) : Dynlib := do
  let some lib := pkg.findLeanLib? `BvDecideQbeArisca
    | error "bvdq_arisca_shared: library 'BvDecideQbeArisca' not found"
  lib.shared.fetch

target cec_obj (pkg : NPackage __name__) : FilePath :=
  emitObjTarget pkg "cec_obj" "cec" "cec_solver.o"
    #[`EmitCommon]
    "LeanQbe.T.Examples.Cec.Build.{ARCH}.EmitData"

target libcec_qbe_static (pkg : NPackage __name__) : FilePath := do
  let objJob ← cec_obj.fetch
  let libFile := pkg.sharedLibDir / nameToStaticLib "cec_qbe"
  buildStaticLib libFile #[objJob]

target libcec_qbe : Dynlib := do
  let symFlags := if System.Platform.isOSX then #[] else #["-Wl,-Bsymbolic"]
  (← buildLeanSharedLibOfStatic (← libcec_qbe_static.fetch) #[] symFlags).mapM fun path =>
    return { path, name := "cec_qbe" }

lean_lib BvDecideQbeCec where
  roots := #[]
  globs := #[`BvDecideQbe.CecFFI]
  precompileModules := true
  moreLinkLibs := #[libcec_qbe]

target bvdq_cec_shared (pkg : NPackage __name__) : Dynlib := do
  let some lib := pkg.findLeanLib? `BvDecideQbeCec
    | error "bvdq_cec_shared: library 'BvDecideQbeCec' not found"
  lib.shared.fetch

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
  moreLinkLibs := #[libkissat_qbe, libarisca_qbe, libcec_qbe]

target bvdq_native_shared (pkg : NPackage __name__) : Dynlib := do
  let some lib := pkg.findLeanLib? `BvDecideQbeNative
    | error "bvdq_native_shared: library 'BvDecideQbeNative' not found"
  lib.shared.fetch

lean_lib BvDecideQbePlugin where
  roots := #[`BvDecideQbePlugin]
  precompileModules := true
  moreLinkLibs := #[libkissat_qbe, libarisca_qbe, libcec_qbe, bvdq_arisca_shared,
                    bvdq_cec_shared, bvdq_native_shared]

@[default_target]
lean_lib BvDecideQbe where
  roots := #[]
  globs := #[
    `BvDecideQbe,
    `BvDecideQbe.FastParse,
    `BvDecideQbe.Tactic,
    `BvDecideQbe.FFIProof
  ]

lean_lib BvDecideQbeAriscaRunExec where
  roots := #[]
  globs := #[
    `BvDecideQbe.AriscaRunExecBridge,
    `BvDecideQbe.AriscaRunExec
  ]

lean_lib BvDecideQbeTest where
  roots := #[]
  globs := #[Glob.submodules `BvDecideQbeTest]

lean_exe bvdq_smoke where
  root := `BvDecideQbeTest.FfiTest

lean_exe adder_bench where
  root := `BvDecideQbeTest.AdderBench
