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

private def hostSubdir : String :=
  let override := run_io (IO.getEnv "LEANQBE_NATIVE_HOST")
  if override == some "none" then
    "none"
  else if override == some "x64" || override == some "x86_64" then
    "x64"
  else if override == some "arm64" || override == some "aarch64" then
    "arm64"
  else
    let t := System.Platform.target
    let isLinux := !System.Platform.isOSX && !System.Platform.isWindows &&
      (t.splitOn "linux").length > 1
    if !isLinux || t.startsWith "aarch64_be" then
      "none"
    else if t.startsWith "x86_64" then
      "x64"
    else if t.startsWith "aarch64" || t.startsWith "arm64" then
      "arm64"
    else
      "none"

/-- Default native realization bundle for `bv_solve_bytes_buf` (`Tier1.Host.BvSolve{X64,Arm64}`
on Linux x86-64 / AArch64, `Tier1.Host.None` elsewhere or when `LEANQBE_NATIVE_HOST=none`). -/
private def bvdqBvSolveHostDir : FilePath :=
  FilePath.mk "host_bvsolve" / hostSubdir

/-- Select `Tier1.Host.{BvSolve,Cec,AriscaCheck,AriscaWasm}{X64,Arm64}` when `BVDQ_WITH_ORACLE=1`
or `WITH_ORACLE=1` (matching `scripts/tier1_check.sh --with-oracle`), else `"host/none"` so
CEC/ARiSCA `LeanQbe.Attest.runExec` dispatches via verified `.interp` realizations. -/
private def bvdqHostDir : FilePath :=
  let bvdqOracle := run_io (IO.getEnv "BVDQ_WITH_ORACLE")
  let tier1Oracle := run_io (IO.getEnv "WITH_ORACLE")
  if bvdqOracle == some "1" || tier1Oracle == some "1" then
    FilePath.mk "host" / hostSubdir
  else
    "host/none"

lean_lib BvDecideQbeInterp where
  roots := #[]
  globs := #[`BvDecideQbe.InterpFast]
  precompileModules := true

lean_lib BvDecideQbeInterpShards where
  roots := #[]
  globs := #[
    `BvDecideQbe.CecInterp.InlFull,
    `BvDecideQbe.CecInterp.Elab,
    `BvDecideQbe.CecInterp.SliceG0,
    `BvDecideQbe.CecInterp.SliceG1,
    `BvDecideQbe.CecInterp.SliceG2,
    `BvDecideQbe.CecInterp.SliceG3
  ]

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

target bvdq_native_shared (pkg : NPackage __name__) : Dynlib := do
  let some lib := pkg.findLeanLib? `BvDecideQbeNative
    | error "bvdq_native_shared: library 'BvDecideQbeNative' not found"
  lib.shared.fetch

lean_lib BvDecideQbePlugin where
  roots := #[`BvDecideQbePlugin]
  precompileModules := true
  moreLinkLibs := #[bvdq_native_shared]

lean_lib BvDecideQbeBvSolveHost where
  srcDir := bvdqBvSolveHostDir
  roots := #[`BvDecideQbeBvSolveHost]

@[default_target]
lean_lib BvDecideQbe where
  roots := #[]
  globs := #[
    `BvDecideQbe,
    `BvDecideQbe.FastParse,
    `BvDecideQbe.BvSolveBridge,
    `BvDecideQbe.BvSolveInterp,
    `BvDecideQbe.BvSolveRunExec,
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
    `BvDecideQbe.CecFFI,
    `BvDecideQbe.AriscaRunExec
  ]

lean_lib BvDecideQbeTest where
  roots := #[]
  globs := #[Glob.submodules `BvDecideQbeTest]

lean_exe bvdq_smoke where
  root := `BvDecideQbeTest.FfiTest
