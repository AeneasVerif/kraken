import Lake
open Lake DSL

package wordloop_qbe where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require LeanQbe from "../.."
require leanqbe_attest from "../../attest"
require tier1 from "../../tier1"
require wordloop from "../wordloop"

/-- Select the static `Tier1.Host.QbeCompiler.{X64,Arm64,None}` re-export for the build host. -/
def qbeCompilerDir : System.FilePath :=
  let override := run_io (IO.getEnv "LEANQBE_NATIVE_HOST")
  if override == some "none" then
    "../../tier1/host/none"
  else if override == some "x64" || override == some "x86_64" then
    "../../tier1/host/x64"
  else if override == some "arm64" || override == some "aarch64" then
    "../../tier1/host/arm64"
  else
    let t := System.Platform.target
    let isLinux := !System.Platform.isOSX && !System.Platform.isWindows &&
      (t.splitOn "linux").length > 1
    if !isLinux || t.startsWith "aarch64_be" then
      "../../tier1/host/none"
    else if t.startsWith "x86_64" then
      "../../tier1/host/x64"
    else if t.startsWith "aarch64" || t.startsWith "arm64" then
      "../../tier1/host/arm64"
    else
      "../../tier1/host/none"

lean_lib QbeCompiler where
  srcDir := qbeCompilerDir

@[default_target]
lean_lib WordLoopQbe

@[default_target]
lean_lib WordLoopQbeCollatz

@[default_target]
lean_lib WordLoopQbeConst

@[default_target]
lean_lib WordLoopMemQbe

@[default_target]
lean_lib WordLoopMemFastInterp

lean_lib WordLoopHost

@[default_target]
lean_lib WordLoopQbeExec
