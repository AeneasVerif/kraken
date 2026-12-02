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

require leanqbe_native from "../../native"
require LeanQbe from "../.."
require leanqbe_attest from "../../attest"
require wordloop from "../wordloop"

/-- The directory of the host-specific `WordLoopHost`: it compiles the example for the build
machine's architecture, or does nothing where native execution is unsupported.
`LEANQBE_NATIVE_HOST` overrides the choice. -/
private def hostDir : System.FilePath :=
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
    if !isLinux then
      "host/none"
    else if t.startsWith "x86_64" then
      "host/x64"
    else if t.startsWith "aarch64_be" then
      "host/none"
    else if t.startsWith "aarch64" || t.startsWith "arm64" then
      "host/arm64"
    else
      "host/none"

@[default_target]
lean_lib WordLoopQbe

@[default_target]
lean_lib WordLoopQbeCollatz

lean_lib WordLoopHost where
  srcDir := hostDir

@[default_target]
lean_lib WordLoopQbeExec
