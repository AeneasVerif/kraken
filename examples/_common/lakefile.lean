import Lake
open Lake DSL

package examples_common where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require leanqbe_native from "../../native"
require LeanQbe from "../.."

/-- Select the host-specific directory (`host/x64`, `host/arm64`, or `host/none`).
`LEANQBE_NATIVE_HOST` overrides auto-detection. -/
def hostDir : System.FilePath :=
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
lean_lib QbeCompiler where
  srcDir := hostDir

lean_lib CecHost where
  srcDir := hostDir

lean_lib CecFdHost where
  srcDir := hostDir

lean_lib CollatzHost where
  srcDir := hostDir

lean_lib LimbsHost where
  srcDir := hostDir

lean_lib LratHost where
  srcDir := hostDir
