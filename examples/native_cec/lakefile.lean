import Lake
open Lake DSL

package native_cec where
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

lean_lib CecHost where
  srcDir := hostDir

lean_lib CecFdHost where
  srcDir := hostDir

lean_lib FastBvMiter

@[default_target]
lean_lib NativeCecDemo

@[default_target]
lean_lib NativeCecCircuitDemo

@[default_target]
lean_lib NativeCecFdDemo

lean_lib NativeCecInterpDemo
