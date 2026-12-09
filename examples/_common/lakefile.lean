import Lake
open Lake DSL

-- Transitional minimal stub retained solely for `LeanQbe/T/Examples/Quartz/Bao1x/Netlist`
-- (`CecHost` & `CecFdHost`) until `JIT-CONSOL-5` migrates `Bao1x/Netlist` onto `tier1/`.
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

/-- Select the host-specific directory (`host/x64`, `host/arm64`, or `host/none`). -/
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
    if !isLinux || t.startsWith "aarch64_be" then
      "host/none"
    else if t.startsWith "x86_64" then
      "host/x64"
    else if t.startsWith "aarch64" || t.startsWith "arm64" then
      "host/arm64"
    else
      "host/none"

@[default_target]
lean_lib CecHost where
  srcDir := hostDir

@[default_target]
lean_lib CecFdHost where
  srcDir := hostDir
