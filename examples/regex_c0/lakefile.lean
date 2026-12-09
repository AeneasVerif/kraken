import Lake
open Lake DSL

package regex_c0 where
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
require tier1 from "../../tier1"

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

/-- Regex semantics and Brzozowski derivatives: Lean core only. -/
@[default_target]
lean_lib RegexSpec where
  globs := #[.submodules `RegexSpec]

/-- The C0 source elaborated by `RegexC0.Program` (tracked, so editing it rebuilds `Program`). -/
input_file rxm_c0 where
  path := "c/rxm.c0"
  text := true

/-- The C0 header of the checker (tracked like `rxm_c0`). -/
input_file rx_h where
  path := "c/rx.h"
  text := true

/-- The C0 membership checker, its contracts and proofs, and the tactic: needs LeanQbe. -/
@[default_target]
lean_lib RegexC0 where
  globs := #[.submodules `RegexC0]
  needs := #[rxm_c0, rx_h]

/-- Full `regex_c0!` showcase and axiom checks (non-default: `lake build RegexC0Demo`). -/
lean_lib RegexC0Demo
