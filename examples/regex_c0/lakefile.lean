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

/-- The per-platform native compiler facade (`qbe_realize`), as in `examples/collatz_onefile`.
`LEANQBE_NATIVE_HOST=none` selects the no-op facade (interpreter / kernel execution only). -/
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

lean_lib QbeCompiler where
  srcDir := hostDir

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
