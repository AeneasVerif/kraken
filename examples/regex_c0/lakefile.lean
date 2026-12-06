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
require examples_common from "../_common"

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
