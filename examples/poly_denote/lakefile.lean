import Lake
open Lake DSL

package poly_denote where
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

/-- Wire format, kernel-fast denotation, normalizer contract, benchmark: Lean core only. -/
@[default_target]
lean_lib PolyDenote where
  globs := #[.submodules `PolyDenote]

/-- The C0 normalizer, its proof, and the reflection demo: needs LeanQbe. -/
@[default_target]
lean_lib PolyNorm where
  globs := #[.submodules `PolyNorm]
