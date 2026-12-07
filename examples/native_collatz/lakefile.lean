import Lake
open Lake DSL

package native_collatz where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require LeanQbe from "../.."
require leanqbe_attest from "../../attest"
require examples_common from "../_common"

@[default_target]
lean_lib CollatzDemo
