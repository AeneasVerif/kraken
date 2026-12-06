import Lake
open Lake DSL

package collatz_onefile where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require leanqbe_native from "../../native"
require LeanQbe from "../.."
require examples_common from "../_common"

@[default_target]
lean_lib CollatzOneFile
