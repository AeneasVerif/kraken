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

require LeanQbe from "../.."
require leanqbe_attest from "../../attest"
require examples_common from "../_common"

lean_lib FastBvMiter

@[default_target]
lean_lib NativeCecDemo

@[default_target]
lean_lib NativeCecCircuitDemo

@[default_target]
lean_lib NativeCecFdDemo

lean_lib NativeCecInterpDemo
