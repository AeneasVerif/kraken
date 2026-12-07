import Lake
open Lake DSL

package wordloop_qbe where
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
require wordloop from "../wordloop"

@[default_target]
lean_lib WordLoopQbe

@[default_target]
lean_lib WordLoopQbeCollatz

@[default_target]
lean_lib WordLoopQbeConst

lean_lib WordLoopHost

@[default_target]
lean_lib WordLoopQbeExec
