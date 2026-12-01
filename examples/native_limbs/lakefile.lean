import Lake
open Lake DSL

package native_limbs where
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
  if System.Platform.target.startsWith "aarch64" || System.Platform.target.startsWith "arm64" then
    "host/arm64"
  else
    "host/x64"

lean_lib LimbsHost where
  srcDir := hostDir

@[default_target]
lean_lib Curve25519LimbsDemo
