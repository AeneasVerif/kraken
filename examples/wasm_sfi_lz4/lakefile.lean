import Lake
open Lake DSL

package wasm_sfi_lz4 where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require LeanQbe from "../.."

@[default_target]
lean_exe lz4_pack64_bench where
  root := `Lz4Pack64Bench
