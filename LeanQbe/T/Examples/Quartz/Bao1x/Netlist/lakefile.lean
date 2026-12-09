import Lake
open Lake DSL

package bao1x_netlist where
  requiresModuleSystem := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require LeanQbe from "../../../../../.."
require leanqbe_attest from "../../../../../../attest"
require examples_common from "../../../../../../examples/_common"

@[default_target]
lean_lib StdCells51

@[default_target]
lean_lib StdCellsSeq

@[default_target]
lean_lib CellLibAudit

@[default_target]
lean_lib JitCecCore

@[default_target]
lean_lib AriscaMulBridge

@[default_target]
lean_lib Sha256Attest

@[default_target]
lean_lib WrapperAudit

@[default_target]
lean_lib SyntheticCec

@[default_target]
lean_lib WholeChipAlign

@[default_target]
lean_lib WholeAttest

@[default_target]
lean_lib Layer4Bridge

@[default_target]
lean_lib Layer4ComposeTest

@[default_target]
lean_lib QuartzWordCerts

lean_lib LiveWholeChip
