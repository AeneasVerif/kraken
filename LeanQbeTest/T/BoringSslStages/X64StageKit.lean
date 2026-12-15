/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
meta import LeanQbeTest.T.BoringSslStages.StageElab

/-!
# Shared x86-64 Stage Import Kit & Macros (`X64StageKit`)

Provides the minimal x86-64 public imports and zero-`maxRecDepth` macros (`bssl_x64_stage!`,
`bssl_x64_stage_staged!`) shared across all 25 `X64S0..X64S17` BoringSSL shards.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages

/-- Emit a standard x86-64 BoringSSL compilation shard (`0` `maxRecDepth` overrides). -/
macro "bssl_x64_stage!" fnsId:ident extId:ident : command =>
  `(meta section
    #eval show Lean.Elab.Command.CommandElabM Unit from
      LeanQbeTest.T.BoringSslStages.StageElab.emitBsslStage
        (I := LeanQbe.T.Amd64.x64Isa)
        { archTag := "X64"
          targConst := ``LeanQbe.T.Amd64.x64Target
          isaConst := ``LeanQbe.T.Amd64.x64Isa
          abiCleanConst := ``LeanQbe.T.Amd64.Native.abiClean
          extraCleanThm := `relClean_ok
          extraCleanConst := ``LeanQbe.T.Amd64.Native.noBareRelLabelProg }
        ``$fnsId $fnsId ``$extId $extId
    end)

/-- Emit a staged `BlockLayout` singleton x86-64 BoringSSL shard (`X64S12c`). -/
macro "bssl_x64_stage_staged!" fnsId:ident extId:ident fnId:ident : command =>
  `(meta section
    #eval show Lean.Elab.Command.CommandElabM Unit from
      LeanQbeTest.T.BoringSslStages.StageElab.emitBsslStagedSingleton
        (I := LeanQbe.T.Amd64.x64Isa)
        { archTag := "X64"
          targConst := ``LeanQbe.T.Amd64.x64Target
          isaConst := ``LeanQbe.T.Amd64.x64Isa
          abiCleanConst := ``LeanQbe.T.Amd64.Native.abiClean
          extraCleanThm := `relClean_ok
          extraCleanConst := ``LeanQbe.T.Amd64.Native.noBareRelLabelProg }
        LeanQbe.T.Amd64.x64LayoutOps ``$fnsId ``$extId $extId ``$fnId $fnId
    end)

end LeanQbeTest.T.BoringSslStages
