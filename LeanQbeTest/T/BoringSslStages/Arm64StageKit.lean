/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecodeAlu
meta import LeanQbeTest.T.BoringSslStages.StageElab

/-!
# Shared AArch64 Stage Import Kit & Macros (`Arm64StageKit`)

Provides the minimal AArch64 public imports and zero-`maxRecDepth` macros (`bssl_arm64_stage!`,
`bssl_arm64_stage_legacy_aes!`, `bssl_arm64_stage_staged!`) shared across all 25 `Arm64S0..Arm64S17`
BoringSSL shards.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages

/-- Emit a standard AArch64 BoringSSL compilation shard (`0` `maxRecDepth` overrides). -/
macro "bssl_arm64_stage!" fnsId:ident extId:ident : command =>
  `(meta section
    #eval show Lean.Elab.Command.CommandElabM Unit from
      LeanQbeTest.T.BoringSslStages.StageElab.emitBsslStage
        (I := LeanQbe.T.Arm64.armIsa)
        { archTag := "Arm64"
          targConst := ``LeanQbe.T.Arm64.armTarget
          isaConst := ``LeanQbe.T.Arm64.armIsa
          abiCleanConst := ``LeanQbe.T.Arm64.Native.abiClean
          extraCleanThm := `noLit_ok
          extraCleanConst := ``LeanQbe.T.Arm64.Native.noLitAddrProgRo }
        ``$fnsId $fnsId ``$extId $extId
    end)

/-- Emit an AArch64 shard using `.legacy` spill hints for `aes_encrypt_4blocks_rounds`
(`Arm64S4`). -/
macro "bssl_arm64_stage_legacy_aes!" fnsId:ident extId:ident : command =>
  `(meta section
    #eval show Lean.Elab.Command.CommandElabM Unit from
      LeanQbeTest.T.BoringSslStages.StageElab.emitBsslStage
        (I := LeanQbe.T.Arm64.armIsa)
        { archTag := "Arm64"
          targConst := ``LeanQbe.T.Arm64.armTarget
          isaConst := ``LeanQbe.T.Arm64.armIsa
          abiCleanConst := ``LeanQbe.T.Arm64.Native.abiClean
          extraCleanThm := `noLit_ok
          extraCleanConst := ``LeanQbe.T.Arm64.Native.noLitAddrProgRo
          legacyAesFn? := some "aes_encrypt_4blocks_rounds" }
        ``$fnsId $fnsId ``$extId $extId
    end)

/-- Emit a staged `BlockLayout` singleton AArch64 BoringSSL shard (`Arm64S12c`). -/
macro "bssl_arm64_stage_staged!" fnsId:ident extId:ident fnId:ident : command =>
  `(meta section
    #eval show Lean.Elab.Command.CommandElabM Unit from
      LeanQbeTest.T.BoringSslStages.StageElab.emitBsslStagedSingleton
        (I := LeanQbe.T.Arm64.armIsa)
        { archTag := "Arm64"
          targConst := ``LeanQbe.T.Arm64.armTarget
          isaConst := ``LeanQbe.T.Arm64.armIsa
          abiCleanConst := ``LeanQbe.T.Arm64.Native.abiClean
          extraCleanThm := `noLit_ok
          extraCleanConst := ``LeanQbe.T.Arm64.Native.noLitAddrProgRo }
        LeanQbe.T.Arm64.armLayoutOps ``$fnsId ``$extId $extId ``$fnId $fnId
    end)

end LeanQbeTest.T.BoringSslStages
