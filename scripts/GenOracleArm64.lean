/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleDriver
import LeanQbe.T.Arm64.Isa

/-! # AAPCS64 Arm64 Oracle Backend (`scripts/GenOracleArm64.lean`) -/

set_option autoImplicit false

open LeanQbe.T.Arm64
open LeanQbeTest.T.SegCertOracle

private def armCfg : ArchOracleCfg where
  isa := armIsa
  lt := armLegalTarget
  archTag := "arm64"
  archDir := "Arm64"
  archTitle := "Arm64"
  archDesc := "AAPCS64 Arm64"
  isaMod := "LeanQbe.T.Arm64.Isa"
  archNs := "LeanQbe.T.Arm64"
  isaExpr := "armIsa"
  vibesatGuestBound := vibesatArm64GuestBound
  fmtRegArg := fun r => (reprArg r).pretty
  fmtVRegArg := fun v => nomatch v
  fmtCondArg := fun cnd => (reprArg cnd).pretty
  fmtReg := fun r => s!"{repr r}"
  fmtVReg := fun v => nomatch v
  fmtCond := fun cnd => s!"{repr cnd}"

def main (args : List String) : IO Unit :=
  runArchOracleMain armCfg "scripts/GenOracleArm64.lean" args
