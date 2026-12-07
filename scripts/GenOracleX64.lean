/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleDriver
import LeanQbe.T.Amd64.Isa

/-! # SysV x64 Oracle Backend (`scripts/GenOracleX64.lean`) -/

set_option autoImplicit false

open LeanQbe.T.Amd64
open LeanQbeTest.T.SegCertOracle

private def x64Cfg : ArchOracleCfg where
  isa := x64Isa
  lt := x64LegalTarget
  archTag := "x64"
  archDir := "Amd64"
  archTitle := "X64"
  archDesc := "SysV x64"
  isaMod := "LeanQbe.T.Amd64.Isa"
  archNs := "LeanQbe.T.Amd64"
  isaExpr := "x64Isa"
  vibesatGuestBound := vibesatX64GuestBound
  fmtRegArg := fun r => (reprArg r).pretty
  fmtVRegArg := fun v => (reprArg v).pretty
  fmtCondArg := fun cnd => (reprArg cnd).pretty
  fmtReg := fun r => s!"{repr r}"
  fmtVReg := fun v => s!"{repr v}"
  fmtCond := fun cnd => s!"{repr cnd}"

def main (args : List String) : IO Unit :=
  runArchOracleMain x64Cfg "scripts/GenOracleX64.lean" args
