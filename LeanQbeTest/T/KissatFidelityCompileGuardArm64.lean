/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Common.KissatFidelityGuard

/-! # KissatFidelity (`418` fns) AAPCS64 Arm64 Fail-Closed Preflight Compile Guard -/

set_option autoImplicit false

#eval show IO Unit from
  LeanQbeTest.T.Common.KissatFidelityGuard.runKissatFidelityGuard
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget rfl "KissatFidelity-arm64"
