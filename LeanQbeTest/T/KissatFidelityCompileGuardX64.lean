/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.Common.KissatFidelityGuard

/-! # KissatFidelity (`418` fns) SysV x64 Fail-Closed Preflight Compile Guard -/

set_option autoImplicit false

#eval show IO Unit from
  LeanQbeTest.T.Common.KissatFidelityGuard.runKissatFidelityGuard
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget rfl "KissatFidelity-x64"
