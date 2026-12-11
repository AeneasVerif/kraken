/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host.X64
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Solver
public meta import Tier1.Host.X64
public meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Solver

/-! Static x86-64 `@[native_realization]` shim for `bwenL0VerifiedSolverUnit` (`47` fns),
enabling automatic W^X JIT discovery in `LeanQbe.Attest.runExec`. -/

set_option autoImplicit false
