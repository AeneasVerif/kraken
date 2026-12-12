/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolver
public meta import Tier1.Host
public meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolver

/-! Static x86-64 `@[native_realization]` shim for `bwenL0CardSolverUnit` (`52` fns, `2` exports),
enabling automatic W^X JIT discovery in `LeanQbe.Attest.runExec`. -/

set_option autoImplicit false
