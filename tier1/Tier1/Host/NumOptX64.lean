/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host
public import LeanQbe.T.Amd64.Examples.NativeNumOptChecker
public import LeanQbe.T.Amd64.Examples.NativeNumOptSolver
public import LeanQbe.T.Amd64.Examples.NativeNumOptCscChecker
public meta import Tier1.Host
public meta import LeanQbe.T.Amd64.Examples.NativeNumOptChecker
public meta import LeanQbe.T.Amd64.Examples.NativeNumOptSolver
public meta import LeanQbe.T.Amd64.Examples.NativeNumOptCscChecker

/-! Static x86-64 `@[native_realization]` shim for `bwenCheckerUnit` (`39` fns),
`bwenVerifiedSolverUnit` (`55` fns), and `bwenCscCheckerUnit`, enabling automatic W^X JIT
discovery in `runExec`. -/

set_option autoImplicit false
