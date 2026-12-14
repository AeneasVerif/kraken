/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import LeanQbeTest.T.Lk3aTypeCheckerX64Elab

/-! SysV x86-64 `TypeChecker` staged kernel-check shard `11/12`. -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S11

open LeanQbeTest.T.Lk3aTypeCheckerX64Elab

run_cmd emitTcX64ShardFast 11

end LeanQbeTest.T.Lk3aTypeCheckerX64S11
