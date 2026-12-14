/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
meta import LeanQbeTest.T.Lk3aTypeCheckerX64Fast

/-! SysV x86-64 `TypeChecker` staged kernel-check shard `3/12`. -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S3

open LeanQbeTest.T.Lk3aTypeCheckerX64Fast

run_cmd emitTcX64ShardFast 3

end LeanQbeTest.T.Lk3aTypeCheckerX64S3
