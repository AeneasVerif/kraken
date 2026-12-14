/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import LeanQbeTest.T.Lk3aTypeCheckerArm64Elab

/-! AAPCS64 AArch64 `TypeChecker` staged kernel-check shard `11/12`. -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S11

open LeanQbeTest.T.Lk3aTypeCheckerArm64Elab

run_cmd emitTcArm64ShardFast 11

end LeanQbeTest.T.Lk3aTypeCheckerArm64S11
