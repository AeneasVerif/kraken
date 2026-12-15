/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.Arm64StageKit
public import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.BoringSslStages.StageElab

set_option autoImplicit false

public section
namespace LeanQbeTest.T.BoringSslStages.Arm64S12d
bssl_arm64_stage! Common.nat_s12d Common.armExt12d
end LeanQbeTest.T.BoringSslStages.Arm64S12d
