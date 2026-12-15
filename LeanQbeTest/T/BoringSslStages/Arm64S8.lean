/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.Arm64StageKit
public import LeanQbeTest.T.BoringSslStages.CryptoCommon
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.BoringSslStages.CryptoCommon
meta import LeanQbeTest.T.BoringSslStages.StageElab

set_option autoImplicit false

public section
namespace LeanQbeTest.T.BoringSslStages.Arm64S8
bssl_arm64_stage! CryptoCommon.s8_x25519 CryptoCommon.armExt8
end LeanQbeTest.T.BoringSslStages.Arm64S8
