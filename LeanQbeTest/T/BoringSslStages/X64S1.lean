/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.X64StageKit
public import LeanQbeTest.T.BoringSslStages.CryptoCommon
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.BoringSslStages.CryptoCommon
meta import LeanQbeTest.T.BoringSslStages.StageElab

set_option autoImplicit false

public section
namespace LeanQbeTest.T.BoringSslStages.X64S1
bssl_x64_stage! CryptoCommon.s1_sha384a CryptoCommon.natExt1
end LeanQbeTest.T.BoringSslStages.X64S1
