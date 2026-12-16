/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.Arm64StageKit
public import LeanQbeTest.T.BoringSslStages.Common
import LeanQbe.T.BlockLayoutStaged
import LeanQbe.T.MainCertFlat
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.BoringSslStages.StageElab

set_option autoImplicit false

public section
namespace LeanQbeTest.T.BoringSslStages.Arm64S12c
bssl_arm64_stage_staged! Common.nat_s12c Common.armExt12c
  LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509.asym_check_v3_extensions
end LeanQbeTest.T.BoringSslStages.Arm64S12c
