/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.X64StageKit
public import LeanQbeTest.T.BoringSslStages.Common
import LeanQbe.T.BlockLayoutStaged
import LeanQbe.T.MainCertFlat
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.BoringSslStages.StageElab

set_option autoImplicit false

public section
namespace LeanQbeTest.T.BoringSslStages.X64S12c
bssl_x64_stage_staged! Common.nat_s12c Common.natExt12c
  LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509.asym_check_v3_extensions
end LeanQbeTest.T.BoringSslStages.X64S12c
