/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0.PwqChecker` (`bwen_pwq_l0_check_bytes`, 36 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenPwqL0CheckerImg := LeanQbe.T.LinkedCert.code bwenPwqL0CheckerCert
  exports ["bwen_pwq_l0_check_bytes"]

public theorem bwenPwqL0Checker_abiClean :
    abiClean bwenPwqL0CheckerCert.code = true :=
  bwenPwqL0CheckerImg.shards.abiClean_prog

public theorem bwenPwqL0Checker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenPwqL0CheckerImg.hostOf base).prog = true := by
  intro base _
  exact bwenPwqL0CheckerImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqCheckerImg

public abbrev bwenPwqL0CheckerImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.bwenPwqL0CheckerImg

public noncomputable abbrev bwenPwqL0CheckerCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.bwenPwqL0CheckerCert

end LeanQbe.T.Examples.NumOpt.Amd64.PwqCheckerImg
