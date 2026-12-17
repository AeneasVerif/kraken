/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Checker` (`bwen_check_bytes`, 39 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenCheckerImg := LeanQbe.T.LinkedCert.code bwenCheckerCert
  exports ["bwen_check_bytes"]

public theorem bwenChecker_abiClean : abiClean bwenCheckerCert.code = true :=
  bwenCheckerImg.shards.abiClean_prog

public theorem bwenChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenCheckerImg.hostOf base).prog = true := by
  intro base _
  exact bwenCheckerImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.Convex

namespace LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg

public abbrev bwenCheckerImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenCheckerImg

public noncomputable abbrev bwenCheckerCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.Convex.bwenCheckerCert

end LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg
