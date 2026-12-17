/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0CardChecker` (`bwen_l0_card_check_bytes`, 48 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenL0CardCheckerImg := LeanQbe.T.LinkedCert.code bwenL0CardCheckerCert
  exports ["bwen_l0_card_check_bytes"]

public theorem bwenL0CardChecker_abiClean :
    abiClean bwenL0CardCheckerCert.code = true :=
  bwenL0CardCheckerImg.shards.abiClean_prog

public theorem bwenL0CardChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardCheckerImg.hostOf base).prog = true := by
  intro base _
  exact bwenL0CardCheckerImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg

public abbrev bwenL0CardCheckerImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.bwenL0CardCheckerImg

public noncomputable abbrev bwenL0CardCheckerCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.bwenL0CardCheckerCert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg
