/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0CardChecker` (`bwen_l0_card_check_bytes`, 37 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenL0CardCheckerImg := bwenL0CardCheckerCert.code
  from [dsL0c1_0, dsL0c1_1, dsL0c1_2]
  with [l0c1Chk0, l0c1Chk1, l0c1Chk2]
  using bwenL0CardCheckerMeta
  proof bwenL0CardCheckerCode_eq_flatten

public theorem bwenL0CardChecker_abiClean : abiClean bwenL0CardCheckerCert.code = true := by
  rw [bwenL0CardCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_dsL0c1_0, abiClean_dsL0c1_1, abiClean_dsL0c1_2, Bool.and_self]

public theorem bwenL0CardChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardCheckerImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenL0CardCheckerCert.code = true
  rw [bwenL0CardCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_dsL0c1_0, noBareRel_dsL0c1_1, noBareRel_dsL0c1_2, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg

public abbrev bwenL0CardCheckerImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.bwenL0CardCheckerImg

public noncomputable abbrev bwenL0CardCheckerCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.bwenL0CardCheckerCert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg
