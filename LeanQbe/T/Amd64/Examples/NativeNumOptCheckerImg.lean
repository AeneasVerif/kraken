/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerChk0
import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerChk1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerLit
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerChk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerChk1

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Checker` (`bwen_check_bytes`, 37 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenCheckerImg := bwenCheckerCert.code
  from [ds0, ds1, ds2]
  with [cChk0, cChk1, cChk2]
  using bwenCheckerMeta
  proof bwenCheckerCode_eq_flatten

public theorem bwenChecker_abiClean : abiClean bwenCheckerCert.code = true := by
  rw [bwenCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, Bool.and_self]

public theorem bwenChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenCheckerImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenCheckerCert.code = true
  rw [bwenCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, Bool.and_self]

end LeanQbe.T.Amd64.Examples.NativeNumOpt

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCheckerImg

public abbrev bwenCheckerImg :=
  LeanQbe.T.Amd64.Examples.NativeNumOpt.bwenCheckerImg

public noncomputable abbrev bwenCheckerCert :=
  LeanQbe.T.Amd64.Examples.NativeNumOpt.bwenCheckerCert

end LeanQbe.T.Amd64.Examples.NativeNumOptCheckerImg
