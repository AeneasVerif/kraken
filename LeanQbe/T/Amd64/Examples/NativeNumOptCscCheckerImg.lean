/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Sk
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Chk0
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Chk1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Lit
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Chk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Chk1

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.CscChecker` (`bwen_csc_check_bytes`, 33 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenCscCheckerImg := bwenCscCheckerCert.code
  from [dsCsc0, dsCsc1, dsCsc2]
  with [cscChk0, cscChk1, cscChk2]
  using bwenCscCheckerMeta
  proof bwenCscCheckerCode_eq_flatten

public theorem bwenCscChecker_abiClean : abiClean bwenCscCheckerCert.code = true := by
  rw [bwenCscCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_dsCsc0, abiClean_dsCsc1, abiClean_dsCsc2, Bool.and_self]

public theorem bwenCscChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenCscCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenCscCheckerImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenCscCheckerCert.code = true
  rw [bwenCscCheckerCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_dsCsc0, noBareRel_dsCsc1, noBareRel_dsCsc2, Bool.and_self]

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCscCheckerImg

public abbrev bwenCscCheckerImg :=
  LeanQbe.T.Amd64.Examples.NativeNumOptCsc.bwenCscCheckerImg

public noncomputable abbrev bwenCscCheckerCert :=
  LeanQbe.T.Amd64.Examples.NativeNumOptCsc.bwenCscCheckerCert

end LeanQbe.T.Amd64.Examples.NativeNumOptCscCheckerImg
