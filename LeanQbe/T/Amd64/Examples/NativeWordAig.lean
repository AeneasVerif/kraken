/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert

/-!
# Closed x86-64 Realization of Native `WordAig` (`LeanQbe.T.Amd64.Examples.NativeWordAig`)

Zero `hbuild` hypotheses, `0` Arm64 imports, strictly `<= std3`:
- `wordAigCert`: verified SysV x86-64 compiler certificate for all `36` functions of
  `wordAigAllUnit.mod` covering all `20` Quartz `WordOp`s + modular `.call` (tag `20`).
- `wordAigImg`: kernel-validated `Nat`-literal x86-64 code image exporting
  `["check_word_aig", "check_mod_word_miter"]`.
- `wordAigReal` (`wordAigRealX64`): closed host-free `@[native_realization]` serving BOTH
  `wordAigCheckProc` (`WAG1/WRD1/WAW1`) and `modWordToMiterCheckProc` (`W2AG/CEC2/MWW1`)
  directly via `LeanQbe.Attest.runExec` / `runExecBatch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeWordAig

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

set_option maxHeartbeats 16000000 in
qbe_realize wordAigAllUnit
  exports ["check_word_aig", "check_mod_word_miter"]
  (name := wordAig) (chunkSize := 4) (imageShards := 6)

/-- Alias for `wordAigReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev wordAigRealX64 :
    Realization byteSem wordAigAllUnit :=
  wordAigReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `check_word_aig`. -/
public theorem wordAig_x64_spec :
    wordAigImg.Spec byteSem wordAigDom "check_word_aig" wordAigAbi wordAigPost :=
  wordAigReal.lift (by decide) wordAig_callSpec

/-- Totality on x86-64 for `check_word_aig`: every admitted triple `#[aig, word, wit]`
has a `byteSem` run satisfying `wordAigPost`. -/
public theorem wordAig_x64_exists_returns {ins : NativeInputs}
    (hdom : wordAigDom ins = true) :
    ∃ obs, wordAigImg.Returns byteSem "check_word_aig" wordAigAbi ins obs ∧
      wordAigCheckProc.Returns ins obs ∧ wordAigPost ins obs :=
  wordAigReal.exists_returns (P := wordAigCheckProc) (by decide) hdom

/-- Closed host-free x86-64 `CodeImage.Spec` for `check_mod_word_miter`. -/
public theorem modWordToMiter_x64_spec :
    wordAigImg.Spec byteSem modWordToMiterDom
      "check_mod_word_miter" modWordToMiterAbi modWordToMiterPost :=
  wordAigReal.lift (by decide) modWordToMiter_callSpec

/-- Totality on x86-64 for `check_mod_word_miter`: every admitted triple `#[pkg, cec, wit]`
has a `byteSem` run satisfying `modWordToMiterPost`. -/
public theorem modWordToMiter_x64_exists_returns {ins : NativeInputs}
    (hdom : modWordToMiterDom ins = true) :
    ∃ obs, wordAigImg.Returns byteSem "check_mod_word_miter" modWordToMiterAbi ins obs ∧
      modWordToMiterCheckProc.Returns ins obs ∧ modWordToMiterPost ins obs :=
  wordAigReal.exists_returns (P := modWordToMiterCheckProc) (by decide) hdom

#assert_std3 wordAigReal
#assert_std3 wordAig_x64_spec
#assert_std3 wordAig_x64_exists_returns
#assert_std3 modWordToMiter_x64_spec
#assert_std3 modWordToMiter_x64_exists_returns

end LeanQbe.T.Amd64.Examples.NativeWordAig
