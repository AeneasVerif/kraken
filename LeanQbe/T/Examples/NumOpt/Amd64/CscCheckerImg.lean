/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.CscChecker` (`bwen_csc_check_bytes`, 33 fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Csc

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenCscCheckerImg := LeanQbe.T.LinkedCert.code bwenCscCheckerCert
  exports ["bwen_csc_check_bytes"]

public theorem bwenCscChecker_abiClean :
    abiClean bwenCscCheckerCert.code = true :=
  bwenCscCheckerImg.shards.abiClean_prog

public theorem bwenCscChecker_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenCscCheckerImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenCscCheckerImg.hostOf base).prog = true := by
  intro base _
  exact bwenCscCheckerImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.Csc

namespace LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg

public abbrev bwenCscCheckerImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.Csc.bwenCscCheckerImg

public noncomputable abbrev bwenCscCheckerCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.Csc.bwenCscCheckerCert

end LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg
