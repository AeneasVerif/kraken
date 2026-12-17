/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert

/-!
# Closed EVEX-512 x86-64 `CodeImage` of `L0CardCheckerAvx512` (`50` fns, `1` export)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenL0CardCheckerAvx512Img :=
  LeanQbe.T.LinkedCert.code bwenL0CardCheckerAvx512Cert
  exports ["bwen_l0_card_check_v8_bytes"]

public theorem bwenL0CardCheckerAvx512_abiClean :
    abiClean bwenL0CardCheckerAvx512Cert.code = true :=
  bwenL0CardCheckerAvx512Img.shards.abiClean_prog

public theorem bwenL0CardCheckerAvx512_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardCheckerAvx512Img.hostOf base).prog = true := by
  intro base _
  exact bwenL0CardCheckerAvx512Img.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img

public abbrev bwenL0CardCheckerAvx512Img :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Img

public noncomputable abbrev bwenL0CardCheckerAvx512Cert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Cert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img
