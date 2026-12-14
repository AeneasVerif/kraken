/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Chk

/-!
# Closed EVEX-512 x86-64 `CodeImage` of `NumOpt.Src.L0CardCheckerAvx512` (`39` fns, `1` export)

Export:
- `bwen_l0_card_check_v8_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenL0CardCheckerAvx512Img := bwenL0CardCheckerAvx512Cert.code
  from [dsL0c1V8_0, dsL0c1V8_1, dsL0c1V8_2]
  with [l0c1V8Chk0, l0c1V8Chk1, l0c1V8Chk2]
  using bwenL0CardCheckerAvx512Meta
  proof bwenL0CardCheckerAvx512Code_eq_flatten

public theorem bwenL0CardCheckerAvx512_abiClean :
    abiClean bwenL0CardCheckerAvx512Cert.code = true := by
  rw [bwenL0CardCheckerAvx512Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_dsL0c1V8_0, abiClean_dsL0c1V8_1, abiClean_dsL0c1V8_2, Bool.and_self]

public theorem bwenL0CardCheckerAvx512_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardCheckerAvx512Img.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenL0CardCheckerAvx512Cert.code = true
  rw [bwenL0CardCheckerAvx512Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_dsL0c1V8_0, noBareRel_dsL0c1V8_1, noBareRel_dsL0c1V8_2, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img

public abbrev bwenL0CardCheckerAvx512Img :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Img

public noncomputable abbrev bwenL0CardCheckerAvx512Cert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Cert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img
