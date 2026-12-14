/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral.RashomonUq` (`24` fns, `1` export)

Export:
- `bwen_ruq_check_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenRashomonUqImg := bwenRashomonUqCert.code
  from [dsRuq_0, dsRuq_1]
  with [ruqChk0, ruqChk1]
  using bwenRashomonUqMeta
  proof bwenRashomonUqCode_eq_flatten

public theorem bwenRashomonUq_abiClean : abiClean bwenRashomonUqCert.code = true := by
  rw [bwenRashomonUqCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_dsRuq_0, abiClean_dsRuq_1, Bool.and_self]

public theorem bwenRashomonUq_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenRashomonUqImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenRashomonUqImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenRashomonUqCert.code = true
  rw [bwenRashomonUqCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_dsRuq_0, noBareRel_dsRuq_1, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUqImg

public abbrev bwenRashomonUqImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.bwenRashomonUqImg

public noncomputable abbrev bwenRashomonUqCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.bwenRashomonUqCert

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUqImg
