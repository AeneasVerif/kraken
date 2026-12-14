/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Lit

/-! # Pass-3 Kernel Validation Shards `0..1` for `bwenRashomonUqImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard ruqChk0 :=
  dsRuq_0 with ruqEnc0 on bwenRashomonUqImg using bwenRashomonUqMeta at 0
x64_check_shard ruqChk1 :=
  dsRuq_1 with ruqEnc1 on bwenRashomonUqImg using bwenRashomonUqMeta at 1

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
