/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Lit

/-! # Pass-3 Kernel Validation Shards `0..2` for `bwenCscCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Csc

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_check_shard cscChk0 :=
  dsCsc0 with cscEnc0 on bwenCscCheckerImg using bwenCscCheckerMeta at 0
x64_check_shard cscChk1 :=
  dsCsc1 with cscEnc1 on bwenCscCheckerImg using bwenCscCheckerMeta at 1
x64_check_shard cscChk2 :=
  dsCsc2 with cscEnc2 on bwenCscCheckerImg using bwenCscCheckerMeta at 2

end LeanQbe.T.Examples.NumOpt.Amd64.Csc
