/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerEnc0
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerLit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerEnc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerLit

/-! # Pass-3 Kernel Validation Shard 0/2 for `bwenCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard cChk0 := ds0 with cEnc0 on bwenCheckerImg using bwenCheckerMeta at 0
x64_check_shard cChk1 := ds1 with cEnc1 on bwenCheckerImg using bwenCheckerMeta at 1

end LeanQbe.T.Amd64.Examples.NativeNumOpt
