/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Enc0
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Lit

/-! # Pass-3 Kernel Validation Shard 0/2 for `bwenCscCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard cscChk0 := dsCsc0 with cscEnc0 on bwenCscCheckerImg using bwenCscCheckerMeta at 0
x64_check_shard cscChk1 := dsCsc1 with cscEnc1 on bwenCscCheckerImg using bwenCscCheckerMeta at 1

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
