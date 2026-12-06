/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc9
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc9
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 9/28 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk18 := NativeCec.ds18 with enc18 on cecFdImg using cecFdMeta at 18
public theorem abiClean_ds18 : abiClean NativeCec.ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg NativeCec.ds18 = true := by
  t_kernel_rfl

x64_check_shard chk19 := NativeCec.ds19 with enc19 on cecFdImg using cecFdMeta at 19
public theorem abiClean_ds19 : abiClean NativeCec.ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg NativeCec.ds19 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
