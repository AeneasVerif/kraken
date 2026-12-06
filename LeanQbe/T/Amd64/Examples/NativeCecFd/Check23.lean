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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc23
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc23
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 23/28 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk46 := NativeCec.ds46 with enc46 on cecFdImg using cecFdMeta at 46
public theorem abiClean_ds46 : abiClean NativeCec.ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg NativeCec.ds46 = true := by
  t_kernel_rfl

x64_check_shard chk47 := NativeCec.ds47 with enc47 on cecFdImg using cecFdMeta at 47
public theorem abiClean_ds47 : abiClean NativeCec.ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg NativeCec.ds47 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
