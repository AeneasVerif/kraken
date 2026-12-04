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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc13
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 13/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk47 := NativeCec.ds47 with enc47 on cecFdImg using cecFdMeta at 47
public theorem abiClean_ds47 : abiClean NativeCec.ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg NativeCec.ds47 = true := by
  t_kernel_rfl

x64_check_shard chk48 := NativeCec.ds48 with enc48 on cecFdImg using cecFdMeta at 48
public theorem abiClean_ds48 : abiClean NativeCec.ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg NativeCec.ds48 = true := by
  t_kernel_rfl

x64_check_shard chk49 := NativeCec.ds49 with enc49 on cecFdImg using cecFdMeta at 49
public theorem abiClean_ds49 : abiClean NativeCec.ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg NativeCec.ds49 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
