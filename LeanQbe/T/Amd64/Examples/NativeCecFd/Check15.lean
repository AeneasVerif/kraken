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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc15
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc15
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 15/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk53 := NativeCec.ds53 with enc53 on cecFdImg using cecFdMeta at 53
public theorem abiClean_ds53 : abiClean NativeCec.ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg NativeCec.ds53 = true := by
  t_kernel_rfl

x64_check_shard chk54 := ds54 with enc54 on cecFdImg using cecFdMeta at 54
public theorem abiClean_ds54 : abiClean ds54 = true := by t_kernel_rfl
public theorem noBareRel_ds54 : noBareRelLabelProg ds54 = true := by
  t_kernel_rfl

x64_check_shard chk55 := ds55 with enc55 on cecFdImg using cecFdMeta at 55
public theorem abiClean_ds55 : abiClean ds55 = true := by t_kernel_rfl
public theorem noBareRel_ds55 : noBareRelLabelProg ds55 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
