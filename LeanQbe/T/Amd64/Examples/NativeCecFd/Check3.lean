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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc3
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc3
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 3/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk12 := NativeCec.ds12 with enc12 on cecFdImg using cecFdMeta at 12
public theorem abiClean_ds12 : abiClean NativeCec.ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg NativeCec.ds12 = true := by
  t_kernel_rfl

x64_check_shard chk13 := NativeCec.ds13 with enc13 on cecFdImg using cecFdMeta at 13
public theorem abiClean_ds13 : abiClean NativeCec.ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg NativeCec.ds13 = true := by
  t_kernel_rfl

x64_check_shard chk14 := NativeCec.ds14 with enc14 on cecFdImg using cecFdMeta at 14
public theorem abiClean_ds14 : abiClean NativeCec.ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg NativeCec.ds14 = true := by
  t_kernel_rfl

x64_check_shard chk15 := NativeCec.ds15 with enc15 on cecFdImg using cecFdMeta at 15
public theorem abiClean_ds15 : abiClean NativeCec.ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg NativeCec.ds15 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
