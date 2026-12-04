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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc7
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 7/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk28 := NativeCec.ds28 with enc28 on cecFdImg using cecFdMeta at 28
public theorem abiClean_ds28 : abiClean NativeCec.ds28 = true := by t_kernel_rfl
public theorem noBareRel_ds28 : noBareRelLabelProg NativeCec.ds28 = true := by
  t_kernel_rfl

x64_check_shard chk29 := NativeCec.ds29 with enc29 on cecFdImg using cecFdMeta at 29
public theorem abiClean_ds29 : abiClean NativeCec.ds29 = true := by t_kernel_rfl
public theorem noBareRel_ds29 : noBareRelLabelProg NativeCec.ds29 = true := by
  t_kernel_rfl

x64_check_shard chk30 := NativeCec.ds30 with enc30 on cecFdImg using cecFdMeta at 30
public theorem abiClean_ds30 : abiClean NativeCec.ds30 = true := by t_kernel_rfl
public theorem noBareRel_ds30 : noBareRelLabelProg NativeCec.ds30 = true := by
  t_kernel_rfl

x64_check_shard chk31 := NativeCec.ds31 with enc31 on cecFdImg using cecFdMeta at 31
public theorem abiClean_ds31 : abiClean NativeCec.ds31 = true := by t_kernel_rfl
public theorem noBareRel_ds31 : noBareRelLabelProg NativeCec.ds31 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
