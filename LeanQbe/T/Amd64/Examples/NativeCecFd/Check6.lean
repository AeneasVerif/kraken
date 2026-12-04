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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc6
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc6
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 6/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk24 := NativeCec.ds24 with enc24 on cecFdImg using cecFdMeta at 24
public theorem abiClean_ds24 : abiClean NativeCec.ds24 = true := by t_kernel_rfl
public theorem noBareRel_ds24 : noBareRelLabelProg NativeCec.ds24 = true := by
  t_kernel_rfl

x64_check_shard chk25 := NativeCec.ds25 with enc25 on cecFdImg using cecFdMeta at 25
public theorem abiClean_ds25 : abiClean NativeCec.ds25 = true := by t_kernel_rfl
public theorem noBareRel_ds25 : noBareRelLabelProg NativeCec.ds25 = true := by
  t_kernel_rfl

x64_check_shard chk26 := NativeCec.ds26 with enc26 on cecFdImg using cecFdMeta at 26
public theorem abiClean_ds26 : abiClean NativeCec.ds26 = true := by t_kernel_rfl
public theorem noBareRel_ds26 : noBareRelLabelProg NativeCec.ds26 = true := by
  t_kernel_rfl

x64_check_shard chk27 := NativeCec.ds27 with enc27 on cecFdImg using cecFdMeta at 27
public theorem abiClean_ds27 : abiClean NativeCec.ds27 = true := by t_kernel_rfl
public theorem noBareRel_ds27 : noBareRelLabelProg NativeCec.ds27 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
