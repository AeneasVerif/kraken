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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 0/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk0 := NativeCec.ds0 with enc0 on cecFdImg using cecFdMeta at 0
public theorem abiClean_ds0 : abiClean NativeCec.ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg NativeCec.ds0 = true := by
  t_kernel_rfl

x64_check_shard chk1 := NativeCec.ds1 with enc1 on cecFdImg using cecFdMeta at 1
public theorem abiClean_ds1 : abiClean NativeCec.ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg NativeCec.ds1 = true := by
  t_kernel_rfl

x64_check_shard chk2 := NativeCec.ds2 with enc2 on cecFdImg using cecFdMeta at 2
public theorem abiClean_ds2 : abiClean NativeCec.ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg NativeCec.ds2 = true := by
  t_kernel_rfl

x64_check_shard chk3 := NativeCec.ds3 with enc3 on cecFdImg using cecFdMeta at 3
public theorem abiClean_ds3 : abiClean NativeCec.ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg NativeCec.ds3 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
