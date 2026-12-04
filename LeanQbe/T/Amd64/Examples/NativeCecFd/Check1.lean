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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 1/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk4 := NativeCec.ds4 with enc4 on cecFdImg using cecFdMeta at 4
public theorem abiClean_ds4 : abiClean NativeCec.ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg NativeCec.ds4 = true := by
  t_kernel_rfl

x64_check_shard chk5 := NativeCec.ds5 with enc5 on cecFdImg using cecFdMeta at 5
public theorem abiClean_ds5 : abiClean NativeCec.ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg NativeCec.ds5 = true := by
  t_kernel_rfl

x64_check_shard chk6 := NativeCec.ds6 with enc6 on cecFdImg using cecFdMeta at 6
public theorem abiClean_ds6 : abiClean NativeCec.ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg NativeCec.ds6 = true := by
  t_kernel_rfl

x64_check_shard chk7 := NativeCec.ds7 with enc7 on cecFdImg using cecFdMeta at 7
public theorem abiClean_ds7 : abiClean NativeCec.ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg NativeCec.ds7 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
