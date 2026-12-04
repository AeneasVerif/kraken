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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc8
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc8
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 8/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk32 := NativeCec.ds32 with enc32 on cecFdImg using cecFdMeta at 32
public theorem abiClean_ds32 : abiClean NativeCec.ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg NativeCec.ds32 = true := by
  t_kernel_rfl

x64_check_shard chk33 := NativeCec.ds33 with enc33 on cecFdImg using cecFdMeta at 33
public theorem abiClean_ds33 : abiClean NativeCec.ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg NativeCec.ds33 = true := by
  t_kernel_rfl

x64_check_shard chk34 := NativeCec.ds34 with enc34 on cecFdImg using cecFdMeta at 34
public theorem abiClean_ds34 : abiClean NativeCec.ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg NativeCec.ds34 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
