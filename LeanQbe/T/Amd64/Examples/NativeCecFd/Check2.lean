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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 2/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk8 := NativeCec.ds8 with enc8 on cecFdImg using cecFdMeta at 8
public theorem abiClean_ds8 : abiClean NativeCec.ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg NativeCec.ds8 = true := by
  t_kernel_rfl

x64_check_shard chk9 := NativeCec.ds9 with enc9 on cecFdImg using cecFdMeta at 9
public theorem abiClean_ds9 : abiClean NativeCec.ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg NativeCec.ds9 = true := by
  t_kernel_rfl

x64_check_shard chk10 := NativeCec.ds10 with enc10 on cecFdImg using cecFdMeta at 10
public theorem abiClean_ds10 : abiClean NativeCec.ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg NativeCec.ds10 = true := by
  t_kernel_rfl

x64_check_shard chk11 := NativeCec.ds11 with enc11 on cecFdImg using cecFdMeta at 11
public theorem abiClean_ds11 : abiClean NativeCec.ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg NativeCec.ds11 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
