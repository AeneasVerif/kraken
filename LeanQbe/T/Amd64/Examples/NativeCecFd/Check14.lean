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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc14
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 14/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk50 := NativeCec.ds50 with enc50 on cecFdImg using cecFdMeta at 50
public theorem abiClean_ds50 : abiClean NativeCec.ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg NativeCec.ds50 = true := by
  t_kernel_rfl

x64_check_shard chk51 := NativeCec.ds51 with enc51 on cecFdImg using cecFdMeta at 51
public theorem abiClean_ds51 : abiClean NativeCec.ds51 = true := by t_kernel_rfl
public theorem noBareRel_ds51 : noBareRelLabelProg NativeCec.ds51 = true := by
  t_kernel_rfl

x64_check_shard chk52 := NativeCec.ds52 with enc52 on cecFdImg using cecFdMeta at 52
public theorem abiClean_ds52 : abiClean NativeCec.ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg NativeCec.ds52 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
