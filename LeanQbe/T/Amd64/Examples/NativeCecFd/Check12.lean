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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc12
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc12
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 12/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk44 := NativeCec.ds44 with enc44 on cecFdImg using cecFdMeta at 44
public theorem abiClean_ds44 : abiClean NativeCec.ds44 = true := by t_kernel_rfl
public theorem noBareRel_ds44 : noBareRelLabelProg NativeCec.ds44 = true := by
  t_kernel_rfl

x64_check_shard chk45 := NativeCec.ds45 with enc45 on cecFdImg using cecFdMeta at 45
public theorem abiClean_ds45 : abiClean NativeCec.ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg NativeCec.ds45 = true := by
  t_kernel_rfl

x64_check_shard chk46 := NativeCec.ds46 with enc46 on cecFdImg using cecFdMeta at 46
public theorem abiClean_ds46 : abiClean NativeCec.ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg NativeCec.ds46 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
