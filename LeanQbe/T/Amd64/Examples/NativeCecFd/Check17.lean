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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc17
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc17
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 17/28 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk34 := NativeCec.ds34 with enc34 on cecFdImg using cecFdMeta at 34
public theorem abiClean_ds34 : abiClean NativeCec.ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg NativeCec.ds34 = true := by
  t_kernel_rfl

x64_check_shard chk35 := NativeCec.ds35 with enc35 on cecFdImg using cecFdMeta at 35
public theorem abiClean_ds35 : abiClean NativeCec.ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg NativeCec.ds35 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
