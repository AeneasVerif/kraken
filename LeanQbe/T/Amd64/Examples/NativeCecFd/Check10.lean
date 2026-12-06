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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc10
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc10
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 10/28 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk20 := NativeCec.ds20 with enc20 on cecFdImg using cecFdMeta at 20
public theorem abiClean_ds20 : abiClean NativeCec.ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg NativeCec.ds20 = true := by
  t_kernel_rfl

x64_check_shard chk21 := NativeCec.ds21 with enc21 on cecFdImg using cecFdMeta at 21
public theorem abiClean_ds21 : abiClean NativeCec.ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg NativeCec.ds21 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
