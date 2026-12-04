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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc11
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc11
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 11/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk41 := NativeCec.ds41 with enc41 on cecFdImg using cecFdMeta at 41
public theorem abiClean_ds41 : abiClean NativeCec.ds41 = true := by t_kernel_rfl
public theorem noBareRel_ds41 : noBareRelLabelProg NativeCec.ds41 = true := by
  t_kernel_rfl

x64_check_shard chk42 := NativeCec.ds42 with enc42 on cecFdImg using cecFdMeta at 42
public theorem abiClean_ds42 : abiClean NativeCec.ds42 = true := by t_kernel_rfl
public theorem noBareRel_ds42 : noBareRelLabelProg NativeCec.ds42 = true := by
  t_kernel_rfl

x64_check_shard chk43 := NativeCec.ds43 with enc43 on cecFdImg using cecFdMeta at 43
public theorem abiClean_ds43 : abiClean NativeCec.ds43 = true := by t_kernel_rfl
public theorem noBareRel_ds43 : noBareRelLabelProg NativeCec.ds43 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
