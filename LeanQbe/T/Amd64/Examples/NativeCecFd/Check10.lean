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
# Pass-3 Kernel Validation Shard 10/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk38 := NativeCec.ds38 with enc38 on cecFdImg using cecFdMeta at 38
public theorem abiClean_ds38 : abiClean NativeCec.ds38 = true := by t_kernel_rfl
public theorem noBareRel_ds38 : noBareRelLabelProg NativeCec.ds38 = true := by
  t_kernel_rfl

x64_check_shard chk39 := NativeCec.ds39 with enc39 on cecFdImg using cecFdMeta at 39
public theorem abiClean_ds39 : abiClean NativeCec.ds39 = true := by t_kernel_rfl
public theorem noBareRel_ds39 : noBareRelLabelProg NativeCec.ds39 = true := by
  t_kernel_rfl

x64_check_shard chk40 := NativeCec.ds40 with enc40 on cecFdImg using cecFdMeta at 40
public theorem abiClean_ds40 : abiClean NativeCec.ds40 = true := by t_kernel_rfl
public theorem noBareRel_ds40 : noBareRelLabelProg NativeCec.ds40 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
