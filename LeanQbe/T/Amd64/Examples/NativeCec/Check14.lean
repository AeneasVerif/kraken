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
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc14
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 14/16 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk48 := ds48 with enc48 on cecImg using cecMeta at 48
public theorem abiClean_ds48 : abiClean ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg ds48 = true := by t_kernel_rfl

x64_check_shard chk49 := ds49 with enc49 on cecImg using cecMeta at 49
public theorem abiClean_ds49 : abiClean ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg ds49 = true := by t_kernel_rfl

x64_check_shard chk50 := ds50 with enc50 on cecImg using cecMeta at 50
public theorem abiClean_ds50 : abiClean ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg ds50 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCec
