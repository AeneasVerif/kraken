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
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 1/16 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk4 := ds4 with enc4 on cecImg using cecMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl

x64_check_shard chk5 := ds5 with enc5 on cecImg using cecMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

x64_check_shard chk6 := ds6 with enc6 on cecImg using cecMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg ds6 = true := by t_kernel_rfl

x64_check_shard chk7 := ds7 with enc7 on cecImg using cecMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg ds7 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCec
