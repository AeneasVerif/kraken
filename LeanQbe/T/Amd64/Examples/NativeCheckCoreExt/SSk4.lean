/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` Shard 4/6 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard sk16 := ds16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg ds16 = true := by t_kernel_rfl

x64_sketch_shard sk17 := ds17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg ds17 = true := by t_kernel_rfl

x64_sketch_shard sk18 := ds18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg ds18 = true := by t_kernel_rfl

x64_sketch_shard sk19 := ds19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg ds19 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
