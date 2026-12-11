/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 5/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk20 := ds20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noLitAddr_ds20 : noLitAddrProg ds20 = true := by t_kernel_rfl

arm64_meta_shard sk21 := ds21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noLitAddr_ds21 : noLitAddrProg ds21 = true := by t_kernel_rfl

arm64_meta_shard sk22 := ds22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noLitAddr_ds22 : noLitAddrProg ds22 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
