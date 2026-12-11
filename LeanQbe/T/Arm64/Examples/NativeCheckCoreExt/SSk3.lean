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
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 3/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk12 := ds12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noLitAddr_ds12 : noLitAddrProg ds12 = true := by t_kernel_rfl

arm64_meta_shard sk13 := ds13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noLitAddr_ds13 : noLitAddrProg ds13 = true := by t_kernel_rfl

arm64_meta_shard sk14 := ds14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noLitAddr_ds14 : noLitAddrProg ds14 = true := by t_kernel_rfl

arm64_meta_shard sk15 := ds15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noLitAddr_ds15 : noLitAddrProg ds15 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
