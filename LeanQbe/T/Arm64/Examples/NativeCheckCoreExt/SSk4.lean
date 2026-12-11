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
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 4/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk16 := ds16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noLitAddr_ds16 : noLitAddrProg ds16 = true := by t_kernel_rfl

arm64_meta_shard sk17 := ds17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noLitAddr_ds17 : noLitAddrProg ds17 = true := by t_kernel_rfl

arm64_meta_shard sk18 := ds18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noLitAddr_ds18 : noLitAddrProg ds18 = true := by t_kernel_rfl

arm64_meta_shard sk19 := ds19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noLitAddr_ds19 : noLitAddrProg ds19 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
