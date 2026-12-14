/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 2/8 for Amd64 `NativeAriscaWasm` (`ds37..ds53`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk37 := ds37 with enc37
  on shippedAriscaImg using shippedAriscaMeta at 37
public theorem abiClean_ds37 : abiClean ds37 = true := by t_kernel_rfl
public theorem noBareRel_ds37 : noBareRelLabelProg ds37 = true := by
  t_kernel_rfl

x64_check_shard_local chk38 := ds38 with enc38
  on shippedAriscaImg using shippedAriscaMeta at 38
public theorem abiClean_ds38 : abiClean ds38 = true := by t_kernel_rfl
public theorem noBareRel_ds38 : noBareRelLabelProg ds38 = true := by
  t_kernel_rfl

x64_check_shard_local chk39 := ds39 with enc39
  on shippedAriscaImg using shippedAriscaMeta at 39
public theorem abiClean_ds39 : abiClean ds39 = true := by t_kernel_rfl
public theorem noBareRel_ds39 : noBareRelLabelProg ds39 = true := by
  t_kernel_rfl

x64_check_shard_local chk40 := ds40 with enc40
  on shippedAriscaImg using shippedAriscaMeta at 40
public theorem abiClean_ds40 : abiClean ds40 = true := by t_kernel_rfl
public theorem noBareRel_ds40 : noBareRelLabelProg ds40 = true := by
  t_kernel_rfl

x64_check_shard_local chk41 := ds41 with enc41
  on shippedAriscaImg using shippedAriscaMeta at 41
public theorem abiClean_ds41 : abiClean ds41 = true := by t_kernel_rfl
public theorem noBareRel_ds41 : noBareRelLabelProg ds41 = true := by
  t_kernel_rfl

x64_check_shard_local chk42 := ds42 with enc42
  on shippedAriscaImg using shippedAriscaMeta at 42
public theorem abiClean_ds42 : abiClean ds42 = true := by t_kernel_rfl
public theorem noBareRel_ds42 : noBareRelLabelProg ds42 = true := by
  t_kernel_rfl

x64_check_shard_local chk43 := ds43 with enc43
  on shippedAriscaImg using shippedAriscaMeta at 43
public theorem abiClean_ds43 : abiClean ds43 = true := by t_kernel_rfl
public theorem noBareRel_ds43 : noBareRelLabelProg ds43 = true := by
  t_kernel_rfl

x64_check_shard_local chk44 := ds44 with enc44
  on shippedAriscaImg using shippedAriscaMeta at 44
public theorem abiClean_ds44 : abiClean ds44 = true := by t_kernel_rfl
public theorem noBareRel_ds44 : noBareRelLabelProg ds44 = true := by
  t_kernel_rfl

x64_check_shard_local chk45 := ds45 with enc45
  on shippedAriscaImg using shippedAriscaMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg ds45 = true := by
  t_kernel_rfl

x64_check_shard_local chk46 := ds46 with enc46
  on shippedAriscaImg using shippedAriscaMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg ds46 = true := by
  t_kernel_rfl

x64_check_shard_local chk47 := ds47 with enc47
  on shippedAriscaImg using shippedAriscaMeta at 47
public theorem abiClean_ds47 : abiClean ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg ds47 = true := by
  t_kernel_rfl

x64_check_shard_local chk48 := ds48 with enc48
  on shippedAriscaImg using shippedAriscaMeta at 48
public theorem abiClean_ds48 : abiClean ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg ds48 = true := by
  t_kernel_rfl

x64_check_shard_local chk49 := ds49 with enc49
  on shippedAriscaImg using shippedAriscaMeta at 49
public theorem abiClean_ds49 : abiClean ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg ds49 = true := by
  t_kernel_rfl

x64_check_shard_local chk50 := ds50 with enc50
  on shippedAriscaImg using shippedAriscaMeta at 50
public theorem abiClean_ds50 : abiClean ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg ds50 = true := by
  t_kernel_rfl

x64_check_shard_local chk51 := ds51 with enc51
  on shippedAriscaImg using shippedAriscaMeta at 51
public theorem abiClean_ds51 : abiClean ds51 = true := by t_kernel_rfl
public theorem noBareRel_ds51 : noBareRelLabelProg ds51 = true := by
  t_kernel_rfl

x64_check_shard_local chk52 := ds52 with enc52
  on shippedAriscaImg using shippedAriscaMeta at 52
public theorem abiClean_ds52 : abiClean ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg ds52 = true := by
  t_kernel_rfl

x64_check_shard_local chk53 := ds53 with enc53
  on shippedAriscaImg using shippedAriscaMeta at 53
public theorem abiClean_ds53 : abiClean ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg ds53 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
