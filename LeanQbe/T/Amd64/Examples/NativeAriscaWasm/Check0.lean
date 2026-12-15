/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 0/2 for Amd64 `NativeAriscaWasm` (`ds0..ds74`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk0 := ds0 with enc0
  on shippedAriscaImg using shippedAriscaMeta at 0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by
  t_kernel_rfl

x64_check_shard_local chk1 := ds1 with enc1
  on shippedAriscaImg using shippedAriscaMeta at 1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by
  t_kernel_rfl

x64_check_shard_local chk2 := ds2 with enc2
  on shippedAriscaImg using shippedAriscaMeta at 2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by
  t_kernel_rfl

x64_check_shard_local chk3 := ds3 with enc3
  on shippedAriscaImg using shippedAriscaMeta at 3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by
  t_kernel_rfl

x64_check_shard_local chk4 := ds4 with enc4
  on shippedAriscaImg using shippedAriscaMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by
  t_kernel_rfl

x64_check_shard_local chk5 := ds5 with enc5
  on shippedAriscaImg using shippedAriscaMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by
  t_kernel_rfl

x64_check_shard_local chk6 := ds6 with enc6
  on shippedAriscaImg using shippedAriscaMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg ds6 = true := by
  t_kernel_rfl

x64_check_shard_local chk7 := ds7 with enc7
  on shippedAriscaImg using shippedAriscaMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg ds7 = true := by
  t_kernel_rfl

x64_check_shard_local chk8 := ds8 with enc8
  on shippedAriscaImg using shippedAriscaMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by
  t_kernel_rfl

x64_check_shard_local chk9 := ds9 with enc9
  on shippedAriscaImg using shippedAriscaMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by
  t_kernel_rfl

x64_check_shard_local chk10 := ds10 with enc10
  on shippedAriscaImg using shippedAriscaMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by
  t_kernel_rfl

x64_check_shard_local chk11 := ds11 with enc11
  on shippedAriscaImg using shippedAriscaMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by
  t_kernel_rfl

x64_check_shard_local chk12 := ds12 with enc12
  on shippedAriscaImg using shippedAriscaMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg ds12 = true := by
  t_kernel_rfl

x64_check_shard_local chk13 := ds13 with enc13
  on shippedAriscaImg using shippedAriscaMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg ds13 = true := by
  t_kernel_rfl

x64_check_shard_local chk14 := ds14 with enc14
  on shippedAriscaImg using shippedAriscaMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg ds14 = true := by
  t_kernel_rfl

x64_check_shard_local chk15 := ds15 with enc15
  on shippedAriscaImg using shippedAriscaMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg ds15 = true := by
  t_kernel_rfl

x64_check_shard_local chk16 := ds16 with enc16
  on shippedAriscaImg using shippedAriscaMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg ds16 = true := by
  t_kernel_rfl

x64_check_shard_local chk17 := ds17 with enc17
  on shippedAriscaImg using shippedAriscaMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg ds17 = true := by
  t_kernel_rfl

x64_check_shard_local chk18 := ds18 with enc18
  on shippedAriscaImg using shippedAriscaMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg ds18 = true := by
  t_kernel_rfl

x64_check_shard_local chk19 := ds19 with enc19
  on shippedAriscaImg using shippedAriscaMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg ds19 = true := by
  t_kernel_rfl

x64_check_shard_local chk20 := ds20 with enc20
  on shippedAriscaImg using shippedAriscaMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg ds20 = true := by
  t_kernel_rfl

x64_check_shard_local chk21 := ds21 with enc21
  on shippedAriscaImg using shippedAriscaMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg ds21 = true := by
  t_kernel_rfl

x64_check_shard_local chk22 := ds22 with enc22
  on shippedAriscaImg using shippedAriscaMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg ds22 = true := by
  t_kernel_rfl

x64_check_shard_local chk23 := ds23 with enc23
  on shippedAriscaImg using shippedAriscaMeta at 23
public theorem abiClean_ds23 : abiClean ds23 = true := by t_kernel_rfl
public theorem noBareRel_ds23 : noBareRelLabelProg ds23 = true := by
  t_kernel_rfl

x64_check_shard_local chk24 := ds24 with enc24
  on shippedAriscaImg using shippedAriscaMeta at 24
public theorem abiClean_ds24 : abiClean ds24 = true := by t_kernel_rfl
public theorem noBareRel_ds24 : noBareRelLabelProg ds24 = true := by
  t_kernel_rfl

x64_check_shard_local chk25 := ds25 with enc25
  on shippedAriscaImg using shippedAriscaMeta at 25
public theorem abiClean_ds25 : abiClean ds25 = true := by t_kernel_rfl
public theorem noBareRel_ds25 : noBareRelLabelProg ds25 = true := by
  t_kernel_rfl

x64_check_shard_local chk26 := ds26 with enc26
  on shippedAriscaImg using shippedAriscaMeta at 26
public theorem abiClean_ds26 : abiClean ds26 = true := by t_kernel_rfl
public theorem noBareRel_ds26 : noBareRelLabelProg ds26 = true := by
  t_kernel_rfl

x64_check_shard_local chk27 := ds27 with enc27
  on shippedAriscaImg using shippedAriscaMeta at 27
public theorem abiClean_ds27 : abiClean ds27 = true := by t_kernel_rfl
public theorem noBareRel_ds27 : noBareRelLabelProg ds27 = true := by
  t_kernel_rfl

x64_check_shard_local chk28 := ds28 with enc28
  on shippedAriscaImg using shippedAriscaMeta at 28
public theorem abiClean_ds28 : abiClean ds28 = true := by t_kernel_rfl
public theorem noBareRel_ds28 : noBareRelLabelProg ds28 = true := by
  t_kernel_rfl

x64_check_shard_local chk29 := ds29 with enc29
  on shippedAriscaImg using shippedAriscaMeta at 29
public theorem abiClean_ds29 : abiClean ds29 = true := by t_kernel_rfl
public theorem noBareRel_ds29 : noBareRelLabelProg ds29 = true := by
  t_kernel_rfl

x64_check_shard_local chk30 := ds30 with enc30
  on shippedAriscaImg using shippedAriscaMeta at 30
public theorem abiClean_ds30 : abiClean ds30 = true := by t_kernel_rfl
public theorem noBareRel_ds30 : noBareRelLabelProg ds30 = true := by
  t_kernel_rfl

x64_check_shard_local chk31 := ds31 with enc31
  on shippedAriscaImg using shippedAriscaMeta at 31
public theorem abiClean_ds31 : abiClean ds31 = true := by t_kernel_rfl
public theorem noBareRel_ds31 : noBareRelLabelProg ds31 = true := by
  t_kernel_rfl

x64_check_shard_local chk32 := ds32 with enc32
  on shippedAriscaImg using shippedAriscaMeta at 32
public theorem abiClean_ds32 : abiClean ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg ds32 = true := by
  t_kernel_rfl

x64_check_shard_local chk33 := ds33 with enc33
  on shippedAriscaImg using shippedAriscaMeta at 33
public theorem abiClean_ds33 : abiClean ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg ds33 = true := by
  t_kernel_rfl

x64_check_shard_local chk34 := ds34 with enc34
  on shippedAriscaImg using shippedAriscaMeta at 34
public theorem abiClean_ds34 : abiClean ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg ds34 = true := by
  t_kernel_rfl

x64_check_shard_local chk35 := ds35 with enc35
  on shippedAriscaImg using shippedAriscaMeta at 35
public theorem abiClean_ds35 : abiClean ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg ds35 = true := by
  t_kernel_rfl

x64_check_shard_local chk36 := ds36 with enc36
  on shippedAriscaImg using shippedAriscaMeta at 36
public theorem abiClean_ds36 : abiClean ds36 = true := by t_kernel_rfl
public theorem noBareRel_ds36 : noBareRelLabelProg ds36 = true := by
  t_kernel_rfl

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

x64_check_shard_local chk54 := ds54 with enc54
  on shippedAriscaImg using shippedAriscaMeta at 54
public theorem abiClean_ds54 : abiClean ds54 = true := by t_kernel_rfl
public theorem noBareRel_ds54 : noBareRelLabelProg ds54 = true := by
  t_kernel_rfl

x64_check_shard_local chk55 := ds55 with enc55
  on shippedAriscaImg using shippedAriscaMeta at 55
public theorem abiClean_ds55 : abiClean ds55 = true := by t_kernel_rfl
public theorem noBareRel_ds55 : noBareRelLabelProg ds55 = true := by
  t_kernel_rfl

x64_check_shard_local chk56 := ds56 with enc56
  on shippedAriscaImg using shippedAriscaMeta at 56
public theorem abiClean_ds56 : abiClean ds56 = true := by t_kernel_rfl
public theorem noBareRel_ds56 : noBareRelLabelProg ds56 = true := by
  t_kernel_rfl

x64_check_shard_local chk57 := ds57 with enc57
  on shippedAriscaImg using shippedAriscaMeta at 57
public theorem abiClean_ds57 : abiClean ds57 = true := by t_kernel_rfl
public theorem noBareRel_ds57 : noBareRelLabelProg ds57 = true := by
  t_kernel_rfl

x64_check_shard_local chk58 := ds58 with enc58
  on shippedAriscaImg using shippedAriscaMeta at 58
public theorem abiClean_ds58 : abiClean ds58 = true := by t_kernel_rfl
public theorem noBareRel_ds58 : noBareRelLabelProg ds58 = true := by
  t_kernel_rfl

x64_check_shard_local chk59 := ds59 with enc59
  on shippedAriscaImg using shippedAriscaMeta at 59
public theorem abiClean_ds59 : abiClean ds59 = true := by t_kernel_rfl
public theorem noBareRel_ds59 : noBareRelLabelProg ds59 = true := by
  t_kernel_rfl

x64_check_shard_local chk60 := ds60 with enc60
  on shippedAriscaImg using shippedAriscaMeta at 60
public theorem abiClean_ds60 : abiClean ds60 = true := by t_kernel_rfl
public theorem noBareRel_ds60 : noBareRelLabelProg ds60 = true := by
  t_kernel_rfl

x64_check_shard_local chk61 := ds61 with enc61
  on shippedAriscaImg using shippedAriscaMeta at 61
public theorem abiClean_ds61 : abiClean ds61 = true := by t_kernel_rfl
public theorem noBareRel_ds61 : noBareRelLabelProg ds61 = true := by
  t_kernel_rfl

x64_check_shard_local chk62 := ds62 with enc62
  on shippedAriscaImg using shippedAriscaMeta at 62
public theorem abiClean_ds62 : abiClean ds62 = true := by t_kernel_rfl
public theorem noBareRel_ds62 : noBareRelLabelProg ds62 = true := by
  t_kernel_rfl

x64_check_shard_local chk63 := ds63 with enc63
  on shippedAriscaImg using shippedAriscaMeta at 63
public theorem abiClean_ds63 : abiClean ds63 = true := by t_kernel_rfl
public theorem noBareRel_ds63 : noBareRelLabelProg ds63 = true := by
  t_kernel_rfl

x64_check_shard_local chk64 := ds64 with enc64
  on shippedAriscaImg using shippedAriscaMeta at 64
public theorem abiClean_ds64 : abiClean ds64 = true := by t_kernel_rfl
public theorem noBareRel_ds64 : noBareRelLabelProg ds64 = true := by
  t_kernel_rfl

x64_check_shard_local chk65 := ds65 with enc65
  on shippedAriscaImg using shippedAriscaMeta at 65
public theorem abiClean_ds65 : abiClean ds65 = true := by t_kernel_rfl
public theorem noBareRel_ds65 : noBareRelLabelProg ds65 = true := by
  t_kernel_rfl

x64_check_shard_local chk66 := ds66 with enc66
  on shippedAriscaImg using shippedAriscaMeta at 66
public theorem abiClean_ds66 : abiClean ds66 = true := by t_kernel_rfl
public theorem noBareRel_ds66 : noBareRelLabelProg ds66 = true := by
  t_kernel_rfl

x64_check_shard_local chk67 := ds67 with enc67
  on shippedAriscaImg using shippedAriscaMeta at 67
public theorem abiClean_ds67 : abiClean ds67 = true := by t_kernel_rfl
public theorem noBareRel_ds67 : noBareRelLabelProg ds67 = true := by
  t_kernel_rfl

x64_check_shard_local chk68 := ds68 with enc68
  on shippedAriscaImg using shippedAriscaMeta at 68
public theorem abiClean_ds68 : abiClean ds68 = true := by t_kernel_rfl
public theorem noBareRel_ds68 : noBareRelLabelProg ds68 = true := by
  t_kernel_rfl

x64_check_shard_local chk69 := ds69 with enc69
  on shippedAriscaImg using shippedAriscaMeta at 69
public theorem abiClean_ds69 : abiClean ds69 = true := by t_kernel_rfl
public theorem noBareRel_ds69 : noBareRelLabelProg ds69 = true := by
  t_kernel_rfl

x64_check_shard_local chk70 := ds70 with enc70
  on shippedAriscaImg using shippedAriscaMeta at 70
public theorem abiClean_ds70 : abiClean ds70 = true := by t_kernel_rfl
public theorem noBareRel_ds70 : noBareRelLabelProg ds70 = true := by
  t_kernel_rfl

x64_check_shard_local chk71 := ds71 with enc71
  on shippedAriscaImg using shippedAriscaMeta at 71
public theorem abiClean_ds71 : abiClean ds71 = true := by t_kernel_rfl
public theorem noBareRel_ds71 : noBareRelLabelProg ds71 = true := by
  t_kernel_rfl

x64_check_shard_local chk72 := ds72 with enc72
  on shippedAriscaImg using shippedAriscaMeta at 72
public theorem abiClean_ds72 : abiClean ds72 = true := by t_kernel_rfl
public theorem noBareRel_ds72 : noBareRelLabelProg ds72 = true := by
  t_kernel_rfl

x64_check_shard_local chk73 := ds73 with enc73
  on shippedAriscaImg using shippedAriscaMeta at 73
public theorem abiClean_ds73 : abiClean ds73 = true := by t_kernel_rfl
public theorem noBareRel_ds73 : noBareRelLabelProg ds73 = true := by
  t_kernel_rfl

x64_check_shard_local chk74 := ds74 with enc74
  on shippedAriscaImg using shippedAriscaMeta at 74
public theorem abiClean_ds74 : abiClean ds74 = true := by t_kernel_rfl
public theorem noBareRel_ds74 : noBareRelLabelProg ds74 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
