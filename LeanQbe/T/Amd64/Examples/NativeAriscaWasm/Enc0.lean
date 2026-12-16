/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 0/2 for Amd64 `NativeAriscaWasm` (`ds0..ds74`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from shippedAriscaMeta at 0
x64_encode_shard enc1 := ds1 from shippedAriscaMeta at 1
x64_encode_shard enc2 := ds2 from shippedAriscaMeta at 2
x64_encode_shard enc3 := ds3 from shippedAriscaMeta at 3
x64_encode_shard enc4 := ds4 from shippedAriscaMeta at 4
x64_encode_shard enc5 := ds5 from shippedAriscaMeta at 5
x64_encode_shard enc6 := ds6 from shippedAriscaMeta at 6
x64_encode_shard enc7 := ds7 from shippedAriscaMeta at 7
x64_encode_shard enc8 := ds8 from shippedAriscaMeta at 8
x64_encode_shard enc9 := ds9 from shippedAriscaMeta at 9
x64_encode_shard enc10 := ds10 from shippedAriscaMeta at 10
x64_encode_shard enc11 := ds11 from shippedAriscaMeta at 11
x64_encode_shard enc12 := ds12 from shippedAriscaMeta at 12
x64_encode_shard enc13 := ds13 from shippedAriscaMeta at 13
x64_encode_shard enc14 := ds14 from shippedAriscaMeta at 14
x64_encode_shard enc15 := ds15 from shippedAriscaMeta at 15
x64_encode_shard enc16 := ds16 from shippedAriscaMeta at 16
x64_encode_shard enc17 := ds17 from shippedAriscaMeta at 17
x64_encode_shard enc18 := ds18 from shippedAriscaMeta at 18
x64_encode_shard enc19 := ds19 from shippedAriscaMeta at 19
x64_encode_shard enc20 := ds20 from shippedAriscaMeta at 20
x64_encode_shard enc21 := ds21 from shippedAriscaMeta at 21
x64_encode_shard enc22 := ds22 from shippedAriscaMeta at 22
x64_encode_shard enc23 := ds23 from shippedAriscaMeta at 23
x64_encode_shard enc24 := ds24 from shippedAriscaMeta at 24
x64_encode_shard enc25 := ds25 from shippedAriscaMeta at 25
x64_encode_shard enc26 := ds26 from shippedAriscaMeta at 26
x64_encode_shard enc27 := ds27 from shippedAriscaMeta at 27
x64_encode_shard enc28 := ds28 from shippedAriscaMeta at 28
x64_encode_shard enc29 := ds29 from shippedAriscaMeta at 29
x64_encode_shard enc30 := ds30 from shippedAriscaMeta at 30
x64_encode_shard enc31 := ds31 from shippedAriscaMeta at 31
x64_encode_shard enc32 := ds32 from shippedAriscaMeta at 32
x64_encode_shard enc33 := ds33 from shippedAriscaMeta at 33
x64_encode_shard enc34 := ds34 from shippedAriscaMeta at 34
x64_encode_shard enc35 := ds35 from shippedAriscaMeta at 35
x64_encode_shard enc36 := ds36 from shippedAriscaMeta at 36
x64_encode_shard enc37 := ds37 from shippedAriscaMeta at 37
x64_encode_shard enc38 := ds38 from shippedAriscaMeta at 38
x64_encode_shard enc39 := ds39 from shippedAriscaMeta at 39
x64_encode_shard enc40 := ds40 from shippedAriscaMeta at 40
x64_encode_shard enc41 := ds41 from shippedAriscaMeta at 41
x64_encode_shard enc42 := ds42 from shippedAriscaMeta at 42
x64_encode_shard enc43 := ds43 from shippedAriscaMeta at 43
x64_encode_shard enc44 := ds44 from shippedAriscaMeta at 44
x64_encode_shard enc45 := ds45 from shippedAriscaMeta at 45
x64_encode_shard enc46 := ds46 from shippedAriscaMeta at 46
x64_encode_shard enc47 := ds47 from shippedAriscaMeta at 47
x64_encode_shard enc48 := ds48 from shippedAriscaMeta at 48
x64_encode_shard enc49 := ds49 from shippedAriscaMeta at 49
x64_encode_shard enc50 := ds50 from shippedAriscaMeta at 50
x64_encode_shard enc51 := ds51 from shippedAriscaMeta at 51
x64_encode_shard enc52 := ds52 from shippedAriscaMeta at 52
x64_encode_shard enc53 := ds53 from shippedAriscaMeta at 53
x64_encode_shard enc54 := ds54 from shippedAriscaMeta at 54
x64_encode_shard enc55 := ds55 from shippedAriscaMeta at 55
x64_encode_shard enc56 := ds56 from shippedAriscaMeta at 56
x64_encode_shard enc57 := ds57 from shippedAriscaMeta at 57
x64_encode_shard enc58 := ds58 from shippedAriscaMeta at 58
x64_encode_shard enc59 := ds59 from shippedAriscaMeta at 59
x64_encode_shard enc60 := ds60 from shippedAriscaMeta at 60
x64_encode_shard enc61 := ds61 from shippedAriscaMeta at 61
x64_encode_shard enc62 := ds62 from shippedAriscaMeta at 62
x64_encode_shard enc63 := ds63 from shippedAriscaMeta at 63
x64_encode_shard enc64 := ds64 from shippedAriscaMeta at 64
x64_encode_shard enc65 := ds65 from shippedAriscaMeta at 65
x64_encode_shard enc66 := ds66 from shippedAriscaMeta at 66
x64_encode_shard enc67 := ds67 from shippedAriscaMeta at 67
x64_encode_shard enc68 := ds68 from shippedAriscaMeta at 68
x64_encode_shard enc69 := ds69 from shippedAriscaMeta at 69
x64_encode_shard enc70 := ds70 from shippedAriscaMeta at 70
x64_encode_shard enc71 := ds71 from shippedAriscaMeta at 71
x64_encode_shard enc72 := ds72 from shippedAriscaMeta at 72
x64_encode_shard enc73 := ds73 from shippedAriscaMeta at 73
x64_encode_shard enc74 := ds74 from shippedAriscaMeta at 74

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
