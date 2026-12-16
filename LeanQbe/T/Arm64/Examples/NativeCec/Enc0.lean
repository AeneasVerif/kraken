/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta

/-!
# Pass-2 Encode Shards (`enc0..enc53`) for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc0 := ds0 from cecMeta at 0
arm64_encode_shard enc1 := ds1 from cecMeta at 1
arm64_encode_shard enc2 := ds2 from cecMeta at 2
arm64_encode_shard enc3 := ds3 from cecMeta at 3
arm64_encode_shard enc4 := ds4 from cecMeta at 4
arm64_encode_shard enc5 := ds5 from cecMeta at 5
arm64_encode_shard enc6 := ds6 from cecMeta at 6
arm64_encode_shard enc7 := ds7 from cecMeta at 7
arm64_encode_shard enc8 := ds8 from cecMeta at 8
arm64_encode_shard enc9 := ds9 from cecMeta at 9
arm64_encode_shard enc10 := ds10 from cecMeta at 10
arm64_encode_shard enc11 := ds11 from cecMeta at 11
arm64_encode_shard enc12 := ds12 from cecMeta at 12
arm64_encode_shard enc13 := ds13 from cecMeta at 13
arm64_encode_shard enc14 := ds14 from cecMeta at 14
arm64_encode_shard enc15 := ds15 from cecMeta at 15
arm64_encode_shard enc16 := ds16 from cecMeta at 16
arm64_encode_shard enc17 := ds17 from cecMeta at 17
arm64_encode_shard enc18 := ds18 from cecMeta at 18
arm64_encode_shard enc19 := ds19 from cecMeta at 19
arm64_encode_shard enc20 := ds20 from cecMeta at 20
arm64_encode_shard enc21 := ds21 from cecMeta at 21
arm64_encode_shard enc22 := ds22 from cecMeta at 22
arm64_encode_shard enc23 := ds23 from cecMeta at 23
arm64_encode_shard enc24 := ds24 from cecMeta at 24
arm64_encode_shard enc25 := ds25 from cecMeta at 25
arm64_encode_shard enc26 := ds26 from cecMeta at 26
arm64_encode_shard enc27 := ds27 from cecMeta at 27
arm64_encode_shard enc28 := ds28 from cecMeta at 28
arm64_encode_shard enc29 := ds29 from cecMeta at 29
arm64_encode_shard enc30 := ds30 from cecMeta at 30
arm64_encode_shard enc31 := ds31 from cecMeta at 31
arm64_encode_shard enc32 := ds32 from cecMeta at 32
arm64_encode_shard enc33 := ds33 from cecMeta at 33
arm64_encode_shard enc34 := ds34 from cecMeta at 34
arm64_encode_shard enc35 := ds35 from cecMeta at 35
arm64_encode_shard enc36 := ds36 from cecMeta at 36
arm64_encode_shard enc37 := ds37 from cecMeta at 37
arm64_encode_shard enc38 := ds38 from cecMeta at 38
arm64_encode_shard enc39 := ds39 from cecMeta at 39
arm64_encode_shard enc40 := ds40 from cecMeta at 40
arm64_encode_shard enc41 := ds41 from cecMeta at 41
arm64_encode_shard enc42 := ds42 from cecMeta at 42
arm64_encode_shard enc43 := ds43 from cecMeta at 43
arm64_encode_shard enc44 := ds44 from cecMeta at 44
arm64_encode_shard enc45 := ds45 from cecMeta at 45
arm64_encode_shard enc46 := ds46 from cecMeta at 46
arm64_encode_shard enc47 := ds47 from cecMeta at 47
arm64_encode_shard enc48 := ds48 from cecMeta at 48
arm64_encode_shard enc49 := ds49 from cecMeta at 49
arm64_encode_shard enc50 := ds50 from cecMeta at 50
arm64_encode_shard enc51 := ds51 from cecMeta at 51
arm64_encode_shard enc52 := ds52 from cecMeta at 52
arm64_encode_shard enc53 := ds53 from cecMeta at 53

end LeanQbe.T.Arm64.Examples.NativeCec
