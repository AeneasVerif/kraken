/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta

/-!
# Pass-2 Encode Shards (`enc0..enc55`) for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc0 := NativeCec.ds0 from cecFdMeta at 0
arm64_encode_shard enc1 := NativeCec.ds1 from cecFdMeta at 1
arm64_encode_shard enc2 := NativeCec.ds2 from cecFdMeta at 2
arm64_encode_shard enc3 := NativeCec.ds3 from cecFdMeta at 3
arm64_encode_shard enc4 := NativeCec.ds4 from cecFdMeta at 4
arm64_encode_shard enc5 := NativeCec.ds5 from cecFdMeta at 5
arm64_encode_shard enc6 := NativeCec.ds6 from cecFdMeta at 6
arm64_encode_shard enc7 := NativeCec.ds7 from cecFdMeta at 7
arm64_encode_shard enc8 := NativeCec.ds8 from cecFdMeta at 8
arm64_encode_shard enc9 := NativeCec.ds9 from cecFdMeta at 9
arm64_encode_shard enc10 := NativeCec.ds10 from cecFdMeta at 10
arm64_encode_shard enc11 := NativeCec.ds11 from cecFdMeta at 11
arm64_encode_shard enc12 := NativeCec.ds12 from cecFdMeta at 12
arm64_encode_shard enc13 := NativeCec.ds13 from cecFdMeta at 13
arm64_encode_shard enc14 := NativeCec.ds14 from cecFdMeta at 14
arm64_encode_shard enc15 := NativeCec.ds15 from cecFdMeta at 15
arm64_encode_shard enc16 := NativeCec.ds16 from cecFdMeta at 16
arm64_encode_shard enc17 := NativeCec.ds17 from cecFdMeta at 17
arm64_encode_shard enc18 := NativeCec.ds18 from cecFdMeta at 18
arm64_encode_shard enc19 := NativeCec.ds19 from cecFdMeta at 19
arm64_encode_shard enc20 := NativeCec.ds20 from cecFdMeta at 20
arm64_encode_shard enc21 := NativeCec.ds21 from cecFdMeta at 21
arm64_encode_shard enc22 := NativeCec.ds22 from cecFdMeta at 22
arm64_encode_shard enc23 := NativeCec.ds23 from cecFdMeta at 23
arm64_encode_shard enc24 := NativeCec.ds24 from cecFdMeta at 24
arm64_encode_shard enc25 := NativeCec.ds25 from cecFdMeta at 25
arm64_encode_shard enc26 := NativeCec.ds26 from cecFdMeta at 26
arm64_encode_shard enc27 := NativeCec.ds27 from cecFdMeta at 27
arm64_encode_shard enc28 := NativeCec.ds28 from cecFdMeta at 28
arm64_encode_shard enc29 := NativeCec.ds29 from cecFdMeta at 29
arm64_encode_shard enc30 := NativeCec.ds30 from cecFdMeta at 30
arm64_encode_shard enc31 := NativeCec.ds31 from cecFdMeta at 31
arm64_encode_shard enc32 := NativeCec.ds32 from cecFdMeta at 32
arm64_encode_shard enc33 := NativeCec.ds33 from cecFdMeta at 33
arm64_encode_shard enc34 := NativeCec.ds34 from cecFdMeta at 34
arm64_encode_shard enc35 := NativeCec.ds35 from cecFdMeta at 35
arm64_encode_shard enc36 := NativeCec.ds36 from cecFdMeta at 36
arm64_encode_shard enc37 := NativeCec.ds37 from cecFdMeta at 37
arm64_encode_shard enc38 := NativeCec.ds38 from cecFdMeta at 38
arm64_encode_shard enc39 := NativeCec.ds39 from cecFdMeta at 39
arm64_encode_shard enc40 := NativeCec.ds40 from cecFdMeta at 40
arm64_encode_shard enc41 := NativeCec.ds41 from cecFdMeta at 41
arm64_encode_shard enc42 := NativeCec.ds42 from cecFdMeta at 42
arm64_encode_shard enc43 := NativeCec.ds43 from cecFdMeta at 43
arm64_encode_shard enc44 := NativeCec.ds44 from cecFdMeta at 44
arm64_encode_shard enc45 := NativeCec.ds45 from cecFdMeta at 45
arm64_encode_shard enc46 := NativeCec.ds46 from cecFdMeta at 46
arm64_encode_shard enc47 := NativeCec.ds47 from cecFdMeta at 47
arm64_encode_shard enc48 := NativeCec.ds48 from cecFdMeta at 48
arm64_encode_shard enc49 := NativeCec.ds49 from cecFdMeta at 49
arm64_encode_shard enc50 := NativeCec.ds50 from cecFdMeta at 50
arm64_encode_shard enc51 := NativeCec.ds51 from cecFdMeta at 51
arm64_encode_shard enc52 := NativeCec.ds52 from cecFdMeta at 52
arm64_encode_shard enc53 := NativeCec.ds53 from cecFdMeta at 53
arm64_encode_shard enc54 := ds54 from cecFdMeta at 54
arm64_encode_shard enc55 := ds55 from cecFdMeta at 55

end LeanQbe.T.Arm64.Examples.NativeCecFd
