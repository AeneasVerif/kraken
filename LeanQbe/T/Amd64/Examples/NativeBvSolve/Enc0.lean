/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta

/-!
# Pass-2 Encode Shard (`enc0..enc53`) for Amd64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeBvSolve

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := NativeCec.ds0 from bvSolveMeta at 0
x64_encode_shard enc1 := NativeCec.ds1 from bvSolveMeta at 1
x64_encode_shard enc2 := NativeCec.ds2 from bvSolveMeta at 2
x64_encode_shard enc3 := NativeCec.ds3 from bvSolveMeta at 3
x64_encode_shard enc4 := NativeCec.ds4 from bvSolveMeta at 4
x64_encode_shard enc5 := NativeCec.ds5 from bvSolveMeta at 5
x64_encode_shard enc6 := NativeCec.ds6 from bvSolveMeta at 6
x64_encode_shard enc7 := NativeCec.ds7 from bvSolveMeta at 7
x64_encode_shard enc8 := NativeCec.ds8 from bvSolveMeta at 8
x64_encode_shard enc9 := NativeCec.ds9 from bvSolveMeta at 9
x64_encode_shard enc10 := NativeCec.ds10 from bvSolveMeta at 10
x64_encode_shard enc11 := NativeCec.ds11 from bvSolveMeta at 11
x64_encode_shard enc12 := NativeCec.ds12 from bvSolveMeta at 12
x64_encode_shard enc13 := NativeCec.ds13 from bvSolveMeta at 13
x64_encode_shard enc14 := NativeCec.ds14 from bvSolveMeta at 14
x64_encode_shard enc15 := NativeCec.ds15 from bvSolveMeta at 15
x64_encode_shard enc16 := NativeCec.ds16 from bvSolveMeta at 16
x64_encode_shard enc17 := NativeCec.ds17 from bvSolveMeta at 17
x64_encode_shard enc18 := NativeCec.ds18 from bvSolveMeta at 18
x64_encode_shard enc19 := NativeCec.ds19 from bvSolveMeta at 19
x64_encode_shard enc20 := NativeCec.ds20 from bvSolveMeta at 20
x64_encode_shard enc21 := NativeCec.ds21 from bvSolveMeta at 21
x64_encode_shard enc22 := NativeCec.ds22 from bvSolveMeta at 22
x64_encode_shard enc23 := NativeCec.ds23 from bvSolveMeta at 23
x64_encode_shard enc24 := NativeCec.ds24 from bvSolveMeta at 24
x64_encode_shard enc25 := NativeCec.ds25 from bvSolveMeta at 25
x64_encode_shard enc26 := NativeCec.ds26 from bvSolveMeta at 26
x64_encode_shard enc27 := NativeCec.ds27 from bvSolveMeta at 27
x64_encode_shard enc28 := NativeCec.ds28 from bvSolveMeta at 28
x64_encode_shard enc29 := NativeCec.ds29 from bvSolveMeta at 29
x64_encode_shard enc30 := NativeCec.ds30 from bvSolveMeta at 30
x64_encode_shard enc31 := NativeCec.ds31 from bvSolveMeta at 31
x64_encode_shard enc32 := NativeCec.ds32 from bvSolveMeta at 32
x64_encode_shard enc33 := NativeCec.ds33 from bvSolveMeta at 33
x64_encode_shard enc34 := NativeCec.ds34 from bvSolveMeta at 34
x64_encode_shard enc35 := NativeCec.ds35 from bvSolveMeta at 35
x64_encode_shard enc36 := NativeCec.ds36 from bvSolveMeta at 36
x64_encode_shard enc37 := NativeCec.ds37 from bvSolveMeta at 37
x64_encode_shard enc38 := NativeCec.ds38 from bvSolveMeta at 38
x64_encode_shard enc39 := NativeCec.ds39 from bvSolveMeta at 39
x64_encode_shard enc40 := NativeCec.ds40 from bvSolveMeta at 40
x64_encode_shard enc41 := NativeCec.ds41 from bvSolveMeta at 41
x64_encode_shard enc42 := NativeCec.ds42 from bvSolveMeta at 42
x64_encode_shard enc43 := NativeCec.ds43 from bvSolveMeta at 43
x64_encode_shard enc44 := NativeCec.ds44 from bvSolveMeta at 44
x64_encode_shard enc45 := NativeCec.ds45 from bvSolveMeta at 45
x64_encode_shard enc46 := NativeCec.ds46 from bvSolveMeta at 46
x64_encode_shard enc47 := NativeCec.ds47 from bvSolveMeta at 47
x64_encode_shard enc48 := NativeCec.ds48 from bvSolveMeta at 48
x64_encode_shard enc49 := NativeCec.ds49 from bvSolveMeta at 49
x64_encode_shard enc50 := NativeCec.ds50 from bvSolveMeta at 50
x64_encode_shard enc51 := NativeCec.ds51 from bvSolveMeta at 51
x64_encode_shard enc52 := ds52 from bvSolveMeta at 52
x64_encode_shard enc53 := ds53 from bvSolveMeta at 53

end LeanQbe.T.Amd64.Examples.NativeBvSolve
