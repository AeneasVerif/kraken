/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta

/-!
# Pass-2 Encode Shard 1/2 (`enc27..enc53`) for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc27 := ds27 from cecMeta at 27
x64_encode_shard enc28 := ds28 from cecMeta at 28
x64_encode_shard enc29 := ds29 from cecMeta at 29
x64_encode_shard enc30 := ds30 from cecMeta at 30
x64_encode_shard enc31 := ds31 from cecMeta at 31
x64_encode_shard enc32 := ds32 from cecMeta at 32
x64_encode_shard enc33 := ds33 from cecMeta at 33
x64_encode_shard enc34 := ds34 from cecMeta at 34
x64_encode_shard enc35 := ds35 from cecMeta at 35
x64_encode_shard enc36 := ds36 from cecMeta at 36
x64_encode_shard enc37 := ds37 from cecMeta at 37
x64_encode_shard enc38 := ds38 from cecMeta at 38
x64_encode_shard enc39 := ds39 from cecMeta at 39
x64_encode_shard enc40 := ds40 from cecMeta at 40
x64_encode_shard enc41 := ds41 from cecMeta at 41
x64_encode_shard enc42 := ds42 from cecMeta at 42
x64_encode_shard enc43 := ds43 from cecMeta at 43
x64_encode_shard enc44 := ds44 from cecMeta at 44
x64_encode_shard enc45 := ds45 from cecMeta at 45
x64_encode_shard enc46 := ds46 from cecMeta at 46
x64_encode_shard enc47 := ds47 from cecMeta at 47
x64_encode_shard enc48 := ds48 from cecMeta at 48
x64_encode_shard enc49 := ds49 from cecMeta at 49
x64_encode_shard enc50 := ds50 from cecMeta at 50
x64_encode_shard enc51 := ds51 from cecMeta at 51
x64_encode_shard enc52 := ds52 from cecMeta at 52
x64_encode_shard enc53 := ds53 from cecMeta at 53

end LeanQbe.T.Amd64.Examples.NativeCec
