/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `44..70` for `1,398`-Fn Kissat `RoCodeImage` (`Lk4fSingleFileKissatImgEnc2`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgEnc2"

x64_encode_shard encK44 := NativeCec.ds0 from kissatMeta at 44
x64_encode_shard encK45 := NativeCec.ds1 from kissatMeta at 45
x64_encode_shard encK46 := NativeCec.ds2 from kissatMeta at 46
x64_encode_shard encK47 := NativeCec.ds3 from kissatMeta at 47
x64_encode_shard encK48 := NativeCec.ds4 from kissatMeta at 48
x64_encode_shard encK49 := NativeCec.ds5 from kissatMeta at 49
x64_encode_shard encK50 := NativeCec.ds6 from kissatMeta at 50
x64_encode_shard encK51 := NativeCec.ds7 from kissatMeta at 51
x64_encode_shard encK52 := NativeCec.ds8 from kissatMeta at 52
x64_encode_shard encK53 := NativeCec.ds9 from kissatMeta at 53
x64_encode_shard encK54 := NativeCec.ds10 from kissatMeta at 54
x64_encode_shard encK55 := NativeCec.ds11 from kissatMeta at 55
x64_encode_shard encK56 := NativeCec.ds12 from kissatMeta at 56
x64_encode_shard encK57 := NativeCec.ds13 from kissatMeta at 57
x64_encode_shard encK58 := NativeCec.ds14 from kissatMeta at 58
x64_encode_shard encK59 := NativeCec.ds15 from kissatMeta at 59
x64_encode_shard encK60 := NativeCec.ds16 from kissatMeta at 60
x64_encode_shard encK61 := NativeCec.ds17 from kissatMeta at 61
x64_encode_shard encK62 := NativeCec.ds18 from kissatMeta at 62
x64_encode_shard encK63 := NativeCec.ds19 from kissatMeta at 63
x64_encode_shard encK64 := NativeCec.ds20 from kissatMeta at 64
x64_encode_shard encK65 := NativeCec.ds21 from kissatMeta at 65
x64_encode_shard encK66 := NativeCec.ds22 from kissatMeta at 66
x64_encode_shard encK67 := NativeCec.ds23 from kissatMeta at 67
x64_encode_shard encK68 := NativeCec.ds24 from kissatMeta at 68
x64_encode_shard encK69 := NativeCec.ds25 from kissatMeta at 69
x64_encode_shard encK70 := NativeCec.ds26 from kissatMeta at 70

end LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
