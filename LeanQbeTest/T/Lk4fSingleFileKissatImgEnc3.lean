/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `71..98` for `1,398`-Fn Kissat `RoCodeImage` (`Lk4fSingleFileKissatImgEnc3`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgEnc3"

x64_encode_shard encK71 := NativeCec.ds27 from kissatMeta at 71
x64_encode_shard encK72 := NativeCec.ds28 from kissatMeta at 72
x64_encode_shard encK73 := NativeCec.ds29 from kissatMeta at 73
x64_encode_shard encK74 := NativeCec.ds30 from kissatMeta at 74
x64_encode_shard encK75 := NativeCec.ds31 from kissatMeta at 75
x64_encode_shard encK76 := NativeCec.ds32 from kissatMeta at 76
x64_encode_shard encK77 := NativeCec.ds33 from kissatMeta at 77
x64_encode_shard encK78 := NativeCec.ds34 from kissatMeta at 78
x64_encode_shard encK79 := NativeCec.ds35 from kissatMeta at 79
x64_encode_shard encK80 := NativeCec.ds36 from kissatMeta at 80
x64_encode_shard encK81 := NativeCec.ds37 from kissatMeta at 81
x64_encode_shard encK82 := NativeCec.ds38 from kissatMeta at 82
x64_encode_shard encK83 := NativeCec.ds39 from kissatMeta at 83
x64_encode_shard encK84 := NativeCec.ds40 from kissatMeta at 84
x64_encode_shard encK85 := NativeCec.ds41 from kissatMeta at 85
x64_encode_shard encK86 := NativeCec.ds42 from kissatMeta at 86
x64_encode_shard encK87 := NativeCec.ds43 from kissatMeta at 87
x64_encode_shard encK88 := NativeCec.ds44 from kissatMeta at 88
x64_encode_shard encK89 := NativeCec.ds45 from kissatMeta at 89
x64_encode_shard encK90 := NativeCec.ds46 from kissatMeta at 90
x64_encode_shard encK91 := NativeCec.ds47 from kissatMeta at 91
x64_encode_shard encK92 := NativeCec.ds48 from kissatMeta at 92
x64_encode_shard encK93 := NativeCec.ds49 from kissatMeta at 93
x64_encode_shard encK94 := NativeCec.ds50 from kissatMeta at 94
x64_encode_shard encK95 := NativeCec.ds51 from kissatMeta at 95
x64_encode_shard encK96 := NativeBvSolve.ds52 from kissatMeta at 96
x64_encode_shard encK97 := NativeBvSolve.ds53 from kissatMeta at 97
x64_encode_shard encK98 := kissatPack.roDirs from kissatMeta at 98

end LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
