/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-2 Encode Shards `40..66` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgEnc2

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgEnc2"

x64_encode_shard encV2_40 := NativeCec.ds0 from v2KissatMeta at 40
x64_encode_shard encV2_41 := NativeCec.ds1 from v2KissatMeta at 41
x64_encode_shard encV2_42 := NativeCec.ds2 from v2KissatMeta at 42
x64_encode_shard encV2_43 := NativeCec.ds3 from v2KissatMeta at 43
x64_encode_shard encV2_44 := NativeCec.ds4 from v2KissatMeta at 44
x64_encode_shard encV2_45 := NativeCec.ds5 from v2KissatMeta at 45
x64_encode_shard encV2_46 := NativeCec.ds6 from v2KissatMeta at 46
x64_encode_shard encV2_47 := NativeCec.ds7 from v2KissatMeta at 47
x64_encode_shard encV2_48 := NativeCec.ds8 from v2KissatMeta at 48
x64_encode_shard encV2_49 := NativeCec.ds9 from v2KissatMeta at 49
x64_encode_shard encV2_50 := NativeCec.ds10 from v2KissatMeta at 50
x64_encode_shard encV2_51 := NativeCec.ds11 from v2KissatMeta at 51
x64_encode_shard encV2_52 := NativeCec.ds12 from v2KissatMeta at 52
x64_encode_shard encV2_53 := NativeCec.ds13 from v2KissatMeta at 53
x64_encode_shard encV2_54 := NativeCec.ds14 from v2KissatMeta at 54
x64_encode_shard encV2_55 := NativeCec.ds15 from v2KissatMeta at 55
x64_encode_shard encV2_56 := NativeCec.ds16 from v2KissatMeta at 56
x64_encode_shard encV2_57 := NativeCec.ds17 from v2KissatMeta at 57
x64_encode_shard encV2_58 := NativeCec.ds18 from v2KissatMeta at 58
x64_encode_shard encV2_59 := NativeCec.ds19 from v2KissatMeta at 59
x64_encode_shard encV2_60 := NativeCec.ds20 from v2KissatMeta at 60
x64_encode_shard encV2_61 := NativeCec.ds21 from v2KissatMeta at 61
x64_encode_shard encV2_62 := NativeCec.ds22 from v2KissatMeta at 62
x64_encode_shard encV2_63 := NativeCec.ds23 from v2KissatMeta at 63
x64_encode_shard encV2_64 := NativeCec.ds24 from v2KissatMeta at 64
x64_encode_shard encV2_65 := NativeCec.ds25 from v2KissatMeta at 65
x64_encode_shard encV2_66 := NativeCec.ds26 from v2KissatMeta at 66

end LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
