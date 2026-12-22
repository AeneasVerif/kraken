/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
public import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
meta import LeanQbeTest.T.Lk4fSfV2KissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-3 Kernel Check Shards `40..66` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgChk2

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc2
open LeanQbeTest.T.Lk4fSfV2KissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgChk2"

x64_check_shard chkV2_40 := NativeCec.ds0 with encV2_40 on v2KissatLit using v2KissatMeta at 40
x64_check_shard chkV2_41 := NativeCec.ds1 with encV2_41 on v2KissatLit using v2KissatMeta at 41
x64_check_shard chkV2_42 := NativeCec.ds2 with encV2_42 on v2KissatLit using v2KissatMeta at 42
x64_check_shard chkV2_43 := NativeCec.ds3 with encV2_43 on v2KissatLit using v2KissatMeta at 43
x64_check_shard chkV2_44 := NativeCec.ds4 with encV2_44 on v2KissatLit using v2KissatMeta at 44
x64_check_shard chkV2_45 := NativeCec.ds5 with encV2_45 on v2KissatLit using v2KissatMeta at 45
x64_check_shard chkV2_46 := NativeCec.ds6 with encV2_46 on v2KissatLit using v2KissatMeta at 46
x64_check_shard chkV2_47 := NativeCec.ds7 with encV2_47 on v2KissatLit using v2KissatMeta at 47
x64_check_shard chkV2_48 := NativeCec.ds8 with encV2_48 on v2KissatLit using v2KissatMeta at 48
x64_check_shard chkV2_49 := NativeCec.ds9 with encV2_49 on v2KissatLit using v2KissatMeta at 49
x64_check_shard chkV2_50 := NativeCec.ds10 with encV2_50 on v2KissatLit using v2KissatMeta at 50
x64_check_shard chkV2_51 := NativeCec.ds11 with encV2_51 on v2KissatLit using v2KissatMeta at 51
x64_check_shard chkV2_52 := NativeCec.ds12 with encV2_52 on v2KissatLit using v2KissatMeta at 52
x64_check_shard chkV2_53 := NativeCec.ds13 with encV2_53 on v2KissatLit using v2KissatMeta at 53
x64_check_shard chkV2_54 := NativeCec.ds14 with encV2_54 on v2KissatLit using v2KissatMeta at 54
x64_check_shard chkV2_55 := NativeCec.ds15 with encV2_55 on v2KissatLit using v2KissatMeta at 55
x64_check_shard chkV2_56 := NativeCec.ds16 with encV2_56 on v2KissatLit using v2KissatMeta at 56
x64_check_shard chkV2_57 := NativeCec.ds17 with encV2_57 on v2KissatLit using v2KissatMeta at 57
x64_check_shard chkV2_58 := NativeCec.ds18 with encV2_58 on v2KissatLit using v2KissatMeta at 58
x64_check_shard chkV2_59 := NativeCec.ds19 with encV2_59 on v2KissatLit using v2KissatMeta at 59
x64_check_shard chkV2_60 := NativeCec.ds20 with encV2_60 on v2KissatLit using v2KissatMeta at 60
x64_check_shard chkV2_61 := NativeCec.ds21 with encV2_61 on v2KissatLit using v2KissatMeta at 61
x64_check_shard chkV2_62 := NativeCec.ds22 with encV2_62 on v2KissatLit using v2KissatMeta at 62
x64_check_shard chkV2_63 := NativeCec.ds23 with encV2_63 on v2KissatLit using v2KissatMeta at 63
x64_check_shard chkV2_64 := NativeCec.ds24 with encV2_64 on v2KissatLit using v2KissatMeta at 64
x64_check_shard chkV2_65 := NativeCec.ds25 with encV2_65 on v2KissatLit using v2KissatMeta at 65
x64_check_shard chkV2_66 := NativeCec.ds26 with encV2_66 on v2KissatLit using v2KissatMeta at 66

end LeanQbeTest.T.Lk4fSfV2KissatImgChk2
