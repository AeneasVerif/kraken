/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
public import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
meta import LeanQbeTest.T.Lk4fSfV2KissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-3 Kernel Check Shards `67..94` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgChk3

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc3
open LeanQbeTest.T.Lk4fSfV2KissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgChk3"

x64_check_shard chkV2_67 := NativeCec.ds27 with encV2_67 on v2KissatLit using v2KissatMeta at 67
x64_check_shard chkV2_68 := NativeCec.ds28 with encV2_68 on v2KissatLit using v2KissatMeta at 68
x64_check_shard chkV2_69 := NativeCec.ds29 with encV2_69 on v2KissatLit using v2KissatMeta at 69
x64_check_shard chkV2_70 := NativeCec.ds30 with encV2_70 on v2KissatLit using v2KissatMeta at 70
x64_check_shard chkV2_71 := NativeCec.ds31 with encV2_71 on v2KissatLit using v2KissatMeta at 71
x64_check_shard chkV2_72 := NativeCec.ds32 with encV2_72 on v2KissatLit using v2KissatMeta at 72
x64_check_shard chkV2_73 := NativeCec.ds33 with encV2_73 on v2KissatLit using v2KissatMeta at 73
x64_check_shard chkV2_74 := NativeCec.ds34 with encV2_74 on v2KissatLit using v2KissatMeta at 74
x64_check_shard chkV2_75 := NativeCec.ds35 with encV2_75 on v2KissatLit using v2KissatMeta at 75
x64_check_shard chkV2_76 := NativeCec.ds36 with encV2_76 on v2KissatLit using v2KissatMeta at 76
x64_check_shard chkV2_77 := NativeCec.ds37 with encV2_77 on v2KissatLit using v2KissatMeta at 77
x64_check_shard chkV2_78 := NativeCec.ds38 with encV2_78 on v2KissatLit using v2KissatMeta at 78
x64_check_shard chkV2_79 := NativeCec.ds39 with encV2_79 on v2KissatLit using v2KissatMeta at 79
x64_check_shard chkV2_80 := NativeCec.ds40 with encV2_80 on v2KissatLit using v2KissatMeta at 80
x64_check_shard chkV2_81 := NativeCec.ds41 with encV2_81 on v2KissatLit using v2KissatMeta at 81
x64_check_shard chkV2_82 := NativeCec.ds42 with encV2_82 on v2KissatLit using v2KissatMeta at 82
x64_check_shard chkV2_83 := NativeCec.ds43 with encV2_83 on v2KissatLit using v2KissatMeta at 83
x64_check_shard chkV2_84 := NativeCec.ds44 with encV2_84 on v2KissatLit using v2KissatMeta at 84
x64_check_shard chkV2_85 := NativeCec.ds45 with encV2_85 on v2KissatLit using v2KissatMeta at 85
x64_check_shard chkV2_86 := NativeCec.ds46 with encV2_86 on v2KissatLit using v2KissatMeta at 86
x64_check_shard chkV2_87 := NativeCec.ds47 with encV2_87 on v2KissatLit using v2KissatMeta at 87
x64_check_shard chkV2_88 := NativeCec.ds48 with encV2_88 on v2KissatLit using v2KissatMeta at 88
x64_check_shard chkV2_89 := NativeCec.ds49 with encV2_89 on v2KissatLit using v2KissatMeta at 89
x64_check_shard chkV2_90 := NativeCec.ds50 with encV2_90 on v2KissatLit using v2KissatMeta at 90
x64_check_shard chkV2_91 := NativeCec.ds51 with encV2_91 on v2KissatLit using v2KissatMeta at 91
x64_check_shard chkV2_92 := NativeBvSolve.ds52 with encV2_92 on v2KissatLit using v2KissatMeta at 92
x64_check_shard chkV2_93 := NativeBvSolve.ds53 with encV2_93 on v2KissatLit using v2KissatMeta at 93
x64_check_shard chkV2_94 :=
  v2KissatPack.roDirs with encV2_94 on v2KissatLit using v2KissatMeta at 94

end LeanQbeTest.T.Lk4fSfV2KissatImgChk3
