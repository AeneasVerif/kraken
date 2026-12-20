/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
public import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
public import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `71..98` for `1,398`-Fn Kissat `RoCodeImage`
(`Lk4fSingleFileKissatImgChk3`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgChk3

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc3
open LeanQbeTest.T.Lk4fSingleFileKissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgChk3"

x64_check_shard chkK71 := NativeCec.ds27 with encK71 on kissatLit using kissatMeta at 71
x64_check_shard chkK72 := NativeCec.ds28 with encK72 on kissatLit using kissatMeta at 72
x64_check_shard chkK73 := NativeCec.ds29 with encK73 on kissatLit using kissatMeta at 73
x64_check_shard chkK74 := NativeCec.ds30 with encK74 on kissatLit using kissatMeta at 74
x64_check_shard chkK75 := NativeCec.ds31 with encK75 on kissatLit using kissatMeta at 75
x64_check_shard chkK76 := NativeCec.ds32 with encK76 on kissatLit using kissatMeta at 76
x64_check_shard chkK77 := NativeCec.ds33 with encK77 on kissatLit using kissatMeta at 77
x64_check_shard chkK78 := NativeCec.ds34 with encK78 on kissatLit using kissatMeta at 78
x64_check_shard chkK79 := NativeCec.ds35 with encK79 on kissatLit using kissatMeta at 79
x64_check_shard chkK80 := NativeCec.ds36 with encK80 on kissatLit using kissatMeta at 80
x64_check_shard chkK81 := NativeCec.ds37 with encK81 on kissatLit using kissatMeta at 81
x64_check_shard chkK82 := NativeCec.ds38 with encK82 on kissatLit using kissatMeta at 82
x64_check_shard chkK83 := NativeCec.ds39 with encK83 on kissatLit using kissatMeta at 83
x64_check_shard chkK84 := NativeCec.ds40 with encK84 on kissatLit using kissatMeta at 84
x64_check_shard chkK85 := NativeCec.ds41 with encK85 on kissatLit using kissatMeta at 85
x64_check_shard chkK86 := NativeCec.ds42 with encK86 on kissatLit using kissatMeta at 86
x64_check_shard chkK87 := NativeCec.ds43 with encK87 on kissatLit using kissatMeta at 87
x64_check_shard chkK88 := NativeCec.ds44 with encK88 on kissatLit using kissatMeta at 88
x64_check_shard chkK89 := NativeCec.ds45 with encK89 on kissatLit using kissatMeta at 89
x64_check_shard chkK90 := NativeCec.ds46 with encK90 on kissatLit using kissatMeta at 90
x64_check_shard chkK91 := NativeCec.ds47 with encK91 on kissatLit using kissatMeta at 91
x64_check_shard chkK92 := NativeCec.ds48 with encK92 on kissatLit using kissatMeta at 92
x64_check_shard chkK93 := NativeCec.ds49 with encK93 on kissatLit using kissatMeta at 93
x64_check_shard chkK94 := NativeCec.ds50 with encK94 on kissatLit using kissatMeta at 94
x64_check_shard chkK95 := NativeCec.ds51 with encK95 on kissatLit using kissatMeta at 95
x64_check_shard chkK96 := NativeBvSolve.ds52 with encK96 on kissatLit using kissatMeta at 96
x64_check_shard chkK97 := NativeBvSolve.ds53 with encK97 on kissatLit using kissatMeta at 97
x64_check_shard chkK98 := kissatPack.roDirs with encK98 on kissatLit using kissatMeta at 98

end LeanQbeTest.T.Lk4fSingleFileKissatImgChk3
