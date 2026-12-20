/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
public import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
public import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `44..70` for `1,398`-Fn Kissat `RoCodeImage`
(`Lk4fSingleFileKissatImgChk2`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgChk2

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc2
open LeanQbeTest.T.Lk4fSingleFileKissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgChk2"

x64_check_shard chkK44 := NativeCec.ds0 with encK44 on kissatLit using kissatMeta at 44
x64_check_shard chkK45 := NativeCec.ds1 with encK45 on kissatLit using kissatMeta at 45
x64_check_shard chkK46 := NativeCec.ds2 with encK46 on kissatLit using kissatMeta at 46
x64_check_shard chkK47 := NativeCec.ds3 with encK47 on kissatLit using kissatMeta at 47
x64_check_shard chkK48 := NativeCec.ds4 with encK48 on kissatLit using kissatMeta at 48
x64_check_shard chkK49 := NativeCec.ds5 with encK49 on kissatLit using kissatMeta at 49
x64_check_shard chkK50 := NativeCec.ds6 with encK50 on kissatLit using kissatMeta at 50
x64_check_shard chkK51 := NativeCec.ds7 with encK51 on kissatLit using kissatMeta at 51
x64_check_shard chkK52 := NativeCec.ds8 with encK52 on kissatLit using kissatMeta at 52
x64_check_shard chkK53 := NativeCec.ds9 with encK53 on kissatLit using kissatMeta at 53
x64_check_shard chkK54 := NativeCec.ds10 with encK54 on kissatLit using kissatMeta at 54
x64_check_shard chkK55 := NativeCec.ds11 with encK55 on kissatLit using kissatMeta at 55
x64_check_shard chkK56 := NativeCec.ds12 with encK56 on kissatLit using kissatMeta at 56
x64_check_shard chkK57 := NativeCec.ds13 with encK57 on kissatLit using kissatMeta at 57
x64_check_shard chkK58 := NativeCec.ds14 with encK58 on kissatLit using kissatMeta at 58
x64_check_shard chkK59 := NativeCec.ds15 with encK59 on kissatLit using kissatMeta at 59
x64_check_shard chkK60 := NativeCec.ds16 with encK60 on kissatLit using kissatMeta at 60
x64_check_shard chkK61 := NativeCec.ds17 with encK61 on kissatLit using kissatMeta at 61
x64_check_shard chkK62 := NativeCec.ds18 with encK62 on kissatLit using kissatMeta at 62
x64_check_shard chkK63 := NativeCec.ds19 with encK63 on kissatLit using kissatMeta at 63
x64_check_shard chkK64 := NativeCec.ds20 with encK64 on kissatLit using kissatMeta at 64
x64_check_shard chkK65 := NativeCec.ds21 with encK65 on kissatLit using kissatMeta at 65
x64_check_shard chkK66 := NativeCec.ds22 with encK66 on kissatLit using kissatMeta at 66
x64_check_shard chkK67 := NativeCec.ds23 with encK67 on kissatLit using kissatMeta at 67
x64_check_shard chkK68 := NativeCec.ds24 with encK68 on kissatLit using kissatMeta at 68
x64_check_shard chkK69 := NativeCec.ds25 with encK69 on kissatLit using kissatMeta at 69
x64_check_shard chkK70 := NativeCec.ds26 with encK70 on kissatLit using kissatMeta at 70

end LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
