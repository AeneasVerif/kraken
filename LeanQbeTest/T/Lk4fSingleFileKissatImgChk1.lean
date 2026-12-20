/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
public import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
public import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
public import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
public import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `23..43` for `1,398`-Fn Kissat `RoCodeImage`
(`Lk4fSingleFileKissatImgChk1`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgChk1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
open LeanQbeTest.T.Lk4fSingleFileKissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgChk1"

x64_check_shard chkK23 := sfTcS0 with encK23 on kissatLit using kissatMeta at 23
x64_check_shard chkK24 := sfTcS1 with encK24 on kissatLit using kissatMeta at 24
x64_check_shard chkK25 := sfTcS2 with encK25 on kissatLit using kissatMeta at 25
x64_check_shard chkK26 := sfTcS3 with encK26 on kissatLit using kissatMeta at 26
x64_check_shard chkK27 := sfTcS4 with encK27 on kissatLit using kissatMeta at 27
x64_check_shard chkK28 := sfTcS5 with encK28 on kissatLit using kissatMeta at 28
x64_check_shard chkK29 := sfTcS6 with encK29 on kissatLit using kissatMeta at 29
x64_check_shard chkK30 := sfTcS7 with encK30 on kissatLit using kissatMeta at 30
x64_check_shard chkK31 := sfTcS8 with encK31 on kissatLit using kissatMeta at 31
x64_check_shard chkK32 := sfTcS9 with encK32 on kissatLit using kissatMeta at 32
x64_check_shard chkK33 := lkSfIndX64_g0_code with encK33 on kissatLit using kissatMeta at 33
x64_check_shard chkK34 := lkSfIndX64_g1_code with encK34 on kissatLit using kissatMeta at 34
x64_check_shard chkK35 := lkSfIndX64_g2_code with encK35 on kissatLit using kissatMeta at 35
x64_check_shard chkK36 := lkSfIndX64_g3_code with encK36 on kissatLit using kissatMeta at 36
x64_check_shard chkK37 := lkSfIndX64_g4_code with encK37 on kissatLit using kissatMeta at 37
x64_check_shard chkK38 := lkSfIndX64_g5_code with encK38 on kissatLit using kissatMeta at 38
x64_check_shard chkK39 := lkSfAdX64_g0_code with encK39 on kissatLit using kissatMeta at 39
x64_check_shard chkK40 := lkSfAdX64_g1_code with encK40 on kissatLit using kissatMeta at 40
x64_check_shard chkK41 := lkSfAdX64_g2_code with encK41 on kissatLit using kissatMeta at 41
x64_check_shard chkK42 := lkSfAdX64_g3_code with encK42 on kissatLit using kissatMeta at 42
x64_check_shard chkK43 := kissatNbCode with encK43 on kissatLit using kissatMeta at 43

end LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
