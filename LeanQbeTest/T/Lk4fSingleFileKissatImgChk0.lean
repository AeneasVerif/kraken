/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
public import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
public import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `0..22` for `1,398`-Fn Kissat `RoCodeImage`
(`Lk4fSingleFileKissatImgChk0`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgChk0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
open LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
open LeanQbeTest.T.Lk4fSingleFileKissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgChk0"

x64_check_shard chkK0 := lkSfRtX64_g0_code with encK0 on kissatLit using kissatMeta at 0
x64_check_shard chkK1 := lkSfRtX64_g1_code with encK1 on kissatLit using kissatMeta at 1
x64_check_shard chkK2 := lkSfRtX64_g2_code with encK2 on kissatLit using kissatMeta at 2
x64_check_shard chkK3 := lkSfRtX64_g3_code with encK3 on kissatLit using kissatMeta at 3
x64_check_shard chkK4 := lkSfRtX64_g4_code with encK4 on kissatLit using kissatMeta at 4
x64_check_shard chkK5 := lkSfRtX64_g5_code with encK5 on kissatLit using kissatMeta at 5
x64_check_shard chkK6 := lkSfRtX64_g6_code with encK6 on kissatLit using kissatMeta at 6
x64_check_shard chkK7 := lkSfRtX64_g7_code with encK7 on kissatLit using kissatMeta at 7
x64_check_shard chkK8 := lkSfRtX64_g8_code with encK8 on kissatLit using kissatMeta at 8
x64_check_shard chkK9 := lkSfRtX64_g9_code with encK9 on kissatLit using kissatMeta at 9
x64_check_shard chkK10 := lkSfRtX64_g10_code with encK10 on kissatLit using kissatMeta at 10
x64_check_shard chkK11 := lkSfRtX64_g11_code with encK11 on kissatLit using kissatMeta at 11
x64_check_shard chkK12 := lkSfRtX64_g12_code with encK12 on kissatLit using kissatMeta at 12
x64_check_shard chkK13 := lkSfRtX64_g13_code with encK13 on kissatLit using kissatMeta at 13
x64_check_shard chkK14 := lkSfRtX64_g14_code with encK14 on kissatLit using kissatMeta at 14
x64_check_shard chkK15 := lkSfRtX64_g15_code with encK15 on kissatLit using kissatMeta at 15
x64_check_shard chkK16 := lkSfRtX64_g16_code with encK16 on kissatLit using kissatMeta at 16
x64_check_shard chkK17 := lkSfRtX64_g17_code with encK17 on kissatLit using kissatMeta at 17
x64_check_shard chkK18 := lkSfRtX64_g18_code with encK18 on kissatLit using kissatMeta at 18
x64_check_shard chkK19 := lkSfRtX64_g19_code with encK19 on kissatLit using kissatMeta at 19
x64_check_shard chkK20 := lkSfRtX64_g20_code with encK20 on kissatLit using kissatMeta at 20
x64_check_shard chkK21 := lkSfRtX64_g21_code with encK21 on kissatLit using kissatMeta at 21
x64_check_shard chkK22 := lkSfAccX64AllCode with encK22 on kissatLit using kissatMeta at 22

end LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
