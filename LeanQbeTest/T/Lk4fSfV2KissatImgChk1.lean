/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
public import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
public import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
meta import LeanQbeTest.T.Lk4fSfV2KissatImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-3 Kernel Check Shards `23..39` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgChk1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2KissatImgChunks
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
open LeanQbeTest.T.Lk4fSfV2KissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgChk1"

x64_check_shard chkV2_23 := v2TcS0 with encV2_23 on v2KissatLit using v2KissatMeta at 23
x64_check_shard chkV2_24 := v2TcS1 with encV2_24 on v2KissatLit using v2KissatMeta at 24
x64_check_shard chkV2_25 := v2TcS2 with encV2_25 on v2KissatLit using v2KissatMeta at 25
x64_check_shard chkV2_26 := v2TcS3 with encV2_26 on v2KissatLit using v2KissatMeta at 26
x64_check_shard chkV2_27 := v2TcS4 with encV2_27 on v2KissatLit using v2KissatMeta at 27
x64_check_shard chkV2_28 := v2TcS5 with encV2_28 on v2KissatLit using v2KissatMeta at 28
x64_check_shard chkV2_29 := v2TcS6 with encV2_29 on v2KissatLit using v2KissatMeta at 29
x64_check_shard chkV2_30 := v2TcS7 with encV2_30 on v2KissatLit using v2KissatMeta at 30
x64_check_shard chkV2_31 := v2TcS8 with encV2_31 on v2KissatLit using v2KissatMeta at 31
x64_check_shard chkV2_32 := v2TcS9 with encV2_32 on v2KissatLit using v2KissatMeta at 32
x64_check_shard chkV2_33 :=
  lkSfV2NbHelperX64AllCode with encV2_33 on v2KissatLit using v2KissatMeta at 33
x64_check_shard chkV2_34 :=
  lkSfV2AdX64_g0_code with encV2_34 on v2KissatLit using v2KissatMeta at 34
x64_check_shard chkV2_35 :=
  lkSfV2AdX64_g1_code with encV2_35 on v2KissatLit using v2KissatMeta at 35
x64_check_shard chkV2_36 :=
  lkSfV2AdX64_g2_code with encV2_36 on v2KissatLit using v2KissatMeta at 36
x64_check_shard chkV2_37 :=
  lkSfV2AdX64_g3_code with encV2_37 on v2KissatLit using v2KissatMeta at 37
x64_check_shard chkV2_38 :=
  lkSfV2AdX64_g4_code with encV2_38 on v2KissatLit using v2KissatMeta at 38
x64_check_shard chkV2_39 :=
  lkSfV2AdX64_g5_code with encV2_39 on v2KissatLit using v2KissatMeta at 39

end LeanQbeTest.T.Lk4fSfV2KissatImgChk1
