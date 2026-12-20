/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
public import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
public import LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
public import LeanQbeTest.T.Lk4fSingleFileSfImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
meta import LeanQbeTest.T.Lk4fSingleFileSfImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `23..43` for `899`-Fn SingleFile `RoCodeImage`
(`Lk4fSingleFileSfImgChk1`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgChk1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta
open LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
open LeanQbeTest.T.Lk4fSingleFileSfImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgChk1"

x64_check_shard chkSf23 := sfTcS0 with encSf23 on sf899Lit using sf899Meta at 23
x64_check_shard chkSf24 := sfTcS1 with encSf24 on sf899Lit using sf899Meta at 24
x64_check_shard chkSf25 := sfTcS2 with encSf25 on sf899Lit using sf899Meta at 25
x64_check_shard chkSf26 := sfTcS3 with encSf26 on sf899Lit using sf899Meta at 26
x64_check_shard chkSf27 := sfTcS4 with encSf27 on sf899Lit using sf899Meta at 27
x64_check_shard chkSf28 := sfTcS5 with encSf28 on sf899Lit using sf899Meta at 28
x64_check_shard chkSf29 := sfTcS6 with encSf29 on sf899Lit using sf899Meta at 29
x64_check_shard chkSf30 := sfTcS7 with encSf30 on sf899Lit using sf899Meta at 30
x64_check_shard chkSf31 := sfTcS8 with encSf31 on sf899Lit using sf899Meta at 31
x64_check_shard chkSf32 := sfTcS9 with encSf32 on sf899Lit using sf899Meta at 32
x64_check_shard chkSf33 := lkSfIndX64_g0_code with encSf33 on sf899Lit using sf899Meta at 33
x64_check_shard chkSf34 := lkSfIndX64_g1_code with encSf34 on sf899Lit using sf899Meta at 34
x64_check_shard chkSf35 := lkSfIndX64_g2_code with encSf35 on sf899Lit using sf899Meta at 35
x64_check_shard chkSf36 := lkSfIndX64_g3_code with encSf36 on sf899Lit using sf899Meta at 36
x64_check_shard chkSf37 := lkSfIndX64_g4_code with encSf37 on sf899Lit using sf899Meta at 37
x64_check_shard chkSf38 := lkSfIndX64_g5_code with encSf38 on sf899Lit using sf899Meta at 38
x64_check_shard chkSf39 := lkSfAdX64_g0_code with encSf39 on sf899Lit using sf899Meta at 39
x64_check_shard chkSf40 := lkSfAdX64_g1_code with encSf40 on sf899Lit using sf899Meta at 40
x64_check_shard chkSf41 := lkSfAdX64_g2_code with encSf41 on sf899Lit using sf899Meta at 41
x64_check_shard chkSf42 := lkSfAdX64_g3_code with encSf42 on sf899Lit using sf899Meta at 42
x64_check_shard chkSf43 := sf899Pack.roDirs with encSf43 on sf899Lit using sf899Meta at 43

end LeanQbeTest.T.Lk4fSingleFileSfImgChk1
