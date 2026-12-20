/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
public import LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
public import LeanQbeTest.T.Lk4fSingleFileSfImgLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
meta import LeanQbeTest.T.Lk4fSingleFileSfImgLit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-3 Kernel Check Shards `0..22` for `899`-Fn SingleFile `RoCodeImage`
(`Lk4fSingleFileSfImgChk0`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgChk0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta
open LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
open LeanQbeTest.T.Lk4fSingleFileSfImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgChk0"

x64_check_shard chkSf0 := lkSfRtX64_g0_code with encSf0 on sf899Lit using sf899Meta at 0
x64_check_shard chkSf1 := lkSfRtX64_g1_code with encSf1 on sf899Lit using sf899Meta at 1
x64_check_shard chkSf2 := lkSfRtX64_g2_code with encSf2 on sf899Lit using sf899Meta at 2
x64_check_shard chkSf3 := lkSfRtX64_g3_code with encSf3 on sf899Lit using sf899Meta at 3
x64_check_shard chkSf4 := lkSfRtX64_g4_code with encSf4 on sf899Lit using sf899Meta at 4
x64_check_shard chkSf5 := lkSfRtX64_g5_code with encSf5 on sf899Lit using sf899Meta at 5
x64_check_shard chkSf6 := lkSfRtX64_g6_code with encSf6 on sf899Lit using sf899Meta at 6
x64_check_shard chkSf7 := lkSfRtX64_g7_code with encSf7 on sf899Lit using sf899Meta at 7
x64_check_shard chkSf8 := lkSfRtX64_g8_code with encSf8 on sf899Lit using sf899Meta at 8
x64_check_shard chkSf9 := lkSfRtX64_g9_code with encSf9 on sf899Lit using sf899Meta at 9
x64_check_shard chkSf10 := lkSfRtX64_g10_code with encSf10 on sf899Lit using sf899Meta at 10
x64_check_shard chkSf11 := lkSfRtX64_g11_code with encSf11 on sf899Lit using sf899Meta at 11
x64_check_shard chkSf12 := lkSfRtX64_g12_code with encSf12 on sf899Lit using sf899Meta at 12
x64_check_shard chkSf13 := lkSfRtX64_g13_code with encSf13 on sf899Lit using sf899Meta at 13
x64_check_shard chkSf14 := lkSfRtX64_g14_code with encSf14 on sf899Lit using sf899Meta at 14
x64_check_shard chkSf15 := lkSfRtX64_g15_code with encSf15 on sf899Lit using sf899Meta at 15
x64_check_shard chkSf16 := lkSfRtX64_g16_code with encSf16 on sf899Lit using sf899Meta at 16
x64_check_shard chkSf17 := lkSfRtX64_g17_code with encSf17 on sf899Lit using sf899Meta at 17
x64_check_shard chkSf18 := lkSfRtX64_g18_code with encSf18 on sf899Lit using sf899Meta at 18
x64_check_shard chkSf19 := lkSfRtX64_g19_code with encSf19 on sf899Lit using sf899Meta at 19
x64_check_shard chkSf20 := lkSfRtX64_g20_code with encSf20 on sf899Lit using sf899Meta at 20
x64_check_shard chkSf21 := lkSfRtX64_g21_code with encSf21 on sf899Lit using sf899Meta at 21
x64_check_shard chkSf22 := lkSfAccX64AllCode with encSf22 on sf899Lit using sf899Meta at 22

end LeanQbeTest.T.Lk4fSingleFileSfImgChk0
