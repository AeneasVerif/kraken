/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `0..22` for `899`-Fn SingleFile `RoCodeImage` (`Lk4fSingleFileSfImgEnc0`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgEnc0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgEnc0"

x64_encode_shard encSf0 := lkSfRtX64_g0_code from sf899Meta at 0
x64_encode_shard encSf1 := lkSfRtX64_g1_code from sf899Meta at 1
x64_encode_shard encSf2 := lkSfRtX64_g2_code from sf899Meta at 2
x64_encode_shard encSf3 := lkSfRtX64_g3_code from sf899Meta at 3
x64_encode_shard encSf4 := lkSfRtX64_g4_code from sf899Meta at 4
x64_encode_shard encSf5 := lkSfRtX64_g5_code from sf899Meta at 5
x64_encode_shard encSf6 := lkSfRtX64_g6_code from sf899Meta at 6
x64_encode_shard encSf7 := lkSfRtX64_g7_code from sf899Meta at 7
x64_encode_shard encSf8 := lkSfRtX64_g8_code from sf899Meta at 8
x64_encode_shard encSf9 := lkSfRtX64_g9_code from sf899Meta at 9
x64_encode_shard encSf10 := lkSfRtX64_g10_code from sf899Meta at 10
x64_encode_shard encSf11 := lkSfRtX64_g11_code from sf899Meta at 11
x64_encode_shard encSf12 := lkSfRtX64_g12_code from sf899Meta at 12
x64_encode_shard encSf13 := lkSfRtX64_g13_code from sf899Meta at 13
x64_encode_shard encSf14 := lkSfRtX64_g14_code from sf899Meta at 14
x64_encode_shard encSf15 := lkSfRtX64_g15_code from sf899Meta at 15
x64_encode_shard encSf16 := lkSfRtX64_g16_code from sf899Meta at 16
x64_encode_shard encSf17 := lkSfRtX64_g17_code from sf899Meta at 17
x64_encode_shard encSf18 := lkSfRtX64_g18_code from sf899Meta at 18
x64_encode_shard encSf19 := lkSfRtX64_g19_code from sf899Meta at 19
x64_encode_shard encSf20 := lkSfRtX64_g20_code from sf899Meta at 20
x64_encode_shard encSf21 := lkSfRtX64_g21_code from sf899Meta at 21
x64_encode_shard encSf22 := lkSfAccX64AllCode from sf899Meta at 22

end LeanQbeTest.T.Lk4fSingleFileSfImgEnc0
