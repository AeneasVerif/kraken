/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-2 Encode Shards `0..22` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgEnc0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgEnc0"

x64_encode_shard encV2_0 := lkSfRtX64_g0_code from v2KissatMeta at 0
x64_encode_shard encV2_1 := lkSfRtX64_g1_code from v2KissatMeta at 1
x64_encode_shard encV2_2 := lkSfRtX64_g2_code from v2KissatMeta at 2
x64_encode_shard encV2_3 := lkSfRtX64_g3_code from v2KissatMeta at 3
x64_encode_shard encV2_4 := lkSfRtX64_g4_code from v2KissatMeta at 4
x64_encode_shard encV2_5 := lkSfRtX64_g5_code from v2KissatMeta at 5
x64_encode_shard encV2_6 := lkSfRtX64_g6_code from v2KissatMeta at 6
x64_encode_shard encV2_7 := lkSfRtX64_g7_code from v2KissatMeta at 7
x64_encode_shard encV2_8 := lkSfRtX64_g8_code from v2KissatMeta at 8
x64_encode_shard encV2_9 := lkSfRtX64_g9_code from v2KissatMeta at 9
x64_encode_shard encV2_10 := lkSfRtX64_g10_code from v2KissatMeta at 10
x64_encode_shard encV2_11 := lkSfRtX64_g11_code from v2KissatMeta at 11
x64_encode_shard encV2_12 := lkSfRtX64_g12_code from v2KissatMeta at 12
x64_encode_shard encV2_13 := lkSfRtX64_g13_code from v2KissatMeta at 13
x64_encode_shard encV2_14 := lkSfRtX64_g14_code from v2KissatMeta at 14
x64_encode_shard encV2_15 := lkSfRtX64_g15_code from v2KissatMeta at 15
x64_encode_shard encV2_16 := lkSfRtX64_g16_code from v2KissatMeta at 16
x64_encode_shard encV2_17 := lkSfRtX64_g17_code from v2KissatMeta at 17
x64_encode_shard encV2_18 := lkSfRtX64_g18_code from v2KissatMeta at 18
x64_encode_shard encV2_19 := lkSfRtX64_g19_code from v2KissatMeta at 19
x64_encode_shard encV2_20 := lkSfRtX64_g20_code from v2KissatMeta at 20
x64_encode_shard encV2_21 := lkSfRtX64_g21_code from v2KissatMeta at 21
x64_encode_shard encV2_22 := lkSfAccX64AllCode from v2KissatMeta at 22

end LeanQbeTest.T.Lk4fSfV2KissatImgEnc0
