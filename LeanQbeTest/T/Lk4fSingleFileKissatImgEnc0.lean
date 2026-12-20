/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `0..22` for `1,398`-Fn Kissat `RoCodeImage` (`Lk4fSingleFileKissatImgEnc0`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgEnc0"

x64_encode_shard encK0 := lkSfRtX64_g0_code from kissatMeta at 0
x64_encode_shard encK1 := lkSfRtX64_g1_code from kissatMeta at 1
x64_encode_shard encK2 := lkSfRtX64_g2_code from kissatMeta at 2
x64_encode_shard encK3 := lkSfRtX64_g3_code from kissatMeta at 3
x64_encode_shard encK4 := lkSfRtX64_g4_code from kissatMeta at 4
x64_encode_shard encK5 := lkSfRtX64_g5_code from kissatMeta at 5
x64_encode_shard encK6 := lkSfRtX64_g6_code from kissatMeta at 6
x64_encode_shard encK7 := lkSfRtX64_g7_code from kissatMeta at 7
x64_encode_shard encK8 := lkSfRtX64_g8_code from kissatMeta at 8
x64_encode_shard encK9 := lkSfRtX64_g9_code from kissatMeta at 9
x64_encode_shard encK10 := lkSfRtX64_g10_code from kissatMeta at 10
x64_encode_shard encK11 := lkSfRtX64_g11_code from kissatMeta at 11
x64_encode_shard encK12 := lkSfRtX64_g12_code from kissatMeta at 12
x64_encode_shard encK13 := lkSfRtX64_g13_code from kissatMeta at 13
x64_encode_shard encK14 := lkSfRtX64_g14_code from kissatMeta at 14
x64_encode_shard encK15 := lkSfRtX64_g15_code from kissatMeta at 15
x64_encode_shard encK16 := lkSfRtX64_g16_code from kissatMeta at 16
x64_encode_shard encK17 := lkSfRtX64_g17_code from kissatMeta at 17
x64_encode_shard encK18 := lkSfRtX64_g18_code from kissatMeta at 18
x64_encode_shard encK19 := lkSfRtX64_g19_code from kissatMeta at 19
x64_encode_shard encK20 := lkSfRtX64_g20_code from kissatMeta at 20
x64_encode_shard encK21 := lkSfRtX64_g21_code from kissatMeta at 21
x64_encode_shard encK22 := lkSfAccX64AllCode from kissatMeta at 22

end LeanQbeTest.T.Lk4fSingleFileKissatImgEnc0
