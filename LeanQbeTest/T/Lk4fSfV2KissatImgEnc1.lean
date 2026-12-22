/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSfV2X64AdPlan
import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Pass-2 Encode Shards `23..39` for `1,345`-Fn V2 Kissat `RoCodeImage` -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgEnc1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2KissatImgChunks
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgEnc1"

x64_encode_shard encV2_23 := v2TcS0 from v2KissatMeta at 23
x64_encode_shard encV2_24 := v2TcS1 from v2KissatMeta at 24
x64_encode_shard encV2_25 := v2TcS2 from v2KissatMeta at 25
x64_encode_shard encV2_26 := v2TcS3 from v2KissatMeta at 26
x64_encode_shard encV2_27 := v2TcS4 from v2KissatMeta at 27
x64_encode_shard encV2_28 := v2TcS5 from v2KissatMeta at 28
x64_encode_shard encV2_29 := v2TcS6 from v2KissatMeta at 29
x64_encode_shard encV2_30 := v2TcS7 from v2KissatMeta at 30
x64_encode_shard encV2_31 := v2TcS8 from v2KissatMeta at 31
x64_encode_shard encV2_32 := v2TcS9 from v2KissatMeta at 32
x64_encode_shard encV2_33 := lkSfV2NbHelperX64AllCode from v2KissatMeta at 33
x64_encode_shard encV2_34 := lkSfV2AdX64_g0_code from v2KissatMeta at 34
x64_encode_shard encV2_35 := lkSfV2AdX64_g1_code from v2KissatMeta at 35
x64_encode_shard encV2_36 := lkSfV2AdX64_g2_code from v2KissatMeta at 36
x64_encode_shard encV2_37 := lkSfV2AdX64_g3_code from v2KissatMeta at 37
x64_encode_shard encV2_38 := lkSfV2AdX64_g4_code from v2KissatMeta at 38
x64_encode_shard encV2_39 := lkSfV2AdX64_g5_code from v2KissatMeta at 39

end LeanQbeTest.T.Lk4fSfV2KissatImgEnc1
