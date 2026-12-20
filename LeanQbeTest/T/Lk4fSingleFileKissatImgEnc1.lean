/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `23..43` for `1,398`-Fn Kissat `RoCodeImage` (`Lk4fSingleFileKissatImgEnc1`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb
open LeanQbeTest.T.Lk4fSingleFileKissatImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgEnc1"

x64_encode_shard encK23 := sfTcS0 from kissatMeta at 23
x64_encode_shard encK24 := sfTcS1 from kissatMeta at 24
x64_encode_shard encK25 := sfTcS2 from kissatMeta at 25
x64_encode_shard encK26 := sfTcS3 from kissatMeta at 26
x64_encode_shard encK27 := sfTcS4 from kissatMeta at 27
x64_encode_shard encK28 := sfTcS5 from kissatMeta at 28
x64_encode_shard encK29 := sfTcS6 from kissatMeta at 29
x64_encode_shard encK30 := sfTcS7 from kissatMeta at 30
x64_encode_shard encK31 := sfTcS8 from kissatMeta at 31
x64_encode_shard encK32 := sfTcS9 from kissatMeta at 32
x64_encode_shard encK33 := lkSfIndX64_g0_code from kissatMeta at 33
x64_encode_shard encK34 := lkSfIndX64_g1_code from kissatMeta at 34
x64_encode_shard encK35 := lkSfIndX64_g2_code from kissatMeta at 35
x64_encode_shard encK36 := lkSfIndX64_g3_code from kissatMeta at 36
x64_encode_shard encK37 := lkSfIndX64_g4_code from kissatMeta at 37
x64_encode_shard encK38 := lkSfIndX64_g5_code from kissatMeta at 38
x64_encode_shard encK39 := lkSfAdX64_g0_code from kissatMeta at 39
x64_encode_shard encK40 := lkSfAdX64_g1_code from kissatMeta at 40
x64_encode_shard encK41 := lkSfAdX64_g2_code from kissatMeta at 41
x64_encode_shard encK42 := lkSfAdX64_g3_code from kissatMeta at 42
x64_encode_shard encK43 := kissatNbCode from kissatMeta at 43

end LeanQbeTest.T.Lk4fSingleFileKissatImgEnc1
