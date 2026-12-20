/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileSfImgMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-2 Encode Shards `23..43` for `899`-Fn SingleFile `RoCodeImage` (`Lk4fSingleFileSfImgEnc1`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgEnc1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileSfImgMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgEnc1"

x64_encode_shard encSf23 := sfTcS0 from sf899Meta at 23
x64_encode_shard encSf24 := sfTcS1 from sf899Meta at 24
x64_encode_shard encSf25 := sfTcS2 from sf899Meta at 25
x64_encode_shard encSf26 := sfTcS3 from sf899Meta at 26
x64_encode_shard encSf27 := sfTcS4 from sf899Meta at 27
x64_encode_shard encSf28 := sfTcS5 from sf899Meta at 28
x64_encode_shard encSf29 := sfTcS6 from sf899Meta at 29
x64_encode_shard encSf30 := sfTcS7 from sf899Meta at 30
x64_encode_shard encSf31 := sfTcS8 from sf899Meta at 31
x64_encode_shard encSf32 := sfTcS9 from sf899Meta at 32
x64_encode_shard encSf33 := lkSfIndX64_g0_code from sf899Meta at 33
x64_encode_shard encSf34 := lkSfIndX64_g1_code from sf899Meta at 34
x64_encode_shard encSf35 := lkSfIndX64_g2_code from sf899Meta at 35
x64_encode_shard encSf36 := lkSfIndX64_g3_code from sf899Meta at 36
x64_encode_shard encSf37 := lkSfIndX64_g4_code from sf899Meta at 37
x64_encode_shard encSf38 := lkSfIndX64_g5_code from sf899Meta at 38
x64_encode_shard encSf39 := lkSfAdX64_g0_code from sf899Meta at 39
x64_encode_shard encSf40 := lkSfAdX64_g1_code from sf899Meta at 40
x64_encode_shard encSf41 := lkSfAdX64_g2_code from sf899Meta at 41
x64_encode_shard encSf42 := lkSfAdX64_g3_code from sf899Meta at 42
x64_encode_shard encSf43 := sf899Pack.roDirs from sf899Meta at 43

end LeanQbeTest.T.Lk4fSingleFileSfImgEnc1
