/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-1 Sketch Shards `23..43` (SingleFile `Tc` + `Ind` + `Ad` + `NativeBinCb`, `310` Fns)
(`Lk4fSingleFileKissatImgSketch1`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgSketch1"

x64_sketch_shard skSf23 := sfTcS0
x64_sketch_shard skSf24 := sfTcS1
x64_sketch_shard skSf25 := sfTcS2
x64_sketch_shard skSf26 := sfTcS3
x64_sketch_shard skSf27 := sfTcS4
x64_sketch_shard skSf28 := sfTcS5
x64_sketch_shard skSf29 := sfTcS6
x64_sketch_shard skSf30 := sfTcS7
x64_sketch_shard skSf31 := sfTcS8
x64_sketch_shard skSf32 := sfTcS9
x64_sketch_shard skSf33 := lkSfIndX64_g0_code
x64_sketch_shard skSf34 := lkSfIndX64_g1_code
x64_sketch_shard skSf35 := lkSfIndX64_g2_code
x64_sketch_shard skSf36 := lkSfIndX64_g3_code
x64_sketch_shard skSf37 := lkSfIndX64_g4_code
x64_sketch_shard skSf38 := lkSfIndX64_g5_code
x64_sketch_shard skSf39 := lkSfAdX64_g0_code
x64_sketch_shard skSf40 := lkSfAdX64_g1_code
x64_sketch_shard skSf41 := lkSfAdX64_g2_code
x64_sketch_shard skSf42 := lkSfAdX64_g3_code
x64_sketch_shard skNb := kissatNbCode

end LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1
