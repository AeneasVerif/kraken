/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-1 Sketch Shards `0..22` (SingleFile `Rt` + `Acc`, `605` Fns)
(`Lk4fSingleFileKissatImgSketch0`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgSketch0"

x64_sketch_shard skSf0 := lkSfRtX64_g0_code
x64_sketch_shard skSf1 := lkSfRtX64_g1_code
x64_sketch_shard skSf2 := lkSfRtX64_g2_code
x64_sketch_shard skSf3 := lkSfRtX64_g3_code
x64_sketch_shard skSf4 := lkSfRtX64_g4_code
x64_sketch_shard skSf5 := lkSfRtX64_g5_code
x64_sketch_shard skSf6 := lkSfRtX64_g6_code
x64_sketch_shard skSf7 := lkSfRtX64_g7_code
x64_sketch_shard skSf8 := lkSfRtX64_g8_code
x64_sketch_shard skSf9 := lkSfRtX64_g9_code
x64_sketch_shard skSf10 := lkSfRtX64_g10_code
x64_sketch_shard skSf11 := lkSfRtX64_g11_code
x64_sketch_shard skSf12 := lkSfRtX64_g12_code
x64_sketch_shard skSf13 := lkSfRtX64_g13_code
x64_sketch_shard skSf14 := lkSfRtX64_g14_code
x64_sketch_shard skSf15 := lkSfRtX64_g15_code
x64_sketch_shard skSf16 := lkSfRtX64_g16_code
x64_sketch_shard skSf17 := lkSfRtX64_g17_code
x64_sketch_shard skSf18 := lkSfRtX64_g18_code
x64_sketch_shard skSf19 := lkSfRtX64_g19_code
x64_sketch_shard skSf20 := lkSfRtX64_g20_code
x64_sketch_shard skSf21 := lkSfRtX64_g21_code
x64_sketch_shard skSf22 := lkSfAccX64AllCode

end LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
