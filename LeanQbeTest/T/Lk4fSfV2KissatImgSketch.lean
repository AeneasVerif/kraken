/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSfV2X64AdPlan
import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2KissatImgChunks
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Pass-1 Sketch Shards `23..39` (V2 `Tc` `10` + `NbHelper` `1` + `Ad` `6` = `17` New Shards)
(`Lk4fSfV2KissatImgSketch`)

Strictly X64-isolated (`checkEnvNoArm`): sketches ONLY the `17` new V2 code chunks; all `23` L1+L1b
sketches (`skSf0..22`) and all `54` Kissat/Bitblast sketches (`NativeCec.sk0..51`,
`NativeBvSolve.sk52..53`) are reused verbatim!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgSketch

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2KissatImgChunks

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgSketch"

x64_sketch_shard skV2Tc0 := v2TcS0
x64_sketch_shard skV2Tc1 := v2TcS1
x64_sketch_shard skV2Tc2 := v2TcS2
x64_sketch_shard skV2Tc3 := v2TcS3
x64_sketch_shard skV2Tc4 := v2TcS4
x64_sketch_shard skV2Tc5 := v2TcS5
x64_sketch_shard skV2Tc6 := v2TcS6
x64_sketch_shard skV2Tc7 := v2TcS7
x64_sketch_shard skV2Tc8 := v2TcS8
x64_sketch_shard skV2Tc9 := v2TcS9
x64_sketch_shard skV2Nb := lkSfV2NbHelperX64AllCode
x64_sketch_shard skV2Ad0 := lkSfV2AdX64_g0_code
x64_sketch_shard skV2Ad1 := lkSfV2AdX64_g1_code
x64_sketch_shard skV2Ad2 := lkSfV2AdX64_g2_code
x64_sketch_shard skV2Ad3 := lkSfV2AdX64_g3_code
x64_sketch_shard skV2Ad4 := lkSfV2AdX64_g4_code
x64_sketch_shard skV2Ad5 := lkSfV2AdX64_g5_code

end LeanQbeTest.T.Lk4fSfV2KissatImgSketch
