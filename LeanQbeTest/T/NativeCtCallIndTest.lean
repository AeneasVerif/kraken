/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Common.NativeCtCallIndX64
import LeanQbeTest.T.Common.NativeCtCallIndArm64
meta import LeanQbe.T.Native.Std3Guard

/-!
# Dual-Arch Native Constant-Time Indirect Call Suite (`NativeCtCallIndTest`)

Leaf test (`rdeps == 0`, private `import`s only per M6, `<= std3`) combining x86-64 (`call *%reg`)
and AArch64 (`BLR xN`) Native `CtCheck` verification:
1. Public-target indirect calls pass `ctCheckProgInd = true` on both architectures and lift to
   `byteSem` constant-time noninterference (`tr₁ = tr₂`).
2. Secret-target indirect calls (`call *%rdi`, `BLR X0`), legacy empty-`indTargets` checks
   (`ctCheckProg`), indirect jumps/branches (`jmp *%rsi`, `BR X1`), and memory-indirect calls
   (`call *(%rsi)`) are all rejected (`= false`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeCtCallIndTest

open LeanQbeTest.T.Common.NativeCtCallIndX64
open LeanQbeTest.T.Common.NativeCtCallIndArm64

theorem dual_arch_pub_callInd_accepted :
    x64PosPubCallIndRes = true ∧ arm64PosPubBlrRes = true :=
  ⟨x64_pos_pub_callInd_accepted, arm64_pos_pub_blr_accepted⟩
#assert_std3 dual_arch_pub_callInd_accepted

theorem dual_arch_callInd_negatives_rejected :
    (x64NegSecCallIndRes = false ∧ x64NegCallIndLegacyRes = false ∧
      x64NegIndJmpUnderIndRes = false ∧ x64NegCallMemUnderIndRes = false) ∧
    (arm64NegSecBlrRes = false ∧ arm64NegBlrLegacyRes = false ∧
      arm64NegIndBrUnderIndRes = false) :=
  ⟨⟨x64_neg_sec_callInd_rejected, x64_neg_callInd_legacy_rejected,
    x64_neg_ind_jmp_under_ind_rejected, x64_neg_call_mem_under_ind_rejected⟩,
   ⟨arm64_neg_sec_blr_rejected, arm64_neg_blr_legacy_rejected,
    arm64_neg_ind_br_under_ind_rejected⟩⟩
#assert_std3 dual_arch_callInd_negatives_rejected

#assert_std3 x64_indCall_constantTime
#assert_std3 arm64_indCall_constantTime

end LeanQbeTest.T.NativeCtCallIndTest
