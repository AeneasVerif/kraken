/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Cert
public import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Cert
meta import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 Arm64 `seg_cert!` Shard 5/6 (`LkM2cJitA64EmitC0Arm64S5`)

Compiles and certifies functions `[25, 29)` of `jitA64EmitUnit.mod`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S5

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common

/-- Callee-bound accumulator entering shard 5. -/
@[expose] def s5ExtIn : List (SigEntry × Nat) := jitA64EmitExtPre 25

open scoped LeanQbe.T in
seg_cert! s5Cert armTarget armLayout armLegalTarget armLabelClean (jitA64EmitSlice 25 4)
  (hints := live) (ext := s5ExtIn) (chunkSize := 1) (maxBound := 4096)

/-- `checkChunksExt` verification for shard 5. -/
theorem s5ExtOk : checkChunksExt s5ExtIn s5Cert.chunks = true := by
  t_kernel_rfl

/-- `CheckedSegGroup` bundle for shard 5. -/
@[expose] noncomputable def s5Group : CheckedSegGroup armTarget armLegalTarget [] 0 4096 :=
  ⟨s5Cert, s5ExtIn, s5ExtOk⟩

end LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S5
