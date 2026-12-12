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
# AAPCS64 Arm64 `seg_cert!` Shard 4/6 (`LkM2cJitA64EmitC0Arm64S4`)

Compiles and certifies functions `[20, 25)` of `jitA64EmitUnit.mod`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S4

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common

/-- Callee-bound accumulator entering shard 4. -/
@[expose] def s4ExtIn : List (SigEntry × Nat) := jitA64EmitExtPre 20

open scoped LeanQbe.T in
seg_cert! s4Cert armTarget armLayout armLegalTarget armLabelClean (jitA64EmitSlice 20 5)
  (hints := live) (ext := s4ExtIn) (chunkSize := 1) (maxBound := 4096)

/-- `checkChunksExt` verification for shard 4. -/
theorem s4ExtOk : checkChunksExt s4ExtIn s4Cert.chunks = true := by
  t_kernel_rfl

/-- `CheckedSegGroup` bundle for shard 4. -/
@[expose] noncomputable def s4Group : CheckedSegGroup armTarget armLegalTarget [] 0 4096 :=
  ⟨s4Cert, s4ExtIn, s4ExtOk⟩

end LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S4
