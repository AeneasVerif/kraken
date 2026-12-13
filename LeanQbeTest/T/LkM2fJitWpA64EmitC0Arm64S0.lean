/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
public import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
meta import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common
meta import LeanQbe.T.MainHints

/-!
# AAPCS64 Arm64 `seg_cert!` Shard 0/4 (`LkM2fJitWpA64EmitC0Arm64S0`)

Compiles and certifies functions `[0, 5)` of `jitWpA64EmitUnit.mod`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S0

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common

/-- Callee-bound accumulator entering shard 0. -/
@[expose] def s0ExtIn : List (SigEntry × Nat) := jitWpA64EmitExtPre 0

open scoped LeanQbe.T in
seg_cert! s0Cert armTarget armLayout armLegalTarget armLabelClean (jitWpA64EmitSlice 0 5)
  (hints := live) (ext := s0ExtIn) (chunkSize := 1) (maxBound := 4096)

/-- `checkChunksExt` verification for shard 0. -/
theorem s0ExtOk : checkChunksExt s0ExtIn s0Cert.chunks = true := by
  t_kernel_rfl

/-- `CheckedSegGroup` bundle for shard 0. -/
@[expose] noncomputable def s0Group : CheckedSegGroup armTarget armLegalTarget [] 0 4096 :=
  ⟨s0Cert, s0ExtIn, s0ExtOk⟩

end LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S0
