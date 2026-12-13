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
# AAPCS64 Arm64 `seg_cert!` Shard 2/4 (`LkM2fJitWpA64EmitC0Arm64S2`)

Compiles and certifies functions `[9, 13)` of `jitWpA64EmitUnit.mod`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S2

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common

/-- Callee-bound accumulator entering shard 2. -/
@[expose] def s2ExtIn : List (SigEntry × Nat) := jitWpA64EmitExtPre 9

open scoped LeanQbe.T in
seg_cert! s2Cert armTarget armLayout armLegalTarget armLabelClean (jitWpA64EmitSlice 9 4)
  (hints := live) (ext := s2ExtIn) (chunkSize := 1) (maxBound := 4096)

/-- `checkChunksExt` verification for shard 2. -/
theorem s2ExtOk : checkChunksExt s2ExtIn s2Cert.chunks = true := by
  t_kernel_rfl

/-- `CheckedSegGroup` bundle for shard 2. -/
@[expose] noncomputable def s2Group : CheckedSegGroup armTarget armLegalTarget [] 0 4096 :=
  ⟨s2Cert, s2ExtIn, s2ExtOk⟩

end LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S2
