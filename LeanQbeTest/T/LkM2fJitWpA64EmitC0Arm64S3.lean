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
# AAPCS64 Arm64 `seg_cert!` Shard 3/4 (`LkM2fJitWpA64EmitC0Arm64S3`)

Compiles and certifies functions `[13, 17)` of `jitWpA64EmitUnit.mod`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S3

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common

/-- Callee-bound accumulator entering shard 3. -/
@[expose] def s3ExtIn : List (SigEntry × Nat) := jitWpA64EmitExtPre 13

open scoped LeanQbe.T in
seg_cert! s3Cert armTarget armLayout armLegalTarget armLabelClean (jitWpA64EmitSlice 13 4)
  (hints := live) (ext := s3ExtIn) (chunkSize := 1) (maxBound := 4096)

/-- `checkChunksExt` verification for shard 3. -/
theorem s3ExtOk : checkChunksExt s3ExtIn s3Cert.chunks = true := by
  t_kernel_rfl

/-- `CheckedSegGroup` bundle for shard 3. -/
@[expose] noncomputable def s3Group : CheckedSegGroup armTarget armLegalTarget [] 0 4096 :=
  ⟨s3Cert, s3ExtIn, s3ExtOk⟩

end LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S3
