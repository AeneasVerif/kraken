/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert

/-!
# Shared Function Slices & Callee-Bound Accumulator for `LkM2fJitWpA64EmitC0Arm64`

Provides `jitWpA64EmitSlice`, `jitWpA64EmitSigBounds`, and `jitWpA64EmitExtPre` so the 4 balanced
AAPCS64 `seg_cert!` shards (`S0`..`S3`) compile in parallel while feeding exact callee stack
bounds into `LinkedCert.ofCheckedSegGroups`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

/-- Contiguous function slice `[start, start + count)` of `jitWpA64EmitUnit.mod.fns`. -/
@[expose] def jitWpA64EmitSlice (start count : Nat) : List Fn :=
  (jitWpA64EmitUnit.mod.fns.drop start).take count

/-- Ordered `(Fn.sig, stackBound)` table across all 17 functions of `jitWpA64EmitUnit.mod`
(`3` reused `CoreVM` wire helpers + `14` strictly-linear Mode-V AArch64 backend functions). -/
@[expose] def jitWpA64EmitSigBounds : List (SigEntry × Nat) :=
  [ (lqb0_load_le.sig, 0)
  , (lqb0_store_le.sig, 0)
  , (lqb0_validate_mod.sig, 48)
  , (jwa_arm_len.sig, 0)
  , (jwa_build_tables.sig, 96)
  , (jwa_put.sig, 16)
  , (jwa_bword.sig, 0)
  , (jwa_emit_stub.sig, 48)
  , (jwa_emit_prologue.sig, 64)
  , (jwa_emit_binop.sig, 64)
  , (jwa_emit_mem.sig, 64)
  , (jwa_emit_call.sig, 64)
  , (jwa_emit_instr.sig, 112)
  , (jwa_emit_fns.sig, 224)
  , (jwa_finish.sig, 272)
  , (jwa_set_meta.sig, 0)
  , (jitwpa64_emit.sig, 352) ]

/-- Callee-bound accumulator prefix preceding index `start` (matching `chunksNextExt`). -/
@[expose] def jitWpA64EmitExtPre (start : Nat) : List (SigEntry × Nat) :=
  (jitWpA64EmitSigBounds.take start).reverse

end LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common
