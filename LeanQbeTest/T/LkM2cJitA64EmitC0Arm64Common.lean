/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Cert

/-!
# Shared Function Slices & Callee-Bound Accumulator for `LkM2cJitA64EmitC0Arm64`

Provides `jitA64EmitSlice`, `jitA64EmitSigBounds`, and `jitA64EmitExtPre` so the 6 independent
AAPCS64 `seg_cert!` shards (`S0`..`S5`) compile in parallel while feeding exact callee stack bounds
into `LinkedCert.ofCheckedSegGroups`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64

/-- Contiguous function slice `[start, start + count)` of `jitA64EmitUnit.mod.fns`. -/
@[expose] def jitA64EmitSlice (start count : Nat) : List Fn :=
  (jitA64EmitUnit.mod.fns.drop start).take count

/-- Ordered `(Fn.sig, stackBound)` table across all 29 functions of `jitA64EmitUnit.mod`
for parallel `CheckedSegGroup` sharding. -/
@[expose] def jitA64EmitSigBounds : List (SigEntry × Nat) :=
  [ (lqb0_load_le.sig, 0)
  , (lqb0_store_le.sig, 0)
  , (lqb0_mem_width.sig, 0)
  , (lqb0_validate_mod.sig, 48)
  , (lqb0_find_fn.sig, 48)
  , (jea_instr_valid.sig, 96)
  , (jea_guard_ok.sig, 32)
  , (jea_jump_ok.sig, 16)
  , (jea_module_ok.sig, 176)
  , (jea_emit_len.sig, 112)
  , (jea_pc_map.sig, 192)
  , (jea_wrap_fn.sig, 320)
  , (jea_wrap_mod.sig, 400)
  , (jea_arm_len.sig, 0)
  , (jea_code_arm_len.sig, 48)
  , (jea_fn_start.sig, 112)
  , (jea_put.sig, 16)
  , (jea_bword.sig, 0)
  , (jea_emit_stub.sig, 48)
  , (jea_emit_prologue.sig, 64)
  , (jea_emit_binop.sig, 64)
  , (jea_emit_mem.sig, 64)
  , (jea_emit_call.sig, 64)
  , (jea_emit_check.sig, 48)
  , (jea_emit_instr.sig, 112)
  , (jea_emit_fns.sig, 224)
  , (jea_materialize.sig, 432)
  , (jea_finish.sig, 272)
  , (jita64_emit.sig, 464) ]

/-- Callee-bound accumulator prefix preceding index `start` (matching `chunksNextExt`). -/
@[expose] def jitA64EmitExtPre (start : Nat) : List (SigEntry × Nat) :=
  (jitA64EmitSigBounds.take start).reverse

end LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common
