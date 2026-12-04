/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base

/-!
# Spec for `bv_solve_bytes_arisca_native` (`Spec.ArtSolver.bv_solve_bytes_arisca_native`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Top-level native-ABI spec for
`bv_solve_bytes_arisca_native(prog_ptr, prog_len, wmem_ptr, wmem_cap, work_ptr, work_cap)`:
carves the 24-byte `vm_ctx` out of `[work_ptr, work_ptr + work_cap)`, runs `bv_solve_bytes_arisca`
with tier-selected `mem_len` and `fuel`, preserves `(bytes progPtr progBytes ⋆ region wmemPtr
wmemCap.toNat ⋆ region workPtr workCap.toNat ⋆ R)` across all outcomes, and guarantees
`ret = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat`. -/
@[expose] def bvSolveBytesAriscaNativeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ⟨⟩⟩ mem Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
        region workPtr workCap.toNat ⋆ R) mem ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
          region workPtr workCap.toNat ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvSolveBytesAriscaNativeSpec_xfree : bvSolveBytesAriscaNativeSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
