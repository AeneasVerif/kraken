/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base

/-!
# Spec for `bv_solve_bytes_arisca` (`Spec.ArtSolver.bv_solve_bytes_arisca`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical TOCTOU-free top-level spec for
`bv_solve_bytes_arisca(prog_ptr, prog_len, vm_ctx, fuel, work_ptr, work_cap)`:
preserves `WasmMemInv` and host `(bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)`
across all outcomes; `ret = 20#64` certifies `prog.Unsat` for any decoded `BVProg.parse`. -/
@[expose] def bvSolveBytesAriscaSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, vmCtx, _fuel, workPtr, workCap, ⟨⟩⟩ mem Q _X =>
    ∃ (progBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      let Rhost := bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m'

theorem bvSolveBytesAriscaSpec_xfree : bvSolveBytesAriscaSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
