/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base

/-!
# Spec for `bv_solve_bytes` (`Spec.Driver.bv_solve_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical top-level spec for `bv_solve_bytes(prog_ptr, prog_len, work_ptr, work_cap, fuel)`. -/
@[expose] def bvSolveBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, workPtr, workCap, fuel, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
        (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
        Q (r, ⟨⟩) m'

theorem bvSolveBytesSpec_xfree : bvSolveBytesSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Driver
