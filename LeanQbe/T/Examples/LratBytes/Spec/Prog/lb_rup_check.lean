/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_rup_check` (`LratBytes.Spec.Prog.lb_rup_check`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T

/-- Exact RUP/RAT check contract for `lb_rup_check(hdr, id, c_ptr, prf_end)`. -/
@[expose] def lbRupCheckSpec : Spec [i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (id : Nat) (c_ptr prf_ptr : BitVec 64) (prfBytes : List UInt8)
    (idx0 poolUsed poolRem : Nat) (clits ptrs : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, BitVec.ofNat 64 id, c_ptr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    id < c.cap ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx0 ≤ prfBytes.length ∧
    (∀ x ∈ clits, IsValidLit c.mv x) ∧
    (∃ R_c, PoolUsed = (ZeroTermInts c_ptr clits ⋆ R_c)) ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match clauseCheckPure c.mv id clits table (prfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some bs' =>
         let idx' := prfBytes.length - bs'.length
         r = 1 ∧ bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table PoolUsed ⋆ R) m') →
      Q (r, ()) m'

theorem lbRupCheckSpec_xfree : lbRupCheckSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
