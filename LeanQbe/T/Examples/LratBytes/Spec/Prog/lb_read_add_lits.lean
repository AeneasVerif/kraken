/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_read_add_lits` (`LratBytes.Spec.Prog.lb_read_add_lits`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T

/-- Exact contract for `lb_read_add_lits(hdr, prf_end)`. -/
@[expose] def lbReadAddLitsSpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (prf_ptr : BitVec 64) (prfBytes : List UInt8) (idx0 poolUsed poolRem : Nat)
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx0 ≤ prfBytes.length ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match readAddLitsPure c.mv poolRem (prfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some (clits, poolRem', bs') =>
         let c_ptr := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
         let idx' := prfBytes.length - bs'.length
         r = (if clits.isEmpty then 2 else 1) ∧
         bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         clits.length + 1 + poolRem' = poolRem ∧
         c_ptr ≠ 0 ∧
         (∀ x ∈ clits, IsValidLit c.mv x) ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c (poolUsed + (clits.length + 1)) poolRem'
             (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table (PoolUsed ⋆ ZeroTermInts c_ptr clits) ⋆ R) m') →
      Q (r, ()) m'

theorem lbReadAddLitsSpec_xfree : lbReadAddLitsSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
