/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_rat_exhaustive` (`LratBytes.Spec.Prog.lb_rat_exhaustive`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T

/-- Exact read-only contract for `lb_rat_exhaustive(hdr, neg_pivot, rat_start, prf_end)`. -/
@[expose] def lbRatExhaustiveSpec : Spec [i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (idx_rs : Nat) (neg_pivot prf_ptr pcur cur : BitVec 64)
    (prfBytes : List UInt8) (ptrs : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, neg_pivot,
      prf_ptr + BitVec.ofNat 64 idx_rs,
      prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx_rs ≤ prfBytes.length ∧
    neg_pivot ≠ 0 ∧
    TableRel c.mv c.cap ptrs table PoolUsed ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      word8Array c.hdr (c.hdrWords pcur cur) ⋆
      word8Array c.cb ptrs ⋆
      PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64),
      r = (if ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) then 1 else 0) →
      Q (r, ()) m

theorem lbRatExhaustiveSpec_xfree : lbRatExhaustiveSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
