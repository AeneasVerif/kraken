/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_parse_dimacs_body` (`LratBytes.Spec.Prog.lb_parse_dimacs_body`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.T

/-- Exact contract for `lb_parse_dimacs_body(cnf_end, hdr)`. -/
@[expose] def lbParseDimacsBodySpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (idx0 : Nat)
    (R : Mem 64 → Prop),
    args = (cnf_ptr + BitVec.ofNat 64 cnfBytes.length, c.hdr, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    idx0 ≤ cnfBytes.length ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆
      WorkState c 0 c.poolInts (cnf_ptr + BitVec.ofNat 64 idx0)
        (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (cnfBytes.At cnf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some (clauses, poolRem') =>
         r = 1 ∧ clauses.length = c.nc ∧ poolRem' ≤ c.poolInts ∧
         ∃ (ptrs : List (BitVec 64)) (PoolUsed : Mem 64 → Prop),
           (Eq (cnfBytes.At cnf_ptr) ⋆
             WorkState c (c.poolInts - poolRem') poolRem'
               (cnf_ptr + BitVec.ofNat 64 idx0)
               ptrs (initClauseTable c.cap clauses) PoolUsed ⋆ R) m') →
      Q (r, ()) m'

theorem lbParseDimacsBodySpec_xfree : lbParseDimacsBodySpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
