/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_check_prf` (`LratBytes.Spec.Prog.lb_check_prf`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.T

/-- Exact contract for `lb_check_prf(hdr, prf_end)`. -/
@[expose] def lbCheckPrfSpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (prf_ptr : BitVec 64) (prfBytes : List UInt8) (poolUsed poolRem : Nat)
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem prf_ptr ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      r = (if checkPrfPure c.mv c.nc poolRem table prfBytes then 1 else 0) →
      (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m' →
      Q (r, ()) m'

theorem lbCheckPrfSpec_xfree : lbCheckPrfSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
