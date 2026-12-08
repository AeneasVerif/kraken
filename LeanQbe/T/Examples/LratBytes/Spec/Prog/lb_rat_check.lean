/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_rat_check` (`LratBytes.Spec.Prog.lb_rat_check`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T

/-- Exact contract for `lb_rat_check(hdr, pivot, te_base, rat_start, prf_end)`. -/
@[expose] def lbRatCheckSpec : Spec [i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (idx_rs poolUsed poolRem : Nat) (pivot te_base prf_ptr cur0 : BitVec 64)
    (prfBytes : List UInt8) (baseAssign : Assignment) (baseTrail tf : List (BitVec 64))
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, pivot, te_base,
      prf_ptr + BitVec.ofNat 64 idx_rs,
      prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx_rs ≤ prfBytes.length ∧
    IsValidLit c.mv pivot ∧
    poolUsed + poolRem = c.poolInts ∧
    TableRel c.mv c.cap ptrs table PoolUsed ∧
    (∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f) ∧
    let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
    (Eq (prfBytes.At prf_ptr) ⋆
      word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te_base baseAssign baseTrail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆
      word8Array c.cb ptrs ⋆
      PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign)
          baseTrail.length (prfBytes.drop idx_rs) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some bs' =>
         let idx' := prfBytes.length - bs'.length
         r = 1 ∧ bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table PoolUsed ⋆ R) m') →
      Q (r, ()) m'

theorem lbRatCheckSpec_xfree : lbRatCheckSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
