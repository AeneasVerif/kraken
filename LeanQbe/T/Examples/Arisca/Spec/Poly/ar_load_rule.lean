/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_load_rule` (`Arisca.Spec.Poly.ar_load_rule`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_load_rule(cx, v)`. -/
@[expose] def arLoadRuleSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      v.toNat < s.n_nets.toNat ∧ ruleN.getD v.toNat 0#32 ≠ cNone32 ∧
      s.tcap.toNat < 2 ^ 30 ∧ s.pcap.toNat < 2 ^ 32 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        rsMem s rsM rsL rsH rsPool ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64)) (pool0' pool1' : List (BitVec 32))
          (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
        s' = { s with tn := s'.tn, ptop := s'.ptop, qn := 0#32 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            SymsBound dstPool dstTm s'.tn.toNat bd) ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
              bv s.modW (σ (2 * v.toNat)))) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
          rsMem s' rsM rsL rsH rsPool ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arLoadRuleSpec_xfree : Spec.XFree arLoadRuleSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
