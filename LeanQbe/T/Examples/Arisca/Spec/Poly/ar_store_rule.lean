/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_store_rule` (`Arisca.Spec.Poly.ar_store_rule`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_store_rule(cx, v)`. -/
@[expose] def arStoreRuleSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTl := if s.tc.toNat = 0 then tl0 else tl1
      let srcTh := if s.tc.toNat = 0 then th0 else th1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      v.toNat < s.n_nets.toNat ∧ s.tn.toNat ≤ s.tcap.toNat ∧ s.tcap.toNat < 2 ^ 30 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat srcPool.length ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.pcap.toNat ∧
      (∀ σ, Valid σ →
        polyEval s.modW σ srcPool srcTm srcTl srcTh s.tn.toNat =
          bv s.modW (σ (2 * v.toNat))) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        rsMem s rsM rsL rsH rsPool ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (ruleOff' ruleN' rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32)) (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          (∀ σ, Valid σ → RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool') ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            SymsBound srcPool srcTm s.tn.toNat bd →
            SymsBound rsPool' rsM' s'.rs_n.toNat bd) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ rsMem s' rsM' rsL' rsH' rsPool' ⋆
          tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arStoreRuleSpec_xfree : Spec.XFree arStoreRuleSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
