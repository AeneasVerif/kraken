/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_install_rule` (`Arisca.Spec.Driver.ar_install_rule`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_install_rule(cx, o, n)`. -/
@[expose] def arInstallRuleSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨cx, o, n, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN partnerArr rsM : List (BitVec 32))
      (rsL rsH : List (BitVec 64)) (rsPool gsy : List (BitVec 32))
      (gcl gch : List (BitVec 64)) (R : Mem 64 → Prop),
      o.toNat < s.n_nets.toNat ∧ n.toNat ≤ 16 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ ruleOff.length ∧ s.n_nets.toNat ≤ ruleN.length ∧
      s.n_nets.toNat ≤ partnerArr.length ∧
      s.rs_n.toNat ≤ s.rs_cap.toNat ∧ s.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
      s.rs_cap.toNat ≤ rsM.length ∧ s.rs_cap.toNat ≤ rsL.length ∧ s.rs_cap.toNat ≤ rsH.length ∧
      s.rs_pcap.toNat ≤ rsPool.length ∧
      80 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < n.toNat,
        MonoSliceOk gsy (5 * i) 80 ∧ (gsy.getD (5 * i) 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < n.toNat, MonoSorted gsy (5 * i)) ∧
      (∀ i < s.rs_n.toNat,
        MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat ∧
        (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∃ σ0 : Nat → Bool, PartnerRep σ0 s.n_nets.toNat partnerArr) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.gsy gsy ⋆
        array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ rsMem s rsM rsL rsH rsPool ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (ruleOff' ruleN' rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32)) (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            (∀ i < n.toNat, ∀ x ∈ symListAt gsy (5 * i), x / 2 < bd) →
            SymsBound rsPool' rsM' s'.rs_n.toNat bd) ∧
          (∀ i < s'.rs_n.toNat,
            MonoSliceOk rsPool' (rsM'.getD i 0#32).toNat s'.rs_ptop.toNat ∧
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ σ : Nat → Bool,
            PartnerRep σ s.n_nets.toNat partnerArr →
            RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool →
            polyEval s.modW σ gsy gsyMOff gcl gch n.toNat =
              bv s.modW (σ (2 * o.toNat)) →
            RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.gsy gsy ⋆ array64 s'.gcl gcl ⋆ array64 s'.gch gch ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arInstallRuleSpec_xfree : Spec.XFree arInstallRuleSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
