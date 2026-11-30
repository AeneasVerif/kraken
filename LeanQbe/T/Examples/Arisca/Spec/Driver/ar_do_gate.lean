/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_do_gate` (`Arisca.Spec.Driver.ar_do_gate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_do_gate(cx)` (universal over AIG assignments `ρ`). -/
@[expose] def arDoGateSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (artBytes : List UInt8)
      (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
      (flippedArr : List (BitVec 8))
      (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
      (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
      (gcl gch : List (BitVec 64)) (rsM : List (BitVec 32))
      (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
      (R : Mem 64 → Prop),
      s.I.toNat = g.I ∧ s.M.toNat = g.M ∧ g.M ≤ 0x3FFFFFF0 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.art.toNat + artBytes.length < 2 ^ 64 ∧ 4 * s.nw.toNat ≤ artBytes.length ∧
      160 ≤ stkN.length ∧ 160 ≤ stkP.length ∧ 64 ≤ memoN.length ∧ 64 ≤ memoV.length ∧
      128 ≤ dense.length ∧ 85 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      AigRep g aig olit ∧
      BindRep s g bindArr inNetArr outRefArr ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ ρ : Nat → Bool,
        PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
        RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool) ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
        netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
        gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
        rsMem s rsM rsL rsH rsPool ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (ruleOff' ruleN' partnerArr' stkN' stkP' memoN' : List (BitVec 32))
          (memoV' dense' : List (BitVec 64)) (gsy' : List (BitVec 32))
          (gcl' gch' : List (BitVec 64)) (rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32))
          (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        (s.pos.toNat ≤ s.nw.toNat → s'.pos.toNat ≤ s.nw.toNat) →
        s' = { s with
          pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
          g_lmask := s'.g_lmask, g_tin := s'.g_tin, g_tto := s'.g_tto,
          g_outs := s'.g_outs, g_innet := s'.g_innet, g_inneg := s'.g_inneg,
          g_lnode := s'.g_lnode, g_vs := s'.g_vs } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        partnerArr'.length = partnerArr.length →
        stkN'.length = stkN.length → stkP'.length = stkP.length →
        memoN'.length = memoN.length → memoV'.length = memoV.length →
        dense'.length = dense.length → gsy'.length = gsy.length →
        gcl'.length = gcl.length → gch'.length = gch.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
            SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ ρ : Nat → Bool,
            PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr' ∧
            RulesRep s'.modW (cSig g ρ bindArr) s'
              ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ bytes s'.art artBytes ⋆ aigArraysMem s' aig olit ⋆
          netTablesMem s' bindArr ruleOff' ruleN' partnerArr' flippedArr inNetArr outRefArr ⋆
          gateScratchMem s' stkN' stkP' memoN' memoV' dense' gsy' gcl' gch' ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arDoGateSpec_xfree : Spec.XFree arDoGateSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
