/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_build_R` (`Arisca.Spec.Poly.ar_build_R`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_build_R(cx, v)`. -/
@[expose] def arBuildRSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool : List (BitVec 32)) (flippedArr : List (BitVec 8))
      (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
      (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
      (rpool ix ix2 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      v.toNat < s.n_nets.toNat ∧ ruleN.getD v.toNat 0#32 ≠ cNone32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ s.n_nets.toNat ≤ flippedArr.length ∧
      16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.rcap.toNat ≤ s.qcap.toNat ∧ s.rpcap.toNat < 2 ^ 32 ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.rcap.toNat ≤ rm.length ∧ s.rcap.toNat ≤ rl.length ∧ s.rcap.toNat ≤ rh.length ∧
      s.rcap.toNat ≤ rm2.length ∧ s.rcap.toNat ≤ rl2.length ∧ s.rcap.toNat ≤ rh2.length ∧
      s.rpcap.toNat ≤ rpool.length ∧ s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      ix.length = ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ →
        (∀ w < s.n_nets.toNat, σ (2 * w + 1) = !(σ (2 * w))) ∧
        RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
        rMem s rm rl rh rm2 rl2 rh2 rpool ⋆ array (t := i32) s.ix ix ⋆
        array (t := i32) s.ix2 ix2 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (rm' : List (BitVec 32)) (rl' rh' : List (BitVec 64))
          (rm2' : List (BitVec 32)) (rl2' rh2' : List (BitVec 64))
          (rpool' ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        s' = { s with
          cur_rm := s'.cur_rm, cur_rl := s'.cur_rl, cur_rh := s'.cur_rh,
          cur_rp := s'.cur_rp, cur_nr := s'.cur_nr } →
        rm'.length = rm.length → rl'.length = rl.length → rh'.length = rh.length →
        rm2'.length = rm2.length → rl2'.length = rl2.length → rh2'.length = rh2.length →
        rpool'.length = rpool.length → ix'.length = ix.length → ix2'.length = ix2.length →
        (ok = true →
          let sym := if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat
          let off := (ruleOff.getD v.toNat 0#32).toNat
          (flippedArr.getD v.toNat 0#8 = 0#8 ∧
            s'.cur_rm = s.rs_m + BitVec.ofNat 64 (4 * off) ∧
            s'.cur_rl = s.rs_l + BitVec.ofNat 64 (8 * off) ∧
            s'.cur_rh = s.rs_h + BitVec.ofNat 64 (8 * off) ∧
            s'.cur_rp = s.rs_pool ∧ s'.cur_nr = ruleN.getD v.toNat 0#32) ∨
          (s'.cur_rm = s.rm2 ∧ s'.cur_rl = s.rl2 ∧ s'.cur_rh = s.rh2 ∧
            s'.cur_rp = s.rpool ∧ s'.cur_nr.toNat ≤ s.rcap.toNat ∧
            (∀ σ, Valid σ →
              CurRRep s.modW σ s'.cur_nr.toNat sym rm2' rl2' rh2' rpool') ∧
            (∀ r < s'.cur_nr.toNat, MonoSorted rpool' (rm2'.getD r 0#32).toNat) ∧
            (∀ r < s'.cur_nr.toNat,
              (rpool'.getD (rm2'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
            monoTotalWords rpool' rm2' s'.cur_nr.toNat ≤ s.rpcap.toNat)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
          array (t := i8) s'.flipped flippedArr ⋆ rsMem s' rsM rsL rsH rsPool ⋆
          rMem s' rm' rl' rh' rm2' rl2' rh2' rpool' ⋆ array (t := i32) s'.ix ix' ⋆
          array (t := i32) s'.ix2 ix2' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arBuildRSpec_xfree : Spec.XFree arBuildRSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
