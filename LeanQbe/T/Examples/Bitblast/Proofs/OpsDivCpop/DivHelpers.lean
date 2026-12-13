/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Pure Loop Invariant & Postcondition Helpers for `bv_blast_udiv_umod`
(`Proofs.OpsDivCpop.DivHelpers`)

Pure arithmetic bounds, loop-invariant definitions, invariant-step transitions, and postcondition
closers for `bv_blast_udiv_umod` (`0` hand-copied C0 ASTs).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

/-! ## Pure Arithmetic Helpers -/

private theorem step_mul_12_add {base step w k : Nat}
    (h : k ≤ base + step * (12 * w) + 9 * w + 3 * w) :
    k ≤ base + (step + 1) * (12 * w) := by
  have hs : (step + 1) * (12 * w) = step * (12 * w) + 12 * w := Nat.succ_mul step (12 * w)
  c0_grind

public theorem step_mul_12_le {step w : Nat} (hlt : step < w) :
    step * (12 * w) + 12 * w ≤ 12 * w * w := by
  have hs : step * (12 * w) + 12 * w = (step + 1) * (12 * w) := (Nat.succ_mul step (12 * w)).symm
  have h1 : (step + 1) * (12 * w) ≤ w * (12 * w) := Nat.mul_le_mul_right _ hlt
  have h2 : w * (12 * w) = 12 * w * w := by rw [Nat.mul_comm w (12 * w), Nat.mul_assoc]
  c0_grind

public theorem udiv_w_sub1_eq {w : BitVec 32} (hw : 0 < w.toNat) :
    w - (1 : BitVec 32) = BitVec.ofNat 32 (w.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem udiv_wn_idx_toNat (n_off w : BitVec 32) {step : Nat}
    (hstep : step < w.toNat) (hn_fit : n_off.toNat + w.toNat < 2 ^ 32) :
    (n_off + (w - (1 : BitVec 32) - BitVec.ofNat 32 step)).toNat =
      n_off.toNat + (w.toNat - 1 - step) := by
  wnf_omega

private theorem udiv_off_add_sub1_toNat (off : BitVec 32) {k : Nat}
    (hk1 : 1 ≤ k) (hfit : off.toNat + k < 2 ^ 32) :
    (off + BitVec.ofNat 32 k - (1 : BitVec 32)).toNat = off.toNat + (k - 1) := by
  wnf_omega

public theorem udiv_alloc_next {w : BitVec 32} {c : Nat} {hdr0 hdrK : BVHdrState}
    (hcap32 : hdr0.lits_cap.toNat < 2 ^ 32) (hfK : hdr0.DcBlastFrame hdrK)
    (hlcapK : hdrK.lits_len.toNat ≤ hdrK.lits_cap.toNat)
    (hlK : hdrK.lits_len.toNat = hdr0.lits_len.toNat + c * w.toNat)
    (hfit : w.toNat ≤ hdrK.lits_cap.toNat - hdrK.lits_len.toNat) :
    let hdrN : BVHdrState := { hdrK with lits_len := hdrK.lits_len + w }
    hdrN.lits_len.toNat = hdr0.lits_len.toNat + (c + 1) * w.toNat ∧
      hdrN.lits_len.toNat ≤ hdrN.lits_cap.toNat ∧
      hdr0.DcBlastFrame hdrN := by
  have hcap : hdrK.lits_cap.toNat = hdr0.lits_cap.toNat := by rw [hfK.lits_cap]
  have hadd : (hdrK.lits_len + w).toNat = hdrK.lits_len.toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  exact ⟨by dsimp only; rw [hadd, hlK, Nat.succ_mul]; c0_grind,
    by dsimp only; rw [hadd]; c0_grind, hfK.with_lits_len (hdrK.lits_len + w)⟩

public theorem udiv_alloc5_facts {n_off d_off w : BitVec 32} {hdr0 : BVHdrState}
    {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    (hinv0 : AigInv hdr0 g0 aw0 ht0)
    (hlcap0 : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat)
    (hwfn0 : SliceLitsWf hdr0 lp0 n_off.toNat w.toNat)
    (hwfd0 : SliceLitsWf hdr0 lp0 d_off.toNat w.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat)
    (hfit3 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w + w).toNat)
    (hfit4 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w + w + w).toNat)
    (hfit5 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w + w + w + w).toNat) :
    let q_off := hdr0.lits_len + w
    let r_off := q_off + w
    let rp_off := r_off + w
    let diff_off := rp_off + w
    let hdr5 : BVHdrState := { hdr0 with lits_len := diff_off + w }
    hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat ∧
      hdr0.DcBlastFrame hdr5 ∧
      AigInv hdr5 g0 aw0 ht0 ∧
      SliceLitsWf hdr5 lp0 n_off.toNat w.toNat ∧
      SliceLitsWf hdr5 lp0 d_off.toNat w.toNat ∧
      q_off.toNat = hdr0.lits_len.toNat + w.toNat ∧
      r_off.toNat = q_off.toNat + w.toNat ∧
      rp_off.toNat = r_off.toNat + w.toNat ∧
      diff_off.toNat = rp_off.toNat + w.toNat ∧
      diff_off.toNat + w.toNat = hdr5.lits_len.toNat := by
  have := hdr0.lits_cap.isLt
  have := hwfn0.1
  have := hwfd0.1
  have h1 : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  have h2 : (hdr0.lits_len + w + w).toNat = (hdr0.lits_len + w).toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  have h3 : (hdr0.lits_len + w + w + w).toNat = (hdr0.lits_len + w + w).toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  have h4 : (hdr0.lits_len + w + w + w + w).toNat =
      (hdr0.lits_len + w + w + w).toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  have h5 : (hdr0.lits_len + w + w + w + w + w).toNat =
      (hdr0.lits_len + w + w + w + w).toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
  exact ⟨by dsimp only; c0_grind, blastFrame_with_lits_len hdr0 _, { hinv0 with },
    ⟨by dsimp only; c0_grind, hwfn0.2⟩, ⟨by dsimp only; c0_grind, hwfd0.2⟩,
    h1, h2, h3, h4, h5.symm⟩

/-! ## Postcondition Signature & OOM / Done Closers -/

public abbrev UdivPostFn (h : Val i64) (n_off d_off w want_rem : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
    (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)) (m' : Mem 64),
    hdr0.DcBlastFrame hdr' → g0 ≤ g' →
    g'.nodes.size ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) →
    AigInv hdr' g' aw' ht' → lp'.length = lp0.length →
    (∀ p, p < hdr0.lits_len.toNat → lp'.getD p 0#32 = lp0.getD p 0#32) →
    (hdr0.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
    (hdr0.oom = 0#32 → hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
      (0 < w.toNat → hdr0.lits_ptr ≠ 0#64) →
      n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat →
      d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat →
      5 * w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat →
      g0.A + 1 + g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ hdr0.aig_cap.toNat →
      g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ bvMaxGates → hdr'.oom = 0#32) →
    (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32 ∧ hdr'.lits_len = hdr0.lits_len) →
    (hdr'.oom = 0#32 → ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
      hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat ∧ SliceLitsWf hdr' lp' ret.toNat w.toNat ∧
      ∀ ρ, sliceVal g' ρ lp' ret.toNat w.toNat =
        if want_rem ≠ 0#32 then
          sliceVal g0 ρ lp0 n_off.toNat w.toNat % sliceVal g0 ρ lp0 d_off.toNat w.toNat
        else
          sliceVal g0 ρ lp0 n_off.toNat w.toNat / sliceVal g0 ρ lp0 d_off.toNat w.toNat) →
    (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m' →
    Q (ret, ()) m'

public theorem udiv_oom_ret_q {h : Val i64} {n_off d_off w want_rem : BitVec 32}
    {hdr0 hdrF : BVHdrState} {g0 gF : Aig} {awF : List (BitVec 64)}
    {htF lp0 lpF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i32]}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hf : hdr0.DcBlastFrame hdrF) (hle : g0 ≤ gF)
    (hnd : gF.nodes.size ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat))
    (hinv : AigInv hdrF gF awF htF) (hlen : lpF.length = lp0.length)
    (hpres : ∀ p, p < hdr0.lits_len.toNat → lpF.getD p 0#32 = lp0.getD p 0#32)
    (hoom : hdrF.oom ≠ 0#32) (hlenc : hdrF.lits_len = hdr0.lits_len)
    (hnob : hdr0.oom = 0#32 → hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
      (0 < w.toNat → hdr0.lits_ptr ≠ 0#64) →
      n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat →
      d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat →
      5 * w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat →
      g0.A + 1 + g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ hdr0.aig_cap.toNat →
      g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ bvMaxGates → False)
    (hmem : (bvHdrMem h hdrF ⋆ array64 hdrF.aig_ptr awF ⋆
      array (t := i32) hdrF.ht_ptr htF ⋆ array (t := i32) hdrF.lits_ptr lpF ⋆ R) mF) :
    Q (0xFFFFFFFF#32, ()) mF :=
  hQ 0xFFFFFFFF#32 hdrF gF awF htF lpF mF hf hle hnd hinv hlen hpres
    (fun _ => hoom)
    (fun h0 h1 h2 h3 h4 h5 h6 h7 => False.elim (hnob h0 h1 h2 h3 h4 h5 h6 h7))
    (fun _ => ⟨rfl, hlenc⟩) (fun hz => False.elim (hoom hz)) hmem

public theorem udiv_alloc_oom_post {h : Val i64} {n_off d_off w want_rem : BitVec 32}
    {c : Nat} {hdr0 hdrK : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)}
    {ht0 lp0 : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i32]}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hc5 : c + 1 ≤ 5) (hfK : hdr0.DcBlastFrame hdrK) (haigK : hdrK.aig_len = hdr0.aig_len)
    (hlK : hdrK.lits_len.toNat = hdr0.lits_len.toNat + c * w.toNat)
    (hinv0 : AigInv hdr0 g0 aw0 ht0)
    (hnofit : ¬ (w.toNat ≤ hdrK.lits_cap.toNat - hdrK.lits_len.toNat))
    (hmF : (bvHdrMem h { hdrK with lits_len := hdr0.lits_len, oom := 1#32 } ⋆
      array64 hdrK.aig_ptr aw0 ⋆ array (t := i32) hdrK.ht_ptr ht0 ⋆
      array (t := i32) hdrK.lits_ptr lp0 ⋆ R) mF) :
    Q (0xFFFFFFFF#32, ()) mF := by
  have hcap : hdrK.lits_cap.toNat = hdr0.lits_cap.toNat := by rw [hfK.lits_cap]
  have hmul : (c + 1) * w.toNat ≤ 5 * w.toNat := Nat.mul_le_mul_right _ hc5
  rw [Nat.succ_mul] at hmul
  have hinvK := aigInv_of_dcBlastFrame hinv0 hfK haigK
  exact udiv_oom_ret_q hQ (hfK.with_lits_len_oom hdr0.lits_len 1#32) (Aig.extends_rfl g0)
    (by simp) { hinvK with } rfl (fun _ _ => rfl) (by simp) rfl
    (fun _ _ _ _ _ h5 _ _ => hnofit (by c0_grind)) hmF

/-! ## Inner Array-Manipulation Loop Invariants & Pure Step Lemmas -/

public abbrev udivZeroQrInv (h : BitVec 64) (w q_off r_off : BitVec 32)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  st.1 ≤ w.toNat ∧ st.2.length = lp0.length ∧
    (∀ p, ¬ (q_off.toNat ≤ p ∧ p < q_off.toNat + st.1) →
      ¬ (r_off.toNat ≤ p ∧ p < r_off.toNat + st.1) → st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    (∀ j, j < st.1 → st.2.getD (q_off.toNat + j) 0#32 = 0#32) ∧
    (∀ j, j < st.1 → st.2.getD (r_off.toNat + j) 0#32 = 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public theorem udiv_zero_qr_step {h : BitVec 64} {w q_off r_off : BitVec 32} {idx : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp0 lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml' : Mem 64}
    (hlt : idx < w.toNat) (hqi_lt : q_off.toNat + idx < lp.length)
    (hri_lt : r_off.toNat + idx < lp.length)
    (hdisj : DisjointSlice q_off.toNat w.toNat r_off.toNat w.toNat)
    (hlen : lp.length = lp0.length)
    (hpres : ∀ p, ¬ (q_off.toNat ≤ p ∧ p < q_off.toNat + idx) →
      ¬ (r_off.toNat ≤ p ∧ p < r_off.toNat + idx) → lp.getD p 0#32 = lp0.getD p 0#32)
    (hqz : ∀ j, j < idx → lp.getD (q_off.toNat + j) 0#32 = 0#32)
    (hrz : ∀ j, j < idx → lp.getD (r_off.toNat + j) 0#32 = 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr
        ((lp.set (q_off.toNat + idx) 0#32).set (r_off.toNat + idx) 0#32) ⋆ R) ml') :
    udivZeroQrInv h w q_off r_off hdr aw ht lp0 R
      (idx + 1, (lp.set (q_off.toNat + idx) 0#32).set (r_off.toNat + idx) 0#32) ml' := by
  unfold DisjointSlice at hdisj
  refine ⟨by c0_grind, by simp [hlen], ?_, ?_, ?_, hm'⟩
  · intro p hpq hpr
    rw [getD_set_ne _ _ _ _ _ (by c0_grind), getD_set_ne _ _ _ _ _ (by c0_grind)]
    exact hpres p (by c0_grind) (by c0_grind)
  · intro j hj
    by_cases hji : j = idx
    · subst hji
      rw [getD_set_ne _ _ _ _ _ (by c0_grind), getD_set_self lp 0#32 _ hqi_lt]
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind), getD_set_ne _ _ _ _ _ (by c0_grind)]
      exact hqz j (by c0_grind)
  · intro j hj
    by_cases hji : j = idx
    · subst hji
      exact getD_set_self _ 0#32 _ (by simp [hri_lt])
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind), getD_set_ne _ _ _ _ _ (by c0_grind)]
      exact hrz j (by c0_grind)

public theorem udiv_zero_qr_done {n_off d_off w q_off r_off : BitVec 32}
    {hdr5 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 lpz : List (BitVec 32)}
    (hinv5 : AigInv hdr5 g0 aw0 ht0)
    (hn : n_off.toNat + w.toNat ≤ q_off.toNat) (hd : d_off.toNat + w.toNat ≤ q_off.toNat)
    (hq_lt_r : q_off.toNat + w.toNat ≤ r_off.toNat)
    (hr_le : r_off.toNat + w.toNat ≤ hdr5.lits_len.toNat)
    (hwfn5 : SliceLitsWf hdr5 lp0 n_off.toNat w.toNat)
    (hwfd5 : SliceLitsWf hdr5 lp0 d_off.toNat w.toNat)
    (hz_pres : ∀ p, ¬ (q_off.toNat ≤ p ∧ p < q_off.toNat + w.toNat) →
      ¬ (r_off.toNat ≤ p ∧ p < r_off.toNat + w.toNat) → lpz.getD p 0#32 = lp0.getD p 0#32)
    (hqz : ∀ j, j < w.toNat → lpz.getD (q_off.toNat + j) 0#32 = 0#32)
    (hrz : ∀ j, j < w.toNat → lpz.getD (r_off.toNat + j) 0#32 = 0#32) :
    (∀ p, p < q_off.toNat → lpz.getD p 0#32 = lp0.getD p 0#32) ∧
      SliceLitsWf hdr5 lpz n_off.toNat w.toNat ∧
      SliceLitsWf hdr5 lpz d_off.toNat w.toNat ∧
      SliceLitsWf hdr5 lpz q_off.toNat w.toNat ∧
      SliceLitsWf hdr5 lpz r_off.toNat w.toNat ∧
      (∀ ρ, sliceVal g0 ρ lpz q_off.toNat w.toNat = 0#w.toNat) ∧
      (∀ ρ, sliceVal g0 ρ lpz r_off.toNat w.toNat = 0#w.toNat) := by
  have hp0 : ∀ p, p < q_off.toNat → lpz.getD p 0#32 = lp0.getD p 0#32 :=
    fun p hp => hz_pres p (by c0_grind) (by c0_grind)
  exact ⟨hp0,
    sliceLitsWf_of_agree (fun p _ _ => hp0 p (by c0_grind)) hwfn5,
    sliceLitsWf_of_agree (fun p _ _ => hp0 p (by c0_grind)) hwfd5,
    sliceLitsWf_zero_of_all (aig_len_pos_of_inv hinv5) (by c0_grind) hqz,
    sliceLitsWf_zero_of_all (aig_len_pos_of_inv hinv5) hr_le hrz,
    fun _ => sliceVal_zero_of_all hqz,
    fun _ => sliceVal_zero_of_all hrz⟩

public abbrev udivShiftRpInv (h : BitVec 64) (w r_off rp_off : BitVec 32)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  1 ≤ st.1 ∧ st.1 ≤ w.toNat ∧ st.2.length = lp0.length ∧
    (∀ p, ¬ (rp_off.toNat + 1 ≤ p ∧ p < rp_off.toNat + st.1) →
      st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    (∀ j, 1 ≤ j → j < st.1 →
      st.2.getD (rp_off.toNat + j) 0#32 = lp0.getD (r_off.toNat + (j - 1)) 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public theorem udiv_shift_rp_step {h : BitVec 64} {w r_off rp_off : BitVec 32} {k : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp1 lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml' : Mem 64}
    (hk1 : 1 ≤ k) (hlt : k < w.toNat) (hrpk_lt : rp_off.toNat + k < lp.length)
    (hdisj : DisjointSlice rp_off.toNat w.toNat r_off.toNat w.toNat)
    (hlen : lp.length = lp1.length)
    (hpres : ∀ p, ¬ (rp_off.toNat + 1 ≤ p ∧ p < rp_off.toNat + k) →
      lp.getD p 0#32 = lp1.getD p 0#32)
    (hsh : ∀ j, 1 ≤ j → j < k →
      lp.getD (rp_off.toNat + j) 0#32 = lp1.getD (r_off.toNat + (j - 1)) 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr
        (lp.set (rp_off.toNat + k) (lp.getD (r_off.toNat + (k - 1)) 0#32)) ⋆ R) ml') :
    udivShiftRpInv h w r_off rp_off hdr aw ht lp1 R
      (k + 1, lp.set (rp_off.toNat + k) (lp.getD (r_off.toNat + (k - 1)) 0#32)) ml' := by
  unfold DisjointSlice at hdisj
  refine ⟨by c0_grind, by c0_grind, by simp [hlen], ?_, ?_, hm'⟩
  · intro p hp; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hpres p (by c0_grind)
  · intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk
      rw [getD_set_self lp 0#32 _ hrpk_lt]; exact hpres _ (by c0_grind)
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hsh j hj1 (by c0_grind)

public theorem udiv_shift_rp_bounds {w r_off rp_off : BitVec 32} {k : Nat}
    {lpr : List (BitVec 32)}
    (hk1 : 1 ≤ k) (hk_lt : k < w.toNat)
    (hr_fit : r_off.toNat + w.toNat < 2 ^ 32)
    (hrp_fit : rp_off.toNat + w.toNat < 2 ^ 32)
    (hr_lp : r_off.toNat + w.toNat ≤ lpr.length)
    (hrp_lp : rp_off.toNat + w.toNat ≤ lpr.length) :
    (r_off + BitVec.ofNat 32 k - (1 : BitVec 32)).toNat = r_off.toNat + (k - 1) ∧
      (rp_off + BitVec.ofNat 32 k).toNat = rp_off.toNat + k ∧
      (r_off + BitVec.ofNat 32 k - (1 : BitVec 32)).toNat < lpr.length ∧
      (rp_off + BitVec.ofNat 32 k).toNat < lpr.length ∧
      ∀ (hlt : (r_off + BitVec.ofNat 32 k - (1 : BitVec 32)).toNat < lpr.length),
        lpr[(r_off + BitVec.ofNat 32 k - (1 : BitVec 32)).toNat]'hlt =
          lpr.getD (r_off.toNat + (k - 1)) 0#32 := by
  have hrk1 := udiv_off_add_sub1_toNat r_off hk1 (by c0_grind)
  have hrpk := bv32_add_ofNat_toNat rp_off (j := k) (by c0_grind)
  exact ⟨hrk1, hrpk, by c0_grind, by c0_grind,
    fun hlt => by rw [getElem_eq_getD lpr 0#32 hlt, hrk1]⟩

public abbrev udivShiftQInv (h : BitVec 64) (w q_off : BitVec 32)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  st.1 ≤ w.toNat - 1 ∧ st.2.length = lp0.length ∧
    (∀ p, ¬ (q_off.toNat + st.1 + 1 ≤ p ∧ p < q_off.toNat + w.toNat) →
      st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    (∀ j, st.1 < j → j < w.toNat →
      st.2.getD (q_off.toNat + j) 0#32 = lp0.getD (q_off.toNat + (j - 1)) 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public theorem udiv_shift_q_step {h : BitVec 64} {w q_off : BitVec 32} {k : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp4 lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml' : Mem 64}
    (hk_pos : 0 < k) (hle : k ≤ w.toNat - 1) (hqk_lt : q_off.toNat + k < lp.length)
    (hlen : lp.length = lp4.length)
    (hpres : ∀ p, ¬ (q_off.toNat + k + 1 ≤ p ∧ p < q_off.toNat + w.toNat) →
      lp.getD p 0#32 = lp4.getD p 0#32)
    (hsh : ∀ j, k < j → j < w.toNat →
      lp.getD (q_off.toNat + j) 0#32 = lp4.getD (q_off.toNat + (j - 1)) 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr
        (lp.set (q_off.toNat + k) (lp.getD (q_off.toNat + (k - 1)) 0#32)) ⋆ R) ml') :
    udivShiftQInv h w q_off hdr aw ht lp4 R
      (k - 1, lp.set (q_off.toNat + k) (lp.getD (q_off.toNat + (k - 1)) 0#32)) ml' := by
  refine ⟨by c0_grind, by simp [hlen], ?_, ?_, hm'⟩
  · intro p hp; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hpres p (by c0_grind)
  · intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk
      rw [getD_set_self lp 0#32 _ hqk_lt]; exact hpres _ (by c0_grind)
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hsh j (by c0_grind) hj2

public theorem udiv_shift_q_bounds {w q_off : BitVec 32} {kq : Nat}
    {lpq : List (BitVec 32)}
    (hkq_pos : 0 < kq) (hq_le : kq ≤ w.toNat - 1)
    (hq_fit : q_off.toNat + w.toNat < 2 ^ 32)
    (hq_lp : q_off.toNat + w.toNat ≤ lpq.length) :
    (q_off + BitVec.ofNat 32 kq - (1 : BitVec 32)).toNat = q_off.toNat + (kq - 1) ∧
      (q_off + BitVec.ofNat 32 kq).toNat = q_off.toNat + kq ∧
      (q_off + BitVec.ofNat 32 kq - (1 : BitVec 32)).toNat < lpq.length ∧
      (q_off + BitVec.ofNat 32 kq).toNat < lpq.length ∧
      ∀ (hlt : (q_off + BitVec.ofNat 32 kq - (1 : BitVec 32)).toNat < lpq.length),
        lpq[(q_off + BitVec.ofNat 32 kq - (1 : BitVec 32)).toNat]'hlt =
          lpq.getD (q_off.toNat + (kq - 1)) 0#32 := by
  have hqk1 := udiv_off_add_sub1_toNat q_off hkq_pos (by c0_grind)
  have hqk := bv32_add_ofNat_toNat q_off (j := kq) (by c0_grind)
  exact ⟨hqk1, hqk, by c0_grind, by c0_grind,
    fun hlt => by rw [getElem_eq_getD lpq 0#32 hlt, hqk1]⟩

public abbrev udivZeroRpInv (h : BitVec 64) (w rp_off : BitVec 32)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  st.1 ≤ w.toNat ∧ st.2.length = lp0.length ∧
    (∀ p, ¬ (rp_off.toNat ≤ p ∧ p < rp_off.toNat + st.1) →
      st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    (∀ j, j < st.1 → st.2.getD (rp_off.toNat + j) 0#32 = 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public theorem udiv_zero_rp_step {h : BitVec 64} {w rp_off : BitVec 32} {k : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lpW lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml' : Mem 64}
    (hlt : k < w.toNat) (hrpk_lt : rp_off.toNat + k < lp.length)
    (hlen : lp.length = lpW.length)
    (hpres : ∀ p, ¬ (rp_off.toNat ≤ p ∧ p < rp_off.toNat + k) →
      lp.getD p 0#32 = lpW.getD p 0#32)
    (hrz : ∀ j, j < k → lp.getD (rp_off.toNat + j) 0#32 = 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr (lp.set (rp_off.toNat + k) 0#32) ⋆ R) ml') :
    udivZeroRpInv h w rp_off hdr aw ht lpW R (k + 1, lp.set (rp_off.toNat + k) 0#32) ml' := by
  refine ⟨by c0_grind, by simp [hlen], ?_, ?_, hm'⟩
  · intro p hp; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hpres p (by c0_grind)
  · intro j hj
    by_cases hjk : j = k
    · subst hjk; exact getD_set_self lp 0#32 _ hrpk_lt
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hrz j (by c0_grind)

/-! ## Main Division Step Loop State & Invariant Transitions -/

public structure UdivStepState where
  dum : BitVec 32
  step : Nat
  hdr : BVHdrState
  g : Aig
  aw : List (BitVec 64)
  ht : List (BitVec 32)
  lp : List (BitVec 32)

public abbrev udivStepInv (h : BitVec 64) (n_off d_off w q_off r_off : BitVec 32)
    (hdrInit : BVHdrState) (gInit : Aig) (lpInit : List (BitVec 32))
    (R : Mem 64 → Prop) (st : UdivStepState) (ml : Mem 64) : Prop :=
  st.step ≤ w.toNat ∧ hdrInit.DcBlastFrame st.hdr ∧ gInit ≤ st.g ∧
    st.g.nodes.size ≤ gInit.nodes.size + st.step * (12 * w.toNat) ∧
    AigInv st.hdr st.g st.aw st.ht ∧ st.hdr.oom = 0#32 ∧ st.hdr.lits_len = hdrInit.lits_len ∧
    st.lp.length = lpInit.length ∧
    (∀ p, p < q_off.toNat → st.lp.getD p 0#32 = lpInit.getD p 0#32) ∧
    SliceLitsWf st.hdr st.lp q_off.toNat w.toNat ∧
    SliceLitsWf st.hdr st.lp r_off.toNat w.toNat ∧
    (∀ ρ,
      let divSt := BitVec.divRec st.step
        { n := sliceVal gInit ρ lpInit n_off.toNat w.toNat,
          d := sliceVal gInit ρ lpInit d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)
      sliceVal st.g ρ st.lp q_off.toNat w.toNat = divSt.q ∧
      sliceVal st.g ρ st.lp r_off.toNat w.toNat = divSt.r) ∧
    (bvHdrMem h st.hdr ⋆ array64 st.hdr.aig_ptr st.aw ⋆
      array (t := i32) st.hdr.ht_ptr st.ht ⋆ array (t := i32) st.hdr.lits_ptr st.lp ⋆ R) ml

public theorem udiv_after_eq_init {h : BitVec 64} {n_off d_off w q_off r_off : BitVec 32}
    {hdr5 hdrEq : BVHdrState} {g0 gEq : Aig} {aw0 awEq : List (BitVec 64)}
    {ht0 htEq lp0 lpz : List (BitVec 32)} {R : Mem 64 → Prop} {mEq : Mem 64}
    (hinv5 : AigInv hdr5 g0 aw0 ht0) (hinvEq : AigInv hdrEq gEq awEq htEq)
    (hf05 : hdr5.lits_cap.toNat ≤ lp0.length)
    (hfEq : hdr5.AigFrame hdrEq) (hleEq : g0 ≤ gEq) (hoomEq : hdrEq.oom = 0#32)
    (hlencap5 : hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat)
    (hz_len : lpz.length = lp0.length)
    (hwf_nZ : SliceLitsWf hdr5 lpz n_off.toNat w.toNat)
    (hwf_dZ : SliceLitsWf hdr5 lpz d_off.toNat w.toNat)
    (hwf_qZ : SliceLitsWf hdr5 lpz q_off.toNat w.toNat)
    (hwf_rZ : SliceLitsWf hdr5 lpz r_off.toNat w.toNat)
    (hqZ : ∀ ρ, sliceVal g0 ρ lpz q_off.toNat w.toNat = 0#w.toNat)
    (hrZ : ∀ ρ, sliceVal g0 ρ lpz r_off.toNat w.toNat = 0#w.toNat)
    (hmemEq : (bvHdrMem h hdrEq ⋆ array64 hdrEq.aig_ptr awEq ⋆
      array (t := i32) hdrEq.ht_ptr htEq ⋆ array (t := i32) hdrEq.lits_ptr lpz ⋆ R) mEq) :
    hdrEq.lits_len.toNat ≤ hdrEq.lits_cap.toNat ∧
      hdrEq.lits_cap.toNat ≤ lpz.length ∧
      SliceLitsWf hdrEq lpz n_off.toNat w.toNat ∧
      SliceLitsWf hdrEq lpz d_off.toNat w.toNat ∧
      udivStepInv h n_off d_off w q_off r_off hdrEq gEq lpz R
        (UdivStepState.mk (BitVec.ofNat 32 w.toNat) 0 hdrEq gEq awEq htEq lpz) mEq := by
  have hle_len : hdr5.lits_len.toNat ≤ hdrEq.lits_len.toNat := by
    rw [hfEq.lits_len]; exact Nat.le_refl _
  exact ⟨by rw [hfEq.lits_len, hfEq.lits_cap]; exact hlencap5,
    by rw [hz_len, hfEq.lits_cap]; exact hf05,
    sliceLitsWf_of_inv_le hinv5 hinvEq hleEq hle_len hwf_nZ (fun _ _ _ => rfl),
    sliceLitsWf_of_inv_le hinv5 hinvEq hleEq hle_len hwf_dZ (fun _ _ _ => rfl),
    Nat.zero_le _, Modifies.refl _ _, Aig.extends_rfl gEq, by simp, hinvEq, hoomEq, rfl, rfl,
    fun _ _ => rfl,
    sliceLitsWf_of_inv_le hinv5 hinvEq hleEq hle_len hwf_qZ (fun _ _ _ => rfl),
    sliceLitsWf_of_inv_le hinv5 hinvEq hleEq hle_len hwf_rZ (fun _ _ _ => rfl),
    fun ρ => by
      simp only [BitVec.divRec_zero, BitVec.DivModState.init]
      exact ⟨(sliceVal_extend hinv5 hleEq hwf_qZ).trans (hqZ ρ),
        (sliceVal_extend hinv5 hleEq hwf_rZ).trans (hrZ ρ)⟩,
    hmemEq⟩

public theorem udiv_rp_wf_and_val {n_off d_off w q_off r_off rp_off : BitVec 32} {step : Nat}
    {hdrInit hdr : BVHdrState} {gInit g : Aig} {awInit aw : List (BitVec 64)}
    {htInit ht lpInit lp lp2 : List (BitVec 32)}
    (hstep_lt : step < w.toNat)
    (hn : n_off.toNat + w.toNat ≤ q_off.toNat)
    (hd : d_off.toNat + w.toNat ≤ q_off.toNat)
    (hq_lt_rp : q_off.toNat < rp_off.toNat)
    (hr_le_rp : r_off.toNat + w.toNat ≤ rp_off.toNat)
    (hrp_len : rp_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hrp0_lt : rp_off.toNat < lp.length)
    (hle : gInit ≤ g) (hinv0 : AigInv hdrInit gInit awInit htInit) (hinv : AigInv hdr g aw ht)
    (hlen_eq : hdr.lits_len = hdrInit.lits_len)
    (hwfn : SliceLitsWf hdrInit lpInit n_off.toNat w.toNat)
    (hwfd : SliceLitsWf hdrInit lpInit d_off.toNat w.toNat)
    (hwfr : SliceLitsWf hdr lp r_off.toNat w.toNat)
    (hpres0 : ∀ p, p < q_off.toNat → lp.getD p 0#32 = lpInit.getD p 0#32)
    (hpres2 : ∀ p, ¬ (rp_off.toNat + 1 ≤ p ∧ p < rp_off.toNat + w.toNat) →
      lp2.getD p 0#32 = (lp.set rp_off.toNat
        (lp.getD (n_off.toNat + (w.toNat - 1 - step)) 0#32)).getD p 0#32)
    (hsh2 : ∀ j, 1 ≤ j → j < w.toNat →
      lp2.getD (rp_off.toNat + j) 0#32 =
        (lp.set rp_off.toNat (lp.getD (n_off.toNat + (w.toNat - 1 - step)) 0#32)).getD
          (r_off.toNat + (j - 1)) 0#32) :
    (∀ p, p < rp_off.toNat → lp2.getD p 0#32 = lp.getD p 0#32) ∧
      SliceLitsWf hdr lp2 d_off.toNat w.toNat ∧
      SliceLitsWf hdr lp2 rp_off.toNat w.toNat ∧
      (∀ ρ, sliceVal g ρ lp2 rp_off.toNat w.toNat =
        (sliceVal g ρ lp r_off.toNat w.toNat).shiftConcat
          ((sliceVal gInit ρ lpInit n_off.toNat w.toNat).getLsbD (w.toNat - 1 - step))) := by
  have hpres_lt_rp : ∀ p, p < rp_off.toNat → lp2.getD p 0#32 = lp.getD p 0#32 := fun p hp => by
    rw [hpres2 p (by c0_grind)]; exact getD_set_ne _ _ _ _ _ (by c0_grind)
  refine ⟨hpres_lt_rp, ?_, ?_, ?_⟩
  · exact sliceLitsWf_of_inv_le hinv0 hinv hle (by rw [hlen_eq]; exact Nat.le_refl _) hwfd
      fun p _ _ => by rw [hpres_lt_rp p (by c0_grind), hpres0 p (by c0_grind)]
  · refine ⟨hrp_len, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.add_zero, hpres2 rp_off.toNat (by c0_grind), getD_set_self lp 0#32 _ hrp0_lt,
        hpres0 _ (by c0_grind)]
      have := aigLen_le_of_inv_le hinv0 hinv hle
      have := hwfn.2 (w.toNat - 1 - step) (by c0_grind)
      c0_grind
    · rw [hsh2 j (by c0_grind) hj, getD_set_ne _ _ _ _ _ (by c0_grind)]
      exact hwfr.2 (j - 1) (by c0_grind)
  · intro ρ
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [sliceVal_getLsbD hj, divRec_rPrime_getLsbD _ _ j hj]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.add_zero, ↓reduceIte]
      rw [hpres2 rp_off.toNat (by c0_grind), getD_set_self lp 0#32 _ hrp0_lt,
        hpres0 _ (by c0_grind), sliceVal_getLsbD (w := w.toNat) (by c0_grind)]
      exact evalLit_extend_of_inv hinv0 hle (hwfn.2 (w.toNat - 1 - step) (by c0_grind))
    · simp only [hj0, ↓reduceIte]
      rw [hsh2 j (by c0_grind) hj, getD_set_ne _ _ _ _ _ (by c0_grind),
        sliceVal_getLsbD (w := w.toNat) (by c0_grind)]

public theorem udiv_step_next_inv {h : BitVec 64}
    {n_off d_off w q_off r_off rp_off diff_off dum' b_lit : BitVec 32} {step : Nat}
    {hdrInit hdr hdr1 hdr2 : BVHdrState} {gInit g g1 g2 : Aig}
    {awInit aw aw1 aw2 : List (BitVec 64)}
    {htInit lpInit ht lp lp2 ht1 lp3 ht2 lp4 lp5 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hstep_lt : step < w.toNat)
    (hd_le_q : d_off.toNat + w.toNat ≤ q_off.toNat)
    (hr_eq : r_off.toNat = q_off.toNat + w.toNat)
    (hrp_eq : rp_off.toNat = r_off.toNat + w.toNat)
    (hdiff_eq : diff_off.toNat = rp_off.toNat + w.toNat)
    (hlen5 : diff_off.toNat + w.toNat = hdrInit.lits_len.toNat)
    (hq0_lt : q_off.toNat < lp5.length)
    (hframe : hdrInit.DcBlastFrame hdr) (hf1 : hdr.AigFrame hdr1) (hf2 : hdr1.AigFrame hdr2)
    (hle : gInit ≤ g) (hle1 : g ≤ g1) (hle2 : g1 ≤ g2)
    (hnodes : g.nodes.size ≤ gInit.nodes.size + step * (12 * w.toNat))
    (hnodes1 : g1.nodes.size ≤ g.nodes.size + 9 * w.toNat)
    (hnodes2 : g2.nodes.size ≤ g1.nodes.size + 3 * w.toNat)
    (hinv0 : AigInv hdrInit gInit awInit htInit) (hinv : AigInv hdr g aw ht)
    (hinv1 : AigInv hdr1 g1 aw1 ht1) (hinv2 : AigInv hdr2 g2 aw2 ht2)
    (hoom2 : hdr2.oom = 0#32) (hlen_eq : hdr.lits_len = hdrInit.lits_len)
    (hlen5_init : lp5.length = lpInit.length)
    (hwfd : SliceLitsWf hdrInit lpInit d_off.toNat w.toNat)
    (hwfq : SliceLitsWf hdr lp q_off.toNat w.toNat)
    (hwf_rp2 : SliceLitsWf hdr lp2 rp_off.toNat w.toNat)
    (hwf_r4 : SliceLitsWf hdr2 lp4 r_off.toNat w.toNat)
    (hb_lt1 : (b_lit >>> 1).toNat < hdr1.aig_len.toNat)
    (hpres0 : ∀ p, p < q_off.toNat → lp.getD p 0#32 = lpInit.getD p 0#32)
    (hpres_lt_rp : ∀ p, p < rp_off.toNat → lp2.getD p 0#32 = lp.getD p 0#32)
    (hpres3 : ∀ p, p < diff_off.toNat ∨ diff_off.toNat + w.toNat ≤ p →
      lp3.getD p 0#32 = lp2.getD p 0#32)
    (hpres4 : ∀ p, p < r_off.toNat ∨ r_off.toNat + w.toNat ≤ p →
      lp4.getD p 0#32 = lp3.getD p 0#32)
    (hpres5 : ∀ p, ¬ (q_off.toNat + 1 ≤ p ∧ p < q_off.toNat + w.toNat) →
      lp5.getD p 0#32 = lp4.getD p 0#32)
    (hsh5 : ∀ j, 1 ≤ j → j < w.toNat →
      lp5.getD (q_off.toNat + j) 0#32 = lp4.getD (q_off.toNat + (j - 1)) 0#32)
    (hval_rp2 : ∀ ρ, sliceVal g ρ lp2 rp_off.toNat w.toNat =
      (sliceVal g ρ lp r_off.toNat w.toNat).shiftConcat
        ((sliceVal gInit ρ lpInit n_off.toNat w.toNat).getLsbD (w.toNat - 1 - step)))
    (hb_val1 : ∀ ρ,
      sliceVal g1 ρ lp3 diff_off.toNat w.toNat =
        sliceVal g ρ lp2 rp_off.toNat w.toNat - sliceVal g ρ lp2 d_off.toNat w.toNat ∧
      g1.evalLit ρ (UInt32.ofBitVec b_lit) =
        (sliceVal g ρ lp2 rp_off.toNat w.toNat).ult (sliceVal g ρ lp2 d_off.toNat w.toNat))
    (hr4_val : ∀ ρ, sliceVal g2 ρ lp4 r_off.toNat w.toNat =
      if g1.evalLit ρ (UInt32.ofBitVec b_lit) then sliceVal g1 ρ lp3 rp_off.toNat w.toNat
      else sliceVal g1 ρ lp3 diff_off.toNat w.toNat)
    (hdiv_inv : ∀ ρ,
      let divSt := BitVec.divRec step
        { n := sliceVal gInit ρ lpInit n_off.toNat w.toNat,
          d := sliceVal gInit ρ lpInit d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)
      sliceVal g ρ lp q_off.toNat w.toNat = divSt.q ∧
      sliceVal g ρ lp r_off.toNat w.toNat = divSt.r)
    (hm6 : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aw2 ⋆ array (t := i32) hdr2.ht_ptr ht2 ⋆
      array (t := i32) hdr2.lits_ptr (lp5.set q_off.toNat (b_lit ^^^ 1#32)) ⋆ R) m6) :
    udivStepInv h n_off d_off w q_off r_off hdrInit gInit lpInit R
      (UdivStepState.mk dum' (step + 1) hdr2 g2 aw2 ht2 (lp5.set q_off.toNat (b_lit ^^^ 1#32)))
      m6 := by
  dsimp only [udivStepInv]
  have hle_init2 := Aig.extends_trans hle (Aig.extends_trans hle1 hle2)
  have hpres_lt_q4 : ∀ p, p < q_off.toNat → lp4.getD p 0#32 = lpInit.getD p 0#32 := fun p hp => by
    rw [hpres4 p (Or.inl (by c0_grind)), hpres3 p (Or.inl (by c0_grind)),
      hpres_lt_rp p (by c0_grind), hpres0 p hp]
  refine ⟨by c0_grind, hframe.trans (hf1.mono.trans hf2.mono), hle_init2,
    step_mul_12_add (by c0_grind), hinv2, hoom2,
    by rw [hf2.lits_len, hf1.lits_len, hlen_eq], by simp [hlen5_init],
    fun p hp => by
      rw [getD_set_ne _ _ _ _ _ (by c0_grind), hpres5 p (by c0_grind), hpres_lt_q4 p hp],
    ?_, ?_, ?_, hm6⟩
  · refine ⟨by rw [hf2.lits_len, hf1.lits_len, hlen_eq]; c0_grind, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.add_zero, getD_set_self lp5 0#32 _ hq0_lt, aigLit_xor_one_shift]
      have := aigLen_le_of_inv_le hinv1 hinv2 hle2; c0_grind
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind), hsh5 j (by c0_grind) hj,
        hpres4 _ (Or.inl (by omega)), hpres3 _ (Or.inl (by omega)), hpres_lt_rp _ (by omega)]
      have := aigLen_le_of_inv_le hinv hinv2 (Aig.extends_trans hle1 hle2)
      have := hwfq.2 (j - 1) (by c0_grind)
      c0_grind
  · exact sliceLitsWf_of_agree
      (fun p _ _ => by rw [getD_set_ne _ _ _ _ _ (by c0_grind), hpres5 p (by c0_grind)]) hwf_r4
  · intro ρ
    let args : BitVec.DivModArgs w.toNat :=
      { n := sliceVal gInit ρ lpInit n_off.toNat w.toNat,
        d := sliceVal gInit ρ lpInit d_off.toNat w.toNat }
    have hst := divRec_step_state step hstep_lt args.n args.d
    have hdiv0 := hdiv_inv ρ
    have hstep_vals := hb_val1 ρ
    have hrp_ext : sliceVal g ρ lp2 rp_off.toNat w.toNat =
        (BitVec.divRec step args (BitVec.DivModState.init w.toNat)).r.shiftConcat
          (args.n.getLsbD (w.toNat - 1 - step)) := by
      rw [hval_rp2 ρ, hdiv0.2]
    have hd2 : sliceVal g ρ lp2 d_off.toNat w.toNat = args.d :=
      (sliceVal_eq_of_agree fun p _ _ => by
        rw [hpres_lt_rp p (by omega), hpres0 p (by omega)]).trans (sliceVal_extend hinv0 hle hwfd)
    have hrp3 : sliceVal g1 ρ lp3 rp_off.toNat w.toNat =
        sliceVal g ρ lp2 rp_off.toNat w.toNat :=
      (sliceVal_eq_of_agree fun p _ _ => hpres3 p (Or.inl (by c0_grind))).trans
        (sliceVal_extend hinv hle1 hwf_rp2)
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [sliceVal_getLsbD hj, hst.2, divRec_rPrime_getLsbD _ _ j hj]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero, ↓reduceIte, getD_set_self lp5 0#32 _ hq0_lt, evalLit_xor_one]
        rw [evalLit_extend_of_inv hinv1 hle2 hb_lt1, hstep_vals.2, hd2, hrp_ext]
      · simp only [hj0, ↓reduceIte]
        rw [getD_set_ne _ _ _ _ _ (by c0_grind), hsh5 j (by c0_grind) hj,
          hpres4 _ (Or.inl (by omega)), hpres3 _ (Or.inl (by omega)), hpres_lt_rp _ (by omega),
          evalLit_extend_of_inv (ρ := ρ) hinv (Aig.extends_trans hle1 hle2)
            (hwfq.2 (j - 1) (by c0_grind)),
          ← sliceVal_getLsbD (w := w.toNat) (off := q_off.toNat) (by c0_grind), hdiv0.1]
    · have hr6_agree : sliceVal g2 ρ (lp5.set q_off.toNat (b_lit ^^^ 1#32)) r_off.toNat w.toNat =
          sliceVal g2 ρ lp4 r_off.toNat w.toNat :=
        sliceVal_eq_of_agree fun p _ _ => by
          rw [getD_set_ne _ _ _ _ _ (by c0_grind), hpres5 p (by c0_grind)]
      rw [hr6_agree, hr4_val ρ, hrp3, hstep_vals.1, hd2, hstep_vals.2, hd2, hrp_ext, hst.1]

public abbrev udivDoneJoinInv (h : BitVec 64) (n_off d_off w out_off want_rem : BitVec 32)
    (hdr0 hdrW : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (hdr' : BVHdrState) (g' : Aig) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)),
    hdr0.DcBlastFrame hdr' ∧ g0 ≤ g' ∧
    g'.nodes.size ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ∧
    AigInv hdr' g' aw' ht' ∧ hdr'.oom = 0#32 ∧ hdr'.lits_len = hdrW.lits_len ∧
    lp'.length = lp0.length ∧
    (∀ p, p < hdr0.lits_len.toNat → lp'.getD p 0#32 = lp0.getD p 0#32) ∧
    SliceLitsWf hdr' lp' out_off.toNat w.toNat ∧
    (∀ ρ, sliceVal g' ρ lp' out_off.toNat w.toNat =
      if want_rem ≠ 0#32 then
        sliceVal g0 ρ lp0 n_off.toNat w.toNat % sliceVal g0 ρ lp0 d_off.toNat w.toNat
      else
        sliceVal g0 ρ lp0 n_off.toNat w.toNat / sliceVal g0 ρ lp0 d_off.toNat w.toNat) ∧
    (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) ml

public theorem udiv_done_post {h : Val i64} {n_off d_off w want_rem : BitVec 32}
    {hdr0 hdrW hdr' : BVHdrState} {g0 g' : Aig} {aw' : List (BitVec 64)}
    {ht' lp0 lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m'' : Mem 64} {Q : Post [i32]}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hoom0 : hdr0.oom = 0#32)
    (hframe0W : hdr0.DcBlastFrame hdrW) (hlencapW : hdrW.lits_len.toNat ≤ hdrW.lits_cap.toNat)
    (hm1_le : hdr0.lits_len.toNat + w.toNat ≤ hdrW.lits_len.toNat)
    (hf' : hdr0.DcBlastFrame hdr') (hle' : g0 ≤ g')
    (hnd' : g'.nodes.size ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat))
    (hinv' : AigInv hdr' g' aw' ht') (hoom' : hdr'.oom = 0#32)
    (hlp' : lp'.length = lp0.length)
    (hpres' : ∀ p, p < hdr0.lits_len.toNat → lp'.getD p 0#32 = lp0.getD p 0#32)
    (hwf' : SliceLitsWf hdr' lp' hdr0.lits_len.toNat w.toNat)
    (hval' : ∀ ρ, sliceVal g' ρ lp' hdr0.lits_len.toNat w.toNat =
      if want_rem ≠ 0#32 then
        sliceVal g0 ρ lp0 n_off.toNat w.toNat % sliceVal g0 ρ lp0 d_off.toNat w.toNat
      else
        sliceVal g0 ρ lp0 n_off.toNat w.toNat / sliceVal g0 ρ lp0 d_off.toNat w.toNat)
    (hm'' : (bvHdrMem h { hdr' with lits_len := hdr0.lits_len + w } ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m'') :
    Q (hdr0.lits_len, ()) m'' := by
  have hcap_eq : hdr'.lits_cap = hdrW.lits_cap := hf'.lits_cap.trans hframe0W.lits_cap.symm
  have hlen_nat : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := hdrW.lits_len.isLt; c0_grind)]
  exact hQ hdr0.lits_len { hdr' with lits_len := hdr0.lits_len + w } g' aw' ht' lp' m''
    (hf'.with_lits_len (hdr0.lits_len + w)) hle' hnd' { hinv' with } hlp' hpres'
    (fun hne0 => False.elim (hne0 hoom0))
    (fun _ _ _ _ _ _ _ _ => hoom')
    (fun hne => False.elim (hne hoom'))
    (fun _ => ⟨rfl, rfl, by dsimp only; rw [hcap_eq, hlen_nat]; exact Nat.le_trans hm1_le hlencapW,
      ⟨by dsimp only; c0_grind, hwf'.2⟩, hval'⟩) hm''

public theorem udiv_after_steps_facts {n_off d_off w q_off r_off d_is_zero : BitVec 32}
    {hdr5 hdrEq hdrW : BVHdrState} {g0 gEq gW : Aig}
    {aw0 awEq awW : List (BitVec 64)} {ht0 htEq htW lp0 lpZ lpW : List (BitVec 32)}
    (hn_le_q : n_off.toNat + w.toNat ≤ q_off.toNat)
    (hd_le_q : d_off.toNat + w.toNat ≤ q_off.toNat)
    (hinv5 : AigInv hdr5 g0 aw0 ht0) (hinvEq : AigInv hdrEq gEq awEq htEq)
    (hinvW : AigInv hdrW gW awW htW)
    (hleEq : g0 ≤ gEq) (hleW : gEq ≤ gW) (hlenW : hdrW.lits_len = hdrEq.lits_len)
    (hwfn5 : SliceLitsWf hdr5 lp0 n_off.toNat w.toNat)
    (hwf_nEq : SliceLitsWf hdrEq lpZ n_off.toNat w.toNat)
    (hwf_nZ : SliceLitsWf hdr5 lpZ n_off.toNat w.toNat)
    (hwf_dZ : SliceLitsWf hdr5 lpZ d_off.toNat w.toNat)
    (hpresZ : ∀ p, p < q_off.toNat → lpZ.getD p 0#32 = lp0.getD p 0#32)
    (hpresW : ∀ p, p < q_off.toNat → lpW.getD p 0#32 = lpZ.getD p 0#32)
    (hqZ : ∀ ρ, sliceVal g0 ρ lpZ q_off.toNat w.toNat = 0#w.toNat)
    (hd0_lt : (d_is_zero >>> 1).toNat < hdrEq.aig_len.toNat)
    (hd0_val : ∀ ρ, gEq.evalLit ρ (UInt32.ofBitVec d_is_zero) =
      decide (sliceVal g0 ρ lpZ d_off.toNat w.toNat = sliceVal g0 ρ lpZ q_off.toNat w.toNat))
    (hdivW : ∀ ρ,
      let out := BitVec.divRec w.toNat
        { n := sliceVal gEq ρ lpZ n_off.toNat w.toNat,
          d := sliceVal gEq ρ lpZ d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)
      sliceVal gW ρ lpW q_off.toNat w.toNat = out.q ∧
      sliceVal gW ρ lpW r_off.toNat w.toNat = out.r) :
    SliceLitsWf hdrW lpW n_off.toNat w.toNat ∧
      (d_is_zero >>> 1).toNat < hdrW.aig_len.toNat ∧
      (∀ ρ, gW.evalLit ρ (UInt32.ofBitVec d_is_zero) =
        decide (sliceVal g0 ρ lp0 d_off.toNat w.toNat = 0#w.toNat)) ∧
      (∀ ρ, sliceVal gW ρ lpW n_off.toNat w.toNat = sliceVal g0 ρ lp0 n_off.toNat w.toNat) ∧
      (∀ ρ,
        let out := BitVec.divRec w.toNat
          { n := sliceVal g0 ρ lp0 n_off.toNat w.toNat,
            d := sliceVal g0 ρ lp0 d_off.toNat w.toNat }
          (BitVec.DivModState.init w.toNat)
        sliceVal gW ρ lpW q_off.toNat w.toNat = out.q ∧
        sliceVal gW ρ lpW r_off.toNat w.toNat = out.r) := by
  have hd_agree : ∀ ρ, sliceVal g0 ρ lpZ d_off.toNat w.toNat =
      sliceVal g0 ρ lp0 d_off.toNat w.toNat := fun _ =>
    sliceVal_eq_of_agree fun p _ _ => hpresZ p (by c0_grind)
  have hn_agree0 : ∀ ρ, sliceVal g0 ρ lpZ n_off.toNat w.toNat =
      sliceVal g0 ρ lp0 n_off.toNat w.toNat := fun _ =>
    sliceVal_eq_of_agree fun p _ _ => hpresZ p (by c0_grind)
  refine ⟨sliceLitsWf_of_inv_le hinvEq hinvW hleW (by rw [hlenW]; exact Nat.le_refl _)
      hwf_nEq (fun p _ _ => hpresW p (by c0_grind)),
    Nat.lt_of_lt_of_le hd0_lt (aigLen_le_of_inv_le hinvEq hinvW hleW),
    fun ρ => by rw [evalLit_extend_of_inv hinvEq hleW hd0_lt, hd0_val ρ, hqZ ρ, hd_agree ρ],
    fun ρ => (sliceVal_eq_of_agree fun p _ _ => by
        rw [hpresW p (by c0_grind), hpresZ p (by c0_grind)]).trans
      (sliceVal_extend hinv5 (Aig.extends_trans hleEq hleW) hwfn5),
    fun ρ => by
      have hn_eq : sliceVal gEq ρ lpZ n_off.toNat w.toNat =
          sliceVal g0 ρ lp0 n_off.toNat w.toNat :=
        (sliceVal_extend hinv5 hleEq hwf_nZ).trans (hn_agree0 ρ)
      have hd_eq : sliceVal gEq ρ lpZ d_off.toNat w.toNat =
          sliceVal g0 ρ lp0 d_off.toNat w.toNat :=
        (sliceVal_extend hinv5 hleEq hwf_dZ).trans (hd_agree ρ)
      simpa [hn_eq, hd_eq] using hdivW ρ⟩

public theorem udiv_rem_ok_inv {h : BitVec 64} {n_off d_off w want_rem d_is_zero r_off : BitVec 32}
    {hdr0 hdrW hdrF : BVHdrState} {g0 gW gF : Aig} {awF : List (BitVec 64)}
    {htF lp0 lpW lpF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hrem : want_rem ≠ 0#32)
    (hframe0W : hdr0.DcBlastFrame hdrW) (hfF : hdrW.AigFrame hdrF)
    (hle0W : g0 ≤ gW) (hleF : gW ≤ gF)
    (hndW : gW.nodes.size ≤ g0.nodes.size + 4 * w.toNat + 12 * w.toNat * w.toNat)
    (hndF : gF.nodes.size ≤ gW.nodes.size + 3 * w.toNat)
    (hinvF : AigInv hdrF gF awF htF) (hoomF : hdrF.oom = 0#32)
    (hlenF_0 : lpF.length = lp0.length)
    (hpresF_0 : ∀ p, p < hdr0.lits_len.toNat → lpF.getD p 0#32 = lp0.getD p 0#32)
    (hwf_oF : SliceLitsWf hdrF lpF hdr0.lits_len.toNat w.toNat)
    (hout_vF : ∀ ρ, sliceVal gF ρ lpF hdr0.lits_len.toNat w.toNat =
      if gW.evalLit ρ (UInt32.ofBitVec d_is_zero) then sliceVal gW ρ lpW n_off.toNat w.toNat
      else sliceVal gW ρ lpW r_off.toNat w.toNat)
    (hd0_valW : ∀ ρ, gW.evalLit ρ (UInt32.ofBitVec d_is_zero) =
      decide (sliceVal g0 ρ lp0 d_off.toNat w.toNat = 0#w.toNat))
    (hn_agreeW : ∀ ρ, sliceVal gW ρ lpW n_off.toNat w.toNat =
      sliceVal g0 ρ lp0 n_off.toNat w.toNat)
    (hr_valW : ∀ ρ, sliceVal gW ρ lpW r_off.toNat w.toNat =
      (BitVec.divRec w.toNat
        { n := sliceVal g0 ρ lp0 n_off.toNat w.toNat,
          d := sliceVal g0 ρ lp0 d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)).r)
    (hmemF : (bvHdrMem h hdrF ⋆ array64 hdrF.aig_ptr awF ⋆
      array (t := i32) hdrF.ht_ptr htF ⋆ array (t := i32) hdrF.lits_ptr lpF ⋆ R) mF) :
    udivDoneJoinInv h n_off d_off w hdr0.lits_len want_rem hdr0 hdrW g0 lp0 R mF := by
  refine ⟨hdrF, gF, awF, htF, lpF, hframe0W.trans hfF.mono, Aig.extends_trans hle0W hleF,
    by c0_grind, hinvF, hoomF, hfF.lits_len, hlenF_0, hpresF_0, hwf_oF, fun ρ => ?_, hmemF⟩
  simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte]
  rw [hout_vF ρ, hd0_valW ρ, hn_agreeW ρ, hr_valW ρ, umod_eq_of_divRec]
  simp only [decide_eq_true_eq]

public theorem udiv_quot_ok_inv {h : BitVec 64}
    {n_off d_off w want_rem d_is_zero q_off rp_off : BitVec 32}
    {hdr0 hdrW hdrF : BVHdrState} {g0 gW gF : Aig} {awF : List (BitVec 64)}
    {htF lp0 lpW lpzr lpF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hrem : want_rem = 0#32) (hq_lt_rp : q_off.toNat + w.toNat ≤ rp_off.toNat)
    (hframe0W : hdr0.DcBlastFrame hdrW) (hfF : hdrW.AigFrame hdrF)
    (hle0W : g0 ≤ gW) (hleF : gW ≤ gF)
    (hndW : gW.nodes.size ≤ g0.nodes.size + 4 * w.toNat + 12 * w.toNat * w.toNat)
    (hndF : gF.nodes.size ≤ gW.nodes.size + 3 * w.toNat)
    (hinvF : AigInv hdrF gF awF htF) (hoomF : hdrF.oom = 0#32)
    (hlenF_0 : lpF.length = lp0.length)
    (hpresF_0 : ∀ p, p < hdr0.lits_len.toNat → lpF.getD p 0#32 = lp0.getD p 0#32)
    (hkz_pres : ∀ p, ¬ (rp_off.toNat ≤ p ∧ p < rp_off.toNat + w.toNat) →
      lpzr.getD p 0#32 = lpW.getD p 0#32)
    (hkz_z : ∀ j, j < w.toNat → lpzr.getD (rp_off.toNat + j) 0#32 = 0#32)
    (hwf_oF : SliceLitsWf hdrF lpF hdr0.lits_len.toNat w.toNat)
    (hout_vF : ∀ ρ, sliceVal gF ρ lpF hdr0.lits_len.toNat w.toNat =
      if gW.evalLit ρ (UInt32.ofBitVec d_is_zero) then sliceVal gW ρ lpzr rp_off.toNat w.toNat
      else sliceVal gW ρ lpzr q_off.toNat w.toNat)
    (hd0_valW : ∀ ρ, gW.evalLit ρ (UInt32.ofBitVec d_is_zero) =
      decide (sliceVal g0 ρ lp0 d_off.toNat w.toNat = 0#w.toNat))
    (hq_valW : ∀ ρ, sliceVal gW ρ lpW q_off.toNat w.toNat =
      (BitVec.divRec w.toNat
        { n := sliceVal g0 ρ lp0 n_off.toNat w.toNat,
          d := sliceVal g0 ρ lp0 d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)).q)
    (hmemF : (bvHdrMem h hdrF ⋆ array64 hdrF.aig_ptr awF ⋆
      array (t := i32) hdrF.ht_ptr htF ⋆ array (t := i32) hdrF.lits_ptr lpF ⋆ R) mF) :
    udivDoneJoinInv h n_off d_off w hdr0.lits_len want_rem hdr0 hdrW g0 lp0 R mF := by
  refine ⟨hdrF, gF, awF, htF, lpF, hframe0W.trans hfF.mono, Aig.extends_trans hle0W hleF,
    by c0_grind, hinvF, hoomF, hfF.lits_len, hlenF_0, hpresF_0, hwf_oF, fun ρ => ?_, hmemF⟩
  simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [hout_vF ρ, hd0_valW ρ, sliceVal_zero_of_all hkz_z,
    sliceVal_eq_of_agree (fun p _ _ => hkz_pres p (by c0_grind)), hq_valW ρ, udiv_eq_of_divRec]
  simp only [decide_eq_true_eq]

public theorem udiv_op_oom_post {h : Val i64} {n_off d_off w want_rem : BitVec 32} {kGates : Nat}
    {hdr0 hdrPrev hdrF : BVHdrState} {g0 gPrev gF : Aig} {awF : List (BitVec 64)}
    {htF lp0 lpF : List (BitVec 32)} {R : Mem 64 → Prop} {mR : Mem 64} {Q : Post [i32]}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hfPrev : hdr0.DcBlastFrame hdrPrev) (hfF : hdr0.DcBlastFrame hdrF)
    (hlePrev : g0 ≤ gPrev) (hleF : g0 ≤ gF)
    (hndPrev : gPrev.nodes.size + kGates ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat))
    (hndF : gF.nodes.size ≤ g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat))
    (hinvF : AigInv hdrF gF awF htF) (hlenF : lpF.length = lp0.length)
    (hpresF : ∀ p, p < hdr0.lits_len.toNat → lpF.getD p 0#32 = lp0.getD p 0#32)
    (hoomF : hdrF.oom ≠ 0#32)
    (hnofit : gPrev.A + 1 + gPrev.nodes.size + kGates ≤ hdrPrev.aig_cap.toNat →
      gPrev.nodes.size + kGates ≤ bvMaxGates → hdrF.oom = 0#32)
    (hmR : (bvHdrMem h { hdrF with lits_len := hdr0.lits_len } ⋆ array64 hdrF.aig_ptr awF ⋆
      array (t := i32) hdrF.ht_ptr htF ⋆ array (t := i32) hdrF.lits_ptr lpF ⋆ R) mR) :
    Q (0xFFFFFFFF#32, ()) mR := by
  refine udiv_oom_ret_q hQ (hfF.with_lits_len hdr0.lits_len) hleF hndF
    (aigInv_with_lits_len_oom hinvF hdr0.lits_len hdrF.oom) hlenF hpresF
    hoomF rfl ?_ hmR
  intro _ _ _ _ _ _ hc0 hm0
  have hA : g0.A = gPrev.A := hlePrev.1
  exact hoomF (hnofit (by rw [← hA, hfPrev.aig_cap]; c0_grind) (by c0_grind))

public theorem udiv_sub_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hsub : ∀ xs m' Q' X', bvBlastSubWithBorrowSpec xs m' Q' X' →
      Γ "bv_blast_sub_with_borrow" [i64, i32, i32, i32, i32] [i32] xs m' Q' X')
    {h : Val i64} {a_off b_off out_off w : Val i32}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aw ht) (ho : hdr.oom = 0#32)
    (hcaplen : hdr.lits_cap.toNat ≤ lp.length)
    (hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (ha_wf : SliceLitsWf hdr lp a_off.toNat w.toNat)
    (hb_wf : SliceLitsWf hdr lp b_off.toNat w.toNat)
    (hout_le : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hdisj_a : DisjointSlice out_off.toNat w.toNat a_off.toNat w.toNat)
    (hdisj_b : DisjointSlice out_off.toNat w.toNat b_off.toNat w.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ (b_lit : BitVec 32) hdr1 g1 aw1 ht1 lp1 m1,
      hdr.AigFrame hdr1 → g ≤ g1 → g1.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr1 g1 aw1 ht1 → lp1.length = lp.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp1.getD p 0#32 = lp.getD p 0#32) →
      (g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr1.oom = 0#32) →
      (hdr1.oom = 0#32 → SliceLitsWf hdr1 lp1 out_off.toNat w.toNat ∧
        (b_lit >>> 1).toNat < hdr1.aig_len.toNat ∧
        ∀ ρ,
          sliceVal g1 ρ lp1 out_off.toNat w.toNat =
            sliceVal g ρ lp a_off.toNat w.toNat - sliceVal g ρ lp b_off.toNat w.toNat ∧
          g1.evalLit ρ (UInt32.ofBitVec b_lit) =
            (sliceVal g ρ lp a_off.toNat w.toNat).ult (sliceVal g ρ lp b_off.toNat w.toNat)) →
      (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
        array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1 →
      wp Γ Q X (k (b_lit, ())) m1) :
    wp Γ Q X (.call "bv_blast_sub_with_borrow" (as := [i64, i32, i32, i32, i32]) (bs := [i32])
      (.var h, .var a_off, .var b_off, .var out_off, .var w, ()) k) m := by
  refine call_spec hsub ⟨hdr, g, aw, ht, lp, R, hinv, hcaplen,
    fun _ _ _ _ _ _ => ⟨ha_wf, hb_wf, hdisj_a, hdisj_b⟩, hm, ?_⟩
  intro ret hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hpres1 _ hbound1 _ hok1 hm1
  exact hk ret hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hpres1
    (hbound1 ho hlencap hptr ha_wf.1 hb_wf.1 hout_le) hok1 hm1

public theorem udiv_ite_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hite : ∀ xs m' Q' X', bvBlastIteIntoSpec xs m' Q' X' →
      Γ "bv_blast_ite_into" [i64, i32, i32, i32, i32, i32] [Ty.bool] xs m' Q' X')
    {h : Val i64} {c t_off f_off out_off w : Val i32}
    {k : Tup Val [Ty.bool] → Expr Val Cont [i32]}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aw ht) (ho : hdr.oom = 0#32)
    (hcaplen : hdr.lits_cap.toNat ≤ lp.length)
    (hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (hc_lt : (c >>> 1).toNat < hdr.aig_len.toNat)
    (ht_wf : SliceLitsWf hdr lp t_off.toNat w.toNat)
    (hf_wf : SliceLitsWf hdr lp f_off.toNat w.toNat)
    (hout_le : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hdisj_t : DisjointSlice out_off.toNat w.toNat t_off.toNat w.toNat)
    (hdisj_f : DisjointSlice out_off.toNat w.toNat f_off.toNat w.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ (ite_ok : Bool) hdr1 g1 aw1 ht1 lp1 m1,
      hdr.AigFrame hdr1 → g ≤ g1 → g1.nodes.size ≤ g.nodes.size + 3 * w.toNat →
      AigInv hdr1 g1 aw1 ht1 → lp1.length = lp.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp1.getD p 0#32 = lp.getD p 0#32) →
      (ite_ok = true ↔ hdr1.oom = 0#32) →
      (g.A + 1 + g.nodes.size + 3 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 3 * w.toNat ≤ bvMaxGates → hdr1.oom = 0#32) →
      (ite_ok = true → SliceLitsWf hdr1 lp1 out_off.toNat w.toNat ∧
        ∀ ρ, sliceVal g1 ρ lp1 out_off.toNat w.toNat =
          if g.evalLit ρ (UInt32.ofBitVec c) then sliceVal g ρ lp t_off.toNat w.toNat
          else sliceVal g ρ lp f_off.toNat w.toNat) →
      (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
        array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1 →
      wp Γ Q X (k (ite_ok, ())) m1) :
    wp Γ Q X (.call "bv_blast_ite_into" (as := [i64, i32, i32, i32, i32, i32]) (bs := [Ty.bool])
      (.var h, .var c, .var t_off, .var f_off, .var out_off, .var w, ()) k) m := by
  refine call_spec hite ⟨hdr, g, aw, ht, lp, R, hinv, hcaplen,
    fun _ _ _ _ _ _ => ⟨fun _ => hc_lt, ht_wf, hf_wf, hdisj_t, hdisj_f⟩, hm, ?_⟩
  intro ret hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hpres1 _ hiff1 hbound1 hok1 hm1
  exact hk ret hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hpres1 hiff1
    (hbound1 ho hlencap hptr ht_wf.1 hf_wf.1 hout_le) hok1 hm1

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
