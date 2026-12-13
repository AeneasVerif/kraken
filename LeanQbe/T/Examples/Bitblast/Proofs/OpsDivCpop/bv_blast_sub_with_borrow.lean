/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_sub_with_borrow` (`Proofs.OpsDivCpop.bv_blast_sub_with_borrow`)

Proves `bv_blast_sub_with_borrow_wp`
(`bvBlastSubWithBorrowSpec.Le (Func.wp Γ bv_blast_sub_with_borrow_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

private theorem bv_sub_oom_post {h : Val i64} {a_off b_off out_off w : Val i32}
    {Q : Post [i32]} {hdr hdr_prev hdr' : BVHdrState} {g g_prev g' : Aig}
    {aw' : List (BitVec 64)} {ht' lp1 litsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {j stepGates : Nat}
    (ho : hdr.oom = 0#32)
    (hf_prev : hdr.AigFrame hdr_prev) (hg_prev : g ≤ g_prev)
    (hsz_prev : g_prev.nodes.size + stepGates ≤ g.nodes.size + 9 * w.toNat)
    (hf' : hdr.AigFrame hdr') (hg' : g ≤ g')
    (hsz' : g'.nodes.size ≤ g.nodes.size + 9 * w.toNat)
    (hinv' : AigInv hdr' g' aw' ht') (hlen1 : lp1.length = litsPool.length)
    (hagree1 : ∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32)
    (hjw : j ≤ w.toNat) (hoom' : hdr'.oom ≠ 0#32)
    (hnofit : g_prev.A + 1 + g_prev.nodes.size + stepGates ≤ hdr_prev.aig_cap.toNat →
      g_prev.nodes.size + stepGates ≤ bvMaxGates → False)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp1 ⋆ R) m')
    (hpost : ∀ ret hdr'' g'' aw'' ht'' lp'' m'',
      hdr.AigFrame hdr'' → g ≤ g'' → g''.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr'' g'' aw'' ht'' → lp''.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp''.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr''.oom ≠ 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr''.oom = 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0#32) →
      (hdr''.oom = 0#32 →
        SliceLitsWf hdr'' lp'' out_off.toNat w.toNat ∧
        (ret >>> 1).toNat < hdr''.aig_len.toNat ∧
        ∀ ρ, sliceVal g'' ρ lp'' out_off.toNat w.toNat =
          sliceVal g ρ litsPool a_off.toNat w.toNat -
            sliceVal g ρ litsPool b_off.toNat w.toNat ∧
          g''.evalLit ρ (UInt32.ofBitVec ret) =
            (sliceVal g ρ litsPool a_off.toNat w.toNat).ult
              (sliceVal g ρ litsPool b_off.toNat w.toNat)) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aw'' ⋆
        array (t := i32) hdr''.ht_ptr ht'' ⋆ array (t := i32) hdr''.lits_ptr lp'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    Q (0#32, ⟨⟩) m' :=
  hpost 0#32 hdr' g' aw' ht' lp1 m' hf' hg' hsz' hinv' hlen1
    (fun p hp => hagree1 p (hp.elim Or.inl fun h => Or.inr (by c0_grind)))
    (fun hne => absurd ho hne)
    (fun _ _ _ _ _ _ ha hb => by
      exfalso; apply hnofit
      · have hA : g.A = g_prev.A := hg_prev.1
        rw [hf_prev.aig_cap, ← hA]; c0_grind
      · c0_grind)
    (fun _ => rfl) (fun hz => absurd hz hoom') hm'

private abbrev swbLoopInv (h : BitVec 64) (a_off b_off out_off w : BitVec 32)
    (hdr : BVHdrState) (g : Aig) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
      List (BitVec 32) × List (BitVec 32))
    (m1 : Mem 64) : Prop :=
  let (j, carry, hdr1, g1, aw1, ht1, lp1) := st
  hdr.AigFrame hdr1 ∧ g ≤ g1 ∧ g1.nodes.size ≤ g.nodes.size + 9 * j ∧
    AigInv hdr1 g1 aw1 ht1 ∧ lp1.length = litsPool.length ∧
    j ≤ w.toNat ∧ hdr1.oom = 0#32 ∧ (carry >>> 1).toNat < hdr1.aig_len.toNat ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k, k < j →
      ((lp1.getD (out_off.toNat + k) 0#32) >>> 1).toNat < hdr1.aig_len.toNat) ∧
    (∀ ρ, g1.evalLit ρ (UInt32.ofBitVec carry) =
      BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
        (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat)) true) ∧
    (∀ k, k < j → ∀ ρ,
      g1.evalLit ρ (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)) =
        (sliceVal g ρ litsPool a_off.toNat w.toNat -
          sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD k) ∧
    (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
      array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1

private theorem swb_step_next_inv {h : BitVec 64}
    {a_off b_off out_off w carry s0 sum cs ab carry' : BitVec 32} {j : Nat}
    {hdr hdr1 hdr2 hdr3 hdr4 hdr6 : BVHdrState} {g g1 g2 g3 g4 g5 g6 : Aig}
    {aw aw1 aw2 aw3 aw4 aw6 : List (BitVec 64)}
    {ht ht1 ht2 ht3 ht4 ht6 litsPool lp1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hjlt : j < w.toNat) (ho_lp : out_off.toNat + j < lp1.length)
    (hf6 : hdr.AigFrame hdr6) (hg1 : g ≤ g1) (hg4 : g ≤ g4) (hg6 : g ≤ g6)
    (hg12 : g1 ≤ g2) (hg23 : g2 ≤ g3) (hg34 : g3 ≤ g4) (hg45 : g4 ≤ g5) (hg56 : g5 ≤ g6)
    (hsz6 : g6.nodes.size ≤ g.nodes.size + 9 * (j + 1))
    (hinv : AigInv hdr g aw ht) (hinv1 : AigInv hdr1 g1 aw1 ht1)
    (hinv2 : AigInv hdr2 g2 aw2 ht2) (hinv3 : AigInv hdr3 g3 aw3 ht3)
    (hinv4 : AigInv hdr4 g4 aw4 ht4) (hinv6 : AigInv hdr6 g6 aw6 ht6)
    (ho6 : hdr6.oom = 0#32) (hlen2 : (lp1.set (out_off.toNat + j) sum).length = litsPool.length)
    (hagree2 : ∀ p, p < out_off.toNat ∨ out_off.toNat + (j + 1) ≤ p →
      (lp1.set (out_off.toNat + j) sum).getD p 0#32 = litsPool.getD p 0#32)
    (ha_wf : SliceLitsWf hdr litsPool a_off.toNat w.toNat)
    (hb_wf : SliceLitsWf hdr litsPool b_off.toNat w.toNat)
    (hwf1 : ∀ k, k < j → ((lp1.getD (out_off.toNat + k) 0#32) >>> 1).toNat < hdr1.aig_len.toNat)
    (hcarry_wf1 : (carry >>> 1).toNat < hdr1.aig_len.toNat)
    (hs0_wf : (s0 >>> 1).toNat < hdr2.aig_len.toNat)
    (hc_wf2 : (carry >>> 1).toNat < hdr2.aig_len.toNat)
    (hsum_wf : (sum >>> 1).toNat < hdr3.aig_len.toNat)
    (hcs_wf : (cs >>> 1).toNat < hdr4.aig_len.toNat)
    (hc'_wf : (carry' >>> 1).toNat < hdr6.aig_len.toNat)
    (hcarry_eval1 : ∀ ρ, g1.evalLit ρ (UInt32.ofBitVec carry) =
      BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
        (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat)) true)
    (heval1 : ∀ k, k < j → ∀ ρ,
      g1.evalLit ρ (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)) =
        (sliceVal g ρ litsPool a_off.toNat w.toNat -
          sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD k)
    (hs0_eval : ∀ ρ, g2.evalLit ρ (UInt32.ofBitVec s0) =
      (g1.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)) !=
        g1.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32 ^^^ 1#32))))
    (hsum_eval : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec sum) =
      (g2.evalLit ρ (UInt32.ofBitVec s0) != g2.evalLit ρ (UInt32.ofBitVec carry)))
    (hcs_eval : ∀ ρ, g4.evalLit ρ (UInt32.ofBitVec cs) =
      (g3.evalLit ρ (UInt32.ofBitVec s0) && g3.evalLit ρ (UInt32.ofBitVec carry)))
    (hab_eval : ∀ ρ, g5.evalLit ρ (UInt32.ofBitVec ab) =
      (g4.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)) &&
        g4.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32 ^^^ 1#32))))
    (hc'_eval : ∀ ρ, g6.evalLit ρ (UInt32.ofBitVec carry') =
      (g5.evalLit ρ (UInt32.ofBitVec cs) || g5.evalLit ρ (UInt32.ofBitVec ab)))
    (hm6 : (bvHdrMem h hdr6 ⋆ array64 hdr6.aig_ptr aw6 ⋆ array (t := i32) hdr6.ht_ptr ht6 ⋆
      array (t := i32) hdr6.lits_ptr (lp1.set (out_off.toNat + j) sum) ⋆ R) m6) :
    swbLoopInv h a_off b_off out_off w hdr g litsPool R
      (j + 1, carry', hdr6, g6, aw6, ht6, lp1.set (out_off.toNat + j) sum) m6 := by
  have hg36 := Aig.extends_trans hg34 (Aig.extends_trans hg45 hg56)
  have hg16 := Aig.extends_trans hg12 (Aig.extends_trans hg23 hg36)
  have haig36 := aigLen_le_of_inv_le hinv3 hinv6 hg36
  have haig16 := aigLen_le_of_inv_le hinv1 hinv6 hg16
  refine ⟨hf6, hg6, hsz6, hinv6, hlen2, by c0_grind, ho6, hc'_wf, hagree2, ?_, ?_, ?_, hm6⟩
  · intro k hk
    by_cases hkj : k = j
    · subst hkj; rw [getD_set_self lp1 0#32 sum ho_lp]; exact Nat.lt_of_lt_of_le hsum_wf haig36
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
      exact Nat.lt_of_lt_of_le (hwf1 k (by c0_grind)) haig16
  · intro ρ
    rw [hc'_eval ρ, evalLit_extend_of_inv hinv4 hg45 hcs_wf, hcs_eval ρ, hab_eval ρ,
      evalLit_xor_one, evalLit_extend_of_inv hinv hg4 (ha_wf.2 j hjlt),
      evalLit_extend_of_inv hinv hg4 (hb_wf.2 j hjlt),
      evalLit_extend_of_inv hinv2 hg23 hs0_wf, hs0_eval ρ, evalLit_xor_one,
      evalLit_extend_of_inv hinv hg1 (ha_wf.2 j hjlt),
      evalLit_extend_of_inv hinv hg1 (hb_wf.2 j hjlt),
      evalLit_extend_of_inv hinv2 hg23 hc_wf2, evalLit_extend_of_inv hinv1 hg12 hcarry_wf1,
      hcarry_eval1 ρ, BitVec.carry_succ, BitVec.getLsbD_not]
    simp only [hjlt, decide_true, Bool.true_and, sliceVal_getLsbD hjlt]
    cases g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)) <;>
      cases g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)) <;>
      cases BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
        (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat)) true <;> rfl
  · intro k hk ρ
    by_cases hkj : k = j
    · subst hkj
      rw [getD_set_self lp1 0#32 sum ho_lp, evalLit_extend_of_inv hinv3 hg36 hsum_wf,
        hsum_eval ρ, hs0_eval ρ, evalLit_xor_one,
        evalLit_extend_of_inv hinv hg1 (ha_wf.2 k hjlt),
        evalLit_extend_of_inv hinv hg1 (hb_wf.2 k hjlt),
        evalLit_extend_of_inv hinv1 hg12 hcarry_wf1, hcarry_eval1 ρ,
        bv_sub_diff_getLsbD _ _ hjlt, sliceVal_getLsbD hjlt, sliceVal_getLsbD hjlt]
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind),
        evalLit_extend_of_inv hinv1 hg16 (hwf1 k (by c0_grind))]
      exact heval1 k (by c0_grind) ρ

/-- WP soundness proof for `bv_blast_sub_with_borrow` against `bvBlastSubWithBorrowSpec`. -/
public theorem bv_blast_sub_with_borrow_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_not : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hΓ_and : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hΓ_or : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hΓ_xor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    bvBlastSubWithBorrowSpec.Le (Func.wp Γ bv_blast_sub_with_borrow_body) := by
  intro ⟨h, a_off, b_off, out_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  unfold Func.wp bv_blast_sub_with_borrow_body
  refine wp_join0 (fun m' => m' = m ∧ (hdr.oom ≠ 0#32 ∨
    ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      a_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      b_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · rintro _ m' ⟨rfl, hfail⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost 0#32 { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          hdr_with_oom_aigFrame (Aig.extends_rfl g) (by c0_grind) { hinv with }
          rfl (fun _ _ => rfl) (fun _ => by simp)
          (fun h0 hlcap0 hlptr ha hb ho _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ha, hb, ho⟩)
          (fun _ => rfl) (fun h => by simp at h) (sep_cast ‹_› (by ac_rfl))
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
      · ftactic => have ho : hdr.oom = 0#32 := by c0_grind
        fcall! hΓ_ok
        fsteps_nogrp
        · fcall! hΓ_ok
          fsteps_nogrp
          · fcall! hΓ_ok
            fsteps_nogrp
            · ftactic =>
                have hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by assumption
                have hlptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64 := by assumption
                have haw : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                have hbw : b_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                have how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                rcases hpre ho hlencap hlptr haw hbw how with ⟨ha_wf, hb_wf, hdisj_a, hdisj_b⟩
                have hcap32 : hdr.lits_cap.toNat < 2 ^ 32 := hdr.lits_cap.isLt
                have hw32 : w.toNat < 2 ^ 32 := w.isLt
                refine wp_while_state
                  (fun st : Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
                      List (BitVec 32) × List (BitVec 32) =>
                    (st.2.1, BitVec.ofNat 32 st.1, ()))
                  (fun st => w.toNat - st.1)
                  (swbLoopInv h a_off b_off out_off w hdr g litsPool R) ?_ ?_
                · intro J2 hJ2
                  exact hJ2 (0, 1#32, hdr, g, aigWords, htSlots, litsPool) m
                    ⟨Modifies.refl _ _, Aig.extends_rfl g, by simp, hinv, rfl,
                      Nat.zero_le _, ho, by rw [hinv.aig_len_eq]; simp; c0_grind,
                      fun _ _ => rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
                      fun ρ => by rw [evalLit_one, BitVec.carry_zero],
                      fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩
                · rintro J2 ⟨j, carry, hdr1, g1, aw1, ht1, lp1⟩ m1
                    ⟨hf1, hg1, hsz1, hinv1, hlen1, hjle, hoom1, hcarry_wf1, hagree1, hwf1,
                      hcarry_eval1, heval1, hm1⟩ hjind
                  clear hmem hJ J
                  have hjn : (BitVec.ofNat 32 j).toNat = j := bv32_ofNat_toNat (by c0_grind)
                  have hlptr1 : hdr1.lits_ptr = hdr.lits_ptr := hf1.lits_ptr
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjlt : j < w.toNat := by c0_grind
                        have ha_idx : (a_off + BitVec.ofNat 32 j).toNat = a_off.toNat + j :=
                          bv32_add_ofNat_toNat a_off (by c0_grind)
                        have hb_idx : (b_off + BitVec.ofNat 32 j).toNat = b_off.toNat + j :=
                          bv32_add_ofNat_toNat b_off (by c0_grind)
                        have ho_idx : (out_off + BitVec.ofNat 32 j).toNat = out_off.toNat + j :=
                          bv32_add_ofNat_toNat out_off (by c0_grind)
                        have ha_lp_lt : (a_off + BitVec.ofNat 32 j).toNat < lp1.length := by omega
                        have hb_lp_lt : (b_off + BitVec.ofNat 32 j).toNat < lp1.length := by omega
                        have ho_lp_lt : (out_off + BitVec.ofNat 32 j).toNat < lp1.length := by omega
                        have _ : a_off.toNat + j < lp1.length := ha_idx ▸ ha_lp_lt
                        have _ : b_off.toNat + j < lp1.length := hb_idx ▸ hb_lp_lt
                        have _ : out_off.toNat + j < lp1.length := ho_idx ▸ ho_lp_lt
                      fsteps_nogrp
                      fcall! hΓ_not
                      fsteps_nogrp
                      ftactic =>
                        have ha_get : lp1[a_off.toNat + j]'(by rw [← ha_idx]; exact ha_lp_lt) =
                            litsPool.getD (a_off.toNat + j) 0#32 := by
                          rw [getElem_eq_getD lp1 0#32 (by rw [← ha_idx]; exact ha_lp_lt)]
                          apply hagree1; unfold DisjointSlice at hdisj_a; c0_grind
                        have hb_get : lp1[b_off.toNat + j]'(by rw [← hb_idx]; exact hb_lp_lt) =
                            litsPool.getD (b_off.toNat + j) 0#32 := by
                          rw [getElem_eq_getD lp1 0#32 (by rw [← hb_idx]; exact hb_lp_lt)]
                          apply hagree1; unfold DisjointSlice at hdisj_b; c0_grind
                        have haig01 := aigLen_le_of_inv_le hinv hinv1 hg1
                        have ha_lt1 :
                            (lp1[a_off.toNat + j]'(by rw [← ha_idx]; exact ha_lp_lt) >>> 1).toNat <
                              hdr1.aig_len.toNat := by
                          rw [ha_get]; exact Nat.lt_of_lt_of_le (ha_wf.2 j hjlt) haig01
                        have hnb_lt1 :
                            ((lp1[b_off.toNat + j]'(by rw [← hb_idx]; exact hb_lp_lt) ^^^ 1#32) >>>
                              1).toNat < hdr1.aig_len.toNat := by
                          rw [aigLit_xor_one_shift, hb_get]
                          exact Nat.lt_of_lt_of_le (hb_wf.2 j hjlt) haig01
                        refine aigBin_step hΓ_xor hinv1 hoom1 ha_lt1 hnb_lt1 hm1
                          fun s0 hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 hoom2 hres2 hm2 => ?_
                        clear hm1
                        have hf2 := hf1.trans hf12
                        have hg2 := Aig.extends_trans hg1 hg12
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hne : hdr2.oom ≠ 0#32 := by c0_grind
                              exact bv_sub_oom_post ho hf1 hg1 (by c0_grind) hf2 hg2 (by c0_grind)
                                hinv2 hlen1 hagree1 (by c0_grind) hne
                                (fun ha hb => hne (hoom2 ha hb)) hm2 hpost
                          · ftactic =>
                              have ho2 : hdr2.oom = 0#32 := by c0_grind
                              rcases hres2 ho2 with ⟨hs0_wf, hs0_eval⟩
                              clear hoom2 hres2
                              have haig12 := aigLen_le_of_inv_le hinv1 hinv2 hg12
                              have hc_wf2 := Nat.lt_of_lt_of_le hcarry_wf1 haig12
                              refine aigBin_step hΓ_xor hinv2 ho2 hs0_wf hc_wf2 hm2
                                fun sum hdr3 g3 aw3 ht3 m3 hf23 hg23 hsz23 hinv3 hoom3 hres3
                                  hm3 => ?_
                              clear hm2
                              have hf3 := hf2.trans hf23
                              have hg3 := Aig.extends_trans hg2 hg23
                              have hlptr3 : hdr3.lits_ptr = hdr.lits_ptr := hf3.lits_ptr
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hne : hdr3.oom ≠ 0#32 := by c0_grind
                                    exact bv_sub_oom_post ho hf2 hg2 (by omega) hf3 hg3 (by omega)
                                      hinv3 hlen1 hagree1 (by c0_grind) hne
                                      (fun ha hb => hne (hoom3 ha hb)) hm3 hpost
                                · fsteps_nogrp
                                  ftactic =>
                                    have ho3 : hdr3.oom = 0#32 := by c0_grind
                                    rcases hres3 ho3 with ⟨hsum_wf, hsum_eval⟩
                                    clear hoom3 hres3
                                    let lp2 := lp1.set (out_off.toNat + j) sum
                                    have hlen2 : lp2.length = litsPool.length := by
                                      dsimp only [lp2]; rw [List.length_set, hlen1]
                                    have hagree2 :
                                        ∀ p, p < out_off.toNat ∨ out_off.toNat + (j + 1) ≤ p →
                                          lp2.getD p 0#32 = litsPool.getD p 0#32 := by
                                      intro p hp; dsimp only [lp2]
                                      rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
                                      exact hagree1 p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
                                    rename_i m_st pk pk_h hpk hm_st
                                    have hm3_set : (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aw3 ⋆
                                        array (t := i32) hdr3.ht_ptr ht3 ⋆
                                        array (t := i32) hdr3.lits_ptr lp2 ⋆ R) m_st := by
                                      change pk = lp2 at pk_h
                                      rw [pk_h] at hm_st
                                      exact sep_cast hm_st (by ac_rfl)
                                    clear hm3 hm_st hpk pk_h pk
                                    have haig23 := aigLen_le_of_inv_le hinv2 hinv3 hg23
                                    refine aigBin_step hΓ_and (lp := lp2) (R := R) hinv3 ho3
                                      (Nat.lt_of_lt_of_le hs0_wf haig23)
                                      (Nat.lt_of_lt_of_le hc_wf2 haig23) hm3_set
                                      fun cs hdr4 g4 aw4 ht4 m4 hf34 hg34 hsz34 hinv4 hoom4 hres4
                                        hm4 => ?_
                                    clear hm3_set
                                    have hf4 := hf3.trans hf34
                                    have hg4 := Aig.extends_trans hg3 hg34
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hne : hdr4.oom ≠ 0#32 := by c0_grind
                                          exact bv_sub_oom_post ho hf3 hg3 (by c0_grind) hf4 hg4
                                            (by c0_grind) hinv4 hlen2 hagree2 (by c0_grind) hne
                                            (fun ha hb => hne (hoom4 ha hb)) hm4 hpost
                                      · ftactic =>
                                          have ho4 : hdr4.oom = 0#32 := by c0_grind
                                          rcases hres4 ho4 with ⟨hcs_wf, hcs_eval⟩
                                          clear hoom4 hres4
                                          have hg14 : g1 ≤ g4 :=
                                            Aig.extends_trans hg12 (Aig.extends_trans hg23 hg34)
                                          have haig14 := aigLen_le_of_inv_le hinv1 hinv4 hg14
                                          refine aigBin_step hΓ_and hinv4 ho4
                                            (Nat.lt_of_lt_of_le ha_lt1 haig14)
                                            (Nat.lt_of_lt_of_le hnb_lt1 haig14) hm4
                                            fun ab hdr5 g5 aw5 ht5 m5 hf45 hg45 hsz45 hinv5 hoom5
                                              hres5 hm5 => ?_
                                          clear hm4
                                          have hf5 := hf4.trans hf45
                                          have hg5 := Aig.extends_trans hg4 hg45
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hne : hdr5.oom ≠ 0#32 := by c0_grind
                                                exact bv_sub_oom_post ho hf4 hg4 (by c0_grind) hf5
                                                  hg5 (by omega) hinv5 hlen2 hagree2 (by omega)
                                                  hne (fun ha hb => hne (hoom5 ha hb)) hm5 hpost
                                            · ftactic =>
                                                have ho5 : hdr5.oom = 0#32 := by c0_grind
                                                rcases hres5 ho5 with ⟨hab_wf, hab_eval⟩
                                                clear hoom5 hres5
                                                have haig45 := aigLen_le_of_inv_le hinv4 hinv5 hg45
                                                refine aigBin_step hΓ_or hinv5 ho5
                                                  (Nat.lt_of_lt_of_le hcs_wf haig45) hab_wf hm5
                                                  fun carry' hdr6 g6 aw6 ht6 m6 hf56 hg56 hsz56
                                                    hinv6 hoom6 hres6 hm6 => ?_
                                                clear hm5
                                                have hf6 := hf5.trans hf56
                                                have hg6 := Aig.extends_trans hg5 hg56
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hne : hdr6.oom ≠ 0#32 := by c0_grind
                                                      exact bv_sub_oom_post ho hf5 hg5 (by c0_grind)
                                                        hf6 hg6 (by c0_grind) hinv6 hlen2 hagree2
                                                        (by c0_grind) hne
                                                        (fun ha hb => hne (hoom6 ha hb)) hm6 hpost
                                                  · ftactic =>
                                                      have ho6 : hdr6.oom = 0#32 := by c0_grind
                                                      rcases hres6 ho6 with ⟨hc'_wf, hc'_eval⟩
                                                      clear hoom6 hres6
                                                      erw [bv32_ofNat_add1 (by c0_grind)]
                                                      rw [ha_get, hb_get] at hs0_eval hab_eval
                                                      exact hjind
                                                        (j + 1, carry', hdr6, g6, aw6, ht6, lp2)
                                                        m6 (by c0_grind)
                                                        (swb_step_next_inv hjlt
                                                          (by rw [← ho_idx]; exact ho_lp_lt)
                                                          hf6 hg1 hg4 hg6 hg12 hg23 hg34 hg45 hg56
                                                          (by omega) hinv hinv1 hinv2 hinv3 hinv4
                                                          hinv6 ho6 hlen2 hagree2 ha_wf hb_wf
                                                          hwf1 hcarry_wf1 hs0_wf hc_wf2 hsum_wf
                                                          hcs_wf hc'_wf hcarry_eval1 heval1
                                                          hs0_eval hsum_eval hcs_eval hab_eval
                                                          hc'_eval hm6)
                    · fcall! hΓ_not
                      fsteps_nogrp
                      ftactic =>
                        have hjge : j = w.toNat := by c0_grind
                        subst hjge
                        refine hpost (carry ^^^ 1#32) hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1
                          hlen1 hagree1 (fun hne => absurd ho hne)
                          (fun _ _ _ _ _ _ _ _ => hoom1) (fun hne => absurd hoom1 hne)
                          (fun _ => ⟨⟨by rw [hf1.lits_len]; exact how, hwf1⟩,
                            by rw [aigLit_xor_one_shift]; exact hcarry_wf1, fun ρ => ⟨?_, ?_⟩⟩) hm1
                        · apply BitVec.eq_of_getLsbD_eq; intro i hi
                          rw [sliceVal_getLsbD hi, heval1 i hi ρ]
                        · rw [evalLit_xor_one, hcarry_eval1 ρ, BitVec.ult_eq_not_carry]
            · ftactic =>
                exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by omega, by omega⟩⟩
          · ftactic =>
              exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by omega, by omega⟩⟩
        · ftactic =>
            exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by omega, by omega⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
