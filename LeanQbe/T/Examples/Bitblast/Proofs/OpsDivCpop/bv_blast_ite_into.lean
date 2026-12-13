/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_ite_into` (`Proofs.OpsDivCpop.bv_blast_ite_into`)

Proves `bv_blast_ite_into_wp` (`bvBlastIteIntoSpec.Le (Func.wp Γ bv_blast_ite_into_body)`).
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

private abbrev iteIntoLoopInv (h : BitVec 64) (cond t_off f_off out_off w : BitVec 32)
    (hdr : BVHdrState) (g : Aig) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (m1 : Mem 64) : Prop :=
  let (j, hdr1, g1, aw1, ht1, lp1) := st
  hdr.AigFrame hdr1 ∧ g ≤ g1 ∧ g1.nodes.size ≤ g.nodes.size + 3 * j ∧
    AigInv hdr1 g1 aw1 ht1 ∧ lp1.length = litsPool.length ∧ j ≤ w.toNat ∧ hdr1.oom = 0#32 ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k, k < j →
      ((lp1.getD (out_off.toNat + k) 0#32) >>> 1).toNat < hdr1.aig_len.toNat) ∧
    (∀ k, k < j → ∀ ρ,
      g1.evalLit ρ (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)) =
        if g.evalLit ρ (UInt32.ofBitVec cond) then
          g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (t_off.toNat + k) 0#32))
        else g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (f_off.toNat + k) 0#32))) ∧
    (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
      array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1

/-- WP soundness proof for `bv_blast_ite_into` against `bvBlastIteIntoSpec`. -/
public theorem bv_blast_ite_into_wp (Γ : Env) (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_ite : Γ.Has "bv_aig_ite" bvAigIteSpec) :
    bvBlastIteIntoSpec.Le (Func.wp Γ bv_blast_ite_into_body) := by
  intro ⟨h, cond, t_off, f_off, out_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  unfold Func.wp bv_blast_ite_into_body
  refine wp_join0 (fun m' => m' = m ∧ (hdr.oom ≠ 0#32 ∨
    ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      t_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      f_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · rintro _ m' ⟨rfl, hfail⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost false { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          hdr_with_oom_aigFrame (Aig.extends_rfl g) (by c0_grind) { hinv with }
          rfl (fun _ _ => rfl) (fun _ => by simp) (by simp)
          (fun h0 hlcap0 hlptr ht hf ho _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ht, hf, ho⟩)
          (fun h => by simp at h) (sep_cast ‹_› (by ac_rfl))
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
                have htw : t_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                have hfw : f_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                have how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
                rcases hpre ho hlencap hlptr htw hfw how with
                  ⟨hcond_wf, ht_wf, hf_wf, hdisj_t, hdisj_f⟩
                have hcap32 : hdr.lits_cap.toNat < 2 ^ 32 := hdr.lits_cap.isLt
                have hw32 : w.toNat < 2 ^ 32 := w.isLt
                refine wp_while_state1
                  (fun st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
                      List (BitVec 32) => BitVec.ofNat 32 st.1)
                  (fun st => w.toNat - st.1)
                  (iteIntoLoopInv h cond t_off f_off out_off w hdr g litsPool R) ?_ ?_
                · intro J2 hJ2
                  exact hJ2 (0, hdr, g, aigWords, htSlots, litsPool) m
                    ⟨Modifies.refl _ _, Aig.extends_rfl g, by simp, hinv, rfl,
                      Nat.zero_le _, ho, fun _ _ => rfl,
                      fun _ hk => False.elim (Nat.not_lt_zero _ hk),
                      fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩
                · rintro J2 ⟨j, hdr1, g1, aw1, ht1, lp1⟩ m1
                    ⟨hf1, hg1, hsz1, hinv1, hlen1, hjle, hoom1, hagree1, hwf1, heval1, hm1⟩ hjind
                  dsimp only at hf1 hg1 hsz1 hinv1 hlen1 hjle hoom1 hagree1 hwf1 heval1 hm1 hjind ⊢
                  have hjn : (BitVec.ofNat 32 j).toNat = j := bv32_ofNat_toNat (by c0_grind)
                  have hlptr1 : hdr1.lits_ptr = hdr.lits_ptr := hf1.lits_ptr
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjlt : j < w.toNat := by c0_grind
                        have ht_idx : (t_off + BitVec.ofNat 32 j).toNat = t_off.toNat + j :=
                          bv32_add_ofNat_toNat t_off (by c0_grind)
                        have hf_idx : (f_off + BitVec.ofNat 32 j).toNat = f_off.toNat + j :=
                          bv32_add_ofNat_toNat f_off (by c0_grind)
                        have ho_idx : (out_off + BitVec.ofNat 32 j).toNat = out_off.toNat + j :=
                          bv32_add_ofNat_toNat out_off (by c0_grind)
                        have ht_lp_lt : (t_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                          c0_grind
                        have hf_lp_lt : (f_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                          c0_grind
                        have ho_lp_lt : (out_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                          c0_grind
                        have _ : t_off.toNat + j < lp1.length := ht_idx ▸ ht_lp_lt
                        have _ : f_off.toNat + j < lp1.length := hf_idx ▸ hf_lp_lt
                        have _ : out_off.toNat + j < lp1.length := ho_idx ▸ ho_lp_lt
                      fsteps_nogrp
                      ftactic =>
                        have haig_le := aigLen_le_of_inv_le hinv hinv1 hg1
                        have ht_get : lp1[t_off.toNat + j]'(by rw [← ht_idx]; exact ht_lp_lt) =
                            litsPool.getD (t_off.toNat + j) 0#32 := by
                          rw [getElem_eq_getD lp1 0#32 (by rw [← ht_idx]; exact ht_lp_lt)]
                          apply hagree1; unfold DisjointSlice at hdisj_t; c0_grind
                        have hf_get : lp1[f_off.toNat + j]'(by rw [← hf_idx]; exact hf_lp_lt) =
                            litsPool.getD (f_off.toNat + j) 0#32 := by
                          rw [getElem_eq_getD lp1 0#32 (by rw [← hf_idx]; exact hf_lp_lt)]
                          apply hagree1; unfold DisjointSlice at hdisj_f; c0_grind
                        refine aigIte_step hΓ_ite hinv1 hoom1
                          (Nat.lt_of_lt_of_le (hcond_wf (by c0_grind)) haig_le)
                          (by rw [ht_get]; exact Nat.lt_of_lt_of_le (ht_wf.2 j hjlt) haig_le)
                          (by rw [hf_get]; exact Nat.lt_of_lt_of_le (hf_wf.2 j hjlt) haig_le)
                          hm1 fun ret hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 hoom2 hres2 hm2 => ?_
                        have hf2 : hdr.AigFrame hdr2 := hf1.trans hf12
                        have hg2 : g ≤ g2 := Aig.extends_trans hg1 hg12
                        have hlptr2 : hdr2.lits_ptr = hdr.lits_ptr := hf2.lits_ptr
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hne_oom : hdr2.oom ≠ 0#32 := by c0_grind
                              exact hpost false hdr2 g2 aw2 ht2 lp1 m2 hf2 hg2 (by c0_grind) hinv2
                                hlen1
                                (fun p hp => hagree1 p (hp.elim Or.inl fun h => Or.inr (by
                                  c0_grind)))
                                (fun h => absurd ho h) (by simp [hne_oom])
                                (fun _ _ _ _ _ _ ha hb => by
                                  exfalso
                                  have hA : g.A = g1.A := hg1.1
                                  exact hne_oom (hoom2 (by rw [hf1.aig_cap, ← hA]; c0_grind)
                                    (by c0_grind)))
                                (fun h => by simp at h) hm2
                          · fsteps_nogrp
                            ftactic =>
                              have ho2 : hdr2.oom = 0#32 := by c0_grind
                              rcases hres2 ho2 with ⟨hret_wf, hret_eval⟩
                              erw [bv32_ofNat_add1 (by c0_grind)]
                              let lp2 := lp1.set (out_off.toNat + j) ret
                              have haig12 := aigLen_le_of_inv_le hinv1 hinv2 hg12
                              refine hjind (j + 1, hdr2, g2, aw2, ht2, lp2) _ (by c0_grind)
                                ⟨hf2, hg2, by c0_grind, hinv2, by simp [lp2, hlen1], by c0_grind,
                                  ho2,
                                  ?_, ?_, ?_, ?_⟩
                              · intro p hp
                                dsimp only [lp2]; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
                                exact hagree1 p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
                              · intro k hk
                                by_cases hkj : k = j
                                · subst hkj; dsimp only [lp2]
                                  rw [getD_set_self lp1 0#32 ret (by c0_grind)]
                                  exact hret_wf
                                · dsimp only [lp2]; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
                                  exact Nat.lt_of_lt_of_le (hwf1 k (by c0_grind)) haig12
                              · intro k hk ρ
                                by_cases hkj : k = j
                                · subst hkj; dsimp only [lp2]
                                  rw [getD_set_self lp1 0#32 ret (by c0_grind), hret_eval ρ,
                                    ht_get, hf_get,
                                    evalLit_extend_of_inv hinv hg1 (hcond_wf (by c0_grind)),
                                    evalLit_extend_of_inv hinv hg1 (ht_wf.2 k hjlt),
                                    evalLit_extend_of_inv hinv hg1 (hf_wf.2 k hjlt)]
                                  cases g.evalLit ρ (UInt32.ofBitVec cond) <;> rfl
                                · dsimp only [lp2]; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
                                  rw [evalLit_extend_of_inv hinv1 hg12 (hwf1 k (by c0_grind))]
                                  exact heval1 k (by c0_grind) ρ
                              · rename_i pk pk_h _ hm_st
                                change pk = lp2 at pk_h
                                rw [pk_h] at hm_st
                                exact sep_cast hm_st (by ac_rfl)
                    · ftactic =>
                        have hjge : j = w.toNat := by c0_grind
                        subst hjge
                        refine hpost true hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hagree1
                          (fun hne => absurd ho hne) (by simp [hoom1])
                          (fun _ _ _ _ _ _ _ _ => hoom1)
                          (fun _ => ⟨⟨by rw [hf1.lits_len]; exact how, hwf1⟩, fun ρ => ?_⟩) hm1
                        apply BitVec.eq_of_getLsbD_eq; intro i hi
                        rw [sliceVal_getLsbD hi, heval1 i hi]
                        cases g.evalLit ρ (UInt32.ofBitVec cond) <;> simp [sliceVal_getLsbD hi]
            · ftactic =>
                exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩
          · ftactic =>
              exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩
        · ftactic =>
            exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
