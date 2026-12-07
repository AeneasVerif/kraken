/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_slice
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_ite_slice` (`Proofs.OpsDivCpop.bv_blast_ite_slice`)

Proves `bv_blast_ite_slice_wp` (`bvBlastIteSliceSpec.Le (Func.wp Γ bv_blast_ite_slice_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

attribute [local framecalc] bvHdrMem_eq_bytes

/-- WP soundness proof for `bv_blast_ite_slice` against `bvBlastIteSliceSpec`. -/
public theorem bv_blast_ite_slice_wp (Γ : Env) (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_mark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hΓ_alloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hΓ_into : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec) :
    bvBlastIteSliceSpec.Le (Func.wp Γ bv_blast_ite_slice_body) := by
  intro ⟨h, cond, t_off, f_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  dsimp [Func.wp, bv_blast_ite_slice_body]
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' =>
    m' = m ∧ (hdr.oom ≠ 0#32 ∨ ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      t_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      f_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · intro J _ m' ⟨hm_eq, hfail⟩
    subst hm_eq
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost 0xFFFFFFFF#32 { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by omega)
          (aigInv_set_oom 1#32 hinv) rfl (fun _ _ => rfl) (fun _ => by simp)
          (fun h0 hlcap0 hlptr ht hf _ _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ht, hf⟩)
          (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by simp)) (by framecalc)
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : hdr.oom ≠ 0#32 := by bv_omega
          c0_hfast_nogrp
          exact hJ () m ⟨rfl, Or.inl hne⟩
      · ftactic =>
          have ho : hdr.oom = 0#32 := by bv_omega
          c0_hcall hΓ_ok
          refine ⟨hdr, _, by framecalc, ?_⟩
          dsimp only
          c0_hsplit
          · have hok_t := hc; clear hc
            c0_hcall hΓ_ok
            refine ⟨hdr, _, by framecalc, ?_⟩
            dsimp only
            c0_hsplit
            · have hok_f := hc; clear hc
              have htw : t_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
              have hfw : f_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
              rcases hpre ho hok_t.1 hok_t.2.1 htw hfw with ⟨hcond_wf, ht_wf, hf_wf⟩
              c0_hcall hΓ_mark
              refine ⟨hdr, _, by framecalc, ?_⟩
              c0_hcall hΓ_alloc
              refine ⟨hdr, _, by framecalc, ?_⟩
              dsimp only
              by_cases hroom : w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat
              · simp only [ho, hok_t.1, hroom, and_self, ↓reduceIte]
                intro m1 hm1
                let hdr1 := { hdr with lits_len := hdr.lits_len + w, oom := 0#32 }
                have hf1 : hdr.DcBlastFrame hdr1 :=
                  Modifies.set_lits_len_oom _ hdr (hdr.lits_len + w) 0#32
                have hinv1 : AigInv hdr1 g aigWords htSlots :=
                  aigInv_blastFrame hinv hf1 rfl
                have hlen1 : hdr1.lits_len.toNat = hdr.lits_len.toNat + w.toNat := by
                  change (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; have := hdr.lits_cap.isLt; omega
                have hlcap1 : hdr1.lits_len.toNat ≤ hdr1.lits_cap.toNat := by
                  change hdr1.lits_len.toNat ≤ hdr.lits_cap.toNat; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    c0_hcall hΓ_into
                    have hdisj_t : DisjointSlice hdr.lits_len.toNat w.toNat t_off.toNat w.toNat :=
                      Or.inr htw
                    have hdisj_f : DisjointSlice hdr.lits_len.toNat w.toNat f_off.toNat w.toNat :=
                      Or.inr hfw
                    refine ⟨hdr1, g, aigWords, htSlots, litsPool, R, hinv1, hlcap, ?_,
                      by framecalc, ?_⟩
                    · intro _ _ _ _ _ _
                      exact ⟨hcond_wf, sliceLitsWf_mono ht_wf (Nat.le_refl _) (by omega)
                          (fun _ _ _ => rfl),
                        sliceLitsWf_mono hf_wf (Nat.le_refl _) (by omega) (fun _ _ _ => rfl),
                        hdisj_t, hdisj_f⟩
                    · intro ret hdr2 g2 aw2 ht2 lp2 m2 hf12 hg12 hsz12 hinv2 hlp2 hagree2 hne2
                        hret2 hoom2 hres2 hm2
                      have hf2 : hdr.DcBlastFrame hdr2 := hf1.trans hf12.mono
                      have hagree_old : ∀ p, p < hdr.lits_len.toNat →
                          lp2.getD p 0#32 = litsPool.getD p 0#32 :=
                        fun p hp => hagree2 p (Or.inl hp)
                      c0_hsplit
                      · have ho2 : hdr2.oom = 0#32 := hret2.mp hc
                        c0_hfast_nogrp
                        rcases hres2 hc with ⟨hwf2, hval2⟩
                        exact hpost hdr.lits_len hdr2 g2 aw2 ht2 lp2 m2 hf2 hg12 hsz12 hinv2 hlp2
                          hagree_old (fun h => absurd ho h) (fun _ _ _ _ _ _ _ _ => ho2)
                          (fun h => absurd ho2 h)
                          (fun _ => ⟨rfl, hf12.lits_len,
                            by rw [hf12.lits_len, hf12.lits_cap]; exact hlcap1,
                            hwf2, hval2⟩) hm2
                      · have hne_oom : hdr2.oom ≠ 0#32 := fun hz => by
                          have := hret2.mpr hz
                          simp [hc] at this
                        clear hc
                        c0_hcall hΓ_rel
                        refine ⟨hdr2, _, by framecalc, ?_⟩
                        have hmark_le : hdr.lits_len.toNat ≤ hdr2.lits_len.toNat := by
                          rw [hf12.lits_len]; omega
                        simp only [hmark_le, ↓reduceIte]
                        intro m3 hm3
                        c0_hfast_nogrp
                        let hdr3 := { hdr2 with lits_len := hdr.lits_len }
                        have hf3 : hdr.DcBlastFrame hdr3 := hf2.with_lits_len hdr.lits_len
                        have hinv3 : AigInv hdr3 g2 aw2 ht2 := aigInv_set_litsLen _ hinv2
                        exact hpost 0xFFFFFFFF#32 hdr3 g2 aw2 ht2 lp2 m3 hf3 hg12 hsz12 hinv3 hlp2
                          hagree_old (fun h => absurd ho h)
                          (fun _ _ _ _ _ _ ha hb => by
                            exfalso
                            have ho_false : hdr2.oom = 0#32 := by
                              apply hoom2 (by simp [hdr1]) hlcap1
                                (by rw [hf1.lits_ptr]; exact hok_t.2.1)
                                (by omega) (by omega) (by omega)
                              · rw [hf1.aig_cap]; exact ha
                              · exact hb
                            exact hne_oom ho_false)
                          (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h hne_oom) (by framecalc)
              · simp only [ho, hok_t.1, hroom, ne_eq, not_true_eq_false, ↓reduceIte]
                intro m1 hm1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    c0_hfast_nogrp
                    let hdr1 := { hdr with oom := 1#32 }
                    exact hpost 0xFFFFFFFF#32 hdr1 g aigWords htSlots litsPool m1
                      (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by omega)
                      (aigInv_set_oom 1#32 hinv) rfl (fun _ _ => rfl) (fun _ => by simp [hdr1])
                      (fun _ _ _ _ _ hw_fit _ _ => False.elim (hroom hw_fit))
                      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by simp [hdr1])) (by framecalc)
            · have hbad := hc; clear hc; c0_hfast_nogrp
              exact hJ () m ⟨rfl, Or.inr fun ⟨h1, h2, h3, h4⟩ =>
                hbad ⟨h1, h2, by omega, by omega⟩⟩
          · have hbad := hc; clear hc; c0_hfast_nogrp
            exact hJ () m ⟨rfl, Or.inr fun ⟨h1, h2, h3, h4⟩ =>
              hbad ⟨h1, h2, by omega, by omega⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
