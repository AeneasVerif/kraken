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
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_ite_slice` (`Proofs.OpsDivCpop.bv_blast_ite_slice`)

Proves `bv_blast_ite_slice_wp` (`bvBlastIteSliceSpec.Le (Func.wp Γ bv_blast_ite_slice_body)`).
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

/-- WP soundness proof for `bv_blast_ite_slice` against `bvBlastIteSliceSpec`. -/
public theorem bv_blast_ite_slice_wp (Γ : Env) (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_mark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hΓ_alloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hΓ_into : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec) :
    bvBlastIteSliceSpec.Le (Func.wp Γ bv_blast_ite_slice_body) := by
  intro ⟨h, cond, t_off, f_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  have hw32 : w.toNat < 2 ^ 32 := w.isLt
  unfold Func.wp bv_blast_ite_slice_body
  refine wp_join0 (fun m' => m' = m ∧ (hdr.oom ≠ 0#32 ∨
    ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      t_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      f_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · rintro _ m' ⟨rfl, hfail⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost 0xFFFFFFFF#32 { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by c0_grind) { hinv with }
          rfl (fun _ _ => rfl) (fun _ => by simp)
          (fun h0 hlcap0 hlptr ht hf _ _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ht, hf⟩)
          (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h) (by framecalc)
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
      · ftactic => have ho : hdr.oom = 0#32 := by c0_grind
        fcall! hΓ_ok
        fsteps_nogrp
        · fcall! hΓ_ok
          fsteps_nogrp
          · fcall! hΓ_mark
            ftactic =>
              have hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by assumption
              have hlptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64 := by assumption
              have htw : t_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
              have hfw : f_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
              rcases hpre ho hlencap hlptr htw hfw with ⟨hcond_wf, ht_wf, hf_wf⟩
              refine lits_alloc_step hΓ_alloc ho hlencap hmem
                (fun hroom m1 hm1 => ?_) (fun hnoroom m1 hm1 => ?_)
              · let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
                have hf1 : hdr.DcBlastFrame hdr1 := blastFrame_with_lits_len hdr (hdr.lits_len + w)
                have hinv1 : AigInv hdr1 g aigWords htSlots := { hinv with }
                have hlen1 : hdr1.lits_len.toNat = hdr.lits_len.toNat + w.toNat := by
                  change (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; have := hdr.lits_cap.isLt; c0_grind
                have hlcap1 : hdr1.lits_len.toNat ≤ hdr1.lits_cap.toNat := by
                  change hdr1.lits_len.toNat ≤ hdr.lits_cap.toNat; c0_grind
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply call_spec hΓ_into
                    dsimp only [vals, Arg.val]
                    refine ⟨hdr1, g, aigWords, htSlots, litsPool, R, hinv1, hlcap, ?_, hm1, ?_⟩
                    · intro _ _ _ _ _ _
                      exact ⟨hcond_wf,
                        sliceLitsWf_mono ht_wf (Nat.le_refl _) (by c0_grind) (fun _ _ _ => rfl),
                        sliceLitsWf_mono hf_wf (Nat.le_refl _) (by c0_grind) (fun _ _ _ => rfl),
                        Or.inr htw, Or.inr hfw⟩
                    · intro ret hdr2 g2 aw2 ht2 lp2 m2 hf12 hg12 hsz12 hinv2 hlp2 hagree2 _
                        hret2 hoom2 hres2 hm2
                      have hf2 : hdr.DcBlastFrame hdr2 := hf1.trans hf12.mono
                      have hagree_old : ∀ p, p < hdr.lits_len.toNat →
                          lp2.getD p 0#32 = litsPool.getD p 0#32 :=
                        fun p hp => hagree2 p (Or.inl hp)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have ho2 : hdr2.oom = 0#32 := hret2.mp hc
                            rcases hres2 hc with ⟨hwf2, hval2⟩
                            exact hpost hdr.lits_len hdr2 g2 aw2 ht2 lp2 m2 hf2 hg12 hsz12 hinv2
                              hlp2 hagree_old (fun h => absurd ho h) (fun _ _ _ _ _ _ _ _ => ho2)
                              (fun h => absurd ho2 h)
                              (fun _ => ⟨rfl, hf12.lits_len,
                                by rw [hf12.lits_len, hf12.lits_cap]; exact hlcap1,
                                hwf2, hval2⟩) hm2
                        · ftactic =>
                            have hne_oom : hdr2.oom ≠ 0#32 := fun hz => by
                              have := hret2.mpr hz; simp [hc] at this
                            refine lits_release_step hΓ_rel (by rw [hf12.lits_len]; c0_grind) hm2
                              fun m3 hm3 => ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hpost 0xFFFFFFFF#32 { hdr2 with lits_len := hdr.lits_len }
                                  g2 aw2 ht2 lp2 m3 (hf2.with_lits_len hdr.lits_len) hg12 hsz12
                                  { hinv2 with } hlp2 hagree_old (fun h => absurd ho h)
                                  (fun _ _ _ _ _ _ ha hb =>
                                    absurd (hoom2 ho hlcap1 hlptr (by c0_grind) (by c0_grind)
                                      (by c0_grind) (by rw [hf1.aig_cap]; exact ha) hb) hne_oom)
                                  (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h hne_oom) hm3
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hpost 0xFFFFFFFF#32 { hdr with oom := 1#32 } g aigWords htSlots
                      litsPool m1 (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by c0_grind)
                      { hinv with } rfl (fun _ _ => rfl) (fun _ => by simp)
                      (fun _ _ _ _ _ hw_fit _ _ => False.elim (hnoroom hw_fit))
                      (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h) hm1
          · ftactic => exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _⟩ => hc ⟨h1, h2, by omega, by omega⟩⟩
        · ftactic => exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
