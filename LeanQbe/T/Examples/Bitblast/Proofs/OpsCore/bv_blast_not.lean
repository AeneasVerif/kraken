/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_not
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_not` (`Proofs.OpsCore.bv_blast_not`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

open scoped LeanQbe.T.C0Grind

private def notLoopInv (a_off w : BitVec 32) (hdr0 : BVHdrState)
    (litsPool0 : List (BitVec 32)) : (BitVec 32 × List (BitVec 32)) → Prop :=
  fun (j, xs) =>
    j.toNat ≤ w.toNat ∧
    xs.length = litsPool0.length ∧
    (∀ i < hdr0.lits_len.toNat, xs.getD i 0#32 = litsPool0.getD i 0#32) ∧
    (∀ i < j.toNat, xs.getD (hdr0.lits_len.toNat + i) 0#32 =
      litsPool0.getD (a_off.toNat + i) 0#32 ^^^ 1#32)

private theorem notLoopInv_step {a_off w j : BitVec 32} {hdr0 : BVHdrState}
    {litsPool0 xs : List (BitVec 32)}
    (hsok : a_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hinv : notLoopInv a_off w hdr0 litsPool0 (j, xs)) (hj : j.toNat < w.toNat)
    (hi_out : hdr0.lits_len.toNat + j.toNat < xs.length) :
    (j + 1#32).toNat = j.toNat + 1 ∧
      notLoopInv a_off w hdr0 litsPool0
        (j + 1#32, xs.set (hdr0.lits_len.toNat + j.toNat)
          (xs.getD (a_off.toNat + j.toNat) 0#32 ^^^ 1#32)) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by c0_grind, by simp [hinv.2.1], ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by c0_grind)]; exact hinv.2.2.1 i hi
  · intro i hi
    by_cases hie : i = j.toNat
    · subst hie
      rw [list_getD_set_self xs 0#32 _ hi_out, hinv.2.2.1 (a_off.toNat + j.toNat) (by c0_grind)]
    · rw [list_getD_set_ne (by c0_grind)]
      exact hinv.2.2.2 i (by rw [hj1] at hi; c0_grind)

/-- WP soundness proof for `bv_blast_not` against `bvBlastNotSpec`. -/
public theorem bv_blast_not_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hAigNot : Γ.Has "bv_aig_not" bvAigNotSpec) :
    ∀ xs m Q X, bvBlastNotSpec xs m Q X → Func.wp Γ bv_blast_not_body xs m Q X := by
  rintro ⟨h, a_off, w, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hcap, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      sym =>
        fsteps
        ftactic =>
          let hdr' : BVHdrState := { hdr with oom := 1#32 }
          have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
          exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
            (fun _ => by simp [hdr']) (fun h0 hs _ => False.elim (hfail ⟨h0, hs⟩))
            (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => ⟨rfl, rfl, rfl⟩)
            (by framecalc))
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, fun ⟨h0, _⟩ => by c0_grind⟩
        · ftactic =>
            have h0 : hdr.oom = 0#32 := by c0_grind
            fcall hSliceOk
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsok : sliceBoundsOk hdr a_off w = true := by assumption
                  obtain ⟨hs_cap, _, hs_sum⟩ := sliceBoundsOk_sum hsok
                  fcall hLitsAlloc
                  split
                  · next hroom =>
                    intro m1 hm1
                    obtain ⟨_, _, hroom'⟩ := hroom
                    let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
                    have hm1' : (bvHdrMem h hdr1 ⋆
                        array (t := i32) hdr1.lits_ptr litsPool ⋆ R) m1 := by framecalc
                    clear hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hfr : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                        refine wp_while_record
                          (ts := [i32])
                          (proj := fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
                          (μ := fun st => w.toNat - st.1.toNat)
                          (Inv := notLoopInv a_off w hdr litsPool)
                          (MemPred := fun st =>
                            bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr st.2)
                          (R := R)
                          (fun Jw hJw => by
                            have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                            try simp only
                            exact hJw (0#32, litsPool) m1
                              ⟨by c0_grind, rfl, fun _ _ => rfl, fun i hi => by c0_grind⟩ hm1')
                          (fun Jw ⟨j, xs⟩ ml hinv hml hrec => by
                            dsimp only [Blocks.get_here] at *
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hlt : j.toNat < w.toNat := by c0_grind
                                  have hwrap_a : a_off.toNat + j.toNat < 2 ^ 32 := by
                                    have := hdr.lits_len.isLt; c0_grind
                                  have hi_a : a_off.toNat + j.toNat < xs.length := by
                                    have := hinv.2.1; c0_grind
                                  have hwrap_o : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                    have := hdr.lits_cap.isLt; c0_grind
                                  have hi_o : hdr.lits_len.toNat + j.toNat < xs.length := by
                                    have := hinv.2.1; c0_grind
                                  have ha_lt : (a_off + j).toNat < xs.length := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwrap_a]; exact hi_a
                                  have ho_lt : (hdr.lits_len + j).toNat < xs.length := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwrap_o]; exact hi_o
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      fcall hAigNot
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          obtain ⟨hj1, hinv'⟩ :=
                                            notLoopInv_step hs_sum hinv hlt hi_o
                                          subst_vars
                                          try simp only [Prod.snd]
                                          rw [ops_list_getElem_eq_getD xs 0#32 _ rfl] at *
                                          refine hrec (j + 1#32, _) _ (by rw [hj1]; c0_grind)
                                            hinv' ?_
                                          framecalc
                              · ftactic =>
                                  have hge : w.toNat ≤ j.toNat := by c0_grind
                                  have heq : j.toNat = w.toNat := by have := hinv.1; c0_grind
                                  refine hQ hdr.lits_len hdr1 xs ml hfr rfl hinv.2.1
                                    hinv.2.2.1 (fun hne => absurd h0 hne) (fun _ _ _ => h0)
                                    ?_ (fun hne => absurd h0 hne) hml
                                  intro _
                                  refine ⟨h0, hsok, hroom', rfl, rfl, fun k hk => ?_⟩
                                  exact hinv.2.2.2 k (heq ▸ hk))
                  · next hnroom =>
                    intro m1 hm1
                    let hdr1 : BVHdrState :=
                      { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                    have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                    have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_oom _ hdr _
                    sym =>
                      fsteps
                      ftactic =>
                        exact hQ 0xFFFFFFFF#32 hdr1 litsPool m1 hfr1 rfl rfl
                          (fun _ _ => rfl) (fun hne => absurd h0 hne)
                          (fun _ _ hr => False.elim (hnroom ⟨h0, hs_cap, hr⟩))
                          (fun h0' => absurd h0' (by rw [hoom1]; decide))
                          (fun _ => ⟨rfl, rfl, rfl⟩) (by framecalc)
              · ftactic => exact ⟨rfl, fun ⟨_, hs⟩ => by simp_all⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
