/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sift
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_congruence_u64_sift`
(`Proofs.Congruence.kissat_congruence_u64_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem sift_swap_heap_step {xs : List (BitVec 64)} {start n pos best : Nat}
    (hst : start ≤ pos) (hpos : pos < n) (hbest : best < n) (hn : n ≤ xs.length)
    (hc1 : 2 * pos + 1 < n)
    (hbest_gt_pos : xs[pos]?.getD 0#64 < xs[best]?.getD 0#64)
    (hbest_c1 : xs[2 * pos + 1]?.getD 0#64 ≤ xs[best]?.getD 0#64)
    (hbest_c2 : 2 * pos + 2 < n → xs[2 * pos + 2]?.getD 0#64 ≤ xs[best]?.getD 0#64)
    (hbest_eq : best = 2 * pos + 1 ∨ (2 * pos + 2 < n ∧ best = 2 * pos + 2))
    (hother : ∀ j, start ≤ j → j < n → j ≠ pos → MaxHeapAt xs n j)
    (hpar : ∀ j, start ≤ j → (2 * j + 1 = pos ∨ 2 * j + 2 = pos) →
      (2 * pos + 1 < n → xs[2 * pos + 1]?.getD 0#64 ≤ xs[j]?.getD 0#64) ∧
      (2 * pos + 2 < n → xs[2 * pos + 2]?.getD 0#64 ≤ xs[j]?.getD 0#64)) :
    let xs1 := (xs.set pos (xs[best]'(by omega))).set best (xs[pos]'(by omega))
    (∀ j, start ≤ j → j < n → j ≠ best → MaxHeapAt xs1 n j) ∧
    (∀ j, start ≤ j → (2 * j + 1 = best ∨ 2 * j + 2 = best) →
      (2 * best + 1 < n → xs1[2 * best + 1]?.getD 0#64 ≤ xs1[j]?.getD 0#64) ∧
      (2 * best + 2 < n → xs1[2 * best + 2]?.getD 0#64 ≤ xs1[j]?.getD 0#64)) := by
  intro xs1
  have get1 : ∀ idx, idx < n →
      xs1[idx]?.getD 0#64 =
        if idx = best then xs[pos]?.getD 0#64
        else if idx = pos then xs[best]?.getD 0#64
        else xs[idx]?.getD 0#64 := by
    intro idx hidx
    by_cases h1 : idx = best
    · subst h1; simp only [↓reduceIte]
      have hset : xs1[idx]? = some (xs[pos]'(by omega)) := by
        dsimp only [xs1]
        exact List.getElem?_set_self (by simp only [List.length_set]; omega)
      rw [hset, Option.getD_some, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · simp only [h1, ↓reduceIte]
      have hne1 : xs1[idx]? = (xs.set pos (xs[best]'(by omega)))[idx]? := by
        dsimp only [xs1]; exact List.getElem?_set_ne (Ne.symm h1)
      rw [hne1]
      by_cases h2 : idx = pos
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem?_set_self (by omega), Option.getD_some,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · simp only [h2, ↓reduceIte, List.getElem?_set_ne (Ne.symm h2)]
  have hb_ne_p : best ≠ pos := by rcases hbest_eq with h | ⟨_, h⟩ <;> omega
  refine ⟨fun j hst_j hj_lt hj_ne => ?_, fun j hst_j hjpar => ?_⟩
  · have hj_eq_at : xs1[j]?.getD 0#64 =
        if j = pos then xs[best]?.getD 0#64 else xs[j]?.getD 0#64 := by
      rw [get1 j hj_lt]; simp only [hj_ne, ↓reduceIte]
    have hchild : ∀ c, c < n → 2 * j + 1 = c ∨ 2 * j + 2 = c →
        xs1[c]?.getD 0#64 ≤ xs1[j]?.getD 0#64 := by
      intro c hc hrel
      rw [get1 c hc, hj_eq_at]
      by_cases hjp : j = pos
      · subst hjp; simp only [↓reduceIte]
        by_cases hcb : c = best
        · simp only [hcb, ↓reduceIte]; exact BitVec.le_of_lt hbest_gt_pos
        · have hcne_j : c ≠ j := by rcases hrel with h | h <;> omega
          simp only [hcb, hcne_j, ↓reduceIte]
          rcases hrel with hrel | hrel
          · rw [← hrel]; exact hbest_c1
          · rw [← hrel]; exact hbest_c2 (by rw [hrel]; exact hc)
      · simp only [hjp, ↓reduceIte]
        have hmj := hother j hst_j hj_lt hjp
        have hjc : xs[c]?.getD 0#64 ≤ xs[j]?.getD 0#64 := by
          rcases hrel with hrel | hrel
          · rw [← hrel]; exact hmj.1 (by rw [hrel]; exact hc)
          · rw [← hrel]; exact hmj.2 (by rw [hrel]; exact hc)
        by_cases hcb : c = best
        · subst hcb; simp only [↓reduceIte]
          exact BitVec.le_trans (BitVec.le_of_lt hbest_gt_pos) hjc
        · simp only [hcb, ↓reduceIte]
          by_cases hcp : c = pos
          · subst hcp; simp only [↓reduceIte]
            have hpc := hpar j hst_j hrel
            rcases hbest_eq with h1 | ⟨hc2, h1⟩ <;> rw [h1]
            · exact hpc.1 hc1
            · exact hpc.2 hc2
          · simp only [hcp, ↓reduceIte]; exact hjc
    exact ⟨fun hc => hchild _ hc (Or.inl rfl), fun hc => hchild _ hc (Or.inr rfl)⟩
  · have hj_eq_pos : j = pos := by
      rcases hbest_eq with h | ⟨_, h⟩ <;> rcases hjpar with hp | hp <;> omega
    have hmb := hother best (by omega) hbest hb_ne_p
    have hp_val : xs1[j]?.getD 0#64 = xs[best]?.getD 0#64 := by
      rw [hj_eq_pos, get1 pos hpos]; simp only [Ne.symm hb_ne_p, ↓reduceIte]
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hgt1 : 2 * best + 1 ≠ best := by omega
      have hgt2 : 2 * best + 1 ≠ pos := by rcases hbest_eq with h | ⟨_, h⟩ <;> omega
      rw [get1 _ h1]; simp only [hgt1, hgt2, ↓reduceIte, hp_val]; exact hmb.1 h1
    · have hgt1 : 2 * best + 2 ≠ best := by omega
      have hgt2 : 2 * best + 2 ≠ pos := by rcases hbest_eq with h | ⟨_, h⟩ <;> omega
      rw [get1 _ h2]; simp only [hgt1, hgt2, ↓reduceIte, hp_val]; exact hmb.2 h2

/-- Canonical WP soundness proof for `kissat_congruence_u64_sift`. -/
public theorem kissat_congruence_u64_sift_wp (Γ : Env) :
    ∀ a m Q X, congU64SiftSpec a m Q X →
      Func.wp Γ kissat_congruence_u64_sift_body a m Q X := by
  rintro ⟨a, start, n, ⟨⟩⟩ m0 Q X ⟨xs, R, hst, hn, hlen, hheap_tail, hm0, hQ⟩
  unfold Func.wp kissat_congruence_u64_sift_body
  refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
    (β := BitVec 64 × List (BitVec 64)) (α := BitVec 64 × List (BitVec 64))
    (fun st => (st.1, ()))
    (fun (_, xs') m1 => xs'.length = xs.length ∧
      (∀ k, n.toNat ≤ k → k < xs.length → xs'[k]? = xs[k]?) ∧
      (∀ k < n.toNat, ∃ j < n.toNat, xs'[k]? = xs[j]?) ∧
      MaxHeapRange xs' start.toNat n.toNat ∧
      (array64 a xs' ⋆ R) m1)
    (fun st => (st.1, ()))
    (fun st => n.toNat - st.1.toNat)
    (fun (pos, xs') mg =>
      xs'.length = xs.length ∧
      start.toNat ≤ pos.toNat ∧ pos.toNat ≤ n.toNat ∧
      (∀ k, n.toNat ≤ k → k < xs.length → xs'[k]? = xs[k]?) ∧
      (∀ k < n.toNat, ∃ j < n.toNat, xs'[k]? = xs[j]?) ∧
      (∀ j, start.toNat ≤ j → j < n.toNat → j ≠ pos.toNat → MaxHeapAt xs' n.toNat j) ∧
      (∀ j, start.toNat ≤ j → (2 * j + 1 = pos.toNat ∨ 2 * j + 2 = pos.toNat) →
        (2 * pos.toNat + 1 < n.toNat → xs'[2 * pos.toNat + 1]?.getD 0#64 ≤ xs'[j]?.getD 0#64) ∧
        (2 * pos.toNat + 2 < n.toNat → xs'[2 * pos.toNat + 2]?.getD 0#64 ≤ xs'[j]?.getD 0#64)) ∧
      (array64 a xs' ⋆ R) mg)
    ?_ ?_ ?_
  · rintro B ⟨_, xs'⟩ m1 ⟨hlen', htail', hperm', hheap', hm1⟩
    rw [Blocks.get_here]
    sym => fsteps; ftactic => exact hQ xs' m1 hlen' htail' hperm' hheap' hm1
  · rintro B L ⟨pos, xs'⟩ mg hB hL
      ⟨hlen', hst_p, hp_n, htail', hperm', hother', hpar', hmg'⟩
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpos_lt : pos.toNat < n.toNat := by omega
          have hc1_ge : ¬(2 * pos.toNat + 1 < n.toNat) := by omega
          exact hB (pos, xs') mg ⟨hlen', htail', hperm', fun j hj1 hj2 =>
            if hjp : j = pos.toNat then
              hjp ▸ ⟨fun h => absurd h hc1_ge, fun h => absurd (by omega) hc1_ge⟩
            else hother' j hj1 hj2 hjp, hmg'⟩
      · ftactic =>
          have hpos_lt : pos.toNat < n.toNat := by omega
          have hc1_lt : 2 * pos.toNat + 1 < n.toNat := by omega
          refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
            (fun best => (best, ()))
            (fun best =>
              best.toNat < n.toNat ∧
              xs'[pos.toNat]?.getD 0#64 ≤ xs'[best.toNat]?.getD 0#64 ∧
              xs'[2 * pos.toNat + 1]?.getD 0#64 ≤ xs'[best.toNat]?.getD 0#64 ∧
              ((best = pos ∧ xs'[2 * pos.toNat + 1]?.getD 0#64 ≤ xs'[pos.toNat]?.getD 0#64) ∨
                (best.toNat = 2 * pos.toNat + 1 ∧
                  xs'[pos.toNat]?.getD 0#64 < xs'[2 * pos.toNat + 1]?.getD 0#64)))
            ?_ ?_
          · rintro Jb best ⟨hb_lt, hb_p, hb_c1, hb_case⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                  (fun best2 => (best2, ()))
                  (fun best2 =>
                    best2.toNat < n.toNat ∧
                    xs'[pos.toNat]?.getD 0#64 ≤ xs'[best2.toNat]?.getD 0#64 ∧
                    xs'[2 * pos.toNat + 1]?.getD 0#64 ≤ xs'[best2.toNat]?.getD 0#64 ∧
                    (2 * pos.toNat + 2 < n.toNat →
                      xs'[2 * pos.toNat + 2]?.getD 0#64 ≤ xs'[best2.toNat]?.getD 0#64) ∧
                    ((best2 = pos ∧ xs'[2 * pos.toNat + 1]?.getD 0#64 ≤ xs'[pos.toNat]?.getD 0#64 ∧
                        (2 * pos.toNat + 2 < n.toNat →
                          xs'[2 * pos.toNat + 2]?.getD 0#64 ≤ xs'[pos.toNat]?.getD 0#64)) ∨
                      (xs'[pos.toNat]?.getD 0#64 < xs'[best2.toNat]?.getD 0#64 ∧
                        (best2.toNat = 2 * pos.toNat + 1 ∨
                          (2 * pos.toNat + 2 < n.toNat ∧ best2.toNat = 2 * pos.toNat + 2)))))
                  ?_ ?_
                · rintro Jb2 best2 ⟨hb2_lt, hb2_p, hb2_c1, hb2_c2, hb2_case⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hmax_pos : MaxHeapAt xs' n.toNat pos.toNat := by
                          rcases hb2_case with ⟨_, h1, h2⟩ | ⟨_, h12⟩
                          · exact ⟨fun _ => h1, h2⟩
                          · exfalso
                            have heq : best2.toNat = pos.toNat :=
                              congrArg BitVec.toNat ‹best2 = pos›
                            rcases h12 with h1 | ⟨_, h1⟩ <;> omega
                        exact hB (pos, xs') mg ⟨hlen', htail', hperm', fun j hj1 hj2 =>
                          if hjp : j = pos.toNat then hjp ▸ hmax_pos else hother' j hj1 hj2 hjp,
                          hmg'⟩
                    · ftactic =>
                        have hne : best2 ≠ pos := by assumption
                        have hb2_spec :
                            xs'[pos.toNat]?.getD 0#64 < xs'[best2.toNat]?.getD 0#64 ∧
                            (best2.toNat = 2 * pos.toNat + 1 ∨
                              (2 * pos.toNat + 2 < n.toNat ∧ best2.toNat = 2 * pos.toNat + 2)) := by
                          rcases hb2_case with ⟨rfl, _⟩ | h
                          · exact absurd rfl hne
                          · exact h
                        let xs1 := (xs'.set pos.toNat (xs'[best2.toNat]'(by omega))).set
                          best2.toNat (xs'[pos.toNat]'(by omega))
                        have hstep := sift_swap_heap_step hst_p hpos_lt hb2_lt (by omega) hc1_lt
                          hb2_spec.1 hb2_c1 hb2_c2 hb2_spec.2 hother' hpar'
                        have hmu : n.toNat - best2.toNat < n.toNat - pos.toNat := by
                          rcases hb2_spec.2 with h | ⟨_, h⟩ <;> omega
                        refine hL (best2, xs1) _ hmu ⟨by simp [xs1, hlen'], by omega, by omega,
                          fun k hk1 hk2 => (bv64_swap_tail hpos_lt hb2_lt hk1).trans
                            (htail' k hk1 hk2),
                          fun k hk => by
                            obtain ⟨m1, hm1, heq1⟩ :=
                              bv64_swap_preserves_elem xs' hpos_lt hb2_lt (by omega) hk
                            obtain ⟨m2, hm2, heq2⟩ := hperm' m1 hm1
                            exact ⟨m2, hm2, by simpa only [xs1] using heq1.trans heq2⟩,
                          hstep.1, hstep.2, ?_⟩
                        dsimp only [xs1]
                        framecalc
                · intro Jb2 hJb2
                  have hc2_eq : (pos * 2 + 1 + 1).toNat = 2 * pos.toNat + 2 := by bv_alg
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hc2_lt : 2 * pos.toNat + 2 < n.toNat := by omega
                        have hlt_bc2 : xs'[best.toNat]?.getD 0#64 <
                            xs'[2 * pos.toNat + 2]?.getD 0#64 := by
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega),
                            Option.getD_some, Option.getD_some]
                          exact BitVec.lt_def.mpr ‹_›
                        have hlt_pc2 : xs'[pos.toNat]?.getD 0#64 <
                            xs'[2 * pos.toNat + 2]?.getD 0#64 :=
                          BitVec.lt_def.mpr (Nat.lt_of_le_of_lt (BitVec.le_def.mp hb_p)
                            (BitVec.lt_def.mp hlt_bc2))
                        exact ⟨by rw [hc2_eq]; exact hc2_lt,
                          by rw [hc2_eq]; exact BitVec.le_of_lt hlt_pc2,
                          by rw [hc2_eq]; exact BitVec.le_trans hb_c1 (BitVec.le_of_lt hlt_bc2),
                          fun _ => by rw [hc2_eq]; exact BitVec.le_refl _,
                          Or.inr ⟨by rw [hc2_eq]; exact hlt_pc2, Or.inr ⟨hc2_lt, hc2_eq⟩⟩⟩
                    · ftactic =>
                        have hle_c2b : xs'[2 * pos.toNat + 2]?.getD 0#64 ≤
                            xs'[best.toNat]?.getD 0#64 := by
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega),
                            Option.getD_some, Option.getD_some]
                          exact BitVec.le_def.mpr (by omega)
                        refine ⟨hb_lt, hb_p, hb_c1, fun _ => hle_c2b, ?_⟩
                        rcases hb_case with ⟨rfl, hc1p⟩ | ⟨hb1, hpc1⟩
                        · exact Or.inl ⟨rfl, hc1p, fun _ => hle_c2b⟩
                        · exact Or.inr ⟨by rw [hb1]; exact hpc1, Or.inl hb1⟩
                    · ftactic =>
                        have hc2_ge : ¬(2 * pos.toNat + 2 < n.toNat) := by omega
                        refine ⟨hb_lt, hb_p, hb_c1, fun h => absurd h hc2_ge, ?_⟩
                        rcases hb_case with ⟨rfl, hc1p⟩ | ⟨hb1, hpc1⟩
                        · exact Or.inl ⟨rfl, hc1p, fun h => absurd h hc2_ge⟩
                        · exact Or.inr ⟨by rw [hb1]; exact hpc1, Or.inl hb1⟩
          · intro Jb hJb
            have hc1_eq : (pos * 2 + 1).toNat = 2 * pos.toNat + 1 := by bv_alg
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt_pc1 : xs'[pos.toNat]?.getD 0#64 <
                      xs'[2 * pos.toNat + 1]?.getD 0#64 := by
                    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                      Option.getD_some, Option.getD_some]
                    exact BitVec.lt_def.mpr ‹_›
                  exact ⟨by rw [hc1_eq]; exact hc1_lt,
                    by rw [hc1_eq]; exact BitVec.le_of_lt hlt_pc1,
                    by rw [hc1_eq]; exact BitVec.le_refl _, Or.inr ⟨hc1_eq, hlt_pc1⟩⟩
              · ftactic =>
                  have hle_c1p : xs'[2 * pos.toNat + 1]?.getD 0#64 ≤
                      xs'[pos.toNat]?.getD 0#64 := by
                    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                      Option.getD_some, Option.getD_some]
                    exact BitVec.le_def.mpr (by omega)
                  exact ⟨hpos_lt, BitVec.le_refl _, hle_c1p, Or.inl ⟨rfl, hle_c1p⟩⟩
      · ftactic =>
          have hpos_ge : ¬ pos.toNat < n.toNat := by omega
          exact hB (pos, xs') mg ⟨hlen', htail', hperm', fun j hj1 hj2 =>
            hother' j hj1 hj2 (by omega), hmg'⟩
  · rintro B L _ hL
    exact hL (start, xs) m0 ⟨rfl, Nat.le_refl _, hst, fun _ _ _ => rfl,
      fun k hk => ⟨k, hk, rfl⟩, fun j hj1 hj2 _ => hheap_tail j (by omega) hj2,
      fun j hj1 hj2 => by omega, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
