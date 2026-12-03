/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_candidate_sift
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sweep_candidate_sift`
(`Proofs.Sweep.kissat_sweep_candidate_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private theorem sift_swap_bound {xs : List (BitVec 32)} {r c n bound : Nat}
    (hr : r < n) (hc : c < n) (hn : n ≤ xs.length)
    (hbd : ∀ i < n, (xs[i]?.getD 0#32).toNat < bound) :
    ∀ i < n, (((xs.set r (xs[c]'(by omega))).set c
      (xs[r]'(by omega)))[i]?.getD 0#32).toNat < bound := by
  intro i hi
  by_cases hic : i = c
  · subst hic
    rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
    have h := hbd r hr
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · rw [List.getElem?_set_ne (Ne.symm hic)]
    by_cases hir : i = r
    · subst hir
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      have h := hbd c hc
      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
    · rw [List.getElem?_set_ne (Ne.symm hir)]
      exact hbd i hi

/-- FrameCalc WP soundness proof for `kissat_sweep_candidate_sift`. -/
public theorem kissat_sweep_candidate_sift_wp (Γ : Env) :
    ∀ args m Q X, sweepCandSiftSpec args m Q X →
      Func.wp Γ kissat_sweep_candidate_sift_body args m Q X := by
  rintro ⟨cands_ptr, deg_ptr, start, n, ⟨⟩⟩ m Q X
    ⟨cands, deg, bound, R, hsn, hnc, hn31, hbd, hclt, hm, hQ⟩
  unfold Func.wp kissat_sweep_candidate_sift_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state
        (α := BitVec 32 × List (BitVec 32)) (β := BitVec 32 × List (BitVec 32))
        (fun b => (b.1, ()))
        (fun b mb => b.2.length = cands.length ∧
          (∀ i < n.toNat, (b.2[i]?.getD 0#32).toNat < bound) ∧
          (array (t := i32) cands_ptr b.2 ⋆ array (t := i32) deg_ptr deg ⋆ R) mb)
        (fun st => (st.1, ()))
        (fun st => n.toNat - st.1.toNat)
        (fun st ml => st.1.toNat < n.toNat ∧ st.2.length = cands.length ∧
          (∀ i < n.toNat, (st.2[i]?.getD 0#32).toNat < bound) ∧
          (array (t := i32) cands_ptr st.2 ⋆ array (t := i32) deg_ptr deg ⋆ R) ml)
        (fun _ (_, candsB) mb ⟨hlenB, hbdB, hmB⟩ => by
          sym =>
            fsteps_nogrp
            ftactic => exact hQ candsB mb hlenB hbdB hmB)
        (fun B L (r, candsL) ml hB hL ⟨hrn, hlenL, hbdL, hmL⟩ => by
          rw [Blocks.get_here]; dsimp only
          dsimp only at hrn hlenL hbdL hmL hL
          have hc_eq : (r <<< (1 : Nat) + 1#32).toNat = 2 * r.toNat + 1 := by grind
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hB (r, candsL) ml ⟨hlenL, hbdL, hmL⟩
            · ftactic =>
                have hcn : (r <<< (1 : Nat) + 1#32).toNat < n.toNat := by grind
                have hc1_eq : ((r <<< (1 : Nat) + 1#32) + 1#32).toNat = 2 * r.toNat + 2 := by
                  grind
                have hdeg_idx : ∀ (i : BitVec 32) (hi : i.toNat < n.toNat),
                    (candsL[i.toNat]'(by omega)).toNat < deg.length := fun i hi => by
                  have h1 := hbdL i.toNat hi
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                  omega
                refine wp_join_state1 (fun c' : BitVec 32 => c')
                  (fun c' mj => mj = ml ∧ r.toNat < c'.toNat ∧ c'.toNat < n.toNat)
                  (fun _ c' mj ⟨hmj, hrc', hc'n⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    rw [← hmj] at hmL
                    have hcr_deg := hdeg_idx r hrn
                    have hcc'_deg := hdeg_idx c' hc'n
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hB (r, candsL) mj ⟨hlenL, hbdL, hmL⟩
                      · ftactic =>
                          rename_i _ pk1 pk1_h _ _ m_sw pk2 pk2_h _ hm_sw
                          have hswap := sift_swap_bound hrn hc'n (by omega) hbdL
                          refine hL (c', pk2) m_sw (by dsimp only; omega)
                            ⟨hc'n, by rw [pk2_h, pk1_h]; simp [hlenL], ?_, ?_⟩
                          · rw [pk2_h, pk1_h]; exact hswap
                          · simpa only [sep_assoc] using hm_sw)
                  (fun _ hJ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc1n : ((r <<< (1 : Nat) + 1#32) + 1#32).toNat < n.toNat := by grind
                          have hc0_deg := hdeg_idx (r <<< (1 : Nat) + 1#32) hcn
                          have hc1_deg := hdeg_idx (r <<< (1 : Nat) + 1#32 + 1#32) hc1n
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, by grind, hc1n⟩
                            · ftactic => exact ⟨rfl, by grind, hcn⟩
                      · ftactic => exact ⟨rfl, by grind, hcn⟩))
        (fun B L _ hL => by
          sym =>
            fsteps_nogrp
            ftactic => exact hL (start, cands) m ⟨hsn, rfl, hclt, hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
