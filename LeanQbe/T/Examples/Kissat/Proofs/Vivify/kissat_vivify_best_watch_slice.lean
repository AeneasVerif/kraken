/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch_slice
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_best_watch_slice`
(`Proofs.Vivify.kissat_vivify_best_watch_slice`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem bws_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivBestWatchSliceArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level) := by
  simp only [vivBestWatchSliceArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private theorem bws_list_count_set_eq {α : Type} [DecidableEq α] (xs : List α)
    {i : Nat} (hi : i < xs.length) (a v : α) :
    (xs.set i a).count v + (if xs[i] = v then 1 else 0) =
      xs.count v + (if a = v then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
      by_cases hxv : x = v <;> by_cases hav : a = v <;> simp [hxv, hav] <;> omega
    | succ i' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
      have hi' : i' < xs.length := by simp at hi; omega
      have hrec := ih hi'
      omega

private theorem bws_list_swap_perm {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    List.Perm ((xs.set j xs[i]).set i xs[j]) xs := by
  rw [List.perm_iff_count]
  intro v
  by_cases hij : i = j
  · subst hij
    have heq : (xs.set i xs[i]).set i xs[i] = xs := by simp
    rw [heq]
  · have h1 := bws_list_count_set_eq (xs.set j xs[i]) (i := i) (by simp [hi]) xs[j] v
    have h2 := bws_list_count_set_eq xs (i := j) hj xs[i] v
    have hget : (xs.set j xs[i])[i]'(by simp [hi]) = xs[i] := by
      simp [List.getElem_set_ne (Ne.symm hij)]
    rw [hget] at h1
    by_cases h1v : xs[i] = v <;> by_cases h2v : xs[j] = v <;> simp_all <;> omega

private theorem bws_list_set_take {α : Type} (l : List α) (m n : Nat) (a : α) :
    (l.set m a).take n = (l.take n).set m a := by
  induction l generalizing m n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases m with
      | zero => simp
      | succ m => simp [ih]

private theorem bws_swap_take_perm {lits : List (BitVec 32)} {n i j : Nat}
    (hn : n ≤ lits.length) (hi : i < n) (hj : j < n) :
    (((lits.set i (lits[j]'(by omega))).set j (lits[i]'(by omega))).take n).Perm
      (lits.take n) := by
  rw [bws_list_set_take, bws_list_set_take]
  have hlen : (lits.take n).length = n := by simp [List.length_take, hn]
  have hget_i : (lits.take n)[i]'(by omega) = lits[i]'(by omega) := List.getElem_take
  have hget_j : (lits.take n)[j]'(by omega) = lits[j]'(by omega) := List.getElem_take
  rw [← hget_i, ← hget_j]
  exact bws_list_swap_perm (xs := lits.take n) (i := j) (j := i) (by omega) (by omega)

/-- FrameCalc WP soundness proof for `kissat_vivify_best_watch_slice`. -/
public theorem kissat_vivify_best_watch_slice_wp (Γ : Env) :
    ∀ a m Q X, vivBestWatchSliceSpec a m Q X →
      Func.wp Γ kissat_vivify_best_watch_slice_body a m Q X := by
  rintro ⟨hp, lits_ptr, start, len, ⟨⟩⟩ m0 Q X
    ⟨h, vs, lits, R, hmv, hcv, hst_lt, hlen_le, hlits_lt, hlen0, hlt0, hm0, hQ⟩
  unfold dimacsBound at hmv hlits_lt
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen0 .level (by decide)
  have hst_lits : start.toNat < lits.length := by omega
  have hfirst_lt : (lits[start.toNat]'hst_lits).toNat < 2 * h.cur_vars.toNat := by
    have := hlt0 start.toNat (Nat.le_refl _) hst_lt
    rwa [List.getElem?_eq_getElem hst_lits, Option.getD_some] at this
  have hfirst_val : (lits[start.toNat]'hst_lits).toNat < vs.values.length := by omega
  have hfirst_lvl : ((lits[start.toNat]'hst_lits) >>> 1#32).toNat < vs.level.length := by
    have : (lits[start.toNat]'hst_lits).toNat < 2 * h.max_vars.toNat := by omega
    grind (instances := 0)
  have hst1_eq : (start + 1#32).toNat = start.toNat + 1 := by grind (instances := 0)
  rw [bws_arrSet_eq] at hm0; simp only [sep_assoc] at hm0
  unfold Func.wp kissat_vivify_best_watch_slice_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
        (fun bp mp => mp = m0 ∧ start.toNat ≤ bp.toNat ∧ bp.toNat < len.toNat) ?_ ?_
      · intro _ bp mp ⟨hmp, hbp_ge, hbp_lt⟩
        subst hmp
        rw [Blocks.get_here]; dsimp only
        refine wp_join0 (fun m' => ∃ lits' : List (BitVec 32),
          lits'.length = lits.length ∧
          (lits'.take len.toNat).Perm (lits.take len.toNat) ∧
          (∀ k < start.toNat, lits'[k]? = lits[k]?) ∧
          (∀ k, len.toNat ≤ k → k < lits.length → lits'[k]? = lits[k]?) ∧
          (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
            array (t := i32) lits_ptr lits' ⋆ R) m') ?_ ?_
        · rintro _ m' ⟨lits', h1, h2, h3, h4, hm'⟩
          sym =>
            fsteps_nogrp
            ftactic => exact hQ lits' m' h1 h2 h3 h4 hm'
        · intro _ hRet
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbp_lits : bp.toNat < lits.length := by omega
                have hbp_lits2 :
                    bp.toNat < (lits.set start.toNat (lits[bp.toNat]'hbp_lits)).length := by
                  simp [hbp_lits]
                let lits' := (lits.set start.toNat (lits[bp.toNat]'hbp_lits)).set bp.toNat
                  (lits[start.toNat]'hst_lits)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨lits', by simp [lits'],
                      bws_swap_take_perm hlen_le hst_lt hbp_lt,
                      (fun k hk => by
                        simp only [lits']
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]),
                      (fun k hk _ => by
                        simp only [lits']
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]),
                      ?_⟩
                    rw [bws_arrSet_eq]
                    framecalc
            · ftactic =>
                refine ⟨lits, rfl, .refl _, (fun _ _ => rfl), (fun _ _ _ => rfl), ?_⟩
                rw [bws_arrSet_eq]; framecalc
      · intro _ hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              let LSt := BitVec 32 × BitVec 32 × BitVec 32
              refine wp_while_state_pure (ts := [i32, i32, i32]) (α := LSt)
                (fun s => (s.1, s.2.1, s.2.2, ()))
                (fun s => len.toNat - s.2.2.toNat)
                (fun (bp, _, k) =>
                  start.toNat ≤ bp.toNat ∧ bp.toNat < len.toNat ∧
                  start.toNat < k.toNat ∧ k.toNat ≤ len.toNat) ?_ ?_
              · intro _ hLk
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hLk (start, vs.level[((lits[start.toNat]'hst_lits) >>> 1#32).toNat]'
                        hfirst_lvl, start + 1#32)
                      ⟨Nat.le_refl _, hst_lt, by rw [hst1_eq]; omega, by rw [hst1_eq]; omega⟩
              · rintro _ ⟨bp, blvl, k⟩ ⟨hbp_ge, hbp_lt, hk_gt, hk_le⟩ hLk
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk_lt : k.toNat < len.toNat := by assumption
                      have hk_lits : k.toNat < lits.length := by omega
                      have hk1_eq : (k + 1#32).toNat = k.toNat + 1 := by grind (instances := 0)
                      have hlit_k : (lits[k.toNat]'hk_lits).toNat < 2 * h.cur_vars.toNat := by
                        have := hlt0 k.toNat (by omega) hk_lt
                        rwa [List.getElem?_eq_getElem hk_lits, Option.getD_some] at this
                      have hlit_val : (lits[k.toNat]'hk_lits).toNat < vs.values.length := by omega
                      have hlit_lvl :
                          ((lits[k.toNat]'hk_lits) >>> 1#32).toNat < vs.level.length := by
                        have : (lits[k.toNat]'hk_lits).toNat < 2 * h.max_vars.toNat := by omega
                        grind (instances := 0)
                      sym =>
                        fsteps
                        all_goals ftactic =>
                          first
                          | exact hLk (k, vs.level[((lits[k.toNat]'hk_lits) >>> 1#32).toNat]'
                                hlit_lvl, k + 1#32)
                              (by dsimp only; rw [hk1_eq]; omega)
                              ⟨by omega, hk_lt, by rw [hk1_eq]; omega, by rw [hk1_eq]; omega⟩
                          | exact hLk (bp, blvl, k + 1#32)
                              (by dsimp only; rw [hk1_eq]; omega)
                              ⟨hbp_ge, hbp_lt, by rw [hk1_eq]; omega, by rw [hk1_eq]; omega⟩
                          | exact hLk (k, blvl, k + 1#32)
                              (by dsimp only; rw [hk1_eq]; omega)
                              ⟨by omega, hk_lt, by rw [hk1_eq]; omega, by rw [hk1_eq]; omega⟩
                  · ftactic => exact ⟨rfl, hbp_ge, hbp_lt⟩
          · ftactic => exact ⟨rfl, Nat.le_refl _, hst_lt⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
