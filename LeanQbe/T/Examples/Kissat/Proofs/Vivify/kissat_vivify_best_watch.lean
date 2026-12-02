/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch
public import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_best_watch`
(`Proofs.Vivify.kissat_vivify_best_watch`)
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

private theorem bw_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivBestWatchArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [vivBestWatchArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem bw_list_count_set_eq {α : Type} [DecidableEq α] (xs : List α)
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

private theorem bw_list_swap_perm {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    List.Perm ((xs.set j xs[i]).set i xs[j]) xs := by
  rw [List.perm_iff_count]
  intro v
  by_cases hij : i = j
  · subst hij
    have heq : (xs.set i xs[i]).set i xs[i] = xs := by simp
    rw [heq]
  · have h1 := bw_list_count_set_eq (xs.set j xs[i]) (i := i) (by simp [hi]) xs[j] v
    have h2 := bw_list_count_set_eq xs (i := j) hj xs[i] v
    have hget : (xs.set j xs[i])[i]'(by simp [hi]) = xs[i] := by
      simp [List.getElem_set_ne (Ne.symm hij)]
    rw [hget] at h1
    by_cases h1v : xs[i] = v <;> by_cases h2v : xs[j] = v <;> simp_all <;> omega

private theorem bw_list_set_take {α : Type} (l : List α) (m n : Nat) (a : α) :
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

private theorem bw_swap_take_perm {ws2 orig : List (BitVec 32)} {n i j : Nat}
    (hn : n ≤ ws2.length) (hi : i < n) (hj : j < n)
    (hperm : (ws2.take n).Perm (orig.take n)) :
    (((ws2.set i (ws2[j]'(by omega))).set j (ws2[i]'(by omega))).take n).Perm
      (orig.take n) := by
  rw [bw_list_set_take, bw_list_set_take]
  have hlen : (ws2.take n).length = n := by simp [List.length_take, hn]
  have hget_i : (ws2.take n)[i]'(by omega) = ws2[i]'(by omega) := List.getElem_take
  have hget_j : (ws2.take n)[j]'(by omega) = ws2[j]'(by omega) := List.getElem_take
  rw [← hget_i, ← hget_j]
  exact (bw_list_swap_perm (xs := ws2.take n) (i := j) (j := i) (by omega) (by omega)).trans
    hperm

private theorem bw_ws2_lt_of_perm {ws2 orig : List (BitVec 32)} {n B : Nat}
    (hln : n ≤ ws2.length) (hperm : (ws2.take n).Perm (orig.take n))
    (hlt : ∀ k < n, (orig[k]?.getD 0#32).toNat < B) :
    ∀ i < n, (ws2[i]?.getD 0#32).toNat < B := fun i hi => by
  have hm : ws2[i]'(by omega) ∈ orig.take n := hperm.mem_iff.mp (by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩)
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm
  have hkn : k < n := by rw [List.length_take] at hk; omega
  have hko : k < orig.length := by rw [List.length_take] at hk; omega
  have hget := hlt k hkn
  rw [List.getElem_take] at hkeq
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hkeq]
  rwa [List.getElem?_eq_getElem hko, Option.getD_some] at hget

private theorem bw_arrLensOk_upd {h : FullHdr} {vs : ArrVals} {ws2 : List (BitVec 32)}
    (hlen : ArrLensOk h vivBestWatchArrs vs) (hws2 : ws2.length = 2 * h.max_vars.toNat) :
    ArrLensOk h vivBestWatchArrs { vs with work_stk2 := ws2 } := fun a ha => by
  cases a with
  | work_stk2 => exact hws2
  | values => exact hlen .values (by decide)
  | level => exact hlen .level (by decide)
  | _ => exact absurd ha (by decide)

private theorem bw_rankArrLensOk {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h vivBestWatchArrs vs) :
    ArrLensOk h vivWatchRankArrs vs :=
  viv_arrLensOk_subset (by decide) hlen

/-- FrameCalc WP soundness proof for `kissat_vivify_best_watch`. -/
public theorem kissat_vivify_best_watch_wp (Γ : Env)
    (hRank : Γ.Has "kissat_vivify_watch_rank" vivWatchRankSpec) :
    ∀ a m Q X, vivBestWatchSpec a m Q X →
      Func.wp Γ kissat_vivify_best_watch_body a m Q X := by
  have hRankArr := vivWatchRankArrSetSpec_of_spec vivBestWatchArrs_nodup (by decide) hRank
  rintro ⟨hp, olen, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hmv, hcv, hol, hlen0, hlt0, hm0, hQ⟩
  unfold dimacsBound at hmv
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen0 .level (by decide)
  have hws2_0 : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen0 .work_stk2 (by decide)
  let St := BitVec 32 × List (BitVec 32)
  let Inv : St → Mem 64 → Prop := fun (pos, ws2) mp =>
    pos.toNat ≤ 2 ∧ pos.toNat ≤ olen.toNat ∧ ws2.length = 2 * h.max_vars.toNat ∧
    (ws2.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) ∧
    (Eq (h.At hp) ⋆ ArrSet h vivBestWatchArrs { vs with work_stk2 := ws2 } ⋆ R) mp
  unfold Func.wp kissat_vivify_best_watch_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := St) (fun st => st.1) (fun st => 2 - st.1.toNat) Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hLoop (0#32, vs.work_stk2) m0 ⟨by decide, Nat.zero_le _, hws2_0, .refl _, hm0⟩
      · rintro _ ⟨pos, ws2⟩ mp ⟨hpos_le2, hpos_le, hws2_len, hperm, hm_p⟩ hLoop
        let vsp : ArrVals := { vs with work_stk2 := ws2 }
        have hlen_p := bw_arrLensOk_upd hlen0 hws2_len
        have hlt_p := bw_ws2_lt_of_perm (by omega) hperm hlt0
        have hm_arr : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
            array (t := i32) h.level vs.level ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R) mp := by
          simpa only [bw_arrSet_eq, sep_assoc] using hm_p
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hpos_lt2 : pos.toNat < 2 := by assumption
              have hpos_lt : pos.toNat < olen.toNat := by assumption
              have hpos_ws : pos.toNat < ws2.length := by omega
              have hpos1_eq : (pos + 1).toNat = pos.toNat + 1 := by grind (instances := 0)
              have hlit_pos : (ws2[pos.toNat]'hpos_ws).toNat < 2 * h.cur_vars.toNat := by
                have := hlt_p pos.toNat hpos_lt
                rwa [List.getElem?_eq_getElem hpos_ws, Option.getD_some] at this
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hRankArr _ mp _ X ?_)
                  dsimp only [vivWatchRankArrSetSpec, vals, Arg.val]
                  refine ⟨h, vsp, R, hmv, hcv, hlit_pos, bw_rankArrLensOk hlen_p, hm_p, ?_⟩
                  intro brank0
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let LSt := BitVec 32 × BitVec 64 × BitVec 32
                      refine wp_while_state_pure (ts := [i32, i64, i32]) (α := LSt)
                        (fun s => (s.1, s.2.1, s.2.2, ()))
                        (fun s => olen.toNat - s.2.2.toNat)
                        (fun (best, _, k) =>
                          pos.toNat ≤ best.toNat ∧ best.toNat < olen.toNat ∧
                          pos.toNat < k.toNat ∧ k.toNat ≤ olen.toNat) ?_ ?_
                      · intro _ hLk
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hLk (pos, brank0, pos + 1)
                              ⟨Nat.le_refl _, hpos_lt, by rw [hpos1_eq]; omega,
                               by rw [hpos1_eq]; omega⟩
                      · rintro _ ⟨best, brank, k⟩ ⟨hbp, hbo, hpk, hk_le⟩ hLk
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hk_lt : k.toNat < olen.toNat := by assumption
                              have hk_ws : k.toNat < ws2.length := by omega
                              have hk1_eq : (k + 1).toNat = k.toNat + 1 := by
                                grind (instances := 0)
                              have hlit_k :
                                  (ws2[k.toNat]'hk_ws).toNat < 2 * h.cur_vars.toNat := by
                                have := hlt_p k.toNat hk_lt
                                rwa [List.getElem?_eq_getElem hk_ws, Option.getD_some] at this
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_of_spec _ _ (hRankArr _ mp _ X ?_)
                                  dsimp only [vivWatchRankArrSetSpec, vals, Arg.val]
                                  refine ⟨h, vsp, R, hmv, hcv, hlit_k,
                                    bw_rankArrLensOk hlen_p, hm_p, ?_⟩
                                  intro rk
                                  sym =>
                                    fsteps
                                    all_goals ftactic =>
                                      first
                                      | exact hLk (k, rk, k + 1) (by dsimp only; rw [hk1_eq]; omega)
                                          ⟨by omega, hk_lt, by rw [hk1_eq]; omega,
                                           by rw [hk1_eq]; omega⟩
                                      | exact hLk (best, brank, k + 1)
                                          (by dsimp only; rw [hk1_eq]; omega)
                                          ⟨hbp, hbo, by rw [hk1_eq]; omega,
                                           by rw [hk1_eq]; omega⟩
                          · ftactic =>
                              refine wp_join_state0 (α := List (BitVec 32))
                                (fun ws2' m' => ws2'.length = 2 * h.max_vars.toNat ∧
                                  (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) ∧
                                  (Eq (h.At hp) ⋆ ArrSet h vivBestWatchArrs
                                    { vs with work_stk2 := ws2' } ⋆ R) m') ?_ ?_
                              · rintro _ ws2' m' ⟨hws2', hperm', hm'⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hLoop (pos + 1, ws2') m'
                                      (by dsimp only; rw [hpos1_eq]; omega)
                                      ⟨by rw [hpos1_eq]; omega, by rw [hpos1_eq]; omega,
                                       hws2', hperm', hm'⟩
                              · intro _ hJp
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hbest_ws : best.toNat < ws2.length := by omega
                                      let ws2' := (ws2.set pos.toNat
                                        (ws2[best.toNat]'hbest_ws)).set best.toNat
                                        (ws2[pos.toNat]'hpos_ws)
                                      have hperm' := bw_swap_take_perm (by omega) hpos_lt hbo hperm
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine hJp ws2' _
                                            ⟨by simp [ws2', hws2_len], hperm', ?_⟩
                                          rw [bw_arrSet_eq]
                                          framecalc
                                  · ftactic => exact hJp ws2 mp ⟨hws2_len, hperm, hm_p⟩
          · ftactic => exact hQ ws2 mp hws2_len hperm hm_p
          · ftactic => exact hQ ws2 mp hws2_len hperm hm_p

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
