/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `kissat_sort_u32` (`Proofs.Limits.kissat_sort_u32`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

private theorem bv_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 32) :
    (k * 4#64).toNat / 4 = k.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]

private theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_div3_toNat (n : BitVec 32) :
    (n.setWidth 64 / (3 : BitVec 64)).toNat = n.toNat / 3 := by
  rw [BitVec.toNat_udiv, BitVec.toNat_setWidth,
    show (3 : BitVec 64).toNat = 3 by decide,
    Nat.mod_eq_of_lt (by have := n.isLt; omega)]

private def SortArrOk (arr0 arr1 : List (BitVec 32)) (len : Nat) : Prop :=
  arr1.length = arr0.length ∧ List.Perm (arr1.take len) (arr0.take len) ∧
    ∀ k, len ≤ k → arr1[k]? = arr0[k]?

private theorem sortArrOk_refl (arr : List (BitVec 32)) (len : Nat) :
    SortArrOk arr arr len :=
  ⟨rfl, List.Perm.refl _, fun _ _ => rfl⟩

private theorem list_count_set_eq {α : Type} [DecidableEq α] (xs : List α)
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

private theorem list_swap_perm {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    List.Perm ((xs.set j xs[i]).set i xs[j]) xs := by
  rw [List.perm_iff_count]
  intro v
  by_cases hij : i = j
  · subst hij
    have heq : (xs.set i xs[i]).set i xs[i] = xs := by simp
    rw [heq]
  · have h1 := list_count_set_eq (xs.set j xs[i]) (i := i) (by simp [hi]) xs[j] v
    have h2 := list_count_set_eq xs (i := j) hj xs[i] v
    have hget : (xs.set j xs[i])[i]'(by simp [hi]) = xs[i] := by
      simp [List.getElem_set_ne (Ne.symm hij)]
    rw [hget] at h1
    by_cases h1v : xs[i] = v <;> by_cases h2v : xs[j] = v <;> simp_all <;> omega

private theorem list_set_take {α : Type} (l : List α) (m n : Nat) (a : α) :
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

private theorem sortArrOk_swap {arr0 arr1 : List (BitVec 32)} {len i j : Nat}
    (hok : SortArrOk arr0 arr1 len) (hlen : len ≤ arr0.length)
    (hi : i < len) (hj : j < len) :
    SortArrOk arr0 ((arr1.set j (arr1[i]'(by have := hok.1; omega))).set i
      (arr1[j]'(by have := hok.1; omega))) len := by
  rcases hok with ⟨h1len, h1perm, h1suf⟩
  refine ⟨by simp [h1len], ?_, ?_⟩
  · have htake :
        (((arr1.set j (arr1[i]'(by omega))).set i (arr1[j]'(by omega))).take len) =
          ((arr1.take len).set j ((arr1.take len)[i]'(by simp [h1len]; omega))).set i
            ((arr1.take len)[j]'(by simp [h1len]; omega)) := by
      rw [list_set_take, list_set_take, List.getElem_take, List.getElem_take]
    rw [htake]
    exact (list_swap_perm (by simp [h1len]; omega) (by simp [h1len]; omega)).trans h1perm
  · intro k hk
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact h1suf k hk

private theorem sortArrOk_shift {arr0 arr1 : List (BitVec 32)} {len j g : Nat}
    {x : BitVec 32} (hok : SortArrOk arr0 (arr1.set j x) len) (hlen : len ≤ arr0.length)
    (hj_lt : j < len) (hg_pos : 0 < g) (hg_le : g ≤ j)
    (h1len : arr1.length = arr0.length) :
    SortArrOk arr0 ((arr1.set j (arr1[j - g]'(by omega))).set (j - g) x) len := by
  have hswap := sortArrOk_swap hok hlen (i := j - g) (j := j) (by omega) hj_lt
  have heq :
      (((arr1.set j x).set j ((arr1.set j x)[j - g]'(by simp [h1len]; omega))).set (j - g)
        ((arr1.set j x)[j]'(by simp [h1len]; omega))) =
      ((arr1.set j (arr1[j - g]'(by omega))).set (j - g) x) := by
    rw [List.set_set, List.getElem_set_ne (by omega),
      List.getElem_set_self (by simp [List.length_set, h1len]; omega)]
  rwa [heq] at hswap

public theorem kissat_sort_u32_wp (_Γ : Env) :
    ∀ a m Q X, sortU32Spec a m Q X → Func.wp _Γ kissat_sort_u32_body a m Q X := by
  intro (arr_ptr, n, ()) m Q X ⟨arr, R, hn_len, hm, hQ⟩
  have hQw : False ∨ (∀ (arr' : List (BitVec 32)) (m' : Mem 64),
      arr'.length = arr.length → List.Perm (arr'.take n.toNat) (arr.take n.toNat) →
      (∀ k, n.toNat ≤ k → arr'[k]? = arr[k]?) →
      (array (t := i32) arr_ptr arr' ⋆ R) m' → Q () m') := Or.inr hQ
  clear hQ
  have hn64 : (n.setWidth 64).toNat = n.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
  unfold Func.wp kissat_sort_u32_body
  sym =>
    fsteps_nogrp
    · ftactic => (
        rcases hQw with hF | hQ
        · exact hF.elim
        exact hQ arr m rfl (List.Perm.refl _) (fun _ _ => rfl) hm)
    · ftactic => (
        have heq2 : n.toNat = 2 := by
          have h2 : n.setWidth 64 = 2#64 := by assumption
          have h2n : (n.setWidth 64).toNat = 2 := by rw [h2]; decide
          omega
        refine wp_join_group (ts := []) (fun _ ml => ∃ arr1,
          SortArrOk arr arr1 n.toNat ∧ (array (t := i32) arr_ptr arr1 ⋆ R) ml) ?_ ?_
        · rintro _ ⟨⟩ ml ⟨arr1, ⟨hl, hp, hs⟩, hml⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              exact hQ arr1 ml hl hp hs hml)
        · intro _ hRet2
          sym =>
            fsteps_nogrp
            · ftactic => (
                have hswap := sortArrOk_swap (sortArrOk_refl arr n.toNat) hn_len
                  (i := 1) (j := 0) (by omega) (by omega)
                refine ⟨_, hswap, ?_⟩
                subst_eqs
                have h04 : BitVec.toNat (0 : BitVec 64) / 4 = 0 := by decide
                have h44 : BitVec.toNat (4 : BitVec 64) / 4 = 1 := by decide
                have h04n : (0 : Nat) / 4 = 0 := by decide
                have h44n : (4 : Nat) / 4 = 1 := by decide
                simp only [h04, h44, h04n, h44n] at *
                assumption)
            · ftactic => exact ⟨arr, sortArrOk_refl arr n.toNat, hm⟩)
    · ftactic => (
        have hgt2 : 2 < n.toNat := by
          have hn_lt := n.isLt
          have h1 : ¬ n.toNat % 2 ^ 64 ≤ BitVec.toNat (1 : BitVec 64) := by assumption
          have h2 : ¬ n.setWidth 64 = (2 : BitVec 64) := by assumption
          have h2n : n.toNat ≠ 2 := fun h =>
            h2 (BitVec.eq_of_toNat_eq (by rw [hn64, h]; decide))
          rw [Nat.mod_eq_of_lt (by omega), show BitVec.toNat (1 : BitVec 64) = 1 by decide] at h1
          omega
        refine wp_join_group (ts := [i64])
          (fun (gap, ()) ml => ml = m ∧ 1 ≤ gap.toNat ∧ gap.toNat ≤ n.toNat) ?_ ?_
        · rintro _ ⟨gap0, ⟨⟩⟩ ml ⟨rfl, hgap1, hgap_le⟩
          rw [Blocks.get_here]; dsimp only
          refine wp_loop_inv (ts := [i64])
            (fun (gap, ()) ml1 => gap.toNat ≤ n.toNat ∧
              ∃ arr1, SortArrOk arr arr1 n.toNat ∧ (array (t := i32) arr_ptr arr1 ⋆ R) ml1)
            (fun (gap, ()) _ => gap.toNat) ?_ ?_
          · intro _ hGapLoop
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨hgap_le, arr, sortArrOk_refl arr n.toNat, hm⟩
          · rintro _ ⟨gap, ⟨⟩⟩ ml1 ⟨hg_le, arr1, hok1, hml1⟩ hGapLoop
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hg1 : 1 ≤ gap.toNat := by assumption
                  refine wp_loop_inv (ts := [i64])
                    (fun (i, ()) ml2 => gap.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
                      ∃ arr2, SortArrOk arr arr2 n.toNat ∧
                        (array (t := i32) arr_ptr arr2 ⋆ R) ml2)
                    (fun (i, ()) _ => n.toNat - i.toNat) ?_ ?_
                  · intro _ hILoop
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨Nat.le_refl _, hg_le, arr1, hok1, hml1⟩
                  · rintro _ ⟨i, ⟨⟩⟩ ml2 ⟨hg_i, hi_le, arr2, hok2, hml2⟩ hILoop
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          have hn_lt := n.isLt
                          have hi_lt : i.toNat < n.toNat := by
                            have hlt' : i.toNat < n.toNat % 2 ^ 64 := by assumption
                            rw [Nat.mod_eq_of_lt (by omega)] at hlt'
                            exact hlt'
                          have harr2_len : arr2.length = arr.length := hok2.1
                          have hi_bd : i.toNat < 2 ^ 32 := by omega
                          have hidxi : (i * (4 : BitVec 64)).toNat / 4 = i.toNat :=
                            bv_mul4_div4 hi_bd
                          have hi4_lt : (i * (4 : BitVec 64)).toNat / 4 < arr2.length := by
                            rw [hidxi, harr2_len]; omega
                          have hi4_mod : (i * (4 : BitVec 64)).toNat % 4 = 0 := by
                            have hi_mul4 : i.toNat * 4 < 2 ^ 64 := by omega
                            rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 by decide,
                              Nat.mod_eq_of_lt hi_mul4]
                            omega
                          sym =>
                            fsteps_nogrp
                            ftactic => (
                              let x := arr2[(i * (4 : BitVec 64)).toNat / 4]'hi4_lt
                              have hx_eq : x = arr2[i.toNat]'(by omega) := by
                                simp only [x, hidxi]
                              refine wp_loop_inv (ts := [i64, .bool])
                                (fun (j, _go, ()) ml3 => j.toNat ≤ i.toNat ∧
                                  ∃ arr3, SortArrOk arr (arr3.set j.toNat x) n.toNat ∧
                                    (array (t := i32) arr_ptr arr3 ⋆ R) ml3)
                                (fun (j, go, ()) _ => if go = true then j.toNat + 1 else 0) ?_ ?_
                              · intro _ hGoLoop
                                sym =>
                                  fsteps_nogrp
                                  ftactic => (
                                    have heq : arr2.set i.toNat x = arr2 := by
                                      rw [hx_eq]; simp
                                    exact ⟨Nat.le_refl _, arr2, by rwa [heq], hml2⟩)
                              · rintro _ ⟨j, go, ⟨⟩⟩ ml3 ⟨hj_le, arr3, hok3, hml3⟩ hGoLoop
                                rw [Blocks.get_here]; dsimp only
                                have harr3_len : arr3.length = arr.length := by
                                  have h1 := hok3.1
                                  simp only [List.length_set] at h1
                                  exact h1
                                by_cases hgo : go = true
                                · subst hgo
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => (
                                      refine wp_join_group (ts := [i64, .bool])
                                        (fun (j', go', ()) ml' => j'.toNat ≤ i.toNat ∧
                                          (go' = true → j'.toNat < j.toNat) ∧
                                          ∃ arr', SortArrOk arr (arr'.set j'.toNat x) n.toNat ∧
                                            (array (t := i32) arr_ptr arr' ⋆ R) ml') ?_ ?_
                                      · rintro _ ⟨j', go', ⟨⟩⟩ ml' ⟨hj'_le, hdec, arr', hok', hml'⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              by_cases hgo' : go' = true
                                              · have := hdec hgo'
                                                simp [hgo']; omega
                                              · simp [hgo'])
                                          · ftactic => exact ⟨hj'_le, arr', hok', hml'⟩
                                      · intro _ hJs
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              have hlt_g : j.toNat < gap.toNat := by assumption
                                              exact ⟨hj_le, fun hf => absurd hf (by decide),
                                                arr3, hok3, hml3⟩)
                                          · ftactic => (
                                              have hge_g : ¬ j.toNat < gap.toNat := by assumption
                                              have hsub_le : gap.toNat ≤ j.toNat := by omega
                                              have hsub_bd : (j - gap).toNat < 2 ^ 32 := by
                                                rw [bv_sub_toNat hsub_le]; omega
                                              have hidxjg : ((j - gap) * 4#64).toNat / 4 =
                                                  j.toNat - gap.toNat := by
                                                rw [bv_mul4_div4 hsub_bd, bv_sub_toNat hsub_le]
                                              have hjg_lt : ((j - gap) * 4#64).toNat / 4 <
                                                  arr3.length := by
                                                rw [hidxjg]; omega
                                              have hjg_mod : ((j - gap) * 4#64).toNat % 4 = 0 := by
                                                have hm4 : (j - gap).toNat * 4 < 2 ^ 64 := by
                                                  rw [bv_sub_toNat hsub_le]; omega
                                                rw [BitVec.toNat_mul,
                                                  show (4#64 : BitVec 64).toNat = 4 by decide,
                                                  Nat.mod_eq_of_lt hm4]
                                                omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => (
                                                  refine wp_join_group (ts := [i64, .bool])
                                                    (fun (j', go', ()) ml' =>
                                                      j'.toNat ≤ i.toNat ∧
                                                      (go' = true → j'.toNat < j.toNat) ∧
                                                      ∃ arr',
                                                        SortArrOk arr (arr'.set j'.toNat x)
                                                          n.toNat ∧
                                                        (array (t := i32) arr_ptr arr' ⋆ R) ml')
                                                    ?_ ?_
                                                  · rintro _ ⟨j', go', ⟨⟩⟩ ml' hm'
                                                    rw [Blocks.get_here]; dsimp only
                                                    sym => fsteps_nogrp; ftactic => exact hm'
                                                  · intro _ hJs1
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => exact ⟨hj_le,
                                                          fun hf => absurd hf (by decide),
                                                          arr3, hok3, hml3⟩
                                                      · ftactic => (
                                                          have hidxj : (j * 4#64).toNat / 4 =
                                                              j.toNat := bv_mul4_div4 (by omega)
                                                          subst_eqs
                                                          refine ⟨
                                                            by rw [bv_sub_toNat hsub_le]; omega,
                                                            fun _ =>
                                                              by rw [bv_sub_toNat hsub_le]; omega,
                                                            _, ?_, by assumption⟩
                                                          have hsh := sortArrOk_shift hok3 hn_len
                                                            (by omega) hg1 hsub_le harr3_len
                                                          simp only [bv_sub_toNat hsub_le, hidxj,
                                                            hidxjg]
                                                          exact hsh))))
                                · have hgof : go = false := Bool.eq_false_iff.mpr hgo
                                  subst hgof
                                  have hidxj : (j * 4#64).toNat / 4 = j.toNat :=
                                    bv_mul4_div4 (by omega)
                                  have hj4_lt : (j * 4#64).toNat / 4 < arr3.length := by
                                    rw [hidxj]; omega
                                  have hj4_mod : (j * 4#64).toNat % 4 = 0 := by
                                    have hm4 : j.toNat * 4 < 2 ^ 64 := by omega
                                    rw [BitVec.toNat_mul,
                                      show (4#64 : BitVec 64).toNat = 4 by decide,
                                      Nat.mod_eq_of_lt hm4]
                                    omega
                                  have hi1_bd : i.toNat + (1 : BitVec 64).toNat < 2 ^ 64 := by
                                    rw [show (1 : BitVec 64).toNat = 1 by decide]; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        rw [bv_add_toNat hi1_bd,
                                          show (1 : BitVec 64).toNat = 1 by decide]
                                        omega)
                                    · ftactic => (
                                        rw [bv_add_toNat hi1_bd,
                                          show (1 : BitVec 64).toNat = 1 by decide]
                                        subst_eqs
                                        refine ⟨by omega, by omega, _, ?_, by assumption⟩
                                        rw [hidxj]
                                        exact hok3)))
                      · ftactic => (
                          have hg1 : 1 ≤ gap.toNat := by assumption
                          rw [BitVec.toNat_udiv, show (3 : BitVec 64).toNat = 3 by decide]
                          omega)
                      · ftactic => (
                          have hg1 : 1 ≤ gap.toNat := by assumption
                          rw [BitVec.toNat_udiv, show (3 : BitVec 64).toNat = 3 by decide]
                          exact ⟨by omega, arr2, hok2, hml2⟩))
              · ftactic => (
                  rcases hQw with hF | hQ
                  · exact hF.elim
                  rcases hok1 with ⟨hl1, hp1, hs1⟩
                  exact hQ arr1 ml1 hl1 hp1 hs1 hml1)
        · intro _ hGapJoin
          have hdiv_mul := Nat.div_mul_le_self n.toNat 3
          sym =>
            fsteps_nogrp
            · ftactic => (
                refine wp_loop_inv (ts := [i64])
                  (fun (g, ()) ml => ml = m ∧ 1 ≤ g.toNat ∧ g.toNat ≤ n.toNat)
                  (fun (g, ()) _ => (n.toNat / 3) - g.toNat) ?_ ?_
                · intro _ hInitLoop
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, by decide, by omega⟩
                · rintro _ ⟨g, ⟨⟩⟩ ml ⟨rfl, hg1, hgle⟩ hInitLoop
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have hn_lt := n.isLt
                        have hglt : g.toNat < (n.setWidth 64 / 3).toNat := by assumption
                        rw [bv_div3_toNat] at hglt
                        have h3 : g.toNat * 3 < n.toNat := by omega
                        have hm3 : (g * 3 : BitVec 64).toNat = g.toNat * 3 := by
                          rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 by decide,
                            Nat.mod_eq_of_lt (by omega)]
                        have hmul1 : (g * 3 + 1 : BitVec 64).toNat = g.toNat * 3 + 1 := by
                          rw [bv_add_toNat (by rw [hm3]; omega), hm3]; rfl
                        rw [hmul1]; omega)
                    · ftactic => (
                        have hn_lt := n.isLt
                        have hglt : g.toNat < (n.setWidth 64 / 3).toNat := by assumption
                        rw [bv_div3_toNat] at hglt
                        have h3 : g.toNat * 3 < n.toNat := by omega
                        have hm3 : (g * 3 : BitVec 64).toNat = g.toNat * 3 := by
                          rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 by decide,
                            Nat.mod_eq_of_lt (by omega)]
                        have hmul1 : (g * 3 + 1 : BitVec 64).toNat = g.toNat * 3 + 1 := by
                          rw [bv_add_toNat (by rw [hm3]; omega), hm3]; rfl
                        refine ⟨rfl, by rw [hmul1]; omega, by rw [hmul1]; omega⟩)
                    · ftactic => exact ⟨rfl, hg1, hgle⟩)
            · ftactic => exact ⟨rfl, by decide, by omega⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
