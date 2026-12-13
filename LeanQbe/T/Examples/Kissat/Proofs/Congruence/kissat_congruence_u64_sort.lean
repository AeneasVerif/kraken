/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sift
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_congruence_u64_sort`
(`Proofs.Congruence.kissat_congruence_u64_sort`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem sort_swap_step {xs : List (BitVec 64)} {e1 n : Nat}
    (he1_pos : 0 < e1) (he1_lt : e1 < n) (hn_len : n ≤ xs.length)
    (hheap : MaxHeapRange xs 0 (e1 + 1))
    (hsorted : SortedRange64 xs (e1 + 1) n)
    (hsplit : ∀ j k, j < e1 + 1 → e1 + 1 ≤ k → k < n →
      xs[j]?.getD 0#64 ≤ xs[k]?.getD 0#64) :
    let xs1 := (xs.set e1 (xs[0]'(by omega))).set 0 (xs[e1]'(by omega))
    xs1.length = xs.length ∧
    MaxHeapRange xs1 1 e1 ∧
    SortedRange64 xs1 e1 n ∧
    (∀ j k, j < e1 → e1 ≤ k → k < n → xs1[j]?.getD 0#64 ≤ xs1[k]?.getD 0#64) ∧
    (∀ k, n ≤ k → k < xs.length → xs1[k]? = xs[k]?) ∧
    (∀ k < n, ∃ j < n, xs1[k]? = xs[j]?) := by
  intro xs1
  have hlen : xs1.length = xs.length := by simp [xs1]
  have h0_lt : (0 : Nat) < e1 + 1 := by omega
  have he1_in : e1 < e1 + 1 := by omega
  have hget_lt : ∀ k, k < e1 → k ≠ 0 → xs1[k]? = xs[k]? := fun k hk1 hk0 => by
    dsimp only [xs1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hget_0 : xs1[0]? = xs[e1]? := by
    dsimp only [xs1]
    rw [List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by omega)]
  have hget_e1 : xs1[e1]? = xs[0]? := by
    dsimp only [xs1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
      List.getElem?_eq_getElem (by omega)]
  have hget_gt : ∀ k, e1 + 1 ≤ k → xs1[k]? = xs[k]? := fun k hk =>
    bv64_swap_tail he1_in h0_lt hk
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have hc1 : ∀ h : 2 * j + 1 < e1, xs1[2 * j + 1]?.getD 0#64 ≤ xs1[j]?.getD 0#64 := fun h => by
      rw [hget_lt _ h (by omega), hget_lt j hj2 (by omega)]
      exact (hheap j (Nat.zero_le _) (by omega)).1 (by omega)
    have hc2 : ∀ h : 2 * j + 2 < e1, xs1[2 * j + 2]?.getD 0#64 ≤ xs1[j]?.getD 0#64 := fun h => by
      rw [hget_lt _ h (by omega), hget_lt j hj2 (by omega)]
      exact (hheap j (Nat.zero_le _) (by omega)).2 (by omega)
    exact ⟨hc1, hc2⟩
  · intro i j hi hij hj
    by_cases hie : i = e1
    · rw [hie]
      by_cases hje : j = e1
      · rw [hje]; exact BitVec.le_refl _
      · rw [hget_e1, hget_gt j (by omega)]
        exact hsplit 0 j h0_lt (by omega) hj
    · rw [hget_gt i (by omega), hget_gt j (by omega)]
      exact hsorted i j (by omega) hij hj
  · intro j k hj hjk hkn
    have hj_old : ∃ m < e1 + 1, xs1[j]? = xs[m]? := by
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨e1, he1_in, hget_0⟩
      · exact ⟨j, by omega, hget_lt j hj hj0⟩
    obtain ⟨m, hm, hjm⟩ := hj_old
    by_cases hke : k = e1
    · subst hke
      rw [hjm, hget_e1]
      exact maxHeap_le_root hheap m hm
    · rw [hjm, hget_gt k (by omega)]
      exact hsplit m k hm (by omega) hkn
  · exact fun k hk1 _ => bv64_swap_tail he1_in h0_lt (by omega)
  · exact fun k hk => by
      by_cases hk_lt : k < e1 + 1
      · obtain ⟨j, hj, hkj⟩ := bv64_swap_preserves_elem xs he1_in h0_lt (by omega) hk_lt
        exact ⟨j, by omega, hkj⟩
      · exact ⟨k, hk, hget_gt k (by omega)⟩

private theorem sort_sift_post_lift {xs xs1 xs2 : List (BitVec 64)} {e1 n : Nat}
    (he1_lt : e1 < n) (hn_len : n ≤ xs.length)
    (hlen1 : xs1.length = xs.length)
    (htail1 : ∀ k, n ≤ k → k < xs.length → xs1[k]? = xs[k]?)
    (hperm1 : ∀ k < n, ∃ j < n, xs1[k]? = xs[j]?)
    (hsorted1 : SortedRange64 xs1 e1 n)
    (hsplit1 : ∀ j k, j < e1 → e1 ≤ k → k < n → xs1[j]?.getD 0#64 ≤ xs1[k]?.getD 0#64)
    (hlen2 : xs2.length = xs1.length)
    (htail2 : ∀ k, e1 ≤ k → k < xs1.length → xs2[k]? = xs1[k]?)
    (hperm2 : ∀ k < e1, ∃ j < e1, xs2[k]? = xs1[j]?) :
    xs2.length = xs.length ∧
    (∀ k, n ≤ k → k < xs.length → xs2[k]? = xs[k]?) ∧
    (∀ k < n, ∃ j < n, xs2[k]? = xs[j]?) ∧
    SortedRange64 xs2 e1 n ∧
    (∀ j k, j < e1 → e1 ≤ k → k < n → xs2[j]?.getD 0#64 ≤ xs2[k]?.getD 0#64) := by
  refine ⟨hlen2.trans hlen1, ?_, ?_, ?_, ?_⟩
  · exact fun k hk1 hk2 => (htail2 k (by omega) (by omega)).trans (htail1 k hk1 hk2)
  · intro k hk
    by_cases hke : k < e1
    · obtain ⟨j1, hj1, hkj1⟩ := hperm2 k hke
      obtain ⟨j2, hj2, hj12⟩ := hperm1 j1 (by omega)
      exact ⟨j2, hj2, hkj1.trans hj12⟩
    · rw [htail2 k (by omega) (by omega)]
      exact hperm1 k hk
  · intro i j hi hij hj
    rw [htail2 i hi (by omega), htail2 j (by omega) (by omega)]
    exact hsorted1 i j hi hij hj
  · intro j k hj hjk hkn
    obtain ⟨m, hm, hjm⟩ := hperm2 j hj
    rw [hjm, htail2 k hjk (by omega)]
    exact hsplit1 m k hm hjk hkn

/-- Canonical WP soundness proof for `kissat_congruence_u64_sort`. -/
public theorem kissat_congruence_u64_sort_wp (Γ : Env)
    (hSift : Γ.Has "kissat_congruence_u64_sift" congU64SiftSpec) :
    ∀ a m Q X, congU64SortSpec a m Q X →
      Func.wp Γ kissat_congruence_u64_sort_body a m Q X := by
  rintro ⟨a, n, ⟨⟩⟩ m0 Q X ⟨xs, R, hn, hlen, hm0, hQ⟩
  unfold Func.wp kissat_congruence_u64_sort_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hn_le1 : n.toNat ≤ (1#64).toNat := by assumption
        rw [show (1#64).toNat = 1 from rfl] at hn_le1
        exact hQ xs m0 rfl (fun _ _ _ => rfl) (fun k hk => ⟨k, hk, rfl⟩)
          (fun i j hi hij hj => by
            have heq : i = j := by omega
            subst heq; exact BitVec.le_refl _)
          hm0
    · ftactic =>
        have hn_gt1 : ¬ n.toNat ≤ (1#64).toNat := by assumption
        rw [show (1#64).toNat = 1 from rfl] at hn_gt1
        have hpos_eq : (n >>> (1 : Nat)).toNat = n.toNat / 2 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
          (fun (i, _) => (i, ()))
          (fun (i, _) => i.toNat)
          (fun (i, xs1) m1 =>
            i.toNat ≤ n.toNat / 2 ∧
            xs1.length = xs.length ∧
            (∀ k, n.toNat ≤ k → k < xs.length → xs1[k]? = xs[k]?) ∧
            (∀ k < n.toNat, ∃ j < n.toNat, xs1[k]? = xs[j]?) ∧
            MaxHeapRange xs1 i.toNat n.toNat ∧
            (array64 a xs1 ⋆ R) m1)
          ?_ ?_
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ1 (n >>> (1 : Nat), xs) m0
                ⟨by omega, rfl, fun _ _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩,
                  fun j hj1 hj2 =>
                    ⟨fun h => by omega, fun h => by omega⟩,
                  hm0⟩
        · rintro J1 ⟨i, xs1⟩ m1 ⟨hi_le, hlen1, htail1, hperm1, hheap1, hm1⟩ ih1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_pos : (0#64).toNat < i.toNat := by assumption
                rw [show (0#64).toNat = 0 from rfl] at hi_pos
                have hi_sub : (i - 1#64).toNat = i.toNat - 1 := by bv_alg
                refine wp_call_of_spec _ _
                  (hSift (a, i - 1#64, n, ()) m1 _ X
                    ⟨xs1, R, by rw [hi_sub]; omega, by rw [hlen1]; exact hn,
                      by rw [hlen1]; exact hlen,
                      (fun j hj1 hj2 => hheap1 j (by rw [hi_sub] at hj1; omega) hj2),
                      hm1, fun xs2 m2 hlen2 htail2 hperm2 hheap2 hm2 => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ih1 (i - 1#64, xs2) m2 (by dsimp only; rw [hi_sub]; omega)
                              ⟨by rw [hi_sub]; omega, hlen2.trans hlen1,
                                fun k hk1 hk2 =>
                                  (htail2 k hk1 (by rw [hlen1]; exact hk2)).trans
                                    (htail1 k hk1 hk2),
                                fun k hk => by
                                  obtain ⟨j1, hj1, hkj1⟩ := hperm2 k hk
                                  obtain ⟨j2, hj2, hj12⟩ := hperm1 j1 hj1
                                  exact ⟨j2, hj2, hkj1.trans hj12⟩,
                                hheap2, hm2⟩⟩)
            · ftactic =>
                have hi_le0 : ¬ (0#64).toNat < i.toNat := by assumption
                rw [show (0#64).toNat = 0 from rfl] at hi_le0
                have hi0 : i.toNat = 0 := by omega
                have hn_sub : (n - 1#64).toNat = n.toNat - 1 := by bv_alg
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                      (fun (end_, _) => (end_, ()))
                      (fun (end_, _) => end_.toNat)
                      (fun (end_, xs2) m2 =>
                        end_.toNat < n.toNat ∧
                        xs2.length = xs.length ∧
                        (∀ k, n.toNat ≤ k → k < xs.length → xs2[k]? = xs[k]?) ∧
                        (∀ k < n.toNat, ∃ j < n.toNat, xs2[k]? = xs[j]?) ∧
                        MaxHeapRange xs2 0 (end_.toNat + 1) ∧
                        SortedRange64 xs2 (end_.toNat + 1) n.toNat ∧
                        (∀ j k, j < end_.toNat + 1 → end_.toNat + 1 ≤ k → k < n.toNat →
                          xs2[j]?.getD 0#64 ≤ xs2[k]?.getD 0#64) ∧
                        (array64 a xs2 ⋆ R) m2)
                      ?_ ?_
                    · intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hJ2 (n - 1#64, xs1) m1
                            ⟨by rw [hn_sub]; omega, hlen1, htail1, hperm1,
                              (by
                                rw [hn_sub, Nat.sub_add_cancel (by omega)]
                                exact hi0 ▸ hheap1),
                              (fun i j hi _ hj => by rw [hn_sub] at hi; omega),
                              (fun j k _ hj hk => by rw [hn_sub] at hj; omega), hm1⟩
                    · rintro J2 ⟨end_, xs2⟩ m2
                        ⟨he_lt, hlen2, htail2, hperm2, hheap2, hsort2, hsplit2, hm2⟩ ih2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have he_pos : (0#64).toNat < end_.toNat := by assumption
                            rw [show (0#64).toNat = 0 from rfl] at he_pos
                            have hstep := sort_swap_step (e1 := end_.toNat) (n := n.toNat)
                              he_pos he_lt (by omega) hheap2 hsort2 hsplit2
                            refine wp_call_of_spec _ _
                              (hSift (a, 0#64, end_, ()) _ _ X
                                ⟨_, R, Nat.zero_le _,
                                  by rw [hstep.1, hlen2]; exact Nat.le_trans (by omega) hn,
                                  by rw [hstep.1, hlen2]; exact hlen,
                                  (by simpa only [BitVec.toNat_ofNat] using hstep.2.1),
                                  ?_, fun xs3 m3 hlen3 htail3 hperm3 hheap3 hm3 => ?_⟩)
                            · framecalc
                            · have he_sub : (end_ - 1#64).toNat = end_.toNat - 1 := by bv_alg
                              have hpost := sort_sift_post_lift (e1 := end_.toNat) (n := n.toNat)
                                he_lt (by omega) hstep.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2
                                hstep.2.2.1 hstep.2.2.2.1 hlen3 htail3 hperm3
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ih2 (end_ - 1#64, xs3) m3
                                    (by dsimp only; rw [he_sub]; omega)
                                    ⟨by rw [he_sub]; omega, hpost.1.trans hlen2,
                                      fun k hk1 hk2 =>
                                        (hpost.2.1 k hk1 (by rw [hlen2]; exact hk2)).trans
                                          (htail2 k hk1 hk2),
                                      fun k hk => by
                                        obtain ⟨j1, hj1, hkj1⟩ := hpost.2.2.1 k hk
                                        obtain ⟨j2, hj2, hj12⟩ := hperm2 j1 hj1
                                        exact ⟨j2, hj2, hkj1.trans hj12⟩,
                                      ?_, ?_, ?_, hm3⟩
                                  · rw [he_sub, Nat.sub_add_cancel he_pos]; exact hheap3
                                  · rw [he_sub, Nat.sub_add_cancel he_pos]; exact hpost.2.2.2.1
                                  · rw [he_sub, Nat.sub_add_cancel he_pos]; exact hpost.2.2.2.2
                        · ftactic =>
                            have he_le0 : ¬ (0#64).toNat < end_.toNat := by assumption
                            rw [show (0#64).toNat = 0 from rfl] at he_le0
                            have he0 : end_.toNat = 0 := by omega
                            have hsort_all : SortedRange64 xs2 0 n.toNat := by
                              intro i j hi hij hj
                              by_cases hi0 : i < 1
                              · by_cases hj0 : j < 1
                                · have : i = j := by omega
                                  subst this; exact BitVec.le_refl _
                                · exact hsplit2 i j (by omega) (by omega) hj
                              · exact hsort2 i j (by omega) hij hj
                            exact hQ xs2 m2 hlen2 htail2 hperm2 hsort_all hm2

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
