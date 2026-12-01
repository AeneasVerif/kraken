/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_queue_sift
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_bump_queue_sift` (`Proofs.Bump.kissat_bump_queue_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Swap elements `i` and `j` of a list. -/
@[expose] public def listSwap {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) : List α :=
  (xs.set i xs[j]).set j xs[i]

public theorem listSwap_length {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j hi hj).length = xs.length := by
  simp [listSwap]

public theorem listSwap_getElem_ge {α : Type} (xs : List α) (i j k : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (hki : i ≠ k) (hkj : j ≠ k) :
    (listSwap xs i j hi hj)[k]? = xs[k]? := by
  simp only [listSwap, List.getElem?_set_ne hkj, List.getElem?_set_ne hki]

private theorem list_count_set {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {k : Nat}
    (hk : k < xs.length) (v a : α) :
    (xs.set k v).count a + (if xs[k] == a then 1 else 0) =
      xs.count a + (if v == a then 1 else 0) := by
  induction xs generalizing k with
  | nil => contradiction
  | cons x xs ih =>
    cases k with
    | zero => simp [List.count_cons]; omega
    | succ k' =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      have h1 := ih (by simp at hk; omega)
      omega

public theorem listSwap_perm {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j hi hj).Perm xs := by
  by_cases hij : i = j
  · subst hij
    rw [List.perm_iff_count]; intro a
    simp only [listSwap]
    have h1 := list_count_set (xs.set i xs[i]) (by simp; omega) xs[i] a
    have h2 := list_count_set xs hi xs[i] a
    rw [List.getElem_set_self (by rw [List.length_set]; exact hi)] at h1
    omega
  · rw [List.perm_iff_count]; intro a
    simp only [listSwap]
    have h1 := list_count_set (xs.set i xs[j]) (by simp; omega) xs[i] a
    have h2 := list_count_set xs hi xs[j] a
    rw [List.getElem_set_ne hij] at h1
    omega

public theorem list_take_set_perm_swap {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    {i j n : Nat} (hi : i < n) (hj : j < n) (hn : n ≤ xs.length) :
    ((listSwap xs i j (by omega) (by omega)).take n).Perm (xs.take n) := by
  have ht : (listSwap xs i j (by omega) (by omega)).take n =
      listSwap (xs.take n) i j (by rw [List.length_take_of_le hn]; omega)
        (by rw [List.length_take_of_le hn]; omega) := by
    apply List.ext_getElem?
    intro k
    have hlt_n : (xs.take n).length = n := List.length_take_of_le hn
    by_cases hk : k < n
    · simp only [List.getElem?_take_of_lt hk, listSwap]
      by_cases hkj : k = j
      · subst hkj
        rw [List.getElem?_set_self (by simp; omega),
          List.getElem?_set_self (by simp [hlt_n]; omega)]
        simp [List.getElem_take]
      · by_cases hki : k = i
        · subst hki
          rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_self (by omega),
            List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_self (by rw [hlt_n]; omega)]
          simp [List.getElem_take]
        · simp [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (Ne.symm hki),
            List.getElem?_take_of_lt hk]
    · rw [List.getElem?_take]; simp only [hk, ↓reduceIte]
      rw [List.getElem?_eq_none]
      rw [listSwap_length, hlt_n]; omega
  rw [ht]
  exact listSwap_perm (xs.take n) _ _

public theorem ana_cov_of_perm (ana ana' : List (BitVec 32)) {n cv : Nat}
    (hn : n ≤ ana.length) (hn' : n ≤ ana'.length)
    (hperm : (ana'.take n).Perm (ana.take n))
    (hcov : ∀ k < n, (ana[k]?.getD 0#32).toNat < cv) :
    ∀ k < n, (ana'[k]?.getD 0#32).toNat < cv := by
  intro k hk
  have hk_take : k < (ana'.take n).length := by rw [List.length_take_of_le hn']; exact hk
  have hmem : ana'[k]'(by omega) ∈ ana'.take n := by
    rw [← List.getElem_take]
    · exact List.getElem_mem _
    · exact hk_take
  have hmem_a : ana'[k]'(by omega) ∈ ana.take n := hperm.mem_iff.mp hmem
  rw [List.mem_iff_getElem] at hmem_a
  obtain ⟨j, hj, hj_eq⟩ := hmem_a
  rw [List.length_take_of_le hn] at hj
  rw [List.getElem_take] at hj_eq
  have hlt := hcov j hj
  simp only [List.getElem?_eq_getElem (by omega : j < ana.length), Option.getD_some] at hlt
  simp only [List.getElem?_eq_getElem (by omega : k < ana'.length), Option.getD_some, ← hj_eq]
  exact hlt

public theorem listSwap_cov {ana : List (BitVec 32)} {i j n cv : Nat}
    (hi : i < n) (hj : j < n) (hn : n ≤ ana.length)
    (hcov : ∀ k < n, (ana[k]?.getD 0#32).toNat < cv) :
    ∀ k < n, ((listSwap ana i j (by omega) (by omega))[k]?.getD 0#32).toNat < cv := by
  apply ana_cov_of_perm ana (listSwap ana i j (by omega) (by omega)) hn
    (by rw [listSwap_length]; exact hn)
  · exact list_take_set_perm_swap ana hi hj hn
  · exact hcov

/-- WP soundness proof for `kissat_bump_queue_sift` against `bumpQueueSiftSpec`. -/
public theorem kissat_bump_queue_sift_wp (Γ : Env) :
    ∀ a m Q X, bumpQueueSiftSpec a m Q X →
      Func.wp Γ kissat_bump_queue_sift_body a m Q X := by
  rintro ⟨qsPtr, anaPtr, cv, start, n, ⟨⟩⟩ m Q X ⟨qs, ana, R, hok, hm, hQ⟩
  have hcv_qs := hok.cv_le
  have hst_n := hok.start_le
  have hn_ana := hok.n_le
  have hn62 := hok.n_lt
  have hcov := hok.cov
  unfold Func.wp kissat_bump_queue_sift_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (_, ()) m_b => Q () m_b)
        (fun _ _ m_b hm_b => by
          sym =>
            fsteps_nogrp
            ftactic => exact hm_b)
        (fun J_brk hJ_brk => ?_)
      refine wp_loop_inv
        (fun (root, ()) m1 => ∃ ana1 : List (BitVec 32),
          ana1.length = ana.length ∧ root.toNat ≤ n.toNat ∧
          (ana1.take n.toNat).Perm (ana.take n.toNat) ∧
          (∀ k, n.toNat ≤ k → ana1[k]? = ana[k]?) ∧
          (∀ k < n.toNat, (ana1[k]?.getD 0#32).toNat < cv.toNat) ∧
          (array (t := i32) qsPtr qs ⋆ array (t := i32) anaPtr ana1 ⋆ R) m1)
        (fun (root, ()) _ => n.toNat - root.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨ana, rfl, hst_n, List.Perm.refl _, fun _ _ => rfl, hcov, hm⟩)
        (fun J1 (root, ()) m1 ⟨ana1, hlen1, hrt_le, hpm1, htail1, hcov1, hm1⟩ ih1 => ?_)
      rw [Blocks.get_here]; dsimp only
      have hsh_lt : (root <<< (1 : Nat)).toNat = 2 * root.toNat :=
        bv64_shl1_toNat (by omega)
      have hch_lt : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 := by
        rw [BitVec.toNat_add, hsh_lt]
        simp [Nat.mod_eq_of_lt (by omega : 2 * root.toNat + 1 < 2 ^ 64)]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ ana1 m1 ⟨hlen1, hpm1, htail1, hcov1⟩ hm1
        · ftactic =>
            have hch_n : 2 * root.toNat + 1 < n.toNat := by
              have h1 :
                  ¬ n.toNat ≤ ((root <<< (1 : Nat)).toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 :=
                hc
              rw [hsh_lt] at h1
              change ¬ n.toNat ≤ (2 * root.toNat + 1) % 2 ^ 64 at h1
              omega
            have hrt_n : root.toNat < n.toNat := by omega
            have hch_ana1 : ((root <<< (1 : Nat)) + 1#64).toNat < ana1.length := by omega
            let ch0 := (root <<< (1 : Nat)) + 1#64
            have hch0_n : ch0.toNat < n.toNat := by
              rw [show ch0.toNat = 2 * root.toNat + 1 from hch_lt]; exact hch_n
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i32]) (fun (_, ()) m2 => m1 = m2) ?_ ?_
                · intro _ ⟨qc0, ⟨⟩⟩ m2 hm2
                  rw [Blocks.get_here]; dsimp only
                  rcases hm2 with rfl
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i64, i32])
                        (fun (ch', _qc', ()) m3 =>
                          m1 = m3 ∧ ch'.toNat < n.toNat ∧ root.toNat < ch'.toNat)
                        ?_ ?_
                      · intro _ ⟨ch', qc', ⟨⟩⟩ m3 ⟨hm3, hch'_n, hrt_ch'⟩
                        rw [Blocks.get_here]; dsimp only
                        rcases hm3 with rfl
                        have hrt_ana1 : root.toNat < ana1.length := by omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [i32]) (fun (_, ()) m4 => m1 = m4) ?_ ?_
                            · intro _ ⟨qr, ⟨⟩⟩ m4 hm4
                              rw [Blocks.get_here]; dsimp only
                              rcases hm4 with rfl
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact hQ ana1 m1 ⟨hlen1, hpm1, htail1, hcov1⟩ hm1
                                · ftactic => omega
                                · ftactic =>
                                    have hch'_ana1 : ch'.toNat < ana1.length := by omega
                                    let ar := ana1[root.toNat]'hrt_ana1
                                    let ana2 := listSwap ana1 root.toNat ch'.toNat
                                      hrt_ana1 hch'_ana1
                                    have hana2_len : ana2.length = ana.length := by
                                      rw [listSwap_length, hlen1]
                                    have hpm2 : (ana2.take n.toNat).Perm (ana.take n.toNat) :=
                                      (list_take_set_perm_swap ana1 hrt_n hch'_n
                                        (by omega)).trans hpm1
                                    have htail2 : ∀ k, n.toNat ≤ k → ana2[k]? = ana[k]? := by
                                      intro k hk
                                      rw [listSwap_getElem_ge ana1 root.toNat ch'.toNat k
                                        hrt_ana1 hch'_ana1 (by omega) (by omega)]
                                      exact htail1 k hk
                                    have hcov2 := listSwap_cov hrt_n hch'_n (by omega) hcov1
                                    refine ⟨ana2, hana2_len, by omega, hpm2, htail2, hcov2, ?_⟩
                                    dsimp only [ana2, listSwap, ar]; framecalc
                            · intro Jqr hJqr
                              let ar := ana1[root.toNat]'hrt_ana1
                              have har_cv : ar.toNat < cv.toNat := by
                                have h1 := hcov1 root.toNat hrt_n
                                rwa [List.getElem?_eq_getElem hrt_ana1, Option.getD_some] at h1
                              have har_qs : (ar.setWidth 64).toNat < qs.length := by
                                rw [bv32_setWidth64_toNat]; omega
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic => rfl
                      · intro Jch hJch
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hch0_nat : ch0.toNat = 2 * root.toNat + 1 := hch_lt
                              have hch1_n : (ch0 + 1#64).toNat < n.toNat := by
                                have h1 : ((root <<< (1 : Nat)).toNat + (1#64 : BitVec 64).toNat +
                                    (1#64 : BitVec 64).toNat) % 2 ^ 64 < n.toNat := hc
                                rw [hsh_lt] at h1
                                have hlt2 : 2 * root.toNat + 1 + 1 < 2 ^ 64 := by
                                  have := n.isLt; omega
                                change (2 * root.toNat + 1 + 1) % 2 ^ 64 < n.toNat at h1
                                rw [Nat.mod_eq_of_lt hlt2] at h1
                                rw [BitVec.toNat_add, hch0_nat]
                                change (2 * root.toNat + 1 + 1) % 2 ^ 64 < n.toNat
                                rw [Nat.mod_eq_of_lt hlt2]
                                exact h1
                              have hch1_ana1 : (ch0 + 1#64).toNat < ana1.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i32])
                                    (fun (_, ()) m3 => m1 = m3) ?_ ?_
                                  · intro _ ⟨qc1, ⟨⟩⟩ m3 hm3
                                    rw [Blocks.get_here]; dsimp only
                                    rcases hm3 with rfl
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group (ts := [i64, i32])
                                          (fun (ch', _qc', ()) m4 =>
                                            m1 = m4 ∧ ch'.toNat < n.toNat ∧
                                              root.toNat < ch'.toNat)
                                          ?_ ?_
                                        · intro _ ⟨ch', qc', ⟨⟩⟩ m4 ⟨hm4, h1, h2⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨hm4, h1, h2⟩
                                        · intro Jcmp hJcmp
                                          have hch0_nat : ch0.toNat = 2 * root.toNat + 1 := hch_lt
                                          have hch0_p1 :
                                              (ch0 + 1#64).toNat = 2 * root.toNat + 2 := by
                                            rw [BitVec.toNat_add, hch0_nat,
                                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by have := n.isLt; omega :
                                                2 * root.toNat + 2 < 2 ^ 64)]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine ⟨rfl, hch1_n, ?_⟩
                                                change root.toNat < (ch0 + 1#64).toNat
                                                rw [hch0_p1]; omega
                                            · ftactic =>
                                                refine ⟨rfl, hch0_n, ?_⟩
                                                change root.toNat < ch0.toNat
                                                rw [hch0_nat]; omega
                                  · intro Jqc1 hJqc1
                                    let ac1 := ana1[(ch0 + 1#64).toNat]'hch1_ana1
                                    have hac1_cv : ac1.toNat < cv.toNat := by
                                      have h1 := hcov1 (ch0 + 1#64).toNat hch1_n
                                      rwa [List.getElem?_eq_getElem hch1_ana1,
                                        Option.getD_some] at h1
                                    have hac1_qs : (ac1.setWidth 64).toNat < qs.length := by
                                      rw [bv32_setWidth64_toNat]; omega
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => rfl
                                      · ftactic => rfl
                          · ftactic =>
                              refine ⟨rfl, hch0_n, ?_⟩
                              change root.toNat < ch0.toNat
                              rw [hch_lt]; omega
                · intro Jqc0 hJqc0
                  let ac0 := ana1[ch0.toNat]'hch_ana1
                  have hac0_cv : ac0.toNat < cv.toNat := by
                    have h1 := hcov1 ch0.toNat hch0_n
                    rwa [List.getElem?_eq_getElem hch_ana1, Option.getD_some] at h1
                  have hac0_qs : (ac0.setWidth 64).toNat < qs.length := by
                    rw [bv32_setWidth64_toNat]; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Bump
