/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_queue_sift
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_bump_queue_sift` (`Proofs.Bump.kissat_bump_queue_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

public theorem ana_cov_of_perm (ana ana' : List (BitVec 32)) {n cv : Nat}
    (hn : n ≤ ana.length) (hn' : n ≤ ana'.length)
    (hperm : (ana'.take n).Perm (ana.take n))
    (hcov : ∀ k < n, (ana[k]?.getD 0#32).toNat < cv) :
    ∀ k < n, (ana'[k]?.getD 0#32).toNat < cv :=
  perm_take_forall_getD 0#32 (P := fun v => v.toNat < cv) hn hn' hperm hcov

public theorem swapIdx_cov {ana : List (BitVec 32)} {i j n cv : Nat}
    (hi : i < n) (hj : j < n) (hn : n ≤ ana.length)
    (hcov : ∀ k < n, (ana[k]?.getD 0#32).toNat < cv) :
    ∀ k < n, ((swapIdx ana i j)[k]?.getD 0#32).toNat < cv :=
  ana_cov_of_perm ana (swapIdx ana i j) hn (by rw [swapIdx_length]; exact hn)
    (swapIdx_take_perm ana hi hj hn) hcov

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
        LeanQbe.T.bv64_shl1_toNat (by omega)
      have hch_lt : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 := by
        grind (instances := 0)
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ ana1 m1 ⟨hlen1, hpm1, htail1, hcov1⟩ hm1
        · ftactic =>
            have hch_n : 2 * root.toNat + 1 < n.toNat := by grind (instances := 0)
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
                                    let ana2 := swapIdx ana1 root.toNat ch'.toNat
                                    have hana2_len : ana2.length = ana.length := by
                                      rw [swapIdx_length, hlen1]
                                    have hpm2 : (ana2.take n.toNat).Perm (ana.take n.toNat) :=
                                      (swapIdx_take_perm ana1 hrt_n hch'_n (by omega)).trans hpm1
                                    have htail2 : ∀ k, n.toNat ≤ k → ana2[k]? = ana[k]? := by
                                      intro k hk
                                      rw [swapIdx_getElem?_other (by omega) (by omega)]
                                      exact htail1 k hk
                                    have hcov2 := swapIdx_cov hrt_n hch'_n (by omega) hcov1
                                    refine ⟨ana2, hana2_len, by omega, hpm2, htail2, hcov2, ?_⟩
                                    dsimp only [ana2]; rw [swapIdx_eq_set hrt_ana1 hch'_ana1]
                                    framecalc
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
                              have hch1_n : (ch0 + 1#64).toNat < n.toNat := by
                                grind (instances := 0)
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
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨rfl, hch1_n, by grind (instances := 0)⟩
                                            · ftactic =>
                                                exact ⟨rfl, hch0_n, by grind (instances := 0)⟩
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
                          · ftactic => exact ⟨rfl, hch0_n, by grind (instances := 0)⟩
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
