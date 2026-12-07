/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_queue_sift
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_sort_bump_queue
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.SortHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.SortRadix
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_sort_bump_queue` (`Proofs.Bump.kissat_sort_bump_queue`)

Insertion sort (`n < 64`), radix sort (via `sort_ana_radix_wp`), and heapsort fallback
(calling `bumpQueueSiftSpec`), with `set_option framecalc.check true` and zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem sort_ana_ins_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {qs ana rp ws sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hok : SortBumpQueuePre h qs ana rp ws sb n)
    (hn_gt1 : 1 < n.toNat) (hn_lt24 : n.toNat < 24)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
      array (t := i32) h.scratch_buf sb ⋆ R) m)
    (hQ : ∀ ana' rp' ws' sb' m', SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
        array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.scratch_buf sb' ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_sort_bump_queue_body (hp, n, ()) m Q X := by
  have hn_cv := hok.n_le_cv
  have hcv_qs := hok.cv_le_qs
  have hn_ana := hok.n_le_ana
  have hqs_lt := hok.qs_lt
  have hana_lt := hok.ana_lt
  have hrp_lt := hok.rp_lt
  have hcov0 := hok.cov
  let rk0 := packPairs64 rp
  have hrk0_len : rk0.length = rp.length / 2 := packPairs64_length rp
  have hn_rk0 : n.toNat ≤ rk0.length := by have := hok.n2_le_rp; omega
  rw [array32_eq_array64_pack h.repr rp hok.rp_even (by omega)] at hm
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) m1 => ∃ rk1 : List (BitVec 64),
          rk1.length = rp.length / 2 ∧ i.toNat ≤ n.toNat ∧
          (∀ k < i.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
            array64 h.repr rk1 ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R) m1)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun Jp hJp => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨rk0, hrk0_len, Nat.zero_le _, fun _ hk => by simp at hk, hm⟩)
        (fun Jp (i, ()) m1 ⟨rk1, hrk1, hi_le, hpk1, hm1⟩ ihp => ?_)
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < n.toNat := by bv_omega
            have hi_ana : i.toNat < ana.length := by omega
            have hi_rk1 : i.toNat < rk1.length := by omega
            have hip1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by bv_omega
            have hi4 : (i * 4#64).toNat / 4 = i.toNat := by bv_omega
            have hi8 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i32]) (fun (_, ()) m2 => m1 = m2) ?_ ?_
                · intro _ ⟨q, ⟨⟩⟩ m2 hm2
                  rw [Blocks.get_here]; dsimp only
                  rcases hm2 with rfl
                  sym =>
                    fsteps_nogrp
                    · ftactic => bv_omega
                    · ftactic =>
                        refine ⟨rk1.set i.toNat (packPair64 (ana[i.toNat]'hi_ana) q),
                          by simp [hrk1], by bv_omega,
                          by rw [hip1]; exact pack_rk_step hi_ana hi_rk1 q hpk1, ?_⟩
                        dsimp only [packPair64]; simp only [hi4, hi8] at *; framecalc
                · intro Jq hJq
                  let av := ana[i.toNat]'hi_ana
                  have hav_cv : av.toNat < h.cur_vars.toNat := by
                    have h1 := hcov0 i.toNat hi_lt
                    rwa [List.getElem?_eq_getElem hi_ana, Option.getD_some] at h1
                  have hav_qs : (av.setWidth 64).toNat < qs.length := by
                    rw [bv32_setWidth64_toNat]; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic => rfl
        · ftactic =>
            have hneq : i.toNat = n.toNat := by bv_omega
            rw [hneq] at hpk1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (i, ()) m2 => ∃ rk2 : List (BitVec 64),
                    rk2.length = rp.length / 2 ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
                    (rk2.take n.toNat).Perm (rk1.take n.toNat) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                      array (t := i32) h.work_stk1 ana ⋆
                      array64 h.repr rk2 ⋆ array (t := i32) h.wsort ws ⋆
                      array (t := i32) h.scratch_buf sb ⋆ R) m2)
                  (fun (i, ()) _ => n.toNat - i.toNat)
                  (fun Ji hJi => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨rk1, hrk1, by decide, by omega, List.Perm.refl _, hm1⟩)
                  (fun Ji (i, ()) m2 ⟨rk2, hrk2, hi1, hi_le2, hpm2, hm2⟩ ihi => ?_)
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hi_lt2 : i.toNat < n.toNat := by bv_omega
                      have hi_rk2 : i.toNat < rk2.length := by omega
                      have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
                      let x := rk2[i.toNat]'hi_rk2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_loop_inv (ts := [i64])
                            (fun (j, ()) m3 => ∃ rk3 : List (BitVec 64),
                              rk3.length = rp.length / 2 ∧ j.toNat ≤ i.toNat ∧
                              ((rk3.set j.toNat x).take n.toNat).Perm (rk2.take n.toNat) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                array (t := i32) h.work_stk1 ana ⋆
                                array64 h.repr rk3 ⋆ array (t := i32) h.wsort ws ⋆
                                array (t := i32) h.scratch_buf sb ⋆ R) m3)
                            (fun (j, ()) _ => j.toNat)
                            (fun Jj hJj => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hself : rk2.set i.toNat x = rk2 :=
                                    List.set_getElem_self hi_rk2
                                  exact ⟨rk2, hrk2, Nat.le_refl _, by rw [hself], hm2⟩)
                            (fun Jj (j, ()) m3 ⟨rk3, hrk3, hj_le, hpm3, hm3⟩ ihj => ?_)
                          rw [Blocks.get_here]; dsimp only
                          refine wp_join_group (ts := [])
                            (fun _ m4 => ∃ rk4 : List (BitVec 64),
                              rk4.length = rp.length / 2 ∧
                              ((rk4.set j.toNat x).take n.toNat).Perm (rk2.take n.toNat) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                array (t := i32) h.work_stk1 ana ⋆
                                array64 h.repr rk4 ⋆ array (t := i32) h.wsort ws ⋆
                                array (t := i32) h.scratch_buf sb ⋆ R) m4)
                            ?_ ?_
                          · intro _ _ m4 ⟨rk4, hrk4, hpm4, hm4⟩
                            rw [Blocks.get_here]
                            have hj_rk4 : j.toNat < rk4.length := by omega
                            sym =>
                              fsteps_nogrp
                              · ftactic => bv_omega
                              · ftactic =>
                                  refine ⟨rk4.set j.toNat x, by simp [hrk4], by bv_omega,
                                    by bv_omega, hpm4.trans hpm2, ?_⟩
                                  framecalc
                          · intro Jtail hJtail
                            sym =>
                              fsteps_nogrp
                              · ftactic => bv_omega
                              · ftactic =>
                                  have hj_pos : 0 < j.toNat := by bv_omega
                                  have hj1 : (j - 1 : BitVec 64).toNat = j.toNat - 1 := by bv_omega
                                  have hj8 : (j * 8#64).toNat / 8 = j.toNat := by bv_omega
                                  have hjm1_8 : ((j - 1 : BitVec 64) * 8#64).toNat / 8 =
                                      j.toNat - 1 := by bv_omega
                                  have hjm1_rk3 : j.toNat - 1 < rk3.length := by omega
                                  have hj_rk3 : j.toNat < rk3.length := by omega
                                  let rk3' := rk3.set j.toNat (rk3[j.toNat - 1]'hjm1_rk3)
                                  have hrk3' : rk3'.length = rp.length / 2 := by simp [rk3', hrk3]
                                  have hsw := ins_step_swap_eq rk3 hj_pos hj_rk3 x
                                  have hpm_step :
                                      ((rk3'.set (j - 1 : BitVec 64).toNat x).take n.toNat).Perm
                                        (rk2.take n.toNat) := by
                                    rw [hj1]; dsimp only [rk3']; rw [hsw]
                                    exact (list_take_set_perm_swap (rk3.set j.toNat x)
                                      (by omega) (by omega)
                                      (by simp [hrk3]; omega)).trans hpm3
                                  refine ⟨rk3', hrk3', by bv_omega, hpm_step, ?_⟩
                                  dsimp only [rk3']; simp only [hj8, hjm1_8] at *; framecalc
                              · ftactic => exact ⟨rk3, hrk3, hpm3, hm3⟩
                              · ftactic => exact ⟨rk3, hrk3, hpm3, hm3⟩
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_loop_inv (ts := [i64])
                            (fun (k, ()) m3 => ∃ ana3 : List (BitVec 32),
                              ana3.length = ana.length ∧ k.toNat ≤ n.toNat ∧
                              (∀ j < k.toNat,
                                ana3[j]? = some ((rk2[j]?.getD 0#64).setWidth 32)) ∧
                              (∀ j, k.toNat ≤ j → ana3[j]? = ana[j]?) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                array (t := i32) h.work_stk1 ana3 ⋆
                                array64 h.repr rk2 ⋆ array (t := i32) h.wsort ws ⋆
                                array (t := i32) h.scratch_buf sb ⋆ R) m3)
                            (fun (k, ()) _ => n.toNat - k.toNat)
                            (fun Jc hJc => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨ana, rfl, Nat.zero_le _, fun _ hj => by simp at hj,
                                    fun _ _ => rfl, hm2⟩)
                            (fun Jc (k, ()) m3 ⟨ana3, hana3, hk_le, hcp3, htl3, hm3⟩ ihc => ?_)
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                have hk_lt : k.toNat < n.toNat := by bv_omega
                                have hk_rk2 : k.toNat < rk2.length := by omega
                                have hk_ana3 : k.toNat < ana3.length := by omega
                                have hkp1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by bv_omega
                                have hk4 : (k * 4#64).toNat / 4 = k.toNat := by bv_omega
                                have hk8 : (k * 8#64).toNat / 8 = k.toNat := by bv_omega
                                refine ⟨ana3.set k.toNat ((rk2[k.toNat]'hk_rk2).setWidth 32),
                                  by simp [hana3], by bv_omega,
                                  by rw [hkp1]; exact copy_ana_step hk_rk2 hk_ana3 hcp3,
                                  fun j hj => by
                                    rw [List.getElem?_set_ne (by bv_omega)]
                                    exact htl3 j (by bv_omega),
                                  ?_⟩
                                simp only [hk4, hk8] at *; framecalc
                            · ftactic =>
                                have hkeq : k.toNat = n.toNat := by bv_omega
                                rw [hkeq] at hcp3 htl3
                                obtain ⟨hpm_end, hcov_end⟩ := ana_copy_perm_cov ana ana3 rk1 rk2
                                  hn_ana hana3 (by omega) (by omega) hpk1 hpm2 hcp3 hcov0
                                rw [array64_eq_array32_unpack h.repr rk2 (by omega)] at hm3
                                exact hQ ana3 (unpackPairs32 rk2) ws sb m3
                                  ⟨hana3, by rw [unpackPairs32_length, hrk2]; have := hok.rp_even
                                             omega,
                                   rfl, rfl, hpm_end, htl3, hcov_end⟩ hm3

private theorem sort_ana_heap_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {qs ana rp ws sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSift : Γ.Has "kissat_bump_queue_sift" bumpQueueSiftSpec)
    (hok : SortBumpQueuePre h qs ana rp ws sb n)
    (hn_ge24 : 24 ≤ n.toNat) (hcap : h.scratch_cap.toNat < 512)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
      array (t := i32) h.scratch_buf sb ⋆ R) m)
    (hQ : ∀ ana' rp' ws' sb' m', SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
        array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.scratch_buf sb' ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_sort_bump_queue_body (hp, n, ()) m Q X := by
  have hn_cv := hok.n_le_cv
  have hcv_qs := hok.cv_le_qs
  have hn_ana := hok.n_le_ana
  have hqs_lt := hok.qs_lt
  have hana_lt := hok.ana_lt
  have hcov0 := hok.cov
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (start, ()) m1 => ∃ ana1 : List (BitVec 32),
          ana1.length = ana.length ∧ start.toNat ≤ n.toNat ∧
          (ana1.take n.toNat).Perm (ana.take n.toNat) ∧
          (∀ k, n.toNat ≤ k → ana1[k]? = ana[k]?) ∧
          (∀ k < n.toNat, (ana1[k]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana1 ⋆
            array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R) m1)
        (fun (start, ()) _ => start.toNat)
        (fun Jb hJb => by
          sym =>
            fsteps_nogrp
            ftactic =>
              have hshr : (n >>> 1 : BitVec 64).toNat ≤ n.toNat := by bv_omega
              exact ⟨ana, rfl, hshr, List.Perm.refl _, fun _ _ => rfl, hcov0, hm⟩)
        (fun Jb (start, ()) m1 ⟨ana1, hana1, hst_le, hpm1, htl1, hcov1, hm1⟩ ihb => ?_)
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hst_pos : 0 < start.toNat := by bv_omega
            have hsm1 : (start - 1 : BitVec 64).toNat = start.toNat - 1 := by bv_omega
            c0_hcall hSift
            refine ⟨qs, ana1,
              Eq (h.At hp) ⋆ array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
                array (t := i32) h.scratch_buf sb ⋆ R,
              ⟨hcv_qs, by bv_omega, by omega, by omega, hcov1⟩,
              by framecalc, fun ana2 m2 ⟨hlen2, hpm2, htl2, hcov2⟩ hm2' => ?_⟩
            sym =>
              fsteps_nogrp
              · ftactic => bv_omega
              · ftactic =>
                  refine ⟨ana2, hlen2.trans hana1, by bv_omega, hpm2.trans hpm1,
                    fun k hk => (htl2 k hk).trans (htl1 k hk), hcov2, ?_⟩
                  framecalc
        · ftactic =>
            have hnm1 : (n - 1#64).toNat = n.toNat - 1 := by bv_omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (endv, ()) m2 => ∃ ana2 : List (BitVec 32),
                    ana2.length = ana.length ∧ endv.toNat < n.toNat ∧
                    (ana2.take n.toNat).Perm (ana.take n.toNat) ∧
                    (∀ k, n.toNat ≤ k → ana2[k]? = ana[k]?) ∧
                    (∀ k < n.toNat, (ana2[k]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                      array (t := i32) h.work_stk1 ana2 ⋆
                      array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
                      array (t := i32) h.scratch_buf sb ⋆ R) m2)
                  (fun (endv, ()) _ => endv.toNat)
                  (fun Je hJe => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨ana1, hana1, by bv_omega, hpm1, htl1, hcov1, hm1⟩)
                  (fun Je (endv, ()) m2 ⟨ana2, hana2, he_lt, hpm2, htl2, hcov2, hm2⟩ ihe => ?_)
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have he_pos : 0 < endv.toNat := by bv_omega
                      have hem1 : (endv - 1 : BitVec 64).toNat = endv.toNat - 1 := by bv_omega
                      have he4 : (endv * 4#64).toNat / 4 = endv.toNat := by bv_omega
                      have h0_ana2 : 0 < ana2.length := by omega
                      have he_ana2 : endv.toNat < ana2.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let ana2' := listSwap ana2 0 endv.toNat h0_ana2 he_ana2
                          have hana2'_len : ana2'.length = ana.length := by
                            rw [listSwap_length, hana2]
                          have hpm2' : (ana2'.take n.toNat).Perm (ana.take n.toNat) :=
                            (list_take_set_perm_swap ana2 (by omega) he_lt (by omega)).trans hpm2
                          have htl2' : ∀ k, n.toNat ≤ k → ana2'[k]? = ana[k]? := by
                            intro k hk
                            rw [listSwap_getElem_ge ana2 0 endv.toNat k h0_ana2 he_ana2
                              (by omega) (by omega)]
                            exact htl2 k hk
                          have hcov2' := listSwap_cov (by omega : 0 < n.toNat) he_lt
                            (by omega) hcov2
                          c0_hcall hSift
                          refine ⟨qs, ana2',
                            Eq (h.At hp) ⋆ array (t := i32) h.repr rp ⋆
                              array (t := i32) h.wsort ws ⋆
                              array (t := i32) h.scratch_buf sb ⋆ R,
                            ⟨hcv_qs, by simp, by omega, by omega,
                             fun k hk => hcov2' k (by omega)⟩,
                            by dsimp only [ana2', listSwap]; simp only [he4] at *; framecalc,
                            fun ana3 m3 ⟨hlen3, hpm3, htl3, hcov3⟩ hm3' => ?_⟩
                          have hpm_n : (ana3.take n.toNat).Perm (ana2'.take n.toNat) :=
                            list_perm_take_split ana2' ana3 (by omega : endv.toNat ≤ n.toNat)
                              hpm3 htl3
                          have hcov3' : ∀ k < n.toNat,
                              (ana3[k]?.getD 0#32).toNat < h.cur_vars.toNat := by
                            intro k hk
                            by_cases hke : k < endv.toNat
                            · exact hcov3 k hke
                            · have h1 := hcov2' k hk; rwa [← htl3 k (by omega)] at h1
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                refine ⟨ana3, hlen3.trans hana2'_len, by bv_omega,
                                  hpm_n.trans hpm2',
                                  fun k hk => (htl3 k (by omega)).trans (htl2' k hk), hcov3', ?_⟩
                                framecalc
                  · ftactic =>
                      exact hQ ana2 rp ws sb m2
                        ⟨hana2, rfl, rfl, rfl, hpm2, htl2, hcov2⟩ hm2

/-- WP soundness proof for `kissat_sort_bump_queue` against `sortBumpQueueSpec`. -/
public theorem kissat_sort_bump_queue_wp (Γ : Env)
    (hSift : Γ.Has "kissat_bump_queue_sift" bumpQueueSiftSpec) :
    ∀ a m Q X, sortBumpQueueSpec a m Q X →
      Func.wp Γ kissat_sort_bump_queue_body a m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨h, qs, ana, rp, ws, sb, R, hok, hm, hQ⟩
  by_cases hn1 : n.toNat ≤ 1
  · unfold Func.wp kissat_sort_bump_queue_body
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hQ ana rp ws sb m ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, fun _ _ => rfl, hok.cov⟩ hm
  · by_cases hn24 : n.toNat < 24
    · exact sort_ana_ins_wp hok (by omega) hn24 hm hQ
    · by_cases hcap : 512 ≤ h.scratch_cap.toNat
      · exact sort_ana_radix_wp hok (by omega) hcap hm hQ
      · exact sort_ana_heap_wp hSift hok (by omega) (by omega) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Bump