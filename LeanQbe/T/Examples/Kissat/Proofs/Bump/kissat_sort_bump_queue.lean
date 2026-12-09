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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_sort_bump_queue` (`Proofs.Bump.kissat_sort_bump_queue`)

Insertion sort (`n < 24`), radix sort (via `sort_ana_radix_wp`), and heapsort fallback
(calling `bumpQueueSiftSpec`), via `Proofs.Lib.RadixSortLemmas`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

private abbrev InsMem (hp : BitVec 64) (h : FullHdr) (qs ana : List (BitVec 32))
    (rk : List (BitVec 64)) (ws sb : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
    array64 h.repr rk ⋆ array (t := i32) h.wsort ws ⋆ array (t := i32) h.scratch_buf sb ⋆ R

private theorem im_rk {hp : BitVec 64} {h : FullHdr} {qs ana ws sb : List (BitVec 32)}
    {rk : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : InsMem hp h qs ana rk ws sb R m) :
    (array64 h.repr rk ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
      array (t := i32) h.work_stk1 ana ⋆ array (t := i32) h.wsort ws ⋆
      array (t := i32) h.scratch_buf sb ⋆ R)) m := by
  dsimp only [InsMem] at hm; framecalc using hm

private theorem im_of_rk {hp : BitVec 64} {h : FullHdr} {qs ana ws sb : List (BitVec 32)}
    {rk : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 h.repr rk ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
      array (t := i32) h.work_stk1 ana ⋆ array (t := i32) h.wsort ws ⋆
      array (t := i32) h.scratch_buf sb ⋆ R)) m) :
    InsMem hp h qs ana rk ws sb R m := by
  dsimp only [InsMem]; framecalc using hm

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
  have hn_cv := hok.n_le_cv; have hcv_qs := hok.cv_le_qs; have hn_ana := hok.n_le_ana
  have hrp_lt := hok.rp_lt; have hcov0 := hok.cov
  let rk0 := packPairs64 rp
  have hrk0_len : rk0.length = rp.length / 2 := packPairs64_length rp
  have hn_rk0 : n.toNat ≤ rk0.length := by have := hok.n2_le_rp; omega
  rw [array32_eq_array64_pack h.repr rp hok.rp_even (by omega)] at hm
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 64))
        (·.1) (fun (i, _) => n.toNat - i.toNat)
        (fun (i, rk1) m1 => rk1.length = rp.length / 2 ∧ i.toNat ≤ n.toNat ∧
          (∀ k < i.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) ∧
          InsMem hp h qs ana rk1 ws sb R m1)
        (fun _ hJp => by
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact hJp (0#64, rk0) m
            ⟨hrk0_len, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩)
        fun _ ⟨i, rk1⟩ m1 ⟨hrk1, hi_le, hpk1, hm1⟩ ihp => ?_
      rw [Blocks.get_here]; dsimp only
      refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
      · have hi_ana : i.toNat < ana.length := Nat.lt_of_lt_of_le hi_lt hn_ana
        have hi_rk1 : i.toNat < rk1.length := hrk1 ▸ (hrk0_len ▸ Nat.lt_of_lt_of_le hi_lt hn_rk0)
        have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
        have hm1_ana : (array (t := i32) h.work_stk1 ana ⋆ (Eq (h.At hp) ⋆
            array (t := i32) h.q_stamp qs ⋆ array64 h.repr rk1 ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R)) m1 := by
          dsimp only [InsMem] at hm1; framecalc using hm1
        have hm1_qs : (array (t := i32) h.q_stamp qs ⋆ (Eq (h.At hp) ⋆
            array (t := i32) h.work_stk1 ana ⋆ array64 h.repr rk1 ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R)) m1 := by
          dsimp only [InsMem] at hm1; framecalc using hm1
        refine bv_load_u32 hm1_ana hi_ana <| bv_tarjan_join _ hm1_qs hcv_qs _ fun q => ?_
        refine rdx_addr_u64 <| rdx_zext_32_64 <| rdx_sext_32_64 ?_
        rw [wp_let_shl_eq, ite_eq_right (by decide)]
        refine rdx_zext_32_64 ?_; rw [wp_let_or_eq]; dsimp only [lift2, Arg.val]
        have hsh32 : ((32 : BitVec 32).signExtend 64).toNat % 64 = 32 := rfl
        refine rdx_store_at_u64 (im_rk hm1) hi_rk1 fun m2 hm2 => ?_
        dsimp only [Arg.val] at hm2; rw [hsh32] at hm2
        rw [wp_let_add_eq, wp_jump]
        exact ihp (i + 1#64, rk1.set i.toNat (packPair64 (ana[i.toNat]'hi_ana) q)) m2
          (by dsimp only; rw [hip1]; pruned_omega)
          ⟨by rw [List.length_set, hrk1], by rw [hip1]; pruned_omega,
           by rw [hip1]; exact pack_rk_step hi_ana hi_rk1 q hpk1, im_of_rk hm2⟩
      · have hneq : i.toNat = n.toNat := Nat.le_antisymm hi_le hi_ge
        rw [hneq] at hpk1
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 64))
          (·.1) (fun (i2, _) => n.toNat - i2.toNat)
          (fun (i2, rk2) m2 => rk2.length = rp.length / 2 ∧ 1 ≤ i2.toNat ∧ i2.toNat ≤ n.toNat ∧
            (rk2.take n.toNat).Perm (rk1.take n.toNat) ∧ InsMem hp h qs ana rk2 ws sb R m2)
          (fun _ hJi => by
            rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJi (1#64, rk1) m1 ⟨hrk1, by decide, by pruned_omega, .refl _, hm1⟩)
          fun _ ⟨i2, rk2⟩ m2 ⟨hrk2, hi1, hi_le2, hpm2, hm2⟩ ihi => ?_
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_ult (fun hi_lt2 => ?_) (fun _ => ?_)
        · have hi_rk2 : i2.toNat < rk2.length :=
            hrk2 ▸ (hrk0_len ▸ Nat.lt_of_lt_of_le hi_lt2 hn_rk0)
          have hip1 : (i2 + 1#64).toNat = i2.toNat + 1 := by bv_arith
          let x := rk2[i2.toNat]'hi_rk2
          refine rdx_load_u64 (im_rk hm2) hi_rk2 <| rdx_sext_32_64 ?_
          rw [wp_let_lshr_eq, ite_eq_right (by decide)]
          refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 64))
            (·.1) (fun (j, _) => j.toNat)
            (fun (j, rk3) m3 => rk3.length = rp.length / 2 ∧ j.toNat ≤ i2.toNat ∧
              ((rk3.set j.toNat x).take n.toNat).Perm (rk2.take n.toNat) ∧
              InsMem hp h qs ana rk3 ws sb R m3)
            (fun _ hJj => by
              rw [wp_jump]
              have hself : rk2.set i2.toNat x = rk2 := List.set_getElem_self hi_rk2
              exact hJj (i2, rk2) m2 ⟨hrk2, Nat.le_refl _, by rw [hself], hm2⟩)
            fun _ ⟨j, rk3⟩ m3 ⟨hrk3, hj_le, hpm3, hm3⟩ ihj => ?_
          rw [Blocks.get_here]; dsimp only
          refine wp_join_group (ts := [])
            (fun _ m4 => ∃ rk4 : List (BitVec 64), rk4.length = rp.length / 2 ∧
              ((rk4.set j.toNat x).take n.toNat).Perm (rk2.take n.toNat) ∧
              InsMem hp h qs ana rk4 ws sb R m4) ?_ ?_
          · rintro _ ⟨⟩ m4 ⟨rk4, hrk4, hpm4, hm4⟩
            rw [Blocks.get_here]
            have hj_rk4 : j.toNat < rk4.length :=
              hrk4 ▸ (hrk0_len ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hj_le hi_lt2) hn_rk0)
            refine rdx_store_u64 (im_rk hm4) hj_rk4 fun m5 hm5 => ?_
            rw [wp_let_add_eq, wp_jump]
            exact ihi (i2 + 1#64, rk4.set j.toNat x) m5
              (by dsimp only; rw [hip1]; pruned_omega)
              ⟨by rw [List.length_set, hrk4], by rw [hip1]; pruned_omega,
               by rw [hip1]; pruned_omega, hpm4.trans hpm2, im_of_rk hm5⟩
          · intro Jtail hJtail
            have hbrk : wp (rs := []) Γ Q X (.jump Jtail ()) m3 := by
              rw [wp_jump]; exact hJtail () m3 ⟨rk3, hrk3, hpm3, hm3⟩
            refine bv_jnz_ugt0 (fun hj_pos => ?_) hbrk
            have hj1 : (j - 1#64).toNat = j.toNat - 1 := by bv_arith
            have hj_rk3 : j.toNat < rk3.length :=
              hrk3 ▸ (hrk0_len ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hj_le hi_lt2) hn_rk0)
            have hjm1_rk3 : (j - 1#64).toNat < rk3.length := by rw [hj1]; pruned_omega
            refine bv_sub_u64 <| rdx_load_u64 (im_rk hm3) hjm1_rk3 <| rdx_sext_32_64 ?_
            rw [wp_let_lshr_eq, ite_eq_right (by decide)]
            refine rdx_jnz_ugt (fun _ => ?_) (fun _ => hbrk)
            refine rdx_addr_u64 <| bv_sub_u64 <| rdx_load_u64 (im_rk hm3) hjm1_rk3 <|
              rdx_store_at_u64 (im_rk hm3) hj_rk3 fun m4 hm4 => ?_
            dsimp only [Arg.val] at hm4
            let rk3' := rk3.set j.toNat (rk3[(j - 1#64).toNat]'hjm1_rk3)
            have hpm_step : ((rk3'.set (j - 1#64).toNat x).take n.toNat).Perm
                (rk2.take n.toNat) := by
              have hsw := ins_step_swap_eq rk3 hj_pos hj_rk3 x
              have heq : rk3' = rk3.set j.toNat (rk3[j.toNat - 1]'(hj1 ▸ hjm1_rk3)) := by
                dsimp only [rk3']; congr 2
              rw [hj1, heq, hsw]
              exact (list_take_set_perm_swap (rk3.set j.toNat x) (by pruned_omega)
                (Nat.lt_of_le_of_lt hj_le hi_lt2)
                (by rw [List.length_set]; exact hrk3 ▸ (hrk0_len ▸ hn_rk0))).trans hpm3
            rw [wp_let_sub_eq, wp_jump]
            exact ihj (j - 1#64, rk3') m4 (by dsimp only; rw [hj1]; pruned_omega)
              ⟨by simp [rk3', hrk3], by rw [hj1]; pruned_omega, hpm_step, im_of_rk hm4⟩
        · have hm2_cp : (array (t := i32) h.work_stk1 ana ⋆ array64 h.repr rk2 ⋆
              (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.wsort ws ⋆
                array (t := i32) h.scratch_buf sb ⋆ R)) m2 := by
            dsimp only [InsMem] at hm2; framecalc using hm2
          refine rdx_copy_trunc64_to_32_wp hn_ana (hrk2 ▸ (hrk0_len ▸ hn_rk0)) hm2_cp
            fun _ ana3 m3 _ hana3 hcp3 htl3 hm3 => ?_
          rw [wp_ret]
          obtain ⟨hpm_end, hcov_end⟩ := ana_copy_perm_cov ana ana3 rk1 rk2 hn_ana hana3
            (hrk1 ▸ (hrk0_len ▸ hn_rk0)) (hrk2.trans hrk1.symm) hpk1 hpm2 hcp3 hcov0
          have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
              array (t := i32) h.work_stk1 ana3 ⋆ array64 h.repr rk2 ⋆
              array (t := i32) h.wsort ws ⋆ array (t := i32) h.scratch_buf sb ⋆ R) m3 := by
            framecalc using hm3
          rw [array64_eq_array32_unpack h.repr rk2 (by omega)] at hm3'
          exact hQ ana3 (unpackPairs32 rk2) ws sb m3
            ⟨hana3, by rw [unpackPairs32_length, hrk2]; have := hok.rp_even; omega,
             rfl, rfl, hpm_end, htl3, hcov_end⟩ hm3'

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
  have hn_cv := hok.n_le_cv; have hcv_qs := hok.cv_le_qs; have hn_ana := hok.n_le_ana
  have hqs_lt := hok.qs_lt; have hana_lt := hok.ana_lt; have hcov0 := hok.cov
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
        (·.1) (fun (start, _) => start.toNat)
        (fun (start, ana1) m1 => ana1.length = ana.length ∧ start.toNat ≤ n.toNat ∧
          (ana1.take n.toNat).Perm (ana.take n.toNat) ∧
          (∀ k, n.toNat ≤ k → ana1[k]? = ana[k]?) ∧
          (∀ k < n.toNat, (ana1[k]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana1 ⋆
            array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R) m1)
        (fun _ hJb => by
          rw [wp_jump]; dsimp only [vals, Arg.val]
          have hshr : (n >>> (1 : Nat)).toNat ≤ n.toNat := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
          exact hJb (n >>> (1 : Nat), ana) m ⟨rfl, hshr, .refl _, fun _ _ => rfl, hcov0, hm⟩)
        fun _ ⟨start, ana1⟩ m1 ⟨hana1, hst_le, hpm1, htl1, hcov1, hm1⟩ ihb => ?_
      rw [Blocks.get_here]; dsimp only
      refine bv_jnz_ugt0 (fun hst_pos => ?_) ?_
      · have hsm1 : (start - 1#64).toNat = start.toNat - 1 := by bv_arith
        refine bv_sub_u64 ?_
        refine wp_call_of_spec _ _ (hSift _ m1 _ X ?_)
        dsimp only [bumpQueueSiftSpec, vals, Arg.val]
        refine ⟨qs, ana1, Eq (h.At hp) ⋆ array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
            array (t := i32) h.scratch_buf sb ⋆ R,
          ⟨hcv_qs, by rw [bv_OfNat_eq 64 1, hsm1]; pruned_omega, hana1 ▸ hn_ana,
           Nat.lt_of_le_of_lt hn_ana hana_lt, hcov1⟩,
          by framecalc using hm1, fun ana2 m2 ⟨hlen2, hpm2, htl2, hcov2⟩ hm2' => ?_⟩
        rw [wp_jump]
        exact ihb (start - 1#64, ana2) m2 (by dsimp only; rw [hsm1]; pruned_omega)
          ⟨hlen2.trans hana1, by rw [hsm1]; pruned_omega, hpm2.trans hpm1,
           fun k hk => (htl2 k hk).trans (htl1 k hk), hcov2, by framecalc using hm2'⟩
      · have hnm1 : (n - 1#64).toNat = n.toNat - 1 := by bv_arith
        refine bv_sub_u64 ?_
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
          (·.1) (fun (endv, _) => endv.toNat)
          (fun (endv, ana2) m2 => ana2.length = ana.length ∧ endv.toNat < n.toNat ∧
            (ana2.take n.toNat).Perm (ana.take n.toNat) ∧
            (∀ k, n.toNat ≤ k → ana2[k]? = ana[k]?) ∧
            (∀ k < n.toNat, (ana2[k]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana2 ⋆
              array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
              array (t := i32) h.scratch_buf sb ⋆ R) m2)
          (fun _ hJe => by
            rw [wp_jump]
            exact hJe (n - 1#64, ana1) m1
              ⟨hana1, by rw [hnm1]; pruned_omega, hpm1, htl1, hcov1, hm1⟩)
          fun _ ⟨endv, ana2⟩ m2 ⟨hana2, he_lt, hpm2, htl2, hcov2, hm2⟩ ihe => ?_
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_ugt0 (fun he_pos => ?_)
          (by rw [wp_ret]; exact hQ ana2 rp ws sb m2 ⟨hana2, rfl, rfl, rfl, hpm2, htl2, hcov2⟩ hm2)
        have hem1 : (endv - 1#64).toNat = endv.toNat - 1 := by bv_arith
        have h0_ana2 : 0 < ana2.length := by pruned_omega
        have he_ana2 : endv.toNat < ana2.length := by pruned_omega
        have hm2_a : (array (t := i32) h.work_stk1 ana2 ⋆ (Eq (h.At hp) ⋆
            array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.repr rp ⋆
            array (t := i32) h.wsort ws ⋆ array (t := i32) h.scratch_buf sb ⋆ R)) m2 := by
          framecalc using hm2
        refine rdx_swap0_u32 hm2_a h0_ana2 he_ana2 fun m2' hm2' => ?_
        let ana2' := listSwap ana2 0 endv.toNat h0_ana2 he_ana2
        have hana2'_len : ana2'.length = ana.length := (listSwap_length _ _ _ _ _).trans hana2
        have hpm2' : (ana2'.take n.toNat).Perm (ana.take n.toNat) :=
          (list_take_set_perm_swap ana2 (by pruned_omega) he_lt (hana2 ▸ hn_ana)).trans hpm2
        have htl2' : ∀ k, n.toNat ≤ k → ana2'[k]? = ana[k]? := fun k hk => by
          rw [listSwap_getElem_ge ana2 0 endv.toNat k h0_ana2 he_ana2
            (by pruned_omega) (by pruned_omega)]
          exact htl2 k hk
        have hcov2' := listSwap_cov (by pruned_omega : 0 < n.toNat) he_lt (hana2 ▸ hn_ana) hcov2
        refine wp_call_of_spec _ _ (hSift _ m2' _ X ?_)
        dsimp only [bumpQueueSiftSpec, vals, Arg.val]
        refine ⟨qs, ana2', Eq (h.At hp) ⋆ array (t := i32) h.repr rp ⋆
            array (t := i32) h.wsort ws ⋆ array (t := i32) h.scratch_buf sb ⋆ R,
          ⟨hcv_qs, Nat.zero_le _, by rw [hana2'_len]; pruned_omega,
           Nat.lt_trans he_lt (Nat.lt_of_le_of_lt hn_ana hana_lt),
           fun k hk => hcov2' k (Nat.lt_trans hk he_lt)⟩,
          by dsimp only [ana2', listSwap]; framecalc using hm2',
          fun ana3 m3 ⟨hlen3, hpm3, htl3, hcov3⟩ hm3' => ?_⟩
        have hpm_n : (ana3.take n.toNat).Perm (ana2'.take n.toNat) :=
          list_perm_take_split ana2' ana3 (Nat.le_of_lt he_lt) hpm3 htl3
        have hcov3' : ∀ k < n.toNat, (ana3[k]?.getD 0#32).toNat < h.cur_vars.toNat := fun k hk => by
          by_cases hke : k < endv.toNat
          · exact hcov3 k hke
          · have h1 := hcov2' k hk; rwa [← htl3 k (Nat.le_of_not_lt hke)] at h1
        rw [wp_let_sub_eq, wp_jump]
        exact ihe (endv - 1#64, ana3) m3 (by dsimp only; rw [hem1]; pruned_omega)
          ⟨hlen3.trans hana2'_len, by rw [hem1]; pruned_omega, hpm_n.trans hpm2',
           fun k hk => (htl3 k (Nat.le_trans (Nat.le_of_lt he_lt) hk)).trans (htl2' k hk),
           hcov3', by framecalc using hm3'⟩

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
        exact hQ ana rp ws sb m ⟨rfl, rfl, rfl, rfl, .refl _, fun _ _ => rfl, hok.cov⟩ hm
  · by_cases hn24 : n.toNat < 24
    · exact sort_ana_ins_wp hok (by pruned_omega) hn24 hm hQ
    · by_cases hcap : 512 ≤ h.scratch_cap.toNat
      · exact sort_ana_radix_wp hok (by pruned_omega) hcap hm hQ
      · exact sort_ana_heap_wp hSift hok (by pruned_omega) (by pruned_omega) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Bump
