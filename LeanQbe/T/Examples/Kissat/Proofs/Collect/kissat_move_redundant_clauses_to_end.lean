/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_move_redundant_clauses_to_end`
(`Proofs.Collect.kissat_move_redundant_clauses_to_end`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

private theorem me_add_m4 {a b : Nat} (h : a + b < 2 ^ 29) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 4#64).toNat / 4 = a + b := by
  rw [← BitVec.ofNat_add (n := 64) a b]
  have hn : (BitVec.ofNat 64 (a + b)).toNat = a + b := Common.bv64_ofNat_toNat (Nat.lt_trans h
      (by decide))
  rw [bv64_mul4_div4 (by rw [hn]; pruned_omega), hn]

private def MoveEndArFrame (h : FullHdr) (hp : BitVec 64) (scr rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.reason rsns ⋆ R

private theorem moveEnd_box_ar {h : FullHdr} {hp : BitVec 64}
    {ar scr rsns : List (BitVec 32)} {vals : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns ⋆ R) m) :
    (array (t := i32) h.arena ar ⋆ MoveEndArFrame h hp scr rsns vals R) m := by
  unfold MoveEndArFrame; framecalc using hm

private theorem moveEnd_unbox_ar {h : FullHdr} {hp : BitVec 64}
    {ar scr rsns : List (BitVec 32)} {vals : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena ar ⋆ MoveEndArFrame h hp scr rsns vals R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns ⋆ R) m := by
  unfold MoveEndArFrame at hm; framecalc using hm

private c0_subexpr! moveEndCountSub from kissat_move_redundant_clauses_to_end_body at [to_group]
private c0_subexpr_slice! moveEndCountSlice from moveEndCountSub at []
  cut [K at [body 0, to_jnz, jnzF]]
private c0_subexpr_slice! moveEndFbSlice from kissat_move_redundant_clauses_to_end_body at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [K at [body 0, to_jnz, jnzF]]

private theorem end_buf_post_to_end_post {h : FullHdr}
    {ar arPre arOut arTail scr scr' scrOut rsns rsns' : List (BitVec 32)} {vals : List (BitVec 8)}
    {fr dst mid rw0 : Nat}
    (_hfr_dst : fr < dst) (hdst_cap : dst ≤ h.arena_cap.toNat)
    (har_len : ar.length = h.arena_cap.toNat)
    (harPre_def : arPre = ar.take dst) (harTail_len : arTail.length = h.arena_cap.toNat - dst)
    (hbuf_post : MoveBufPost h arPre scr rsns arOut scr' rsns' vals fr mid dst)
    (hscrOut_len : scrOut.length = h.scratch_cap.toNat)
    (hmv_orig : MoveRangeChain ar fr dst rw0) :
    MoveEndPost h ar (arOut ++ arTail) scrOut rsns rsns' vals fr dst (dst - mid) := by
  obtain ⟨harOut_len, _, hrsnsOut_len, _hfr_mid, hmid_dst, hpre_out, hmv_irred, hmv_red,
    hblk, hrsn⟩ := hbuf_post
  let ar' := arOut ++ arTail
  have har_eq : ∀ i, i < dst → ar'[i]? = arOut[i]? := fun i hi =>
    List.getElem?_append_left (by omega)
  have hpre_eq : ∀ i, i < dst → arPre[i]? = ar[i]? := fun i hi => by
    rw [harPre_def, List.getElem?_take_of_lt hi]
  have hmv_pre_orig : MoveRangeChain arPre fr dst rw0 :=
    moveRangeChain_congr hmv_orig (fun i _ hi => hpre_eq i hi)
  have hmv_irred' : MoveRangeChain ar' fr mid 0 :=
    moveRangeChain_congr hmv_irred (fun i _ hi => har_eq i (by omega))
  have hmv_red' : MoveRangeChain ar' mid dst (dst - mid) :=
    moveRangeChain_congr hmv_red (fun i _ hi => har_eq i hi)
  have hmv_full : MoveRangeChain ar' fr dst (dst - mid) := by
    simpa only [Nat.zero_add] using moveRangeChain_append hmv_irred' hmv_red'
  refine ⟨by rw [List.length_append, harOut_len, harTail_len]; omega, hscrOut_len, hrsnsOut_len,
    fun i hi => by rw [har_eq i (by omega), hpre_out i hi, hpre_eq i (by omega)],
    hmv_full, fun r hr => ?_, fun v hv => ?_⟩
  · have hr_fit := (refInChain_of_moveRangeChain hmv_full hr).2.2.2
    have hr_b := refInChain_bounds hr
    have hsplit : RefInChain arOut fr mid r ∨ RefInChain arOut mid dst r := by
      rcases refInChain_split hmv_irred' hr with h1 | h2
      · exact Or.inl (refInChain_congr h1 (fun i _ hi => (har_eq i (by omega)).symm))
      · exact Or.inr (refInChain_congr h2 (fun i _ hi => (har_eq i hi).symm))
    obtain ⟨h0, src, hsrc, h2, h1, hsz_s, hcp_s⟩ := hblk r hsplit
    have hsrc_fit := (refInChain_of_moveRangeChain hmv_pre_orig hsrc).2.2.2
    have har_r2 := har_eq (r + 2) (by omega)
    have hpre_s2 := hpre_eq (src + 2) (by omega)
    have hfit_out : r + 3 + (arOut[r + 2]?.getD 0#32).toNat ≤ dst := by
      rw [← har_r2]; exact hr_fit
    refine ⟨by rw [har_eq r (by omega)]; exact h0, src,
      refInChain_congr hsrc (fun i _ hi => (hpre_eq i hi).symm),
      (by rcases hsplit with hr1 | hr2
          · exact Or.inr (by rw [har_eq (r + 1) (by omega),
              h1 (by have := (refInChain_bounds hr1).2; omega), hpre_eq (src + 1) (by omega)])
          · exact Or.inl (by rw [har_eq (r + 1) (by omega)]; exact h2 (refInChain_bounds hr2).1)),
      by rw [har_r2, ← hsz_s, hpre_s2], fun j hj => ?_⟩
    have hj' : j < (arOut[r + 2]?.getD 0#32).toNat := by rw [← hsz_s, hpre_s2]; exact hj
    rw [har_eq (r + 3 + j) (by omega), ← hpre_eq (src + 3 + j) (by omega)]
    exact hcp_s j hj'
  · dsimp only
    have h1 := hrsn v hv; dsimp only at h1
    by_cases hcond : MoveLiveRsn ar vals rsns fr dst v
    · have hr0_fit := (refInChain_of_moveRangeChain hmv_orig hcond.2.2.1).2.2.2
      have hcond_pre : MoveLiveRsn arPre vals rsns fr dst v := by
        refine ⟨hcond.1, hcond.2.1, refInChain_congr hcond.2.2.1 (fun i _ hi => hpre_eq i hi),
          by rw [hpre_eq _ hcond.2.1]; exact hcond.2.2.2.1, ?_⟩
        obtain ⟨j, hj, hlit, hval⟩ := hcond.2.2.2.2
        exact ⟨j, by rw [hpre_eq _ (by omega)]; exact hj,
          by rw [hpre_eq _ (by omega)]; exact hlit, by rw [hpre_eq _ (by omega)]; exact hval⟩
      rw [ite_eq_left hcond]; rw [ite_eq_left hcond_pre] at h1
      obtain ⟨ha, hb, hc, hd, he, hf⟩ := h1
      have hd' : RefInChain ar' fr dst (rsns'[v]?.getD 0xFFFFFFFF#32).toNat := by
        rcases hd with hd1 | hd2
        · exact refInChain_append_left hmid_dst
            (refInChain_congr hd1 (fun i _ hi => har_eq i (by omega)))
        · exact refInChain_append_right hmv_irred'
            (refInChain_congr hd2 (fun i _ hi => har_eq i hi))
      have hr'_fit := (refInChain_of_moveRangeChain hmv_full hd').2.2.2
      have har_r2 := har_eq ((rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 2) (by omega)
      have hpre_r02 := hpre_eq ((rsns[v]?.getD 0xFFFFFFFF#32).toNat + 2) (by omega)
      have hfit_out : (rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
          (arOut[(rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤ dst := by
        rw [← har_r2]; exact hr'_fit
      refine ⟨ha, hb, hc, hd', by rw [har_r2, he, hpre_r02], fun j hj => ?_⟩
      have hj_pre : j < (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat := by
        rw [hpre_r02]; exact hj
      have hj_out : j < (arOut[(rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat := by
        rw [he]; exact hj_pre
      rw [har_eq _ (by omega), ← hpre_eq _ (by omega)]; exact hf j hj_pre
    · have hcond_npre : ¬ MoveLiveRsn arPre vals rsns fr dst v := by
        intro hp; apply hcond
        have hr0_fit := (refInChain_of_moveRangeChain hmv_pre_orig hp.2.2.1).2.2.2
        refine ⟨hp.1, hp.2.1, refInChain_congr hp.2.2.1 (fun i _ hi => (hpre_eq i hi).symm),
          by rw [← hpre_eq _ hp.2.1]; exact hp.2.2.2.1, ?_⟩
        obtain ⟨j, hj, hlit, hval⟩ := hp.2.2.2.2
        exact ⟨j, by rw [← hpre_eq _ (by omega)]; exact hj,
          by rw [← hpre_eq _ (by omega)]; exact hlit, by rw [← hpre_eq _ (by omega)]; exact hval⟩
      rw [ite_eq_right hcond]; rw [ite_eq_right hcond_npre] at h1; exact h1

private theorem end_buf_fred_ok {h : FullHdr}
    {arPre arOut arTail scr scr' rsns rsns' : List (BitVec 32)} {vals : List (BitVec 8)}
    {fr dst mid : Nat} (hdst_lt : dst < 2 ^ 64)
    (hbuf_post : MoveBufPost h arPre scr rsns arOut scr' rsns' vals fr mid dst) :
    let fred' := if mid < dst then BitVec.ofNat 64 mid else 0xFFFFFFFF#64
    fred' = 0xFFFFFFFF#64 ∨ RefInChain (arOut ++ arTail) fr dst fred'.toNat := by
  obtain ⟨harOut_len, _, _, _, _, _, hmv_irred, hmv_red, _, _⟩ := hbuf_post
  let ar' := arOut ++ arTail
  have har_eq : ∀ i, i < dst → ar'[i]? = arOut[i]? := fun i hi =>
    List.getElem?_append_left (by omega)
  have hmv_irred' : MoveRangeChain ar' fr mid 0 :=
    moveRangeChain_congr hmv_irred (fun i _ hi => har_eq i (by omega))
  have hmv_red' : MoveRangeChain ar' mid dst (dst - mid) :=
    moveRangeChain_congr hmv_red (fun i _ hi => har_eq i hi)
  by_cases hlt : mid < dst
  · dsimp only; rw [ite_eq_left hlt]; right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt hdst_lt)]
    exact refInChain_append_right hmv_irred' (moveRangeChain_head_of_lt hmv_red' hlt)
  · dsimp only; rw [ite_eq_right hlt]; exact Or.inl rfl

private theorem count_inv_exit {ar : List (BitVec 32)} {fr dst rw0 p rwc : Nat}
    (hp_dst : p ≤ dst) (hnl : ¬ (p % 2 ^ 64 < dst)) (hdst_lt : dst < 2 ^ 64)
    (hrwc_le : rwc ≤ rw0)
    (hmv_pre : MoveRangeChain ar fr p rwc) (hmv_rem : MoveRangeChain ar p dst (rw0 - rwc)) :
    p = dst ∧ rwc = rw0 ∧ MoveRangeChain (ar.take dst) fr dst rw0 := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_dst hdst_lt)] at hnl
  have hp_eq : p = dst := by omega
  subst hp_eq
  have hrw_rem : rw0 - rwc = 0 := moveRangeChain_empty_rw hmv_rem
  have hrwc_eq : rwc = rw0 := by omega
  subst hrwc_eq
  exact ⟨rfl, rfl, moveRangeChain_congr hmv_pre fun _ _ hi => List.getElem?_take_of_lt hi⟩

private theorem moveEnd_count_wp {Γ : Env} {Q : Post []} {X : XPost}
    {first_red dst ar_ptr : BitVec 64} {ar : List (BitVec 32)} {rw0 : Nat}
    {R_ar : Mem 64 → Prop} {m : Mem 64}
    {K : Val i64 → Expr Val Cont []}
    (_hfr_dst : first_red.toNat < dst.toNat) (hdst_lt29 : dst.toNat < 2 ^ 29)
    (har_bd : dst.toNat ≤ ar.length) (hmv_orig : MoveRangeChain ar first_red.toNat dst.toNat rw0)
    (hm_ar : (array (t := i32) ar_ptr ar ⋆ R_ar) m)
    (hK : MoveRangeChain (ar.take dst.toNat) first_red.toNat dst.toNat rw0 →
      wp Γ Q X (K (BitVec.ofNat 64 rw0)) m) :
    wp Γ Q X (moveEndCountSlice first_red dst ar_ptr K) m := by
  have hrw0_le : rw0 ≤ dst.toNat - first_red.toNat := (moveRangeChain_le hmv_orig).2
  let CountInv : (Nat × Nat) → Mem 64 → Prop := fun (p, rwc) mC =>
    mC = m ∧ first_red.toNat ≤ p ∧ p ≤ dst.toNat ∧ rwc ≤ rw0 ∧
    MoveRangeChain ar first_red.toNat p rwc ∧ MoveRangeChain ar p dst.toNat (rw0 - rwc)
  refine wp_while_state
    (fun (p, rwc) => (BitVec.ofNat 64 p, BitVec.ofNat 64 rwc, ()))
    (fun (p, _) => dst.toNat - p) CountInv ?_ ?_
  · intro JL hLoop
    have hfr64 : BitVec.ofNat 64 first_red.toNat = first_red :=
      BitVec.eq_of_toNat_eq (Common.bv64_ofNat_toNat first_red.isLt)
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [← hfr64]
        exact hLoop (first_red.toNat, 0) m ⟨rfl, Nat.le_refl _, by omega, Nat.zero_le _,
          .empty, by simpa only [Nat.sub_zero] using hmv_orig⟩
  · intro JL ⟨p, rwc⟩ mL ⟨hmL_eq, hfr_p, hp_dst, hrwc_le, hmv_pre, hmv_rem⟩ hLoop
    subst mL
    rw [Blocks.get_here]; dsimp only
    have hp64 : (BitVec.ofNat 64 p).toNat = p := Common.bv64_ofNat_toNat (by pruned_omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p < dst.toNat := by bv_arith
          obtain ⟨rwRem, hclean_p, hsz3_p, hfit_p, hrw_step, hmv_rem'⟩ :=
            moveRangeChain_uncons hmv_rem hp_lt
          have hp0_lt : p < ar.length := by omega
          have hp2_lt : p + 2 < ar.length := by omega
          let hdr := ar[p]
          let sz := ar[p + 2]
          have hhdr_ar : ar[p]? = some hdr := List.getElem?_eq_getElem hp0_lt
          have hsz_ar : ar[p + 2]? = some sz := List.getElem?_eq_getElem hp2_lt
          have hfit : p + 3 + sz.toNat ≤ dst.toNat := by rwa [hsz_ar, Option.getD_some] at hfit_p
          have hp2_m4 := me_add_m4 (a := p) (b := 2) (by pruned_omega)
          have har_0 : ar[p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
              have : p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p := by pruned_omega
              omega) = hdr := by dsimp [hdr]; congr 1; pruned_omega
          have har_2 : ar[((BitVec.ofNat 64 p + 2#64) * 4#64).toNat / 4]'(by
              rw [hp2_m4]; exact hp2_lt) = sz := by dsimp [sz]; congr 1
          have hcl_sz : (3 + BitVec.setWidth 64 sz).toNat = 3 + sz.toNat :=
            bv64_add3_zext_toNat sz
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (fun rwc' => BitVec.ofNat 64 rwc')
                (fun rwc' mJ => mJ = m ∧
                  rwc' = rwc + (if (hdr &&& 0x00400000#32) ≠ 0#32 then 3 + sz.toNat else 0) ∧
                  rwc' ≤ rw0) ?_ ?_
              · intro _ rwc' mJ ⟨hmJ, hrwc', hrwc'_le⟩
                subst mJ
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [har_2]
                    have hp_next_64 : BitVec.ofNat 64 p + (3 + BitVec.setWidth 64 sz) =
                        BitVec.ofNat 64 (p + 3 + sz.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [bv64_add_toNat (by rw [hp64, hcl_sz]; pruned_omega), hp64, hcl_sz,
                        Common.bv64_ofNat_toNat (by pruned_omega)]; pruned_omega
                    rw [hp_next_64]
                    refine hLoop (p + 3 + sz.toNat, rwc') m (by dsimp only; omega)
                      ⟨rfl, by omega, by omega, hrwc'_le, ?_, ?_⟩
                    · exact moveRangeChain_snoc_rw hmv_pre (by omega) hclean_p hsz3_p
                        (by rw [hsz_ar, Option.getD_some])
                        (by rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some]
                            exact hrwc'.symm)
                    · have hrem_eq : rw0 - rwc' = rwRem := by
                        rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some] at hrw_step
                        omega
                      rw [hrem_eq]; simpa only [hsz_ar, Option.getD_some] using hmv_rem'
              · intro Js_w hJs_w
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      simp only [har_0] at hc
                      have hred : (hdr &&& 0x00400000#32) ≠ 0#32 := by assumption
                      have hadd_le : rwc + (3 + sz.toNat) ≤ rw0 := by
                        rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some,
                          ite_eq_left hred] at hrw_step; omega
                      rw [har_2]
                      have hsz_add : (BitVec.ofNat 64 rwc).toNat +
                          (3 + BitVec.setWidth 64 sz).toNat = rwc + (3 + sz.toNat) := by
                        rw [Common.bv64_ofNat_toNat (by pruned_omega), hcl_sz]
                      rw [hsz_add, ite_eq_left hred]
                      exact ⟨rfl, rfl, hadd_le⟩
                  · ftactic =>
                      simp only [har_0] at hc
                      have hirr : (hdr &&& 0x00400000#32) = 0#32 := by assumption
                      rw [ite_eq_right (fun h => h hirr), Nat.add_zero]
                      exact ⟨rfl, rfl, hrwc_le⟩
      · ftactic =>
          obtain ⟨hp_eq, hrwc_eq, hmv_take⟩ :=
            count_inv_exit hp_dst (by assumption) (by omega) hrwc_le hmv_pre hmv_rem
          subst p; subst rwc
          exact hK hmv_take

private theorem moveEnd_fb_wp {Γ : Env} {Q : Post []} {X : XPost}
    {first_red dst ar_ptr : BitVec 64} {ar : List (BitVec 32)} {acap rw0 : Nat}
    {R_ar : Mem 64 → Prop} {m : Mem 64} {K : Expr Val Cont []}
    (_hfr_dst : first_red.toNat < dst.toNat) (hdst_cap : dst.toNat ≤ acap)
    (hacap_lt29 : acap < 2 ^ 29) (har_len : ar.length = acap)
    (hmv_orig : MoveRangeChain ar first_red.toNat dst.toNat rw0)
    (hm_ar : (array (t := i32) ar_ptr ar ⋆ R_ar) m)
    (hK : ∀ (arCurr : List (BitVec 32)) (mF : Mem 64),
      arCurr.length = acap →
      (∀ i < first_red.toNat, arCurr[i]? = ar[i]?) →
      MoveRangeChain arCurr first_red.toNat dst.toNat rw0 →
      (∀ r, RefInChain ar first_red.toNat dst.toNat r →
        RefInChain arCurr first_red.toNat dst.toNat r) →
      (∀ r, RefInChain arCurr first_red.toNat dst.toNat r →
        (arCurr[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
        RefInChain ar first_red.toNat dst.toNat r ∧
        arCurr[r + 1]? = ar[r + 1]? ∧
        (arCurr[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat ∧
        ∀ j < (ar[r + 2]?.getD 0#32).toNat, arCurr[r + 3 + j]? = ar[r + 3 + j]?) →
      (array (t := i32) ar_ptr arCurr ⋆ R_ar) mF →
      wp Γ Q X K mF) :
    wp Γ Q X (moveEndFbSlice first_red dst ar_ptr K) m := by
  let FbInv : Nat → Mem 64 → Prop := fun q mF =>
    first_red.toNat ≤ q ∧ q ≤ dst.toNat ∧
    ∃ arCurr : List (BitVec 32), arCurr.length = acap ∧
      (∀ i < first_red.toNat, arCurr[i]? = ar[i]?) ∧
      (∀ i, q ≤ i → i < acap → arCurr[i]? = ar[i]?) ∧
      ∃ rwPre rwRem, rwPre + rwRem = rw0 ∧
        MoveRangeChain ar first_red.toNat q rwPre ∧
        MoveRangeChain ar q dst.toNat rwRem ∧
        MoveRangeChain arCurr first_red.toNat q rwPre ∧
        (∀ r, RefInChain ar first_red.toNat q r → RefInChain arCurr first_red.toNat q r) ∧
        (∀ r, RefInChain arCurr first_red.toNat q r →
          (arCurr[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
          RefInChain ar first_red.toNat dst.toNat r ∧
          arCurr[r + 1]? = ar[r + 1]? ∧
          (arCurr[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat ∧
          ∀ j < (ar[r + 2]?.getD 0#32).toNat, arCurr[r + 3 + j]? = ar[r + 3 + j]?) ∧
        (array (t := i32) ar_ptr arCurr ⋆ R_ar) mF
  refine wp_while_state1 (fun q => BitVec.ofNat 64 q) (fun q => dst.toNat - q) FbInv ?_ ?_
  · intro Jf hFb
    have hfr64 : BitVec.ofNat 64 first_red.toNat = first_red :=
      BitVec.eq_of_toNat_eq (Common.bv64_ofNat_toNat first_red.isLt)
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [← hfr64]
        exact hFb first_red.toNat m ⟨Nat.le_refl _, by omega, ar, har_len,
          fun _ _ => rfl, fun _ _ _ => rfl, 0, rw0, Nat.zero_add _,
          .empty, hmv_orig, .empty,
          fun _ hr => absurd (refInChain_bounds hr).2 (by have := refInChain_bounds hr; omega),
          fun _ hr => absurd (refInChain_bounds hr).2 (by have := refInChain_bounds hr; omega),
          hm_ar⟩
  · intro Jf q mF ⟨hfr_q, hq_dst, arCurr, harC_len, harC_pre, harC_suf,
        rwPre, rwRem, hrw_sum, hmv_p, hmv_r, hmvC_p, hrc_fwd, hblkC, hmF⟩ hFb
    rw [Blocks.get_here]; dsimp only
    have hq64 : (BitVec.ofNat 64 q).toNat = q := Common.bv64_ofNat_toNat (by pruned_omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq_lt : q < dst.toNat := by bv_arith
          obtain ⟨rwRem', hclean_q, hsz3_q, hfit_q, hrw_step, hmv_r'⟩ :=
            moveRangeChain_uncons hmv_r hq_lt
          have hq0_lt : q < arCurr.length := by rw [harC_len]; omega
          have hq2_lt : q + 2 < arCurr.length := by rw [harC_len]; omega
          let hdr := arCurr[q]
          let sz := arCurr[q + 2]
          have hhdr_ar : ar[q]? = some hdr := by
            dsimp [hdr]; rw [← harC_suf q (Nat.le_refl _) (by omega)]
            exact List.getElem?_eq_getElem hq0_lt
          have hsz_ar : ar[q + 2]? = some sz := by
            have h1 : arCurr[q + 2]? = some sz := List.getElem?_eq_getElem hq2_lt
            rw [harC_suf (q + 2) (by omega) (by omega)] at h1; exact h1
          have hclean : (hdr &&& 0x00880000#32) = 0#32 := by
            rwa [hhdr_ar, Option.getD_some] at hclean_q
          have hsz3 : 3 ≤ sz.toNat := by rwa [hsz_ar, Option.getD_some] at hsz3_q
          have hfit : q + 3 + sz.toNat ≤ dst.toNat := by rwa [hsz_ar, Option.getD_some] at hfit_q
          let arCurr' := arCurr.set q (hdr &&& ~~~0x00200000#32)
          have hcl_p := bv32_clear_0020_props hclean
          have harC'_pre_m : MoveRangeChain arCurr' first_red.toNat q rwPre :=
            moveRangeChain_congr hmvC_p fun i _ hi => by
              dsimp [arCurr']; exact List.getElem?_set_ne (by omega)
          have harC'_0 : arCurr'[q]? = some (hdr &&& ~~~0x00200000#32) := by
            dsimp [arCurr']; exact List.getElem?_set_self hq0_lt
          have harC'_2 : arCurr'[q + 2]? = some sz := by
            dsimp [arCurr']; rw [List.getElem?_set_ne (by omega), ← hsz_ar]
            exact harC_suf (q + 2) (by omega) (by omega)
          have hmvC'_next : MoveRangeChain arCurr' first_red.toNat (q + 3 + sz.toNat)
              (rwPre + if (hdr &&& 0x00400000#32) ≠ 0#32 then 3 + sz.toNat else 0) :=
            moveRangeChain_snoc_rw harC'_pre_m (by omega)
              (by rw [harC'_0, Option.getD_some]; exact hcl_p.1)
              (by rw [harC'_2, Option.getD_some]; exact hsz3)
              (by rw [harC'_2, Option.getD_some])
              (by rw [harC'_0, harC'_2, Option.getD_some, Option.getD_some, hcl_p.2.1])
          have hmv_next : MoveRangeChain ar first_red.toNat (q + 3 + sz.toNat)
              (rwPre + if (hdr &&& 0x00400000#32) ≠ 0#32 then 3 + sz.toNat else 0) :=
            moveRangeChain_snoc_rw hmv_p (by omega) hclean_q hsz3_q
              (by rw [hsz_ar, Option.getD_some])
              (by rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some])
          have hrw_sum_next :
              (rwPre + if (hdr &&& 0x00400000#32) ≠ 0#32 then 3 + sz.toNat else 0) + rwRem' =
                rw0 := by
            rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some] at hrw_step; omega
          have hmv_r_next : MoveRangeChain ar (q + 3 + sz.toNat) dst.toNat rwRem' := by
            simpa only [hsz_ar, Option.getD_some] using hmv_r'
          have hrc_fwd_next : ∀ r, RefInChain ar first_red.toNat (q + 3 + sz.toNat) r →
              RefInChain arCurr' first_red.toNat (q + 3 + sz.toNat) r := by
            intro r hr
            rcases refInChain_split hmv_p hr with hr1 | hr2
            · have hrc1 := hrc_fwd r hr1
              have hrc1_b := refInChain_bounds hrc1
              exact refInChain_append_left (by omega) (refInChain_congr hrc1 fun i _ hi => by
                dsimp [arCurr']; exact List.getElem?_set_ne (by omega))
            · cases hr2 with
              | head =>
                exact refInChain_append_right harC'_pre_m
                  (.head (by omega) (by rw [harC'_0, Option.getD_some]; exact hcl_p.1)
                    (by rw [harC'_2, Option.getD_some]; exact hsz3)
                    (Nat.le_of_eq (by rw [harC'_2, Option.getD_some])))
              | tail _ _ _ _ hr_tl =>
                exfalso; have h1 := refInChain_bounds hr_tl
                rw [hsz_ar, Option.getD_some] at h1; omega
          have hblkC_next : ∀ r, RefInChain arCurr' first_red.toNat (q + 3 + sz.toNat) r →
              (arCurr'[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
              RefInChain ar first_red.toNat dst.toNat r ∧
              arCurr'[r + 1]? = ar[r + 1]? ∧
              (arCurr'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat ∧
              ∀ j < (ar[r + 2]?.getD 0#32).toNat, arCurr'[r + 3 + j]? = ar[r + 3 + j]? := by
            intro r hr
            rcases refInChain_split harC'_pre_m hr with hr1 | hr2
            · have hr1_b := refInChain_bounds hr1
              have harC'_r2 : arCurr'[r + 2]? = arCurr[r + 2]? := by
                dsimp [arCurr']; exact List.getElem?_set_ne (by omega)
              have hr1_c : RefInChain arCurr first_red.toNat q r :=
                refInChain_congr hr1 fun i _ hi => by
                  dsimp [arCurr']; exact (List.getElem?_set_ne (by omega)).symm
              obtain ⟨hfl0, hrf0, h1_eq, hsz0, hcp0⟩ := hblkC r hr1_c
              have hr_lt_q : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ q := by
                have h1 := (refInChain_bounds hr1_c).2; rw [← hsz0]; exact h1
              refine ⟨?_, hrf0, ?_, by rw [harC'_r2]; exact hsz0, fun j hj => ?_⟩
              · dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]; exact hfl0
              · dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]; exact h1_eq
              · dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]; exact hcp0 j hj
            · cases hr2 with
              | head =>
                refine ⟨by rw [harC'_0, Option.getD_some]; exact hcl_p.2.2,
                  refInChain_append_left hfit (refInChain_append_right hmv_p
                    (.head (by omega) hclean_q hsz3_q
                      (Nat.le_of_eq (by rw [hsz_ar, Option.getD_some])))),
                  by dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]
                     exact harC_suf (q + 1) (by omega) (by omega),
                  by rw [harC'_2, hsz_ar], fun j hj => ?_⟩
                rw [hsz_ar, Option.getD_some] at hj
                dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]
                exact harC_suf (q + 3 + j) (by omega) (by omega)
              | tail _ _ _ _ hr_tl =>
                exfalso; have h1 := refInChain_bounds hr_tl
                rw [harC'_2, Option.getD_some] at h1; omega
          have hq2_m4 := me_add_m4 (a := q) (b := 2) (by pruned_omega)
          have harC_2 : arCurr[((BitVec.ofNat 64 q + 2#64) * 4#64).toNat / 4]'(by
              rw [hq2_m4]; exact hq2_lt) = sz := by dsimp [sz]; congr 1
          have hq_next_eq : (BitVec.ofNat 64 q + 3).toNat + (BitVec.setWidth 64 sz).toNat =
              q + 3 + sz.toNat := by
            rw [show (BitVec.ofNat 64 q + 3) = BitVec.ofNat 64 (q + 3) from
                (BitVec.ofNat_add (n := 64) q 3).symm,
              Common.bv64_ofNat_toNat (by pruned_omega), bv32_zext64_toNat]
          sym =>
            fsteps_nogrp
            · ftactic => rw [harC_2, hq_next_eq]; omega
            · ftactic =>
                have hset_eq : arCurr.set (q % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4)
                    (arCurr[q % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                      have : q % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = q := by omega
                      rw [harC_len]; omega) &&& ~~~2097152#32) = arCurr' := by
                  have hqm : q % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = q := by omega
                  dsimp [arCurr', hdr]; congr 1; congr 1; congr 1
                rw [harC_2, hq_next_eq]
                refine ⟨by omega, hfit, arCurr', by simp [arCurr', harC_len],
                  fun i hi => by
                    dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]; exact harC_pre i hi,
                  fun i hi1 hi2 => by
                    dsimp [arCurr']; rw [List.getElem?_set_ne (by omega)]
                    exact harC_suf i (by omega) hi2,
                  _, rwRem', hrw_sum_next, hmv_next, hmv_r_next, hmvC'_next,
                  hrc_fwd_next, hblkC_next, by rw [← hset_eq]; framecalc⟩
      · ftactic =>
          have hq_ge : dst.toNat ≤ q := by bv_arith
          have hq_eq : q = dst.toNat := by pruned_omega
          subst q
          have hrw_rem0 : rwRem = 0 := moveRangeChain_empty_rw hmv_r
          have hrw_pre_eq : rwPre = rw0 := by omega
          rw [hrw_pre_eq] at hmvC_p
          exact hK arCurr mF harC_len harC_pre hmvC_p hrc_fwd hblkC hmF

private theorem buf_call_spec {Γ : Env}
    (hBuf : Γ.Has "kissat_move_redundant_buffered" moveBufSpec)
    (h : FullHdr) (arPre buf0 rsns : List (BitVec 32)) (vals : List (BitVec 8)) (rw0 : Nat) :
    ∀ xs m' Q' X',
      (fun (hp', fr', dst', buf', ()) m' Q' _ =>
        ∃ R' : Mem 64 → Prop,
          MoveBufPre h arPre buf0 rsns vals fr'.toNat dst'.toNat rw0 ∧
          (Eq (h.At hp') ⋆ array (t := i32) h.arena arPre ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.reason rsns ⋆ array (t := i32) buf' buf0 ⋆ R') m' ∧
          ∀ (arOut bufOut rsns'' : List (BitVec 32)) (mid : Nat) m'',
            let fred' := if mid < dst'.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64
            MoveBufPost h arPre buf0 rsns arOut bufOut rsns'' vals fr'.toNat mid dst'.toNat →
            (Eq ((h.set_first_reducible fred').At hp') ⋆ array (t := i32) h.arena arOut ⋆
              array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns'' ⋆
              array (t := i32) buf' bufOut ⋆ R') m'' →
            Q' () m'') xs m' Q' X' →
      Γ "kissat_move_redundant_buffered" [i64, i64, i64, i64] [] xs m' Q' X' := by
  rintro ⟨hp', fr', dst', buf', ⟨⟩⟩ m' Q' X' ⟨R', h1, h2, h3⟩
  exact hBuf (hp', fr', dst', buf', ()) m' Q' X' ⟨h, arPre, buf0, rsns, vals, rw0, R', h1, h2, h3⟩

public theorem kissat_move_redundant_clauses_to_end_wp (Γ : Env)
    (hBuf : Γ.Has "kissat_move_redundant_buffered" moveBufSpec) :
    ∀ xs m Q X, moveEndSpec xs m Q X →
      Func.wp Γ kissat_move_redundant_clauses_to_end_body xs m Q X := by
  rintro ⟨hp, first_red, dst, ⟨⟩⟩ m Q X ⟨h, ar, scr, rsns, vals, rw0, R, hpre, hm, hQ⟩
  obtain ⟨hfr_dst, hdst_cap, har_cap_bd, har_len, hscr_cap_bd, hscr_len, hcv_bd, hcv_vals,
    hvals_bd, hcv_rsn, hrsn_bd, hrw0_pos, hmv_orig, hvals_tri, huniq⟩ := hpre
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_bd : dst.toNat < 2 * dimacsBound := by omega
  have hrw0_le : rw0 ≤ dst.toNat - first_red.toNat := (moveRangeChain_le hmv_orig).2
  sym =>
    fsteps_nogrp
    ftactic =>
      change wp Γ Q X (moveEndCountSub hp first_red dst h.arena) m
      rw [moveEndCountSlice_eq]
      refine moveEnd_count_wp hfr_dst (by omega) (by omega) hmv_orig (moveEnd_box_ar hm)
        fun hmv_take => ?_
      have hrw64 : (BitVec.ofNat 64 rw0).toNat = rw0 := Common.bv64_ofNat_toNat (by pruned_omega)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hrw_scr : rw0 ≤ h.scratch_cap.toNat := by bv_arith
            have htake_len : (ar.take dst.toNat).length = dst.toNat := by
              rw [List.length_take, har_len]; exact Nat.min_eq_left hdst_cap
            have hm_split := hm; clear hm
            rw [array_i32_split_at h.arena ar dst.toNat (by omega)] at hm_split
            sym =>
              fsteps_nogrp; fcall (buf_call_spec hBuf h (ar.take dst.toNat) scr rsns vals rw0)
              fsteps_nogrp
              · ftactic =>
                  rename_i arOut scrOut rsns' mid m' hbuf_post
                  have htail_len : (ar.drop dst.toNat).length = h.arena_cap.toNat - dst.toNat := by
                    simp [har_len]
                  have hscrOut_len : scrOut.length = h.scratch_cap.toNat :=
                    hbuf_post.2.1.trans hscr_len
                  have hend := end_buf_post_to_end_post
                    (scrOut := scrOut) (arTail := ar.drop dst.toNat)
                    hfr_dst hdst_cap har_len rfl htail_len hbuf_post hscrOut_len hmv_orig
                  refine hQ (arOut ++ ar.drop dst.toNat) scrOut rsns'
                    (if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64)
                    (dst.toNat - mid) m' hend (end_buf_fred_ok dst.isLt hbuf_post) ?_
                  have harOut_len := hbuf_post.1
                  rw [array_i32_split_at h.arena (arOut ++ ar.drop dst.toNat) dst.toNat
                      (by rw [List.length_append, harOut_len, htail_len]; omega),
                    List.take_left' harOut_len, List.drop_left' harOut_len]
                  framecalc
              · ftactic =>
                  exact ⟨Nat.le_of_lt hfr_dst, hdst_bd, htake_len,
                    by rw [hscr_len]; exact hrw_scr,
                    by rw [hscr_len]; exact hscr_cap_bd, hcv_bd, hcv_vals, hvals_bd, hcv_rsn,
                    hrsn_bd, hmv_take, hvals_tri, huniq⟩
        · ftactic =>
            have hrw_ar : dst.toNat + rw0 ≤ h.arena_cap.toNat := by pruned_omega
            have htake_len : (ar.take dst.toNat).length = dst.toNat := by
              rw [List.length_take, har_len]; exact Nat.min_eq_left hdst_cap
            have htail_len : (ar.drop dst.toNat).length = h.arena_cap.toNat - dst.toNat := by
              simp [har_len]
            have hp_eq2 : h.arena + BitVec.ofNat 64 (4 * dst.toNat) = h.arena + dst * 4#64 :=
              congrArg (h.arena + ·) (bv64_mul4_eq dst)
            have hm_split := hm; clear hm
            rw [array_i32_split_at h.arena ar dst.toNat (by omega), hp_eq2] at hm_split
            sym =>
              fsteps_nogrp
              fcall (buf_call_spec hBuf h (ar.take dst.toNat) (ar.drop dst.toNat) rsns vals rw0)
              fsteps_nogrp
              · ftactic =>
                  rename_i arOut bufOut rsns' mid m' hbuf_post
                  have harOut_len := hbuf_post.1
                  have hbufOut_len : bufOut.length = h.arena_cap.toNat - dst.toNat :=
                    hbuf_post.2.1.trans htail_len
                  have hend := end_buf_post_to_end_post (scrOut := scr) (arTail := bufOut)
                    hfr_dst hdst_cap har_len rfl hbufOut_len hbuf_post hscr_len hmv_orig
                  refine hQ (arOut ++ bufOut) scr rsns'
                    (if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64)
                    (dst.toNat - mid) m' hend (end_buf_fred_ok dst.isLt hbuf_post) ?_
                  rw [array_i32_split_at h.arena (arOut ++ bufOut) dst.toNat
                      (by rw [List.length_append, harOut_len, hbufOut_len]; omega),
                    List.take_left' harOut_len, List.drop_left' harOut_len, hp_eq2]
                  framecalc
              · ftactic =>
                  exact ⟨Nat.le_of_lt hfr_dst, hdst_bd, htake_len, by omega, by omega, hcv_bd,
                    hcv_vals, hvals_bd, hcv_rsn, hrsn_bd, hmv_take, hvals_tri, huniq⟩
        · ftactic =>
            refine moveEnd_fb_wp hfr_dst hdst_cap (by omega) har_len hmv_orig
              (moveEnd_box_ar hm) fun arCurr mF harC_len harC_pre hmvC_p hrc_fwd hblkC hmF => ?_
            have hmF_full := moveEnd_unbox_ar hmF; clear hmF
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hQ arCurr scr rsns first_red rw0 _ ⟨harC_len, hscr_len,
                  rfl, harC_pre, hmvC_p, fun r hr => ?_, fun v _ => ?_⟩
                  (Or.inr (moveRangeChain_head_of_lt hmvC_p hfr_dst))
                  (by framecalc)
                · obtain ⟨h0, hsrc, h1_eq, hsz_r, hcp_r⟩ := hblkC r hr
                  exact ⟨h0, r, hsrc, Or.inr h1_eq, hsz_r, hcp_r⟩
                · dsimp only
                  by_cases hcond : MoveLiveRsn ar vals rsns first_red.toNat dst.toNat v
                  · rw [ite_eq_left hcond]
                    have hr0_fit := (refInChain_of_moveRangeChain hmv_orig hcond.2.2.1).2.2.2
                    have hrc_curr := hrc_fwd _ hcond.2.2.1
                    have h1 := hblkC _ hrc_curr
                    exact ⟨hcond.1, hcond.2.1, by omega, hrc_curr, h1.2.2.2.1, h1.2.2.2.2⟩
                  · rw [ite_eq_right hcond]

end LeanQbe.T.Examples.Kissat.Proofs.Collect
