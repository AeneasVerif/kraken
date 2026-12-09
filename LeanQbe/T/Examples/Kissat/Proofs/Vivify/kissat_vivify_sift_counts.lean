/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_vivify_sift_counts`
(`Proofs.Vivify.kissat_vivify_sift_counts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private abbrev SiftMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach) ⋆ R) m

private theorem sm_tmp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : SiftMem hp h vs tmp R m) :
    (array (t := i32) h.tmp_lits tmp ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R)) m := by
  dsimp only [SiftMem] at hm; framecalc using hm

private theorem sm_of_tmp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R)) m) :
    SiftMem hp h vs tmp R m := by
  dsimp only [SiftMem]; framecalc using hm

private theorem sm_cnt {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : SiftMem hp h vs tmp R m) :
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ R)) m := by
  dsimp only [SiftMem] at hm; framecalc using hm

private theorem sift_load_cnt {Γ : Env} {Q : Post []} {X : XPost}
    {base : BitVec 64} {lit : BitVec 32} {cnt : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 32 → Expr Val Cont []}
    (hm : (array (t := i32) base cnt ⋆ R) m) (hi : lit.toNat < cnt.length)
    (hk : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var lit, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
       .load i32 (.var p.1) k) m := by
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  exact bv_load_u32 hm (by rw [bv32_zext64_toNat]; exact hi) (hk _)

private theorem sift_cons_set_perm {α : Type} (x : α) :
    ∀ (xs : List α) {b : Nat} (hb : b < xs.length),
      List.Perm (xs[b]'hb :: xs.set b x) (x :: xs)
  | [], _, hb => absurd hb (Nat.not_lt_zero _)
  | y :: ys, 0, _ => List.Perm.swap x y ys
  | y :: ys, b + 1, hb =>
    (List.Perm.swap y (ys[b]'(Nat.lt_of_succ_lt_succ hb)) _).trans
      (((sift_cons_set_perm x ys (Nat.lt_of_succ_lt_succ hb)).cons y).trans
        (List.Perm.swap x y ys))

private theorem sift_swap_perm_lt {α : Type} :
    ∀ (xs : List α) {a b : Nat} (hab : a < b) (hb : b < xs.length),
      List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(Nat.lt_trans hab hb))) xs
  | [], _, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | _ :: _, 0, 0, hab, _ => absurd hab (Nat.lt_irrefl _)
  | x :: xs, 0, _ + 1, _, hb => sift_cons_set_perm x xs (Nat.lt_of_succ_lt_succ hb)
  | _ :: _, _ + 1, 0, hab, _ => absurd hab (Nat.not_lt_zero _)
  | x :: xs, _ + 1, _ + 1, hab, hb =>
    (sift_swap_perm_lt xs (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)).cons x

private theorem sift_swap_take_perm {α : Type} {xs : List α} {n i j : Nat}
    {vi vj : α} (hij : i < j) (hj : j < n) (hn : n ≤ xs.length)
    (hvi : xs[i]? = some vi) (hvj : xs[j]? = some vj) :
    (((xs.set i vj).set j vi).take n).Perm (xs.take n) := by
  have hi_len : i < xs.length := Nat.lt_of_lt_of_le (Nat.lt_trans hij hj) hn
  have hj_len : j < xs.length := Nat.lt_of_lt_of_le hj hn
  rw [List.getElem?_eq_getElem hi_len, Option.some.injEq] at hvi
  rw [List.getElem?_eq_getElem hj_len, Option.some.injEq] at hvj
  have htlen : (xs.take n).length = n := List.length_take_of_le hn
  have hj_t : j < (xs.take n).length := by rw [htlen]; exact hj
  have h1 : ((xs.set i vj).set j vi).take n =
      ((xs.take n).set i ((xs.take n)[j]'hj_t)).set j ((xs.take n)[i]'(Nat.lt_trans hij hj_t)) := by
    simp only [List.take_set, List.getElem_take, hvi, hvj]
  rw [h1]; exact sift_swap_perm_lt (xs.take n) hij hj_t

private theorem sift_swap_lt_bound {xs : List (BitVec 32)} {n i j m : Nat}
    {v1 v2 : BitVec 32} (hn : n ≤ xs.length)
    (hb : ∀ k < n, (xs[k]?.getD 0#32).toNat < 2 * xs.length)
    (hv1 : v1.toNat < 2 * xs.length) (hv2 : v2.toNat < 2 * xs.length) (hm : m < n) :
    (((xs.set i v1).set j v2)[m]?.getD 0#32).toNat < 2 * xs.length := by
  have hm_len : m < xs.length := Nat.lt_of_lt_of_le hm hn
  by_cases hmj : m = j
  · subst hmj
    rw [List.getElem?_eq_getElem (by simp [hm_len]), Option.getD_some,
      List.getElem_set_self (by simp [hm_len])]; exact hv2
  · rw [List.getElem?_set_ne (Ne.symm hmj)]
    by_cases hmi : m = i
    · subst hmi
      rw [List.getElem?_eq_getElem (by simp [hm_len]), Option.getD_some,
        List.getElem_set_self (by simp [hm_len])]; exact hv1
    · rw [List.getElem?_set_ne (Ne.symm hmi)]; exact hb m hm

/-- WP soundness proof for `kissat_vivify_sift_counts` against `vivSiftCountsSpec`. -/
public theorem kissat_vivify_sift_counts_wp (Γ : Env) :
    ∀ a m Q X, vivSiftCountsSpec a m Q X →
      Func.wp Γ kissat_vivify_sift_counts_body a m Q X := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X ⟨h, vs, R, sz, hmv, hlen, hn_le, hsz_le, hst_lt, htmp, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp] at hm
  unfold Func.wp kissat_vivify_sift_counts_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let LpInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (r, tmpL) mL =>
        r.toNat < n.toNat ∧ tmpL.length = h.max_vars.toNat ∧
        (tmpL.take sz).Perm (vs.tmp_lits.take sz) ∧
        (∀ k, sz ≤ k → k < h.max_vars.toNat → tmpL[k]? = vs.tmp_lits[k]?) ∧
        (∀ k < sz, (tmpL[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
        SiftMem hp h vs tmpL R mL
      refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
        (fun st => n.toNat - st.1.toNat) LpInv
        (fun _ hLoop => by
          rw [wp_jump]; exact hLoop (start, vs.tmp_lits) m
            ⟨hst_lt, htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩)
        fun _ ⟨r, tmpL⟩ mL ⟨hr_lt, htmpL_len, hperm, htail, hbd, hmL⟩ hLoop => ?_
      rw [Blocks.get_here]; dsimp only
      have hRet : Q () mL := by
        refine hQ tmpL mL htmpL_len hperm htail ?_
        simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]
        exact hmL
      have hret : wp Γ Q X (.ret (rs := []) PUnit.unit) mL := by rw [wp_ret]; exact hRet
      have hc1_eq : (r <<< (1 : Nat) + 1#64).toNat = 2 * r.toNat + 1 :=
        bv64_shl1_nat_add1_toNat (by pruned_omega)
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      rw [wp_let_shl_eq, wp_let_add_eq]
      dsimp only [Ty.hasFloat, lift2, Arg.val]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      refine bv_jnz_ult (fun hc1_lt => ?_) (fun _ => hret)
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      rw [wp_let_shl_eq, wp_let_add_eq]
      dsimp only [Ty.hasFloat, lift2, Arg.val]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      let c1 := r <<< (1 : Nat) + 1#64
      have hc1_nat : c1.toNat = 2 * r.toNat + 1 := hc1_eq
      change c1.toNat < n.toNat at hc1_lt
      have hc1_len : c1.toNat < tmpL.length := by pruned_omega
      have hl1_bd : (tmpL[c1.toNat]'hc1_len).toNat < vs.tarjan_reach.length := by
        have h1 := hbd c1.toNat (by pruned_omega)
        rw [List.getElem?_eq_getElem hc1_len, Option.getD_some] at h1; pruned_omega
      refine bv_load_u32 (sm_tmp hmL) hc1_len ?_
      refine sift_load_cnt (sm_cnt hmL) hl1_bd fun wc1 => ?_
      have hc2_eq : (c1 + 1#64).toNat = c1.toNat + 1 := bv64_add1_toNat (by pruned_omega)
      rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [ite_eq_right (by decide)]
      refine wp_join_group (ts := [i64, i32, i32])
        (fun (wIdx, wLit, _wCnt, ()) m1 =>
          m1 = mL ∧ r.toNat < wIdx.toNat ∧ wIdx.toNat < n.toNat ∧
          wLit = tmpL[wIdx.toNat]?.getD 0#32) ?_ ?_
      · rintro _ ⟨wIdx, wLit, wCnt, ⟨⟩⟩ m1 ⟨hm1_eq, hr_w, hw_lt, hwLit⟩
        subst m1; rw [Blocks.get_here]; dsimp only
        have hr_len : r.toNat < tmpL.length := by pruned_omega
        have hw_len : wIdx.toNat < tmpL.length := by pruned_omega
        have hli_elem : (tmpL[r.toNat]'hr_len).toNat < 2 * h.max_vars.toNat := by
          have h1 := hbd r.toNat (by pruned_omega)
          rwa [List.getElem?_eq_getElem hr_len, Option.getD_some] at h1
        have hlw_elem : (tmpL[wIdx.toNat]'hw_len).toNat < 2 * h.max_vars.toNat := by
          have h1 := hbd wIdx.toNat (by pruned_omega)
          rwa [List.getElem?_eq_getElem hw_len, Option.getD_some] at h1
        refine bv_load_u32 (sm_tmp hmL) hr_len ?_
        refine sift_load_cnt (sm_cnt hmL) (by pruned_omega) fun rc => ?_
        refine wp_join_group (ts := []) (fun () m2 => m2 = mL) ?_ fun Jsw hJsw => ?_
        · rintro _ ⟨⟩ m2 hm2_eq; subst m2; rw [Blocks.get_here]
          have hvc_eq : tmpL[wIdx.toNat]'hw_len = wLit := by
            rw [hwLit, List.getElem?_eq_getElem hw_len, Option.getD_some]
          refine bv_store_u32 (sm_tmp hmL) hr_len fun m1 hm1 => ?_
          refine bv_store_u32 hm1 (by simp [hw_len]) fun m2 hm2 => ?_
          rw [wp_jump]
          refine hLoop (wIdx, (tmpL.set r.toNat wLit).set wIdx.toNat (tmpL[r.toNat]'hr_len)) m2
            (by dsimp only; pruned_omega)
            ⟨hw_lt, by simp [htmpL_len], ?_, ?_, ?_, sm_of_tmp hm2⟩
          · rw [← hvc_eq]
            exact (sift_swap_take_perm hr_w (by pruned_omega) (by pruned_omega)
              (List.getElem?_eq_getElem hr_len) (List.getElem?_eq_getElem hw_len)).trans hperm
          · intro k hk1 hk2
            rw [List.getElem?_set_ne (by pruned_omega), List.getElem?_set_ne (by pruned_omega)]
            exact htail k hk1 hk2
          · intro k hk
            rw [← hvc_eq]
            simpa [htmpL_len] using sift_swap_lt_bound (xs := tmpL) (by pruned_omega)
              (by simpa [htmpL_len] using hbd) (by simpa [htmpL_len] using hlw_elem)
              (by simpa [htmpL_len] using hli_elem) hk
        · have hsw : wp (rs := []) Γ Q X (.jump Jsw ()) mL := by rw [wp_jump]; exact hJsw () mL rfl
          exact bv_cmp32_jnz hsw (bv_cmp32_jnz (bv_cmp32_jnz hsw hret) hret)
      · intro J1 hJ1
        have h1c1 : wp (rs := []) Γ Q X
            (.jump J1 (.var c1, .var (tmpL[c1.toNat]'hc1_len), .var wc1, ())) mL := by
          rw [wp_jump]; exact hJ1 (c1, tmpL[c1.toNat]'hc1_len, wc1, ()) mL
            ⟨rfl, by pruned_omega, hc1_lt,
              by rw [List.getElem?_eq_getElem hc1_len, Option.getD_some]⟩
        refine bv_jnz_ult (fun hc2_lt => ?_) (fun _ => h1c1)
        change (c1 + 1#64).toNat < n.toNat at hc2_lt
        have hc2_len : (c1 + 1#64).toNat < tmpL.length := by pruned_omega
        have hl2_bd : (tmpL[(c1 + 1#64).toNat]'hc2_len).toNat < vs.tarjan_reach.length := by
          have h1 := hbd (c1 + 1#64).toNat (by pruned_omega)
          rw [List.getElem?_eq_getElem hc2_len, Option.getD_some] at h1; pruned_omega
        refine bv_load_u32 (sm_tmp hmL) hc2_len ?_
        refine sift_load_cnt (sm_cnt hmL) hl2_bd fun c2v => ?_
        refine wp_join_group (ts := [i64, i32, i32])
          (fun (wIdx, wLit, _wCnt, ()) m2 =>
            m2 = mL ∧ r.toNat < wIdx.toNat ∧ wIdx.toNat < n.toNat ∧
            wLit = tmpL[wIdx.toNat]?.getD 0#32)
          (fun _ (wIdx, wLit, wCnt, ()) m2 ⟨hm2, h1, h2, h3⟩ => by
            subst m2; rw [Blocks.get_here, wp_jump]
            exact hJ1 (wIdx, wLit, wCnt, ()) mL ⟨rfl, h1, h2, h3⟩)
          fun J2 hJ2 => ?_
        have hj1 : wp (rs := []) Γ Q X
            (.jump J2 (.var c1, .var (tmpL[c1.toNat]'hc1_len), .var wc1, ())) mL := by
          rw [wp_jump]; exact hJ2 (c1, tmpL[c1.toNat]'hc1_len, wc1, ()) mL
            ⟨rfl, by pruned_omega, hc1_lt,
              by rw [List.getElem?_eq_getElem hc1_len, Option.getD_some]⟩
        have hj2 : wp (rs := []) Γ Q X (.jump J2 (.var (c1 + 1#64),
            .var (tmpL[(c1 + 1#64).toNat]'hc2_len), .var c2v, ())) mL := by
          rw [wp_jump]; exact hJ2 (c1 + 1#64, tmpL[(c1 + 1#64).toNat]'hc2_len, c2v, ()) mL
            ⟨rfl, by pruned_omega, hc2_lt,
              by rw [List.getElem?_eq_getElem hc2_len, Option.getD_some]⟩
        exact bv_cmp32_jnz hj2 (bv_cmp32_jnz (bv_cmp32_jnz hj2 hj1) hj1)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
