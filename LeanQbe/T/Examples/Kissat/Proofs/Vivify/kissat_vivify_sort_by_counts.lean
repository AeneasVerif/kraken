/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_vivify_sort_by_counts`
(`Proofs.Vivify.kissat_vivify_sort_by_counts`)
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
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private c0_subexpr! sortInsSub from kissat_vivify_sort_by_counts_body at
  [to_jnz, jnzF, to_jnz, jnzT, to_group]
private c0_subexpr! sortHeapSub from kissat_vivify_sort_by_counts_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group]

private abbrev SortMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach) ⋆ R) m

private abbrev SortInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (sz : Nat)
    (R : Mem 64 → Prop) (tmpL : List (BitVec 32)) (mL : Mem 64) : Prop :=
  tmpL.length = h.max_vars.toNat ∧
  (tmpL.take sz).Perm (vs.tmp_lits.take sz) ∧
  (∀ k, sz ≤ k → k < h.max_vars.toNat → tmpL[k]? = vs.tmp_lits[k]?) ∧
  (∀ k < sz, (tmpL[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
  SortMem hp h vs tmpL R mL

private theorem sb_tmp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : SortMem hp h vs tmp R m) :
    (array (t := i32) h.tmp_lits tmp ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R)) m := by
  dsimp only [SortMem] at hm; framecalc using hm

private theorem sb_of_tmp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R)) m) :
    SortMem hp h vs tmp R m := by
  dsimp only [SortMem]; framecalc using hm

private theorem sb_cnt {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : SortMem hp h vs tmp R m) :
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ R)) m := by
  dsimp only [SortMem] at hm; framecalc using hm

private theorem sb_load_key {Γ : Env} {Q : Post []} {X : XPost}
    {base : BitVec 64} {lit : BitVec 32} {cnt : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hm : (array (t := i32) base cnt ⋆ R) m) (hi : lit.toNat < cnt.length)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k (v, ())) m) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var lit, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p1 =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 32, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .shl i64, args := (.var p1.1, .var p2.1, ()) } fun p3 =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.var lit, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .or i64, args := (.var p3.1, .var p4.1, ()) } k) m := by
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  refine bv_load_u32 hm (by rw [bv32_zext64_toNat]; exact hi) ?_
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_shl_eq]; dsimp only [Arg.val]
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_or_eq]; dsimp only [Arg.val]
  exact hk _

private theorem sort_cons_set_perm {α : Type} (x : α) :
    ∀ (xs : List α) {b : Nat} (hb : b < xs.length),
      List.Perm (xs[b]'hb :: xs.set b x) (x :: xs)
  | [], _, hb => absurd hb (Nat.not_lt_zero _)
  | y :: ys, 0, _ => List.Perm.swap x y ys
  | y :: ys, b + 1, hb =>
    (List.Perm.swap y (ys[b]'(Nat.lt_of_succ_lt_succ hb)) _).trans
      (((sort_cons_set_perm x ys (Nat.lt_of_succ_lt_succ hb)).cons y).trans
        (List.Perm.swap x y ys))

private theorem sort_swap_perm_lt {α : Type} :
    ∀ (xs : List α) {a b : Nat} (hab : a < b) (hb : b < xs.length),
      List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(Nat.lt_trans hab hb))) xs
  | [], _, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | _ :: _, 0, 0, hab, _ => absurd hab (Nat.lt_irrefl _)
  | x :: xs, 0, _ + 1, _, hb => sort_cons_set_perm x xs (Nat.lt_of_succ_lt_succ hb)
  | _ :: _, _ + 1, 0, hab, _ => absurd hab (Nat.not_lt_zero _)
  | x :: xs, _ + 1, _ + 1, hab, hb =>
    (sort_swap_perm_lt xs (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)).cons x

private theorem sort_swap0_take_perm {α : Type} {xs : List α} {n b : Nat}
    {v0 vb : α} (hb0 : 0 < b) (hb : b < n) (hn : n ≤ xs.length)
    (hv0 : xs[0]? = some v0) (hvb : xs[b]? = some vb) :
    (((xs.set 0 vb).set b v0).take n).Perm (xs.take n) := by
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.lt_trans hb0 hb) hn),
    Option.some.injEq] at hv0
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hb hn), Option.some.injEq] at hvb
  have htlen : (xs.take n).length = n := List.length_take_of_le hn
  have hb_t : b < (xs.take n).length := by rw [htlen]; exact hb
  have h1 : ((xs.set 0 vb).set b v0).take n =
      ((xs.take n).set 0 ((xs.take n)[b]'hb_t)).set b
        ((xs.take n)[0]'(Nat.lt_trans hb0 hb_t)) := by
    simp only [List.take_set, List.getElem_take, hv0, hvb]
  rw [h1]; exact sort_swap_perm_lt (xs.take n) hb0 hb_t

private theorem sort_swap0_lt_bound {xs : List (BitVec 32)} {n b m : Nat}
    {v1 v2 : BitVec 32} (hn : n ≤ xs.length)
    (hb : ∀ k < n, (xs[k]?.getD 0#32).toNat < 2 * xs.length)
    (hv1 : v1.toNat < 2 * xs.length) (hv2 : v2.toNat < 2 * xs.length) (hm : m < n) :
    (((xs.set 0 v1).set b v2)[m]?.getD 0#32).toNat < 2 * xs.length := by
  have hm_len : m < xs.length := Nat.lt_of_lt_of_le hm hn
  by_cases hmb : m = b
  · subst hmb
    rw [List.getElem?_eq_getElem (by simp [hm_len]), Option.getD_some,
      List.getElem_set_self (by simp [hm_len])]; exact hv2
  · rw [List.getElem?_set_ne (Ne.symm hmb)]
    by_cases hm0 : m = 0
    · subst hm0
      rw [List.getElem?_eq_getElem (by simp [hm_len]), Option.getD_some,
        List.getElem_set_self (by simp [hm_len])]; exact hv1
    · rw [List.getElem?_set_ne (Ne.symm hm0)]; exact hb m hm

private theorem sort_perm_lt_bound {tmp' tmpL : List (BitVec 32)} {sz mv : Nat}
    (hlen' : tmp'.length = mv) (hlen : tmpL.length = mv) (hsz : sz ≤ mv)
    (hperm' : (tmp'.take sz).Perm (tmpL.take sz))
    (hbd : ∀ k < sz, (tmpL[k]?.getD 0#32).toNat < 2 * mv) :
    ∀ j < sz, (tmp'[j]?.getD 0#32).toNat < 2 * mv := by
  intro j hj
  have hmem_take : tmp'[j]?.getD 0#32 ∈ tmp'.take sz := by
    rw [List.mem_take_iff_getElem]
    refine ⟨j, by pruned_omega, ?_⟩
    rw [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some]
  have hmem_old : tmp'[j]?.getD 0#32 ∈ tmpL.take sz := hperm'.mem_iff.mp hmem_take
  rw [List.mem_take_iff_getElem] at hmem_old
  obtain ⟨j0, hj0, heq0⟩ := hmem_old
  have hj0' : j0 < sz := by pruned_omega
  have hget0 : tmpL[j0]?.getD 0#32 = tmp'[j]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some, ← heq0]
  rw [← hget0]; exact hbd j0 hj0'

private theorem sort_shift_hole_take_perm {xs orig : List (BitVec 32)} {sz j : Nat}
    {x prev : BitVec 32} (hlen : xs.length = orig.length) (hsz : sz ≤ orig.length)
    (hj0 : 0 < j) (hjsz : j < sz) (hprev : xs[j - 1]? = some prev)
    (hperm : ((xs.set j x).take sz).Perm (orig.take sz)) :
    (((xs.set j prev).set (j - 1) x).take sz).Perm (orig.take sz) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  rw [Nat.succ_sub_one] at hprev ⊢
  let ys := (xs.set (m + 1) x).take sz
  have hylen : ys.length = sz := by simp [ys, hlen]; pruned_omega
  have hm1_y : m + 1 < ys.length := by rw [hylen]; exact hjsz
  have hm_y : m < ys.length := Nat.lt_trans (Nat.lt_succ_self m) hm1_y
  have hm_xs : m < xs.length := by pruned_omega
  have hm1_xs : m + 1 < xs.length := by pruned_omega
  rw [List.getElem?_eq_getElem hm_xs, Option.some.injEq] at hprev
  have hys_m : ys[m]'hm_y = prev := by
    dsimp only [ys]; rw [List.getElem_take, List.getElem_set_ne (by pruned_omega), hprev]
  have hys_m1 : ys[m + 1]'hm1_y = x := by
    dsimp only [ys]; rw [List.getElem_take, List.getElem_set_self]
  have heq : ((xs.set (m + 1) prev).set m x).take sz =
      (ys.set m (ys[m + 1]'hm1_y)).set (m + 1) (ys[m]'hm_y) := by
    rw [hys_m, hys_m1]; simp only [ys, ← List.take_set]
    rw [List.set_comm _ _ (Nat.ne_of_lt (Nat.lt_succ_self m)), List.set_set]
  rw [heq]; exact (sort_swap_perm_lt ys (Nat.lt_succ_self m) hm1_y).trans hperm

private theorem sort_ins_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {sz : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htl : vs.tmp_lits.length = h.max_vars.toNat)
    (htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hsz_gt1 : 1 < sz.toNat) (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hm : SortMem hp h vs vs.tmp_lits R m)
    (hRet : ∀ tmpI mI, SortInv hp h vs sz.toNat R tmpI mI → Q () mI) :
    wp Γ Q X (sortInsSub h.tmp_lits (sz.setWidth 64) h.tarjan_reach) m := by
  have hsz64 : (sz.setWidth 64).toNat = sz.toNat := bv32_zext64_toNat sz
  dsimp only [sortInsSub]
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st => sz.toNat - st.1.toNat)
    (fun (i, tmpI) mI => 1 ≤ i.toNat ∧ i.toNat ≤ sz.toNat ∧ SortInv hp h vs sz.toNat R tmpI mI)
    (fun _ hLoopI => by
      rw [wp_jump]; exact hLoopI (1#64, vs.tmp_lits) m
        ⟨by decide, by bv_arith, htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩)
    fun _ ⟨i, tmpI⟩ mI ⟨hi_ge1, hi_le, htmpI_len, hpermI, htailI, hbdI, hmI⟩ hLoopI => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_)
    (fun _ => by rw [wp_ret]; exact hRet tmpI mI ⟨htmpI_len, hpermI, htailI, hbdI, hmI⟩)
  rw [hsz64] at hi_lt
  have hi_len : i.toNat < tmpI.length := by pruned_omega
  let x := tmpI[i.toNat]'hi_len
  have hx_bd : x.toNat < vs.tarjan_reach.length := by
    have h1 := hbdI i.toNat hi_lt
    dsimp only [x]; rw [List.getElem?_eq_getElem hi_len, Option.getD_some] at h1; pruned_omega
  have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
  refine bv_load_u32 (sb_tmp hmI) hi_len ?_
  refine sb_load_key (sb_cnt hmI) hx_bd fun kx => ?_
  let JInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (j, tmpJ) mJ =>
    j.toNat ≤ i.toNat ∧ tmpJ.length = h.max_vars.toNat ∧
    ((tmpJ.set j.toNat x).take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) ∧
    (∀ k, sz.toNat ≤ k → k < h.max_vars.toNat → tmpJ[k]? = vs.tmp_lits[k]?) ∧
    SortMem hp h vs tmpJ R mJ
  refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
    (β := BitVec 64 × List (BitVec 32)) (α := BitVec 64 × List (BitVec 32))
    (fun b => (b.1, ())) JInv (fun s => (s.1, ())) (fun s => s.1.toNat) JInv ?_ ?_ ?_
  · rintro _ ⟨jF, tmpF⟩ mF ⟨hjF_le, htmpF_len, hpermF, htailF, hmF⟩
    rw [Blocks.get_here]; dsimp only
    have hjF_len : jF.toNat < tmpF.length := by pruned_omega
    refine bv_store_u32 (sb_tmp hmF) hjF_len fun m' hm' => ?_
    rw [wp_let_add_eq, wp_jump]
    refine hLoopI (i + 1#64, tmpF.set jF.toNat x) m' (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [hip1]; pruned_omega, by rw [hip1]; pruned_omega, by simp [htmpF_len], hpermF,
        fun k hk1 hk2 => by rw [List.getElem?_set_ne (by pruned_omega)]; exact htailF k hk1 hk2,
        sort_perm_lt_bound (by simp [htmpF_len]) htl hsz_le hpermF htmp, sb_of_tmp hm'⟩
  · rintro Jbrk _ ⟨j, tmpJ⟩ mJ hBk hLj ⟨hj_le, htmpJ_len, hpermJ, htailJ, hmJ⟩
    rw [Blocks.get_here]; dsimp only
    have hbk : wp Γ Q X (.jump Jbrk (.var j, ())) mJ := by
      rw [wp_jump]; exact hBk (j, tmpJ) mJ ⟨hj_le, htmpJ_len, hpermJ, htailJ, hmJ⟩
    refine bv_jnz_ugt0 (fun hj_pos => ?_) hbk
    have hjm1 : (j - 1#64).toNat = j.toNat - 1 := by bv_arith
    have hjm1_len : (j - 1#64).toNat < tmpJ.length := by rw [hjm1]; pruned_omega
    have hj_len : j.toNat < tmpJ.length := by pruned_omega
    have hbdJ := sort_perm_lt_bound (tmp' := tmpJ.set j.toNat x)
      (by simp [htmpJ_len]) htl hsz_le hpermJ htmp
    let prev := tmpJ[(j - 1#64).toNat]'hjm1_len
    have hprev_bd : prev.toNat < vs.tarjan_reach.length := by
      have h1 := hbdJ (j - 1#64).toNat (by rw [hjm1]; pruned_omega)
      dsimp only [prev]
      rw [List.getElem?_set_ne (by rw [hjm1]; pruned_omega),
        List.getElem?_eq_getElem hjm1_len, Option.getD_some] at h1; pruned_omega
    rw [wp_let_sub_eq]; dsimp only
    refine bv_load_u32 (sb_tmp hmJ) hjm1_len ?_
    refine sb_load_key (sb_cnt hmJ) hprev_bd fun kp => ?_
    refine bv_jnz_uge (fun _ => hbk) (fun _ => ?_)
    refine bv_store_u32 (sb_tmp hmJ) hj_len fun m' hm' => ?_
    rw [wp_let_sub_eq, wp_jump]
    refine hLj (j - 1#64, tmpJ.set j.toNat prev) m'
      (by dsimp only; rw [hjm1]; pruned_omega)
      ⟨by rw [hjm1]; pruned_omega, by simp [htmpJ_len], ?_,
        fun k hk1 hk2 => by rw [List.getElem?_set_ne (by pruned_omega)]; exact htailJ k hk1 hk2,
        sb_of_tmp hm'⟩
    rw [hjm1]
    exact sort_shift_hole_take_perm (htmpJ_len.trans htl.symm) (htl.symm ▸ hsz_le) hj_pos
      (by pruned_omega) (by rw [← hjm1]; exact List.getElem?_eq_getElem hjm1_len) hpermJ
  · intro _ _ _ hLj; rw [wp_jump]
    have hself : tmpI.set i.toNat x = tmpI := List.set_getElem_self hi_len
    exact hLj (i, tmpI) mI ⟨Nat.le_refl _, htmpI_len, by rwa [hself], htailI, hmI⟩

private theorem sort_heap_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSift : Γ.Has "kissat_vivify_sift_counts" vivSiftCountsSpec)
    {hp : BitVec 64} {sz : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28)
    (htl : vs.tmp_lits.length = h.max_vars.toNat)
    (htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hm : SortMem hp h vs vs.tmp_lits R m)
    (hRet : ∀ tmp2 m2, SortInv hp h vs sz.toNat R tmp2 m2 → Q () m2) :
    wp Γ Q X (sortHeapSub hp h.tmp_lits (sz.setWidth 64) ((sz.setWidth 64) >>> 1#64)) m := by
  have hsz64 : (sz.setWidth 64).toNat = sz.toNat := bv32_zext64_toNat sz
  have hmid_le : ((sz.setWidth 64) >>> 1#64).toNat ≤ sz.toNat := by
    rw [bv64_lshr1_toNat, hsz64]; exact Nat.div_le_self _ _
  have hSiftStep : ∀ (a0 a1 : BitVec 64) (tmp0 : List (BitVec 32)) (m0 : Mem 64)
      (k : Tup Val [] → Expr Val Cont []),
      a1.toNat ≤ sz.toNat → a0.toNat < a1.toNat → SortInv hp h vs sz.toNat R tmp0 m0 →
      (∀ tmp' m', SortInv hp h vs sz.toNat R tmp' m' → wp Γ Q X (k ()) m') →
      wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [])
        "kissat_vivify_sift_counts" (.var hp, .var a0, .var a1, ()) k) m0 := by
    intro a0 a1 tmp0 m0 k ha1 ha0 ⟨hlen0, hperm0, htail0, hbd0, hm0⟩ hk
    refine wp_call_of_spec _ _ (hSift (hp, a0, a1, ()) m0 _ X ?_)
    dsimp only [vivSiftCountsSpec, vals, Arg.val]
    refine ⟨h, { vs with tmp_lits := tmp0 }, R, sz.toNat, hmv,
      fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hlen0
        · rw [List.mem_singleton.mp ha]; exact htrl,
      ha1, hsz_le, ha0, hbd0, ?_, fun tmp' m' hlen' hperm' htail' hm' => ?_⟩
    · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]; exact hm0
    · simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp] at hm'
      exact hk tmp' m' ⟨hlen', hperm'.trans hperm0,
        fun j hj1 hj2 => by rw [htail' j hj1 hj2]; exact htail0 j hj1 hj2,
        sort_perm_lt_bound hlen' hlen0 hsz_le hperm' hbd0, hm'⟩
  dsimp only [sortHeapSub]
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1) (fun st => st.1.toNat)
    (fun (k, tmpL) mL => k.toNat ≤ sz.toNat ∧ SortInv hp h vs sz.toNat R tmpL mL)
    (fun _ hLoop => by
      rw [wp_jump]; exact hLoop ((sz.setWidth 64) >>> 1#64, vs.tmp_lits) m
        ⟨hmid_le, htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩)
    fun _ ⟨k, tmpL⟩ mL ⟨hk_le, hInvL⟩ hLoop => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ugt0 (fun hk_pos => ?_) ?_
  · have hk1 : (k - 1#64).toNat = k.toNat - 1 := by bv_arith
    rw [wp_let_sub_eq]; dsimp only
    exact hSiftStep (k - 1#64) (sz.setWidth 64) tmpL mL _ (by rw [hsz64]; exact Nat.le_refl _)
      (by rw [hk1, hsz64]; pruned_omega) hInvL fun tmp' m' hInv' => by
        rw [wp_jump]
        exact hLoop (k - 1#64, tmp') m' (by dsimp only; rw [hk1]; pruned_omega)
          ⟨by rw [hk1]; pruned_omega, hInv'⟩
  · refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
      (fun st => st.1.toNat)
      (fun (mIdx, tmp2) m2 => mIdx.toNat ≤ sz.toNat ∧ SortInv hp h vs sz.toNat R tmp2 m2)
      (fun _ hLoop2 => by
        rw [wp_jump]
        exact hLoop2 (sz.setWidth 64, tmpL) mL ⟨by rw [hsz64]; exact Nat.le_refl _, hInvL⟩)
      fun _ ⟨mIdx, tmp2⟩ m2 ⟨hm_le, htmp2_len, hperm2, htail2, hbd2, hm2⟩ hLoop2 => ?_
    rw [Blocks.get_here]; dsimp only
    rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
    refine wp_jnz_decide (1 < mIdx.toNat) (by simp [BitVec.ult]) (fun hm_gt1 => ?_)
      (fun _ => by rw [wp_ret]; exact hRet tmp2 m2 ⟨htmp2_len, hperm2, htail2, hbd2, hm2⟩)
    have hm1 : (mIdx - 1#64).toNat = mIdx.toNat - 1 := by bv_arith
    have h0_len : 0 < tmp2.length := by pruned_omega
    have hm1_len : (mIdx - 1#64).toNat < tmp2.length := by rw [hm1]; pruned_omega
    have hv0_lt : (tmp2[0]'h0_len).toNat < 2 * h.max_vars.toNat := by
      have h1 := hbd2 0 (by pruned_omega)
      rwa [List.getElem?_eq_getElem h0_len, Option.getD_some] at h1
    have hvm_lt : (tmp2[(mIdx - 1#64).toNat]'hm1_len).toNat < 2 * h.max_vars.toNat := by
      have h1 := hbd2 (mIdx - 1#64).toNat (by rw [hm1]; pruned_omega)
      rwa [List.getElem?_eq_getElem hm1_len, Option.getD_some] at h1
    rw [wp_let_sub_eq]; dsimp only
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    refine bv_load_u32 (sb_tmp hm2) h0_len ?_
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
    refine bv_load_u32 (sb_tmp hm2) hm1_len ?_
    refine wp_store_array (i := 0) (by decide) (by dsimp only [lift2]; simp) h0_len (sb_tmp hm2)
      fun m3 hm3 => ?_
    refine bv_store_u32 hm3 (by rw [List.length_set]; exact hm1_len) fun m4 hm4 => ?_
    let tmp2' := (tmp2.set 0 (tmp2[(mIdx - 1#64).toNat]'hm1_len)).set (mIdx - 1#64).toNat
      (tmp2[0]'h0_len)
    have hInv2' : SortInv hp h vs sz.toNat R tmp2' m4 :=
      ⟨by simp [tmp2', htmp2_len],
       (sort_swap0_take_perm (by rw [hm1]; pruned_omega) (by rw [hm1]; pruned_omega)
         (by pruned_omega) (List.getElem?_eq_getElem h0_len)
         (List.getElem?_eq_getElem hm1_len)).trans hperm2,
       fun j hj1 hj2 => by
         rw [List.getElem?_set_ne (by rw [hm1]; pruned_omega),
           List.getElem?_set_ne (by pruned_omega)]
         exact htail2 j hj1 hj2,
       fun j hj => by
         have hb' := sort_swap0_lt_bound (xs := tmp2) (b := (mIdx - 1#64).toNat)
           (by pruned_omega) (by rw [htmp2_len]; exact hbd2)
           (by rw [htmp2_len]; exact hvm_lt) (by rw [htmp2_len]; exact hv0_lt) hj
         rw [htmp2_len] at hb'; exact hb',
       sb_of_tmp hm4⟩
    exact hSiftStep 0#64 (mIdx - 1#64) tmp2' m4 _ (by rw [hm1]; pruned_omega)
      (by rw [bv64_zero_toNat, hm1]; pruned_omega) hInv2' fun tmp'' m'' hInv'' => by
        rw [wp_jump]
        exact hLoop2 (mIdx - 1#64, tmp'') m'' (by dsimp only; rw [hm1]; pruned_omega)
          ⟨by rw [hm1]; pruned_omega, hInv''⟩

/-- WP soundness proof for `kissat_vivify_sort_by_counts` against `vivSortCountsSpec`. -/
public theorem kissat_vivify_sort_by_counts_wp (Γ : Env)
    (hSift : Γ.Has "kissat_vivify_sift_counts" vivSiftCountsSpec) :
    ∀ a m Q X, vivSortCountsSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_by_counts_body a m Q X := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hlen, hsz_le, htmp, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp] at hm
  have hRet : ∀ tmpL mL, SortInv hp h vs sz.toNat R tmpL mL → Q () mL :=
    fun tmpL mL ⟨h1, h2, h3, _, h5⟩ => by
      refine hQ tmpL mL h1 h2 h3 ?_
      simp only [ArrSet, vivSiftCountsArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]; exact h5
  unfold Func.wp kissat_vivify_sort_by_counts_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet vs.tmp_lits m ⟨htl, List.Perm.refl _, fun _ _ _ => rfl, htmp, hm⟩
    · ftactic =>
        have hsz_gt1 : 1 < sz.toNat := by bv_arith
        exact sort_ins_wp htl htrl hsz_gt1 hsz_le htmp hm hRet
    · ftactic => exact sort_heap_wp hSift hmv htl htrl hsz_le htmp hm hRet

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
