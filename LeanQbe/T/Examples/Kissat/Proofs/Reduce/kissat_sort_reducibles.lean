/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_sift
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sort_reducibles` (`Proofs.Reduce.kissat_sort_reducibles`)

FrameCalc WP proof covering all `3` sorting branches (insertion sort `n < 32`, 8-pass LSD radix
sort via 5-slice `scratch_buf` split, and heapsort fallback via `kissat_reducible_sift`), using
`Proofs.Lib.RadixSortLemmas`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

private c0_subexpr! redsInsSub from kissat_sort_reducibles_body at
  [to_jnz, jnzF, to_jnz, jnzT, to_group]
private c0_subexpr! redsRadixSub from kissat_sort_reducibles_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group]
private c0_subexpr! redsRadixShiftSub from redsRadixSub at
  [body 0, to_jnz, jnzF, to_group]
private c0_subexpr! redsHeapSub from kissat_sort_reducibles_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]

/-! ## Local Invariants, Focus Helpers & Pure Step Lemmas -/

private abbrev RadixHeap (hp : BitVec 64) (h : FullHdr) (ar rr : List (BitVec 32))
    (ranks : List (BitVec 64)) (src dst : BitVec 64) (srcArr dstArr : List (BitVec 32))
    (cntP : BitVec 64) (cnt : List (BitVec 64)) (RT : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
    array64 h.scratch_buf ranks ⋆ array (t := i32) src srcArr ⋆ array (t := i32) dst dstArr ⋆
    array64 cntP cnt ⋆ RT

private abbrev IdxLt (xs : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ k < n, (xs[k]?.getD 0#32).toNat < n

section Focus
variable {hp src dst cntP : BitVec 64} {h : FullHdr} {ar rr sb srcA dstA : List (BitVec 32)}
  {rks cnt : List (BitVec 64)} {R RT : Mem 64 → Prop} {m : Mem 64}

private theorem srm_ar (hm : (SortRedsMem hp h ar rr sb ⋆ R) m) :
    (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.red_refs rr ⋆
      array (t := i32) h.scratch_buf sb ⋆ R)) m := by dsimp only [SortRedsMem] at hm; framecalc
private theorem srm_rr (hm : (SortRedsMem hp h ar rr sb ⋆ R) m) :
    (array (t := i32) h.red_refs rr ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.scratch_buf sb ⋆ R)) m := by dsimp only [SortRedsMem] at hm; framecalc
private theorem srm_of_rr (hm : (array (t := i32) h.red_refs rr ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf sb ⋆ R)) m) :
    (SortRedsMem hp h ar rr sb ⋆ R) m := by dsimp only [SortRedsMem]; framecalc
private theorem rh_ar (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.red_refs rr ⋆
      array64 h.scratch_buf rks ⋆ array (t := i32) src srcA ⋆ array (t := i32) dst dstA ⋆
      array64 cntP cnt ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_rr (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array (t := i32) h.red_refs rr ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array64 h.scratch_buf rks ⋆ array (t := i32) src srcA ⋆ array (t := i32) dst dstA ⋆
      array64 cntP cnt ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_rks (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array64 h.scratch_buf rks ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) src srcA ⋆ array (t := i32) dst dstA ⋆
      array64 cntP cnt ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_of_rks (hm : (array64 h.scratch_buf rks ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ array (t := i32) src srcA ⋆
    array (t := i32) dst dstA ⋆ array64 cntP cnt ⋆ RT)) m) :
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m := by dsimp only [RadixHeap]; framecalc
private theorem rh_src (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array (t := i32) src srcA ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆ array (t := i32) dst dstA ⋆
      array64 cntP cnt ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_of_src (hm : (array (t := i32) src srcA ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆
    array (t := i32) dst dstA ⋆ array64 cntP cnt ⋆ RT)) m) :
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m := by dsimp only [RadixHeap]; framecalc
private theorem rh_dst (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array (t := i32) dst dstA ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆ array (t := i32) src srcA ⋆
      array64 cntP cnt ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_of_dst (hm : (array (t := i32) dst dstA ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆
    array (t := i32) src srcA ⋆ array64 cntP cnt ⋆ RT)) m) :
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m := by dsimp only [RadixHeap]; framecalc
private theorem rh_cnt (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array64 cntP cnt ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆ array (t := i32) src srcA ⋆
      array (t := i32) dst dstA ⋆ RT)) m := by dsimp only [RadixHeap] at hm; framecalc
private theorem rh_of_cnt (hm : (array64 cntP cnt ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array64 h.scratch_buf rks ⋆ array (t := i32) src srcA ⋆
    array (t := i32) dst dstA ⋆ RT)) m) :
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m := by dsimp only [RadixHeap]; framecalc
private theorem rh_swap (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    RadixHeap hp h ar rr rks dst src dstA srcA cntP cnt RT m := by
  dsimp only [RadixHeap] at hm ⊢; framecalc
private theorem rh_cp2 (hm : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m) :
    (array (t := i32) h.red_refs rr ⋆ array (t := i32) dst dstA ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array64 h.scratch_buf rks ⋆
        array (t := i32) src srcA ⋆ array64 cntP cnt ⋆ RT)) m := by
  dsimp only [RadixHeap] at hm; framecalc
private theorem rh_of_cp2 (hm : (array (t := i32) h.red_refs rr ⋆ array (t := i32) dst dstA ⋆
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array64 h.scratch_buf rks ⋆
      array (t := i32) src srcA ⋆ array64 cntP cnt ⋆ RT)) m) :
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m := by dsimp only [RadixHeap]; framecalc

end Focus

private theorem idxLt_getElem {xs : List (BitVec 32)} {n k : Nat}
    (hlt : IdxLt xs n) (hk : k < n) (hk_len : k < xs.length) :
    (xs[k]'hk_len).toNat < n := by
  have h := hlt k hk; rwa [List.getElem?_eq_getElem hk_len, Option.getD_some] at h

private theorem idxLt_of_perm {src dst : List (BitVec 32)} {n : Nat}
    (hsrc : src.length = n) (hdst : dst.length = n)
    (hperm : (dst.take n).Perm (src.take n)) (hlt : IdxLt src n) : IdxLt dst n := by
  rw [List.take_of_length_le (Nat.le_of_eq hdst),
    List.take_of_length_le (Nat.le_of_eq hsrc)] at hperm
  intro k hk
  have hk_d : k < dst.length := hdst ▸ hk
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hperm.mem_iff.mp (List.getElem_mem hk_d))
  have h1 := hlt j (hsrc ▸ hj)
  rw [List.getElem?_eq_getElem hk_d, Option.getD_some, ← hjeq]
  rwa [List.getElem?_eq_getElem hj, Option.getD_some] at h1

private theorem radix_pair_ne {base n : BitVec 64} (hn_pos : 0 < n.toNat)
    (hn_lt : n.toNat < 2 ^ 32) :
    base + 2#64 * n * 4#64 + n * 4#64 ≠ base + 2#64 * n * 4#64 := by
  intro heq
  have ha := (base + 2#64 * n * 4#64).isLt
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, bv64_mul4_toNat (a := n) (by pruned_omega)] at h1
  omega

private theorem radix_init_step_pure {i0 : List (BitVec 32)} {i n : BitVec 64}
    (hi_lt : i.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32) (hi0_l : i0.length = n.toNat)
    (hprev : ∀ k < i.toNat, (i0[k]?.getD 0#32).toNat < n.toNat) :
    ∀ k < i.toNat + 1, ((i0.set i.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < n.toNat := by
  intro k hk
  by_cases hki : k = i.toNat
  · subst hki
    rw [List.getElem?_set_self (by pruned_omega), Option.getD_some,
      bv64_trunc32_toNat (Nat.lt_trans hi_lt hn_lt)]
    exact hi_lt
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hprev k (by pruned_omega)

/-! ## Branch 1: Insertion Sort (`n < 32`) -/

private theorem reds_load_key {Γ : Env} {Q : Post []} {X : XPost}
    {ar_ptr : BitVec 64} {ref : BitVec 32} {ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hm : (array (t := i32) ar_ptr ar ⋆ R) m) (hr_bd : ref.toNat + 2 < ar.length)
    (hk : ∀ kv : BitVec 64, wp Γ Q X (k (kv, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var ref, ())) fun p =>
       .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var ar_ptr, .var p.1, ())) fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ (Op.mk (.and i32) (.var ld, .imm 524287, ())) fun p =>
       .let_ (Op.mk (.not i32) (.var p.1, ())) fun p =>
       .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p =>
       .let_ (Op.mk (.sext 32 64) (.imm 32, ())) fun p1 =>
       .let_ (Op.mk (.shl i64) (.var p.1, .var p1.1, ())) fun p =>
       .let_ (Op.mk (.zext 32 64) (.var ref, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var p2.1, .imm 2, ())) fun p3 =>
       .let_ (Op.mk (.mul i64) (.var p3.1, .imm 4, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var ar_ptr, .var p4.1, ())) fun p5 =>
       .load i32 (.var p5.1) fun ld2 =>
       .let_ (Op.mk (.not i32) (.var ld2, ())) fun p6 =>
       .let_ (Op.mk (.zext 32 64) (.var p6.1, ())) fun p7 =>
       .let_ (Op.mk (.or i64) (.var p.1, .var p7.1, ())) k) m := by
  refine rdx_zext_load_u32 hm (by pruned_omega) ?_
  rw [wp_let_and_eq, wp_let_not_eq]
  refine rdx_zext_32_64 <| rdx_sext_32_64 ?_
  rw [wp_let_shl_eq, ite_eq_right (by decide)]
  refine bv_load_ar_off (off := 2) hm (by decide) hr_bd ?_
  rw [wp_let_not_eq]; refine rdx_zext_32_64 ?_; rw [wp_let_or_eq]; exact hk _

private theorem sort_reds_ins_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {ar rr sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hn_rr : n.toNat ≤ rr.length) (hn_gt1 : 1 < n.toNat) (hrefs : RedRefsBounded ar rr n.toNat)
    (hm : (SortRedsMem hp h ar rr sb ⋆ R) m)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    wp Γ Q X (redsInsSub n h.red_refs h.arena) m := by
  dsimp only [redsInsSub]
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (·.1) (fun (i, _) => n.toNat - i.toNat)
    (fun (i, rr1) m1 => i.toNat ≤ n.toNat ∧ rr1.length = rr.length ∧
      RedRefsSubset rr rr1 n.toNat ∧ (SortRedsMem hp h ar rr1 sb ⋆ R) m1)
    (fun _ hL => by
      rw [wp_jump]
      exact hL (1#64, rr) m ⟨by change 1 ≤ n.toNat; pruned_omega, rfl,
        redRefsSubset_refl rr n.toNat, hm⟩)
    fun _ ⟨i, rr1⟩ m1 ⟨hi_le, hlen1, hsub1, hm1⟩ hL => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_)
    (fun _ => by rw [wp_ret]; exact hQ rr1 sb m1 hlen1 rfl hsub1 hm1)
  have hi_rr : i.toNat < rr1.length := hlen1 ▸ Nat.lt_of_lt_of_le hi_lt hn_rr
  have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
  have hx_bd := redRefsBounded_getElem (redRefsBounded_of_subset hrefs hsub1) hi_lt hi_rr
  obtain ⟨jx, hjx, hxeq⟩ := hsub1 i.toNat hi_lt
  have hxeq' : rr[jx]? = some (rr1[i.toNat]'hi_rr) := by
    rw [← hxeq, List.getElem?_eq_getElem hi_rr]
  refine bv_load_u32 (srm_rr hm1) hi_rr <| reds_load_key (srm_ar hm1) hx_bd fun kx => ?_
  let InInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (j, rr2) m2 =>
    j.toNat ≤ i.toNat ∧ rr2.length = rr.length ∧
    (∀ k < n.toNat, k ≠ j.toNat → ∃ j0 < n.toNat, rr2[k]? = rr[j0]?) ∧
    (SortRedsMem hp h ar rr2 sb ⋆ R) m2
  refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
    (β := BitVec 64 × List (BitVec 32)) (α := BitVec 64 × List (BitVec 32))
    (fun b => (b.1, ())) InInv (fun s => (s.1, ())) (fun s => s.1.toNat) InInv ?_ ?_ ?_
  · rintro _ ⟨j, rr2⟩ m2 ⟨hj_le, hlen2, hmem2, hm2⟩
    rw [Blocks.get_here]; dsimp only
    have hj_rr : j.toNat < rr2.length :=
      hlen2 ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hj_le hi_lt) hn_rr
    refine bv_store_u32 (srm_rr hm2) hj_rr fun m3 hm3 => ?_
    rw [wp_let_add_eq, wp_jump]
    exact hL (i + 1#64, rr2.set j.toNat (rr1[i.toNat]'hi_rr)) m3
      (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hlen2],
       ins_finish_step hj_rr hjx hxeq' hmem2, srm_of_rr hm3⟩
  · rintro Jbrk _ ⟨j, rr2⟩ m2 hBk hL2 ⟨hj_le, hlen2, hmem2, hm2⟩
    rw [Blocks.get_here]; dsimp only
    have hbk : wp (rs := []) Γ Q X (.jump Jbrk (.var j, ())) m2 := by
      rw [wp_jump]; exact hBk (j, rr2) m2 ⟨hj_le, hlen2, hmem2, hm2⟩
    refine bv_jnz_ugt0 (fun hj_pos => ?_) hbk
    have hjm1 : (j - 1#64).toNat = j.toNat - 1 := by bv_arith
    have hj_rr : j.toNat < rr2.length :=
      hlen2 ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hj_le hi_lt) hn_rr
    have hjm1_rr : (j - 1#64).toNat < rr2.length := by rw [hjm1]; pruned_omega
    obtain ⟨jy, hjy, hyeq⟩ := hmem2 (j - 1#64).toNat (by rw [hjm1]; pruned_omega)
      (by rw [hjm1]; pruned_omega)
    have hy_bd := hrefs jy hjy
    rw [← hyeq, List.getElem?_eq_getElem hjm1_rr, Option.getD_some] at hy_bd
    have hyeq' : rr[jy]? = some (rr2[(j - 1#64).toNat]'hjm1_rr) := by
      rw [← hyeq, List.getElem?_eq_getElem hjm1_rr]
    refine bv_sub_u64 <| bv_load_u32 (srm_rr hm2) hjm1_rr <|
      reds_load_key (srm_ar hm2) hy_bd fun ky => ?_
    refine rdx_jnz_ule (fun _ => hbk) (fun _ => ?_)
    refine bv_store_u32 (srm_rr hm2) hj_rr fun m3 hm3 => ?_
    rw [wp_let_sub_eq, wp_jump]
    exact hL2 (j - 1#64, rr2.set j.toNat (rr2[(j - 1#64).toNat]'hjm1_rr)) m3
      (by dsimp only; rw [hjm1]; pruned_omega)
      ⟨by rw [hjm1]; pruned_omega, by rw [List.length_set, hlen2],
       fun k hk _ => ins_finish_step hj_rr hjy hyeq' hmem2 k hk, srm_of_rr hm3⟩
  · intro _ _ _ hL2; rw [wp_jump]
    exact hL2 (i, rr1) m1 ⟨Nat.le_refl _, hlen1, fun k hk _ => hsub1 k hk, hm1⟩

/-! ## Branch 2: 8-Pass LSD Radix Sort -/

private theorem sort_reds_radix_shift_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n i : BitVec 64}
    {h : FullHdr} {ar rr sb i0 idx1_0 tail : List (BitVec 32)} {rks cnt0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn_rr : n.toNat ≤ rr.length) (hn_lt : n.toNat < 2 ^ 32) (hn_gt1 : 1 < n.toNat)
    (hcap : 4 * n.toNat + 512 ≤ sb.length)
    (hrk_l : rks.length = n.toNat) (hi0_l : i0.length = n.toNat) (hi1_0 : idx1_0.length = n.toNat)
    (hcnt0 : cnt0.length = 256) (htail : tail.length = sb.length - (4 * n.toNat + 512))
    (hi0_lt : IdxLt i0 n.toNat)
    (hm0 : RadixHeap hp h ar rr rks (h.scratch_buf + 2#64 * n * 4#64)
      (h.scratch_buf + 2#64 * n * 4#64 + n * 4#64) i0 idx1_0 (h.scratch_buf + 2#64 * n * 8#64) cnt0
      (array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))) tail ⋆ R) m0)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    wp Γ Q X (redsRadixShiftSub n h.red_refs h.scratch_buf (h.scratch_buf + 2#64 * n * 4#64)
      (h.scratch_buf + 2#64 * n * 4#64 + n * 4#64) (h.scratch_buf + 2#64 * n * 8#64) i) m0 := by
  have hn64 : n.toNat < 2 ^ 64 := Nat.lt_trans hn_lt (by decide)
  let tailP := h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
  let RT : Mem 64 → Prop := array (t := i32) tailP tail ⋆ R
  let idx0P := h.scratch_buf + 2#64 * n * 4#64
  let idx1P := idx0P + n * 4#64
  let cntP := h.scratch_buf + 2#64 * n * 8#64
  let PassInv (src' dst' : BitVec 64)
      (srcA' dstA' : List (BitVec 32)) (cnt' : List (BitVec 64)) (mP : Mem 64) : Prop :=
    ((src' = idx0P ∧ dst' = idx1P) ∨ (src' = idx1P ∧ dst' = idx0P)) ∧
    srcA'.length = n.toNat ∧ dstA'.length = n.toNat ∧ cnt'.length = 256 ∧
    IdxLt srcA' n.toNat ∧ RadixHeap hp h ar rr rks src' dst' srcA' dstA' cntP cnt' RT mP
  dsimp only [redsRadixShiftSub]
  refine wp_while_state (ts := [i64, i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 64))
    (fun (iv, s, d, sh, _) => (iv, s, d, sh, ())) (fun (_, _, _, sh, _) => 64 - sh.toNat)
    (fun (_, s, d, sh, sA, dA, c) m1 => sh.toNat ≤ 64 ∧ sh.toNat % 8 = 0 ∧ PassInv s d sA dA c m1)
    (fun _ hLs => by
      rw [wp_jump]
      exact hLs (i, idx0P, idx1P, 0#64, i0, idx1_0, cnt0) m0
        ⟨Nat.zero_le _, rfl, .inl ⟨rfl, rfl⟩, hi0_l, hi1_0, hcnt0, hi0_lt, hm0⟩)
    fun _ ⟨_, src, dst, shift, srcA, dstA, cnt⟩ m1
      ⟨hsh_le, hsh_mod, hsd, hsrc_l, hdst_l, hcnt_l, hsrc_lt, hm1⟩ hLs => ?_
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_ult (fun hsh_lt => ?_) (fun _ => ?_)
  · change shift.toNat < 64 at hsh_lt
    let keyFn : Nat → Nat := fun k =>
      ((rks[(srcA[k]?.getD 0#32).toNat]?.getD 0#64 >>> shift.toNat) &&& 255#64).toNat
    refine rdx_zero_cnt64_wp (hcnt_l ▸ Nat.le_refl 256) (rh_cnt hm1)
      fun bZ cntZ m2 _ hcz_l hcz_0 hm2 => ?_
    refine wp_while_state (ts := [i64, i64, i64])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64))
      (fun (ic, lo, hi, _) => (ic, lo, hi, ())) (fun (ic, _) => n.toNat - ic.toNat)
      (fun (ic, _, _, cntC) m3 => ic.toNat ≤ n.toNat ∧ cntC.length = 256 ∧
        (∀ k < 256, (cntC[k]?.getD 0#64).toNat = rdxCount keyFn ic.toNat k) ∧
        RadixHeap hp h ar rr rks src dst srcA dstA cntP cntC RT m3)
      (fun _ hLi => by
        rw [wp_jump]
        refine hLi (0#64, 255#64, 0#64, cntZ) m2
          ⟨Nat.zero_le _, hcz_l.trans hcnt_l, fun k hk => ?_, rh_of_cnt hm2⟩
        rw [bv64_zero_toNat, rdxCount_zero, hcz_0 k hk, Option.getD_some]; rfl)
      fun _ ⟨ic, lo, hi, cntC⟩ m3 ⟨hic_le, hcc_l, hcc_eq, hm3⟩ hLi => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hic_lt => ?_) (fun hic_ge => ?_)
    · have hic_s : ic.toNat < srcA.length := hsrc_l ▸ hic_lt
      have hip1 : (ic + 1#64).toNat = ic.toNat + 1 := by bv_arith
      have hsid_lt := idxLt_getElem hsrc_lt hic_lt hic_s
      have hsid_r : (srcA[ic.toNat]'hic_s).toNat < rks.length := hrk_l ▸ hsid_lt
      let btv := (rks[(srcA[ic.toNat]'hic_s).toNat]'hsid_r >>> shift.toNat) &&& 255#64
      have hbt_lt : btv.toNat < 256 := bv64_byte_nat_lt _ _
      have hbt_c : btv.toNat < cntC.length := hcc_l ▸ hbt_lt
      have hbt_key : btv.toNat = keyFn ic.toNat := by
        dsimp only [btv, keyFn]
        rw [List.getElem?_eq_getElem hic_s, Option.getD_some,
          List.getElem?_eq_getElem hsid_r, Option.getD_some]
      refine bv_load_u32 (rh_src hm3) hic_s <| rdx_zext_load_u64 (rh_rks hm3) hsid_r <|
        rdx_byte64 hsh_lt <| rdx_addr_u64 <| rdx_load_u64 (rh_cnt hm3) hbt_c <|
        bv_add_u64 <| rdx_store_at_u64 (rh_cnt hm3) hbt_c fun m3' hm3' => ?_
      refine wp_join_state_pure (ts := [i64]) (fun x : BitVec 64 => (x, ())) (fun _ => True)
        (fun _ lo' _ => ?_) (fun _ hJl =>
          rdx_jnz_ult (fun _ => by rw [wp_jump]; exact hJl _ trivial)
            (fun _ => by rw [wp_jump]; exact hJl _ trivial))
      rw [Blocks.get_here]; dsimp only
      refine wp_join_state_pure (ts := [i64]) (fun x : BitVec 64 => (x, ())) (fun _ => True)
        (fun _ hi' _ => ?_) (fun _ hJh =>
          rdx_jnz_ugt (fun _ => by rw [wp_jump]; exact hJh _ trivial)
            (fun _ => by rw [wp_jump]; exact hJh _ trivial))
      rw [Blocks.get_here]; dsimp only; rw [wp_let_add_eq, wp_jump]
      exact hLi (ic + 1#64, lo', hi', cntC.set btv.toNat (cntC[btv.toNat]'hbt_c + 1#64)) m3'
        (by dsimp only; rw [hip1]; pruned_omega)
        ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hcc_l],
         by rw [hip1]; exact rdx_hist_step64 (by pruned_omega) hbt_lt hbt_c hbt_key hcc_eq,
         rh_of_cnt hm3'⟩
    · have hic_eq : ic.toNat = n.toNat := Nat.le_antisymm hic_le hic_ge
      have hhist_n : ∀ k < 256, (cntC[k]?.getD 0#64).toNat = rdxCount keyFn n.toNat k :=
        fun k hk => hic_eq ▸ hcc_eq k hk
      refine wp_join_state (ts := [i64, i64, i64, i64])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
          List (BitVec 32) × List (BitVec 32) × List (BitVec 64))
        (fun (i', s', d', b', _) => (i', s', d', b', ()))
        (fun (_, s', d', _, sA', dA', c') mP => PassInv s' d' sA' dA' c' mP) ?_ ?_
      · rintro _ ⟨i', src', dst', _, srcA', dstA', cnt'⟩ mP hP
        rw [Blocks.get_here]; dsimp only
        have hsh8 : (shift + 8#64).toNat = shift.toNat + 8 :=
          bv64_add_off_toNat 8 (by pruned_omega)
        rw [wp_let_add_eq, wp_jump]
        exact hLs (i', src', dst', shift + 8#64, srcA', dstA', cnt') mP
          (by dsimp only; rw [hsh8]; pruned_omega)
          ⟨by rw [hsh8]; pruned_omega, by rw [hsh8]; omega, hP⟩
      · intro _ hJp
        refine rdx_jnz_ne (fun _ => ?_) (fun _ => by
          rw [wp_jump]
          exact hJp (ic, src, dst, bZ, srcA, dstA, cntC) m3
            ⟨hsd, hsrc_l, hdst_l, hcc_l, hsrc_lt, hm3⟩)
        refine rdx_prefix_cnt64_wp hn64 (hcc_l ▸ Nat.le_refl 256) hhist_n (rh_cnt hm3)
          fun bp _ cntP4 m4 _ hcp_l hpref4 hm4 => ?_
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32) × List (BitVec 64))
          (·.1) (fun (is_, _) => n.toNat - is_.toNat)
          (fun (is_, dstS, cntS) m5 => is_.toNat ≤ n.toNat ∧ dstS.length = n.toNat ∧
            cntS.length = 256 ∧
            (∀ k < 256, (cntS[k]?.getD 0#64).toNat =
              rdxPrefix keyFn n.toNat k + rdxCount keyFn is_.toNat k) ∧
            (∀ j < is_.toNat, dstS[rdxPlace keyFn n.toNat j]? = srcA[j]?) ∧
            RadixHeap hp h ar rr rks src dst srcA dstS cntP cntS RT m5)
          (fun _ hLsc => by
            rw [wp_jump]
            refine hLsc (0#64, dstA, cntP4) m4
              ⟨Nat.zero_le _, hdst_l, hcp_l.trans hcc_l, fun k hk => ?_,
               fun _ h => absurd h (Nat.not_lt_zero _), rh_of_cnt hm4⟩
            rw [bv64_zero_toNat, rdxCount_zero, Nat.add_zero]; exact hpref4 k hk)
          fun _ ⟨is_, dstS, cntS⟩ m5 ⟨his_le, hds_l, hcs_l, hcs_eq, hplace, hm5⟩ hLsc => ?_
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_ult (fun his_lt => ?_) (fun his_ge => ?_)
        · have his_s : is_.toNat < srcA.length := hsrc_l ▸ his_lt
          have hip1 : (is_ + 1#64).toNat = is_.toNat + 1 := by bv_arith
          have hid_lt := idxLt_getElem hsrc_lt his_lt his_s
          have hid_r : (srcA[is_.toNat]'his_s).toNat < rks.length := hrk_l ▸ hid_lt
          let btv := (rks[(srcA[is_.toNat]'his_s).toNat]'hid_r >>> shift.toNat) &&& 255#64
          have hbt_lt : btv.toNat < 256 := bv64_byte_nat_lt _ _
          have hbt_c : btv.toNat < cntS.length := hcs_l ▸ hbt_lt
          have hbt_key : btv.toNat = keyFn is_.toNat := by
            dsimp only [btv, keyFn]
            rw [List.getElem?_eq_getElem his_s, Option.getD_some,
              List.getElem?_eq_getElem hid_r, Option.getD_some]
          obtain ⟨_, hp_lt_d, hcs_next, hplace_next⟩ :=
            rdx_scatter_step64 his_lt (Nat.le_of_eq hsrc_l.symm) (Nat.le_of_eq hds_l.symm)
              hn64 hbt_lt hbt_c hbt_key hcs_eq hplace
          let pos := cntS[btv.toNat]'hbt_c
          refine bv_load_u32 (rh_src hm5) his_s <| rdx_zext_load_u64 (rh_rks hm5) hid_r <|
            rdx_byte64 hsh_lt <| rdx_load_u64 (rh_cnt hm5) hbt_c <|
            bv_store_u32 (rh_dst hm5) hp_lt_d fun m5' hm5' => ?_
          have hm5'' := rh_of_dst hm5'
          refine rdx_addr_u64 <| rdx_load_u64 (rh_cnt hm5'') hbt_c <| bv_add_u64 <|
            rdx_store_at_u64 (rh_cnt hm5'') hbt_c fun m6 hm6 => ?_
          rw [wp_let_add_eq, wp_jump]
          exact hLsc (is_ + 1#64, dstS.set pos.toNat (srcA[is_.toNat]'his_s),
              cntS.set btv.toNat (pos + 1#64)) m6
            (by dsimp only; rw [hip1]; pruned_omega)
            ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hds_l],
             by rw [List.length_set, hcs_l], by rw [hip1]; exact hcs_next,
             by rw [hip1]; exact hplace_next, rh_of_cnt hm6⟩
        · have his_eq : is_.toNat = n.toNat := Nat.le_antisymm his_le his_ge
          have hperm := rdx_scatter_perm (Nat.le_of_eq hsrc_l.symm)
            (Nat.le_of_eq hds_l.symm) (fun j hj => hplace j (his_eq ▸ hj))
          rw [wp_jump]
          exact hJp (is_, dst, src, bp, dstS, srcA, cntS) m5
            ⟨hsd.elim (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => .inl ⟨h2, h1⟩),
             hds_l, hsrc_l, hcs_l, idxLt_of_perm hsrc_l hds_l hperm hsrc_lt, rh_swap hm5⟩
  · have hidx_ne : idx1P ≠ idx0P := radix_pair_ne (by pruned_omega) hn_lt
    refine wp_join_group (ts := [i64]) (fun (tmprr, ()) mt => m1 = mt ∧ dst = tmprr) ?_
      (fun Jt hJt => rdx_jnz_eq
        (fun heq => by
          dsimp only [Arg.val] at heq; rw [wp_jump]
          rcases hsd with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hJt _ m1 ⟨rfl, rfl⟩
          · exact absurd heq hidx_ne)
        (fun hne => by
          dsimp only [Arg.val] at hne; rw [wp_jump]
          rcases hsd with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd rfl hne
          · exact hJt _ m1 ⟨rfl, rfl⟩))
    rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; rw [Blocks.get_here]; dsimp only
    refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
      (·.1) (fun (ic1, _) => n.toNat - ic1.toNat)
      (fun (ic1, dst1) m2 => ic1.toNat ≤ n.toNat ∧ dst1.length = n.toNat ∧
        (∀ k < ic1.toNat, ∃ j < n.toNat, dst1[k]? = rr[j]?) ∧
        RadixHeap hp h ar rr rks src dst srcA dst1 cntP cnt RT m2)
      (fun _ hLc1 => by
        rw [wp_jump]
        exact hLc1 (0#64, dstA) m1
          ⟨Nat.zero_le _, hdst_l, fun _ hk => absurd hk (Nat.not_lt_zero _), hm1⟩)
      fun _ ⟨ic1, dst1⟩ m2 ⟨hic1_le, hd1_l, hd1_sub, hm2⟩ hLc1 => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hic1_lt => ?_) (fun hic1_ge => ?_)
    · have hic1_s : ic1.toNat < srcA.length := hsrc_l ▸ hic1_lt
      have hip1 : (ic1 + 1#64).toNat = ic1.toNat + 1 := by bv_arith
      have hsid_lt := idxLt_getElem hsrc_lt hic1_lt hic1_s
      have hsid_rr : (srcA[ic1.toNat]'hic1_s).toNat < rr.length :=
        Nat.lt_of_lt_of_le hsid_lt hn_rr
      have hic1_d : ic1.toNat < dst1.length := hd1_l ▸ hic1_lt
      refine rdx_addr_u32 <| bv_load_u32 (rh_src hm2) hic1_s <|
        rdx_zext_load_u32 (rh_rr hm2) hsid_rr <|
        rdx_store_at_u32 (rh_dst hm2) hic1_d fun m2' hm2' => ?_
      rw [wp_let_add_eq, wp_jump]
      refine hLc1 (ic1 + 1#64, dst1.set ic1.toNat (rr[(srcA[ic1.toNat]'hic1_s).toNat]'hsid_rr)) m2'
        (by dsimp only; rw [hip1]; pruned_omega)
        ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hd1_l], fun k hk => ?_, rh_of_dst hm2'⟩
      rw [hip1] at hk
      by_cases hki : k = ic1.toNat
      · subst hki
        exact ⟨_, hsid_lt, by rw [List.getElem?_set_self hic1_d, List.getElem?_eq_getElem hsid_rr]⟩
      · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hd1_sub k (by pruned_omega)
    · have hic1_eq : ic1.toNat = n.toNat := Nat.le_antisymm hic1_le hic1_ge
      refine rdx_copy_u32_wp hn_rr (Nat.le_of_eq hd1_l.symm) (rh_cp2 hm2)
        fun _ rr1 m3 _ hr1_l hcp2 _ hm3 => ?_
      rw [wp_ret]; have hm3' := rh_of_cp2 hm3
      have hm_m : ∃ sb' : List (BitVec 32), sb'.length = sb.length ∧
          (array (t := i32) h.scratch_buf sb' ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.red_refs rr1 ⋆ R)) m3 := by
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact scratch_buf_radix_merge hcap hrk_l hsrc_l hd1_l hcnt_l htail
            (by dsimp only [RadixHeap, RT, tailP, idx0P, idx1P, cntP] at hm3'; framecalc using hm3')
        · exact scratch_buf_radix_merge hcap hrk_l hd1_l hsrc_l hcnt_l htail
            (by dsimp only [RadixHeap, RT, tailP, idx0P, idx1P, cntP] at hm3'; framecalc using hm3')
      obtain ⟨sb', hsb'_len, hmb'⟩ := hm_m
      refine hQ rr1 sb' m3 hr1_l hsb'_len (fun k hk => ?_)
        (by dsimp only [SortRedsMem]; framecalc using hmb')
      obtain ⟨j, hj, heq⟩ := hd1_sub k (hic1_eq ▸ hk)
      exact ⟨j, hj, (hcp2 k hk).trans heq⟩

private theorem sort_reds_radix_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {ar rr sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hn_rr : n.toNat ≤ rr.length) (hn_lt : n.toNat < 2 ^ 32) (hn_gt1 : 1 < n.toNat)
    (hcap : 4 * n.toNat + 512 ≤ sb.length) (hrefs : RedRefsBounded ar rr n.toNat)
    (hm : (SortRedsMem hp h ar rr sb ⋆ R) m)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    wp Γ Q X (redsRadixSub n h.red_refs h.arena h.scratch_buf (h.scratch_buf + 2#64 * n * 4#64)
      (h.scratch_buf + 2#64 * n * 4#64 + n * 4#64) (h.scratch_buf + 2#64 * n * 8#64)) m := by
  let tailP := h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
  have hm_sb : (array (t := i32) h.scratch_buf sb ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ R)) m := by
    dsimp only [SortRedsMem] at hm; framecalc using hm
  obtain ⟨ranks0, idx0_0, idx1_0, cnt0, tail, hrk0, hi0_0, hi1_0, hcnt0, htail, hm_sp⟩ :=
    scratch_buf_radix_split hn_lt hcap hm_sb
  let RT : Mem 64 → Prop := array (t := i32) tailP tail ⋆ R
  let idx0P := h.scratch_buf + 2#64 * n * 4#64
  let idx1P := idx0P + n * 4#64
  let cntP := h.scratch_buf + 2#64 * n * 8#64
  have hm_r0 : RadixHeap hp h ar rr ranks0 idx0P idx1P idx0_0 idx1_0 cntP cnt0 RT m := by
    dsimp only [RadixHeap, RT, tailP, idx0P, idx1P, cntP]; framecalc using hm_sp
  clear hm hm_sb hm_sp; dsimp only [redsRadixSub]
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 64) × List (BitVec 32))
    (·.1) (fun (i, _) => n.toNat - i.toNat)
    (fun (i, rks, i0) m0 => i.toNat ≤ n.toNat ∧ rks.length = n.toNat ∧ i0.length = n.toNat ∧
      (∀ k < i.toNat, (i0[k]?.getD 0#32).toNat < n.toNat) ∧
      RadixHeap hp h ar rr rks idx0P idx1P i0 idx1_0 cntP cnt0 RT m0)
    (fun _ hL0 => by
      rw [wp_jump]
      exact hL0 (0#64, ranks0, idx0_0) m
        ⟨Nat.zero_le _, hrk0, hi0_0, fun _ hk => absurd hk (Nat.not_lt_zero _), hm_r0⟩)
    fun _ ⟨i, rks, i0⟩ m0 ⟨hi_le, hrk_l, hi0_l, hi0_lt, hm0⟩ hL0 => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · have hi_rr : i.toNat < rr.length := Nat.lt_of_lt_of_le hi_lt hn_rr
    have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
    have hr_bd := redRefsBounded_getElem hrefs hi_lt hi_rr
    refine bv_load_u32 (rh_rr hm0) hi_rr <| rdx_zext_load_u32 (rh_ar hm0) (by pruned_omega) ?_
    rw [wp_let_and_eq]
    refine bv_load_ar_off (off := 2) (rh_ar hm0) (by decide) hr_bd <| rdx_addr_u64 ?_
    rw [wp_let_sub_eq, ite_eq_right (by decide)]
    refine rdx_zext_32_64 <| rdx_sext_32_64 ?_
    rw [wp_let_shl_eq, ite_eq_right (by decide), wp_let_sub_eq, ite_eq_right (by decide)]
    refine rdx_zext_32_64 ?_; rw [wp_let_or_eq]
    refine rdx_store_at_u64 (rh_rks hm0) (hrk_l ▸ hi_lt) fun m0' hm0' => ?_
    refine rdx_addr_u32 <| rdx_trunc_64_32 ?_; dsimp only [Arg.val]
    refine rdx_store_at_u32 (rh_src (rh_of_rks hm0')) (hi0_l ▸ hi_lt) fun m0'' hm0'' => ?_
    rw [wp_let_add_eq, wp_jump]
    exact hL0 (i + 1#64, _, i0.set i.toNat (i.setWidth 32)) m0''
      (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hrk_l], by rw [List.length_set, hi0_l],
       by rw [hip1]; exact radix_init_step_pure hi_lt hn_lt hi0_l hi0_lt, rh_of_src hm0''⟩
  · have hi_eq : i.toNat = n.toNat := Nat.le_antisymm hi_le hi_ge
    exact sort_reds_radix_shift_wp hn_rr hn_lt hn_gt1 hcap hrk_l hi0_l hi1_0 hcnt0 htail
      (fun k hk => hi0_lt k (hi_eq ▸ hk)) hm0 hQ

/-! ## Branch 3: Heapsort Fallback -/

private theorem sort_reds_heap_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {ar rr sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSift : Γ.Has "kissat_reducible_sift" reducibleSiftSpec)
    (hn_rr : n.toNat ≤ rr.length) (hn_lt : n.toNat < 2 ^ 32) (hn_gt1 : 1 < n.toNat)
    (hrefs : RedRefsBounded ar rr n.toNat)
    (hm : (SortRedsMem hp h ar rr sb ⋆ R) m)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    wp Γ Q X (redsHeapSub n h.red_refs h.arena (n >>> (1 : Nat))) m := by
  dsimp only [redsHeapSub]
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (·.1) (fun (st, _) => st.toNat)
    (fun (st, rr1) m1 => st.toNat ≤ n.toNat ∧ rr1.length = rr.length ∧
      RedRefsSubset rr rr1 n.toNat ∧ (SortRedsMem hp h ar rr1 sb ⋆ R) m1)
    (fun _ hL1 => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      have hst0 : (n >>> (1 : Nat)).toNat ≤ n.toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      exact hL1 (n >>> (1 : Nat), rr) m ⟨hst0, rfl, redRefsSubset_refl rr n.toNat, hm⟩)
    fun _ ⟨st, rr1⟩ m1 ⟨hst_le, hlen1, hsub1, hm1⟩ hL1 => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ugt0 (fun hst_pos => ?_) ?_
  · have hsm1 : (st - 1#64).toNat = st.toNat - 1 := by bv_arith
    refine bv_sub_u64 ?_
    refine wp_call_of_spec _ _ (hSift _ m1 _ X ?_)
    dsimp only [reducibleSiftSpec, vals, Arg.val]
    refine ⟨ar, rr1, Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf sb ⋆ R,
      by rw [bv_OfNat_eq 64 1, hsm1]; pruned_omega, hlen1 ▸ hn_rr,
      Nat.lt_trans hn_lt (by decide),
      redRefsBounded_of_subset hrefs hsub1,
      by dsimp only [SortRedsMem] at hm1; framecalc using hm1,
      fun rr2 m2 hlen2 _ hsub2 hm2 => ?_⟩
    rw [wp_jump]
    exact hL1 (st - 1#64, rr2) m2 (by dsimp only; rw [hsm1]; pruned_omega)
      ⟨by rw [hsm1]; pruned_omega, hlen2.trans hlen1, redRefsSubset_trans hsub1 hsub2,
       by dsimp only [SortRedsMem]; framecalc using hm2⟩
  · have hnm1 : (n - 1#64).toNat = n.toNat - 1 := by bv_arith
    refine bv_sub_u64 ?_
    refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
      (·.1) (fun (ed, _) => ed.toNat)
      (fun (ed, rr2) m2 => ed.toNat < n.toNat ∧ rr2.length = rr.length ∧
        RedRefsSubset rr rr2 n.toNat ∧ (SortRedsMem hp h ar rr2 sb ⋆ R) m2)
      (fun _ hL2 => by
        rw [wp_jump]
        exact hL2 (n - 1#64, rr1) m1 ⟨by rw [hnm1]; pruned_omega, hlen1, hsub1, hm1⟩)
      fun _ ⟨ed, rr2⟩ m2 ⟨hed_lt, hlen2, hsub2, hm2⟩ hL2 => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ugt0 (fun hed_pos => ?_)
      (by rw [wp_ret]; exact hQ rr2 sb m2 hlen2 rfl hsub2 hm2)
    have hem1 : (ed - 1#64).toNat = ed.toNat - 1 := by bv_arith
    have h0_rr : 0 < rr2.length := by pruned_omega
    have hed_rr : ed.toNat < rr2.length := hlen2 ▸ Nat.lt_of_lt_of_le hed_lt hn_rr
    have hsw := list_swap_subset (n := n.toNat) h0_rr hed_rr (by pruned_omega) hed_lt
    let rr_sw := (rr2.set 0 (rr2[ed.toNat]'hed_rr)).set ed.toNat (rr2[0]'h0_rr)
    have hsub_sw : RedRefsSubset rr rr_sw n.toNat := redRefsSubset_trans hsub2 hsw.2
    have hb_sw : RedRefsBounded ar rr_sw ed.toNat := fun k hk =>
      redRefsBounded_of_subset hrefs hsub_sw k (Nat.lt_trans hk hed_lt)
    refine rdx_swap0_u32 (srm_rr hm2) h0_rr hed_rr fun m2' hm2' => ?_
    refine wp_call_of_spec _ _ (hSift _ m2' _ X ?_)
    dsimp only [reducibleSiftSpec, vals, Arg.val]
    refine ⟨ar, rr_sw, Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf sb ⋆ R,
      Nat.zero_le _, by simp only [rr_sw, List.length_set, hlen2]; pruned_omega,
      Nat.lt_trans hed_lt (Nat.lt_trans hn_lt (by decide)), hb_sw, by framecalc using hm2',
      fun rr3 m3 hlen3 hout3 hsub3 hm3 => ?_⟩
    rw [wp_let_sub_eq, wp_jump]
    refine hL2 (ed - 1#64, rr3) m3 (by dsimp only; rw [hem1]; pruned_omega)
      ⟨by rw [hem1]; pruned_omega,
       by simp only [rr_sw, List.length_set, hlen2] at hlen3; exact hlen3,
       fun k hk => ?_, by dsimp only [SortRedsMem]; framecalc using hm3⟩
    by_cases hke : k < ed.toNat
    · obtain ⟨j, hj, heq⟩ := hsub3 k hke
      obtain ⟨j0, hj0, heq0⟩ := hsub_sw j (Nat.lt_trans hj hed_lt)
      exact ⟨j0, hj0, heq.trans heq0⟩
    · obtain ⟨j0, hj0, heq0⟩ := hsub_sw k hk
      exact ⟨j0, hj0, (hout3 k (Nat.le_of_not_lt hke)).trans heq0⟩

/-! ## Main WP Proof (`kissat_sort_reducibles_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_sort_reducibles` against `sortReduciblesSpec`. -/
public theorem kissat_sort_reducibles_wp (Γ : Env)
    (hSift : Γ.Has "kissat_reducible_sift" reducibleSiftSpec) :
    ∀ xs m Q X, sortReduciblesSpec xs m Q X →
      Func.wp Γ kissat_sort_reducibles_body xs m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨h, ar, rr, sb, R, hok, hm, hQ⟩
  obtain ⟨hn_rr, hn_lt, hsb_len, hsb_lt, hrefs⟩ := hok
  dsimp only [SortRedsMem] at hm
  unfold Func.wp kissat_sort_reducibles_body; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ rr sb m rfl rfl (redRefsSubset_refl rr n.toNat) hm
    · ftactic =>
        exact sort_reds_ins_wp hn_rr (by bv_arith) hrefs hm hQ
    · ftactic =>
        rename_i hc
        rw [show (4 : BitVec 64).toNat = 4 from rfl,
          show (512 : BitVec 64).toNat = 512 from rfl] at hc
        exact sort_reds_radix_wp hn_rr hn_lt (by bv_arith) (by rw [hsb_len]; pruned_omega)
          hrefs hm hQ
    · ftactic =>
        exact sort_reds_heap_wp hSift hn_rr hn_lt (by bv_arith) hrefs hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
