/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.Common.GrindMergeSortKit`: Shared Bottom-Up Merge-Sort Proof Combinators

Consolidates pure `List.Perm`, index-arithmetic, 1D/SoA slice-invariant, and C0 tail-drain /
prefix-copy WP combinators shared across the bottom-up `O(n log n)` merge-sort implementations in:
* `GrindCheckers.AC` (`ac_merge_run`, `ac_merge_pass`, `ac_sort_u32` over `u32` slices)
* `GrindCheckers.BvPoly` (`bvpoly_copy_range`, `bvpoly_merge_run`, `bvpoly_merge_pass`,
  `bvpoly_sort` over 3-plane SoA `u64` term arenas)
* `GrindCheckers.CommRing` (`crp_merge_pass`, `crp_sort_ix` over `u64` index arrays)

Arch-free, `<= std3`, zero `public import` of tactic modules.
-/

set_option autoImplicit false
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure `List.Perm` & Merge Index Arithmetic -/

public section

private theorem perm_step_left {α : Type} {out xs ys rhs : List α} {x : α}
    (h : List.Perm (out ++ (x :: xs) ++ ys) rhs) :
    List.Perm ((out ++ [x]) ++ xs ++ ys) rhs := by
  rw [List.append_assoc out [x] xs]
  exact h

private theorem perm_step_right {α : Type} {out xs ys rhs : List α} {y : α}
    (h : List.Perm (out ++ xs ++ (y :: ys)) rhs) :
    List.Perm ((out ++ [y]) ++ xs ++ ys) rhs := by
  have hswap : List.Perm ([y] ++ xs) (xs ++ [y]) := List.perm_append_comm
  have h1 : List.Perm ((out ++ [y]) ++ xs ++ ys) (out ++ ([y] ++ xs) ++ ys) := by
    simp only [List.append_assoc]; exact List.Perm.refl _
  have h2 : List.Perm (out ++ ([y] ++ xs) ++ ys) (out ++ (xs ++ [y]) ++ ys) :=
    (List.Perm.refl out).append hswap |>.append (List.Perm.refl ys)
  have h3 : out ++ (xs ++ [y]) ++ ys = out ++ xs ++ (y :: ys) := by
    simp only [List.append_assoc]; rfl
  exact h1.trans (h2.trans (h3 ▸ h))

private theorem merge_stepP_arith {lo mid hi p q o cap : Nat}
    (hlp : lo ≤ p) (hpLt : p < mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) :
    p + 1 ≤ mid ∧ o < cap ∧ o + 1 = (p + 1) + (q - mid) ∧
    0 + lo ≤ o ∧ lo ≤ o ∧ o + 1 - lo = (o - lo) + 1 ∧
    p + 1 - lo = (p - lo) + 1 ∧ lo + (o - lo) = o ∧ lo + (p - lo) = p := by
  have hmc : mid ≤ cap := Nat.le_trans hmq (Nat.le_trans hqh hhic)
  have hqc : q - mid ≤ cap - mid := Nat.sub_le_sub_right (Nat.le_trans hqh hhic) mid
  have hoLt : o < cap := by
    rw [hoEq]
    have hlt := Nat.add_lt_add_of_lt_of_le hpLt hqc
    rwa [Nat.add_sub_of_le hmc] at hlt
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  exact ⟨hpLt, hoLt, hoEq ▸ Nat.add_right_comm p (q - mid) 1,
    by rw [Nat.zero_add]; exact hlo, hlo, @Nat.sub_add_comm o 1 lo hlo,
    @Nat.sub_add_comm p 1 lo hlp, Nat.add_sub_of_le hlo, Nat.add_sub_of_le hlp⟩

private theorem merge_stepQ_arith {lo mid hi p q o cap : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqLt : q < hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) :
    q + 1 ≤ hi ∧ o < cap ∧ o + 1 = p + (q + 1 - mid) ∧
    0 + lo ≤ o ∧ lo ≤ o ∧ o + 1 - lo = (o - lo) + 1 ∧
    q + 1 - mid = (q - mid) + 1 ∧ lo + (o - lo) = o ∧ mid + (q - mid) = q := by
  have hmh : mid ≤ hi := Nat.le_trans hmq (Nat.le_of_lt hqLt)
  have hqm : q - mid < hi - mid := Nat.sub_lt_sub_right hmq hqLt
  have hoLt : o < cap := by
    rw [hoEq]
    have hlt := Nat.add_lt_add_of_le_of_lt hpm hqm
    rw [Nat.add_sub_of_le hmh] at hlt
    exact Nat.lt_of_lt_of_le hlt hhic
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  have hq1 : q + 1 - mid = (q - mid) + 1 := @Nat.sub_add_comm q 1 mid hmq
  exact ⟨hqLt, hoLt, by rw [hoEq, hq1, ← Nat.add_assoc],
    by rw [Nat.zero_add]; exact hlo, hlo, @Nat.sub_add_comm o 1 lo hlo,
    hq1, Nat.add_sub_of_le hlo, Nat.add_sub_of_le hmq⟩

private theorem merge_drain_arith {lo mid hi p q o : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hoEq : o = p + (q - mid)) :
    lo ≤ o ∧ o ≤ o + (mid - p) ∧
    o + (mid - p) - lo + (hi - q) = hi - lo ∧
    lo + (o + (mid - p) - lo) = o + (mid - p) ∧
    o - lo + (mid - p) = o + (mid - p) - lo ∧
    lo + (o - lo) = o ∧
    o + (mid - p) - o = mid - p ∧
    p - lo + (mid - p) = mid - lo ∧
    lo + (p - lo) = p ∧
    q - mid + (hi - q) = hi - mid ∧
    mid + (q - mid) = q ∧
    mid - lo + (hi - mid) = hi - lo ∧
    lo + (mid - lo) = mid := by
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  have hmo : lo ≤ o + (mid - p) := Nat.le_trans hlo (Nat.le_add_right _ _)
  have hlmi : lo ≤ mid := Nat.le_trans hlp hpm
  have hmh : mid ≤ hi := Nat.le_trans hmq hqh
  have hplm : p - lo + (mid - p) = mid - lo :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hpm hlp)
  have hqmh : q - mid + (hi - q) = hi - mid :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hqh hmq)
  have hmhl : mid - lo + (hi - mid) = hi - lo :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hmh hlmi)
  have ho_eq3 : o + (mid - p) = q := by
    rw [hoEq, Nat.add_right_comm, Nat.add_sub_of_le hpm, Nat.add_sub_of_le hmq]
  have h1 : o + (mid - p) - lo + (hi - q) = hi - lo := by
    rw [ho_eq3, Nat.add_comm]
    exact Nat.sub_add_sub_cancel hqh (Nat.le_trans hlmi hmq)
  exact ⟨hlo, Nat.le_add_right _ _, h1, Nat.add_sub_of_le hmo,
    (@Nat.sub_add_comm o (mid - p) lo hlo).symm, Nat.add_sub_of_le hlo,
    Nat.add_sub_cancel_left _ _, hplm, Nat.add_sub_of_le hlp, hqmh,
    Nat.add_sub_of_le hmq, hmhl, Nat.add_sub_of_le hlmi⟩

theorem mergePass_mid_hi_bounds {lo w n : BitVec 64}
    (hlo : lo.toNat < n.toNat) (hwpos : 0 < w.toNat)
    (hlow : (lo + w).toNat = lo.toNat + w.toNat)
    (hlow2 : (lo + w + w).toNat = lo.toNat + w.toNat + w.toNat) :
    let mid := if (lo + w).toNat < n.toNat then lo + w else n
    let hi := if (lo + w + w).toNat < n.toNat then lo + w + w else n
    lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ n.toNat ∧ lo.toNat < hi.toNat := by
  dsimp only
  by_cases hm : (lo + w).toNat < n.toNat
  · rw [ite_eq_left hm]
    by_cases hh : (lo + w + w).toNat < n.toNat
    · rw [ite_eq_left hh]
      exact ⟨hlow ▸ Nat.le_add_right _ _,
        by rw [hlow, hlow2]; exact Nat.le_add_right _ _, Nat.le_of_lt hh,
        by rw [hlow2]
           exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwpos) (Nat.le_add_right _ _)⟩
    · rw [ite_eq_right hh]
      exact ⟨hlow ▸ Nat.le_add_right _ _, Nat.le_of_lt hm, Nat.le_refl _, hlo⟩
  · rw [ite_eq_right hm]
    have hh : ¬ (lo + w + w).toNat < n.toNat := fun h =>
      hm (Nat.lt_of_le_of_lt (by rw [hlow, hlow2]; exact Nat.le_add_right _ _) h)
    rw [ite_eq_right hh]
    exact ⟨Nat.le_of_lt hlo, Nat.le_refl _, Nat.le_refl _, hlo⟩

theorem range_map_succ {α : Type} (f : Nat → α) (k : Nat) :
    (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private theorem bv64_add1_lt30 {x y : BitVec 64} (hxy : x.toNat < y.toNat) (hy : y.toNat < 2 ^ 30) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hxy hy)) (by decide))

/-! ## 2. Polymorphic 1D `List` Slice Merge-Step & Pass Combinators -/

theorem listMerge_init_perm {α : Type} (ss ds : List α) {lo mid hi : Nat}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) (hhi : hi ≤ ss.length) :
    List.Perm
      (((ds.drop lo).take (lo - lo)) ++ ((ss.drop lo).take (mid - lo)) ++
        ((ss.drop mid).take (hi - mid)))
      ((ss.drop lo).take (hi - lo)) := by
  rw [Nat.sub_self, List.take_zero, List.nil_append, drop_take_split ss lo mid hi hlm hmh hhi]

theorem listMerge_step_p {α : Type} {ss ds0 ds1 pk : List α} {lo mid hi p q o : Nat}
    {hvp : p < ss.length}
    (hlo_p : lo ≤ p) (hp_lt : p < mid) (hmid_q : mid ≤ q) (hq_hi : q ≤ hi)
    (hhi_s : hi ≤ ss.length) (hhi_d : hi ≤ ds1.length)
    (ho_eq : o = lo + (p - lo) + (q - mid))
    (hpref : ds1.take lo = ds0.take lo)
    (hpkeq : pk = ds1.set o (ss[p]'hvp))
    (hperm : List.Perm
      (((ds1.drop lo).take (o - lo)) ++ ((ss.drop p).take (mid - p)) ++
        ((ss.drop q).take (hi - q)))
      ((ss.drop lo).take (hi - lo))) :
    pk.take lo = ds0.take lo ∧
    List.Perm
      (((pk.drop lo).take ((o + 1) - lo)) ++ ((ss.drop (p + 1)).take (mid - (p + 1))) ++
        ((ss.drop q).take (hi - q)))
      ((ss.drop lo).take (hi - lo)) := by
  have ho_eq' : o = p + (q - mid) := by rw [ho_eq, Nat.add_sub_of_le hlo_p]
  have ha := merge_stepP_arith hlo_p hp_lt hmid_q hq_hi hhi_d ho_eq'
  have hms : mid ≤ ss.length := Nat.le_trans hmid_q (Nat.le_trans hq_hi hhi_s)
  refine ⟨?_, ?_⟩
  · rw [hpkeq, List.take_set_of_le ha.2.2.2.2.1]; exact hpref
  · rw [hpkeq, drop_take_set_succ' ds1 lo o _ ha.2.2.2.2.1 ha.2.1]
    rw [drop_take_cons_left ss p mid hp_lt hms] at hperm
    exact perm_step_left hperm

theorem listMerge_step_q {α : Type} {ss ds0 ds1 pk : List α} {lo mid hi p q o : Nat}
    {hvq : q < ss.length}
    (hlo_p : lo ≤ p) (hp_mid : p ≤ mid) (hmid_q : mid ≤ q) (hq_lt : q < hi)
    (hhi_s : hi ≤ ss.length) (hhi_d : hi ≤ ds1.length)
    (ho_eq : o = lo + (p - lo) + (q - mid))
    (hpref : ds1.take lo = ds0.take lo)
    (hpkeq : pk = ds1.set o (ss[q]'hvq))
    (hperm : List.Perm
      (((ds1.drop lo).take (o - lo)) ++ ((ss.drop p).take (mid - p)) ++
        ((ss.drop q).take (hi - q)))
      ((ss.drop lo).take (hi - lo))) :
    pk.take lo = ds0.take lo ∧
    List.Perm
      (((pk.drop lo).take ((o + 1) - lo)) ++ ((ss.drop p).take (mid - p)) ++
        ((ss.drop (q + 1)).take (hi - (q + 1))))
      ((ss.drop lo).take (hi - lo)) := by
  have ho_eq' : o = p + (q - mid) := by rw [ho_eq, Nat.add_sub_of_le hlo_p]
  have ha := merge_stepQ_arith hlo_p hp_mid hmid_q hq_lt hhi_d ho_eq'
  refine ⟨?_, ?_⟩
  · rw [hpkeq, List.take_set_of_le ha.2.2.2.2.1]; exact hpref
  · rw [hpkeq, drop_take_set_succ' ds1 lo o _ ha.2.2.2.2.1 ha.2.1]
    rw [drop_take_cons_left ss q hi hq_lt hhi_s] at hperm
    exact perm_step_right hperm

theorem listMerge_pass_combine {α : Type} {ss ds ds' : List α} {lo hi : Nat}
    (hlo : lo ≤ hi)
    (hprev : List.Perm (ds.take lo) (ss.take lo))
    (htk : ds'.take lo = ds.take lo)
    (hrun : List.Perm ((ds'.drop lo).take (hi - lo)) ((ss.drop lo).take (hi - lo))) :
    List.Perm (ds'.take hi) (ss.take hi) := by
  have hsplit : ∀ xs : List α, xs.take hi = xs.take lo ++ (xs.drop lo).take (hi - lo) :=
    fun xs => by conv => lhs; rw [(Nat.add_sub_of_le hlo).symm, List.take_add]
  rw [hsplit ds', hsplit ss, htk]
  exact hprev.append hrun

/-! ## 3. Abstract `MergeSliceOps` & 3-Plane SoA Arena Split/Rejoin -/

end

@[expose] public section

structure MergeSliceOps (S E : Type) where
  getSlice : S → Nat → Nat → List E
  atElem : S → Nat → E
  slice_zero : ∀ s lo, getSlice s lo 0 = []
  slice_snoc : ∀ s lo n, getSlice s lo (n + 1) = getSlice s lo n ++ [atElem s (lo + n)]
  slice_append : ∀ s lo n1 n2,
    getSlice s lo (n1 + n2) = getSlice s lo n1 ++ getSlice s (lo + n1) n2
  slice_sub_of_eq : ∀ {s1 s2 : S} {lo hi : Nat}, lo ≤ hi → getSlice s1 0 hi = getSlice s2 0 hi →
    getSlice s1 0 lo = getSlice s2 0 lo ∧ getSlice s1 lo (hi - lo) = getSlice s2 lo (hi - lo)

end

namespace MergeSliceOps

public section

theorem copy_step {S E : Type} (M : MergeSliceOps S E) {ss ds ds' pk : S}
    {cap srcI srcEnd dstI s d rem : BitVec 64}
    (hs1 : srcI.toNat ≤ s.toNat) (hsLt : s.toNat < srcEnd.toNat)
    (hsendc : srcEnd.toNat ≤ cap.toNat)
    (hdcap : dstI.toNat + (srcEnd.toNat - srcI.toNat) ≤ cap.toNat)
    (hcapLt : cap.toNat < 2 ^ 30)
    (hremEq : rem.toNat = srcEnd.toNat - s.toNat)
    (hdEq : d.toNat = dstI.toNat + (s.toNat - srcI.toNat))
    (hpre : M.getSlice ds' 0 dstI.toNat = M.getSlice ds 0 dstI.toNat)
    (hcopied : M.getSlice ds' dstI.toNat (s.toNat - srcI.toNat) =
      M.getSlice ss srcI.toNat (s.toNat - srcI.toNat))
    (hwlt : 0 + dstI.toNat ≤ d.toNat → d.toNat < cap.toNat →
      M.getSlice pk 0 dstI.toNat = M.getSlice ds' 0 dstI.toNat)
    (hwsnoc : dstI.toNat + (s.toNat - srcI.toNat) < cap.toNat →
      M.getSlice pk dstI.toNat ((s.toNat - srcI.toNat) + 1) =
        M.getSlice ds' dstI.toNat (s.toNat - srcI.toNat) ++ [M.atElem ss s.toNat]) :
    srcI.toNat ≤ (s + 1).toNat ∧ (s + 1).toNat ≤ srcEnd.toNat ∧
    (rem - 1).toNat = srcEnd.toNat - (s + 1).toNat ∧
    (d + 1).toNat = dstI.toNat + ((s + 1).toNat - srcI.toNat) ∧
    M.getSlice pk 0 dstI.toNat = M.getSlice ds 0 dstI.toNat ∧
    M.getSlice pk dstI.toNat ((s + 1).toNat - srcI.toNat) =
      M.getSlice ss srcI.toNat ((s + 1).toNat - srcI.toNat) := by
  have hs1' : (s + 1).toNat = s.toNat + 1 :=
    bv64_add1_lt30 (Nat.lt_of_lt_of_le hsLt hsendc) hcapLt
  have hsub_lt : s.toNat - srcI.toNat < srcEnd.toNat - srcI.toNat :=
    Nat.sub_lt_sub_right hs1 hsLt
  have hdsnoc : dstI.toNat + (s.toNat - srcI.toNat) < cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub_lt _) hdcap
  have hdLt' : d.toNat < cap.toNat := hdEq ▸ hdsnoc
  have hd1' : (d + 1).toNat = d.toNat + 1 := bv64_add1_lt30 hdLt' hcapLt
  have hrem1 : (rem - 1).toNat = rem.toNat - 1 :=
    bv64_sub1_pos (hremEq ▸ Nat.sub_pos_of_lt hsLt)
  have hdlo : 0 + dstI.toNat ≤ d.toNat := by rw [Nat.zero_add, hdEq]; exact Nat.le_add_right _ _
  have hsub1 : s.toNat + 1 - srcI.toNat = (s.toNat - srcI.toNat) + 1 :=
    @Nat.sub_add_comm s.toNat 1 srcI.toNat hs1
  refine ⟨hs1' ▸ Nat.le_succ_of_le hs1, hs1' ▸ hsLt, ?_, ?_, ?_, ?_⟩
  · rw [hrem1, hremEq, hs1', ← Nat.sub_add_eq]
  · rw [hd1', hdEq, hs1', hsub1, Nat.add_assoc]
  · rw [hwlt hdlo hdLt', hpre]
  · rw [hs1', hsub1, hwsnoc hdsnoc, hcopied, M.slice_snoc, Nat.add_sub_of_le hs1]

theorem stepP_perm {S E : Type} (M : MergeSliceOps S E) {ss ds ds' pk : S}
    {cap lo mid hi p q o : BitVec 64}
    (hlp : lo.toNat ≤ p.toNat) (hpLt : p.toNat < mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqh : q.toNat ≤ hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : M.getSlice ds' 0 lo.toNat = M.getSlice ds 0 lo.toNat)
    (hperm : List.Perm (M.getSlice ds' lo.toNat (o.toNat - lo.toNat))
      (M.getSlice ss lo.toNat (p.toNat - lo.toNat) ++
       M.getSlice ss mid.toNat (q.toNat - mid.toNat)))
    (hwlt : 0 + lo.toNat ≤ o.toNat → o.toNat < cap.toNat →
      M.getSlice pk 0 lo.toNat = M.getSlice ds' 0 lo.toNat)
    (hwsnoc : lo.toNat + (o.toNat - lo.toNat) < cap.toNat →
      M.getSlice pk lo.toNat ((o.toNat - lo.toNat) + 1) =
        M.getSlice ds' lo.toNat (o.toNat - lo.toNat) ++ [M.atElem ss p.toNat]) :
    lo.toNat ≤ (p + 1).toNat ∧ (p + 1).toNat ≤ mid.toNat ∧
    mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
    (o + 1).toNat = (p + 1).toNat + (q.toNat - mid.toNat) ∧
    M.getSlice pk 0 lo.toNat = M.getSlice ds 0 lo.toNat ∧
    List.Perm (M.getSlice pk lo.toNat ((o + 1).toNat - lo.toNat))
      (M.getSlice ss lo.toNat ((p + 1).toNat - lo.toNat) ++
       M.getSlice ss mid.toNat (q.toNat - mid.toNat)) := by
  have ha := merge_stepP_arith hlp hpLt hmq hqh hhic hoEq
  have hp1 : (p + 1).toNat = p.toNat + 1 :=
    bv64_add1_lt30 (Nat.lt_of_lt_of_le hpLt (Nat.le_trans hmq (Nat.le_trans hqh hhic))) hcapLt
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt30 ha.2.1 hcapLt
  refine ⟨hp1 ▸ Nat.le_succ_of_le hlp, hp1 ▸ ha.1, hmq, hqh,
    by rw [ho1, hp1]; exact ha.2.2.1, ?_, ?_⟩
  · rw [hwlt ha.2.2.2.1 ha.2.1, hpre]
  · rw [ho1, hp1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
      hwsnoc (by rw [ha.2.2.2.2.2.2.2.1]; exact ha.2.1), M.slice_snoc, ha.2.2.2.2.2.2.2.2]
    refine (hperm.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

theorem stepQ_perm {S E : Type} (M : MergeSliceOps S E) {ss ds ds' pk : S}
    {cap lo mid hi p q o : BitVec 64}
    (hlp : lo.toNat ≤ p.toNat) (hpm : p.toNat ≤ mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqLt : q.toNat < hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : M.getSlice ds' 0 lo.toNat = M.getSlice ds 0 lo.toNat)
    (hperm : List.Perm (M.getSlice ds' lo.toNat (o.toNat - lo.toNat))
      (M.getSlice ss lo.toNat (p.toNat - lo.toNat) ++
       M.getSlice ss mid.toNat (q.toNat - mid.toNat)))
    (hwlt : 0 + lo.toNat ≤ o.toNat → o.toNat < cap.toNat →
      M.getSlice pk 0 lo.toNat = M.getSlice ds' 0 lo.toNat)
    (hwsnoc : lo.toNat + (o.toNat - lo.toNat) < cap.toNat →
      M.getSlice pk lo.toNat ((o.toNat - lo.toNat) + 1) =
        M.getSlice ds' lo.toNat (o.toNat - lo.toNat) ++ [M.atElem ss q.toNat]) :
    lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
    mid.toNat ≤ (q + 1).toNat ∧ (q + 1).toNat ≤ hi.toNat ∧
    (o + 1).toNat = p.toNat + ((q + 1).toNat - mid.toNat) ∧
    M.getSlice pk 0 lo.toNat = M.getSlice ds 0 lo.toNat ∧
    List.Perm (M.getSlice pk lo.toNat ((o + 1).toNat - lo.toNat))
      (M.getSlice ss lo.toNat (p.toNat - lo.toNat) ++
       M.getSlice ss mid.toNat ((q + 1).toNat - mid.toNat)) := by
  have ha := merge_stepQ_arith hlp hpm hmq hqLt hhic hoEq
  have hq1 : (q + 1).toNat = q.toNat + 1 :=
    bv64_add1_lt30 (Nat.lt_of_lt_of_le hqLt hhic) hcapLt
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt30 ha.2.1 hcapLt
  refine ⟨hlp, hpm, hq1 ▸ Nat.le_succ_of_le hmq, hq1 ▸ ha.1,
    by rw [ho1, hq1]; exact ha.2.2.1, ?_, ?_⟩
  · rw [hwlt ha.2.2.2.1 ha.2.1, hpre]
  · rw [ho1, hq1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
      hwsnoc (by rw [ha.2.2.2.2.2.2.2.1]; exact ha.2.1), M.slice_snoc, ha.2.2.2.2.2.2.2.2,
      ← List.append_assoc]
    exact hperm.append_right _

theorem drain_perm {S E : Type} (M : MergeSliceOps S E) {ss ds ds' ds2 ds3 : S}
    {lo mid hi p q o : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hoEq : o = p + (q - mid))
    (hpre : M.getSlice ds' 0 lo = M.getSlice ds 0 lo)
    (hperm : List.Perm (M.getSlice ds' lo (o - lo))
      (M.getSlice ss lo (p - lo) ++ M.getSlice ss mid (q - mid)))
    (hpre2 : M.getSlice ds2 0 o = M.getSlice ds' 0 o)
    (hcp2 : M.getSlice ds2 o (mid - p) = M.getSlice ss p (mid - p))
    (hpre3 : M.getSlice ds3 0 (o + (mid - p)) = M.getSlice ds2 0 (o + (mid - p)))
    (hcp3 : M.getSlice ds3 (o + (mid - p)) (hi - q) = M.getSlice ss q (hi - q)) :
    M.getSlice ds3 0 lo = M.getSlice ds 0 lo ∧
    List.Perm (M.getSlice ds3 lo (hi - lo)) (M.getSlice ss lo (hi - lo)) := by
  have ha := merge_drain_arith hlp hpm hmq hqh hoEq
  have ⟨h2lo, h2mid⟩ := M.slice_sub_of_eq ha.1 hpre2
  have ⟨h3o, h3p⟩ := M.slice_sub_of_eq ha.2.1 hpre3
  have ⟨h3lo, h3mid⟩ := M.slice_sub_of_eq ha.1 h3o
  refine ⟨h3lo.trans (h2lo.trans hpre), ?_⟩
  have hds3 : M.getSlice ds3 lo (hi - lo) =
      M.getSlice ds' lo (o - lo) ++ M.getSlice ss p (mid - p) ++ M.getSlice ss q (hi - q) := by
    have hA := M.slice_append ds3 lo (o + (mid - p) - lo) (hi - q)
    rw [ha.2.2.1, ha.2.2.2.1] at hA
    have hB := M.slice_append ds3 lo (o - lo) (mid - p)
    rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1] at hB
    rw [ha.2.2.2.2.2.2.1] at h3p
    rw [hA, hB, h3mid, h2mid, h3p, hcp2, hcp3]
  rw [hds3]
  refine (((hperm.append_right _).append_right _)).trans ?_
  have hswap : List.Perm
      ((M.getSlice ss lo (p - lo) ++ M.getSlice ss mid (q - mid)) ++
        M.getSlice ss p (mid - p))
      ((M.getSlice ss lo (p - lo) ++ M.getSlice ss p (mid - p)) ++
        M.getSlice ss mid (q - mid)) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine (hswap.append_right _).trans ?_
  have hleft := M.slice_append ss lo (p - lo) (mid - p)
  rw [ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1] at hleft
  have hright := M.slice_append ss mid (q - mid) (hi - q)
  rw [ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1] at hright
  have hfull := M.slice_append ss lo (mid - lo) (hi - mid)
  rw [ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2] at hfull
  rw [← hleft, List.append_assoc, ← hright, ← hfull]

theorem pass_combine {S E : Type} (M : MergeSliceOps S E) {ss ds2 : S} {lo hi : Nat}
    (hle : lo ≤ hi)
    (hperm : List.Perm (M.getSlice ds2 0 lo) (M.getSlice ss 0 lo))
    (hrun : List.Perm (M.getSlice ds2 lo (hi - lo)) (M.getSlice ss lo (hi - lo))) :
    List.Perm (M.getSlice ds2 0 hi) (M.getSlice ss 0 hi) := by
  have h1 := M.slice_append ds2 0 lo (hi - lo)
  have h2 := M.slice_append ss 0 lo (hi - lo)
  rw [Nat.zero_add, Nat.add_sub_of_le hle] at h1 h2
  rw [h1, h2]
  exact hperm.append hrun

end

end MergeSliceOps

public section

theorem nat_mul_lt_pow64 {k n : Nat} (hk : k ≤ 64) (hn : n < 2 ^ 33) : k * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n hk)
    (Nat.mul_lt_mul_of_pos_left hn (by decide))) (by decide)

theorem bv64_mul24_eq (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 (8 * (3 * x.toNat)) = 3#64 * x * 8#64 := by
  have hx33 : x.toNat < 2 ^ 33 := Nat.lt_trans hx (by decide)
  apply BitVec.eq_of_toNat_eq
  have h3x : (3#64 * x).toNat = 3 * x.toNat := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (nat_mul_lt_pow64 (by decide) hx33)]
  have h24 : 8 * (3 * x.toNat) < 2 ^ 64 := by
    rw [← Nat.mul_assoc]; exact nat_mul_lt_pow64 (by decide) hx33
  rw [BitVec.toNat_mul, h3x, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm (3 * x.toNat) 8, Nat.mod_eq_of_lt h24]

theorem array64_split_soa3_sort (work cap : BitVec 64) (ws : List (BitVec 64))
    (R : Mem 64 → Prop) {mem : Mem 64}
    (hwl : ws.length = 6 * cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hm : (array (t := i64) work ws ⋆ R) mem) :
    3 * cap.toNat ≤ ws.length ∧
    (ws.take (3 * cap.toNat)).length = 3 * cap.toNat ∧
    (ws.drop (3 * cap.toNat)).length = 3 * cap.toNat ∧
    (array (t := i64) work (ws.take (3 * cap.toNat)) ⋆
      array (t := i64) (work + 3#64 * cap * 8#64) (ws.drop (3 * cap.toNat)) ⋆ R) mem ∧
    (∀ (a b : List (BitVec 64)) (m' : Mem 64),
      a.length = 3 * cap.toNat → b.length = 3 * cap.toNat →
      (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        ws'.take (3 * cap.toNat) = a ∧ (array (t := i64) work ws' ⋆ R) m') := by
  have hfit : 8 * ws.length ≤ 2 ^ 64 := by
    rw [hwl, ← Nat.mul_assoc]
    exact Nat.le_of_lt (nat_mul_lt_pow64 (by decide) (Nat.lt_trans hcapLt (by decide)))
  have h3le : 3 * cap.toNat ≤ ws.length := by
    rw [hwl]; exact Nat.mul_le_mul_right _ (by decide)
  have h6eq : 6 * cap.toNat = 3 * cap.toNat + 3 * cap.toNat := by
    rw [← Nat.add_mul]
  have htmpAddr : work + BitVec.ofNat 64 (8 * (3 * cap.toNat)) = work + 3#64 * cap * 8#64 := by
    rw [bv64_mul24_eq cap hcapLt]
  have hsplit := array64_split work ws (3 * cap.toNat) h3le hfit
  simp only [array64_eq_array] at hsplit
  rw [htmpAddr] at hsplit
  refine ⟨h3le, List.length_take_of_le h3le,
    by rw [List.length_drop, hwl, h6eq, Nat.add_sub_cancel_left],
    by rw [hsplit] at hm; fperm hm, fun a b m' hal hbl hm' => ?_⟩
  have habLen : (a ++ b).length = ws.length := by
    rw [List.length_append, hal, hbl, hwl, h6eq]
  refine ⟨a ++ b, habLen, List.take_left' hal, ?_⟩
  have hsp := array64_split work (a ++ b) (3 * cap.toNat)
    (by rw [List.length_append, hal]; exact Nat.le_add_right _ _) (habLen ▸ hfit)
  simp only [array64_eq_array] at hsp
  rw [htmpAddr, List.take_left' hal, List.drop_left' hal] at hsp
  rw [hsp]; fperm hm'

end

/-! ## 4. Shared C0 Drain-Tail & Prefix-Copy Loop WP Combinators -/

/-- PHOAS loop body of `while (idx < endIdx) { dst[o] = src[idx]; idx++; o++; } kExit(o)`
over `u32` arrays, shared by both tail-drain loops of `ac_merge_run`. -/
@[expose] public def drainSliceU32Expr (src dst endIdx idxInit oInit : Val i64)
    (kExit : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (.var p.fst) (.var endIdx)) fun p_1 =>
          Expr.jnz (.var p_1.fst)
            (Expr.let_ (op2 (.mul i64) (.var p.snd.fst) (.imm 4)) fun p_2 =>
            Expr.let_ (op2 (.add i64) (.var dst) (.var p_2.fst)) fun p_3 =>
            Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 4)) fun p_4 =>
            Expr.let_ (op2 (.add i64) (.var src) (.var p_4.fst)) fun p_5 =>
            Expr.load i32 (.var p_5.fst) fun ld =>
            Expr.store (.var ld) (.var p_3.fst)
              (Expr.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun p_6 =>
              Expr.let_ (op2 (.add i64) (.var p.snd.fst) (.imm 1)) fun p_7 =>
                Expr.jump Js.fst (.var p_6.fst, .var p_7.fst, ())))
            (kExit p.snd.fst))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (.var idxInit, .var oInit, ())

/-- Shared WP theorem for `drainSliceU32Expr`: appends `slice32 ss idxInit (endIdx - idxInit)`
onto `slice32 dsInit lo (oInit - lo)` while preserving `dsInit.take lo`. -/
public theorem wp_drain_slice_u32 (Γ : Env)
    (src dst endIdx idxInit oInit : BitVec 64) (lo : Nat)
    (ss dsInit : List (BitVec 32)) (R : Mem 64 → Prop) (mlInit : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (kExit : Val i64 → Expr Val Cont [i64])
    (hidxEnd : idxInit.toNat ≤ endIdx.toNat) (hendSs : endIdx.toNat ≤ ss.length)
    (hloO : lo ≤ oInit.toNat)
    (hoEndDs : oInit.toNat + (endIdx.toNat - idxInit.toNat) ≤ dsInit.length)
    (hfss : ss.length < 2 ^ 60) (hfds : dsInit.length < 2 ^ 60)
    (hml : (array (t := i32) src ss ⋆ array (t := i32) dst dsInit ⋆ R) mlInit)
    (hExit : ∀ (oEnd : BitVec 64) (dsEnd : List (BitVec 32)) (mlEnd : Mem 64),
      dsEnd.length = dsInit.length →
      oEnd.toNat = oInit.toNat + (endIdx.toNat - idxInit.toNat) →
      dsEnd.take lo = dsInit.take lo →
      slice32 dsEnd lo (oEnd.toNat - lo) =
        slice32 dsInit lo (oInit.toNat - lo) ++
          slice32 ss idxInit.toNat (endIdx.toNat - idxInit.toNat) →
      (array (t := i32) src ss ⋆ array (t := i32) dst dsEnd ⋆ R) mlEnd →
      wp Γ Q X (kExit oEnd) mlEnd) :
    wp Γ Q X (drainSliceU32Expr src dst endIdx idxInit oInit kExit) mlInit := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (idx, o, ()) ml => ∃ ds2 : List (BitVec 32),
      ds2.length = dsInit.length ∧
      idxInit.toNat ≤ idx.toNat ∧ idx.toNat ≤ endIdx.toNat ∧
      o.toNat = oInit.toNat + (idx.toNat - idxInit.toNat) ∧
      ds2.take lo = dsInit.take lo ∧
      slice32 ds2 lo (o.toNat - lo) =
        slice32 dsInit lo (oInit.toNat - lo) ++
          slice32 ss idxInit.toNat (idx.toNat - idxInit.toNat) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds2 ⋆ R) ml)
    (fun (idx, _, ()) _ => endIdx.toNat - idx.toNat)
    (fun J hJ => hJ (idxInit, oInit, ()) mlInit
      ⟨dsInit, rfl, Nat.le_refl _, hidxEnd, by rw [Nat.sub_self, Nat.add_zero], rfl,
        by rw [Nat.sub_self, slice32_zero, List.append_nil], hml⟩)
    (fun J ((idx : BitVec 64), (o : BitVec 64), ()) ml hi ih => ?_)
  rcases hi with ⟨ds2, hdl2, hloIdx, hidxLe, hoEq, htkLo, hslEq, hml2⟩
  sym =>
    fsteps_nogrp
    · tactic => wnf_omega
    · tactic =>
        rename_i hlt mm pk hpkeq hpk hmem
        have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by wnf_omega
        have ho1 : (o + 1).toNat = o.toNat + 1 := by wnf_omega
        refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, ?_, ?_, fperm% hmem⟩
        · rw [hpkeq, List.take_set_of_le (by wnf_omega)]; exact htkLo
        · have hsub : idx.toNat + 1 - idxInit.toNat = (idx.toNat - idxInit.toNat) + 1 :=
            @Nat.sub_add_comm idx.toNat 1 idxInit.toNat hloIdx
          have hget : ss[idxInit.toNat + (idx.toNat - idxInit.toNat)]'(by wnf_omega) =
              ss[idx.toNat]'(by wnf_omega) := by
            congr 1; exact Nat.add_sub_of_le hloIdx
          rw [ho1, hidx1, hpkeq, slice32_set_snoc _ _ _ _ (by wnf_omega) (by wnf_omega),
            hslEq, hsub, slice32_snoc ss idxInit.toNat (idx.toNat - idxInit.toNat) (by wnf_omega),
            hget, List.append_assoc]
    · ftactic =>
        have hidxEq : idx.toNat = endIdx.toNat := by wnf_omega
        rw [hidxEq] at hoEq hslEq
        exact hExit o ds2 ml hdl2 hoEq htkLo hslEq hml2

end LeanQbe.T.Examples.GrindCheckers.Common
