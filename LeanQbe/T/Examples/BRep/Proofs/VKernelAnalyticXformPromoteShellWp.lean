/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellMainWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Polyhedral Shell Edge Promotion WP Proof (`17`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformPromoteShellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proof for Function `17`:
- `vkax_promote_poly_edges_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Fixed-Point-Free Involution & Random-Access Scratch Array Helpers -/

/-- Exact half-count theorem for a fixed-point-free involution on `0..n-1`. -/
private theorem vkax_involution_half_count {n : Nat} {tw : Nat → Nat}
    (hB : ∀ h < n, tw h < n ∧ tw h ≠ h ∧ tw (tw h) = h) :
    ((List.range n).filter fun h => decide (h < tw h)).length * 2 = n := by
  let p : Nat → Bool := fun h => decide (h < tw h)
  have hSum : ((List.range n).filter p).length + ((List.range n).filter fun h =>
    !p h).length = n := by
    have hL : ∀ xs : List Nat, (xs.filter p).length + (xs.filter fun h =>
      !p h).length = xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih => simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega
    simpa only [List.length_range] using hL (List.range n)
  have hMapEq : ∀ (xs : List Nat),
      (∀ x ∈ xs, x < n) → xs.Nodup →
      (xs.map tw).Nodup ∧ (∀ y ∈ xs.map tw, y < n) := by
    intro xs
    induction xs with
    | nil => intro _ _; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
    | cons a tl ih =>
      intro hlt hnd
      rw [List.nodup_cons] at hnd
      have hTl := ih (fun x hx => hlt x (List.mem_cons_of_mem a hx)) hnd.2
      refine ⟨List.nodup_cons.mpr ⟨fun hMem => ?_, hTl.1⟩, fun y hy => ?_⟩
      · obtain ⟨b, hb, hab⟩ := List.mem_map.mp hMem
        have ha' := (hB a (hlt a List.mem_cons_self)).2.2
        have hb' := (hB b (hlt b (List.mem_cons_of_mem a hb))).2.2
        have hEq : b = a := by rw [← hb', hab, ha']
        exact hnd.1 (hEq ▸ hb)
      · rcases List.mem_cons.mp hy with rfl | hyt
        · exact (hB a (hlt a List.mem_cons_self)).1
        · exact hTl.2 y hyt
  have hFilterNd : ∀ (q : Nat → Bool) (xs : List Nat), xs.Nodup → (xs.filter q).Nodup := by
    intro q xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases q a
      · exact ih hnd.2
      · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
  have hSubLen : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd hsub
      rw [List.nodup_cons] at hnd
      have hxB : x ∈ b := hsub x List.mem_cons_self
      have hSub' : ∀ y ∈ xs, y ∈ b.erase x := fun y hy => by
        have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
      have hLe := ih (b.erase x) hnd.2 hSub'
      have hEr : (b.erase x).length + 1 = b.length := by
        have := List.length_erase_of_mem hxB; have := List.length_pos_of_mem hxB; omega
      simp only [List.length_cons]; omega
  let lo := (List.range n).filter p
  let hi := (List.range n).filter fun h => !p h
  have hLoNd : lo.Nodup := hFilterNd p (List.range n) List.nodup_range
  have hHiNd : hi.Nodup := hFilterNd (fun h => !p h) (List.range n) List.nodup_range
  have hLoLt : ∀ x ∈ lo, x < n := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  have hHiLt : ∀ x ∈ hi, x < n := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  have h1 : (lo.map tw).length ≤ hi.length :=
    hSubLen (lo.map tw) hi (hMapEq lo hLoLt hLoNd).1 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have ⟨hxR, hxP⟩ := List.mem_filter.mp hx
    have hxn := List.mem_range.mp hxR
    have ⟨htwLt, _, hInv⟩ := hB x hxn
    simp only [p, decide_eq_true_eq] at hxP
    exact List.mem_filter.mpr ⟨List.mem_range.mpr htwLt, by
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, hInv]; omega⟩
  have h2 : (hi.map tw).length ≤ lo.length :=
    hSubLen (hi.map tw) lo (hMapEq hi hHiLt hHiNd).1 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have ⟨hxR, hxP⟩ := List.mem_filter.mp hx
    have hxn := List.mem_range.mp hxR
    have ⟨htwLt, hNe, hInv⟩ := hB x hxn
    simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hxP
    exact List.mem_filter.mpr ⟨List.mem_range.mpr htwLt, by
      simp only [p, decide_eq_true_eq, hInv]; omega⟩
  rw [List.length_map] at h1 h2; dsimp only [lo, hi] at h1 h2; dsimp only [p] at hSum h1 h2; omega

/-- Owned `u64` array predicate for random-access scratch buffer. -/
private def VkaxU64BufAt (base : BitVec 64) (xs : List (BitVec 64)) : Mem 64 → Prop :=
  VkaxArrayAt 8 (fun p w => cell64 p w) base xs

private theorem vkax_arrayAt_append_list' {α : Type} (stride : Nat) (P : BitVec 64 → α → Mem 64 →
  Prop)
    (base : BitVec 64) : ∀ (xs ys : List α),
    VkaxArrayAt stride P base (xs ++ ys) =
      (VkaxArrayAt stride P base xs ⋆
        VkaxArrayAt stride P (base + BitVec.ofNat 64 (stride * xs.length)) ys)
  | [], ys => by
      simp only [List.nil_append, VkaxArrayAt, List.length_nil, Nat.mul_zero,
        show base + BitVec.ofNat 64 0 = base by simp]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | x :: xs, ys => by
      simp only [List.cons_append, VkaxArrayAt, List.length_cons]
      rw [vkax_arrayAt_append_list' stride P (base + BitVec.ofNat 64 stride) xs ys,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm stride]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkax_word64Slots_to_u64Buf {base : BitVec 64} {n : Nat} {R : Mem 64 →
  Prop} {m : Mem 64}
    (h : (VkaxWord64Slots base n ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ (VkaxU64BufAt base xs ⋆ R) m := by
  induction n generalizing base R m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    unfold VkaxU64BufAt VkaxArrayAt; unfold VkaxWord64Slots at h; fperm h
  | succ k ih =>
    unfold VkaxWord64Slots at h
    obtain ⟨w, hw⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ v, cell64 base v mx) ⋆ _) m)
    obtain ⟨xs, hlen, hxs⟩ := ih (fperm% hw : (VkaxWord64Slots (base + 8#64) k ⋆ _) m)
    refine ⟨w :: xs, by simp [hlen], ?_⟩
    unfold VkaxU64BufAt at hxs ⊢; unfold VkaxArrayAt; fperm hxs

private theorem vkax_u64Buf_to_word64Slots {base : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkaxU64BufAt base xs ⋆ R) m) :
    (VkaxWord64Slots base xs.length ⋆ R) m := by
  induction xs generalizing base R m with
  | nil => simp only [List.length_nil,
    VkaxWord64Slots]; unfold VkaxU64BufAt VkaxArrayAt at h; fperm h
  | cons w tl ih =>
    unfold VkaxU64BufAt at h; unfold VkaxArrayAt at h
    have h1 := vkax_sep_weaken_l' (fperm% h : (cell64 base w ⋆ _) m) fun _ c =>
      (⟨w, c⟩ : ∃ v, cell64 base v _)
    have h2 : (VkaxU64BufAt (base + 8#64) tl ⋆ ((fun mx => ∃ v, cell64 base v mx) ⋆ R)) m := by
      unfold VkaxU64BufAt; fperm h1
    have h3 := ih h2
    simp only [List.length_cons, VkaxWord64Slots]; fperm h3

private theorem vkax_word64Slots_split {base : BitVec 64} {k cap : Nat} (hk : k ≤ cap) :
    VkaxWord64Slots base cap =
      (VkaxWord64Slots base k ⋆ VkaxWord64Slots (base + BitVec.ofNat 64 (8 * k)) (cap - k)) := by
  induction k generalizing base cap with
  | zero =>
    simp only [VkaxWord64Slots, Nat.mul_zero, Nat.sub_zero]
    rw [show base + BitVec.ofNat 64 0 = base by simp]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ j ih =>
    cases cap with
    | zero => omega
    | succ c =>
      simp only [VkaxWord64Slots, Nat.succ_sub_succ_eq_sub]
      rw [ih (base := base + 8#64) (cap := c) (by omega),
          show base + 8#64 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact congrArg (fun d => base + BitVec.ofNat 64 d) (by omega)]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkax_u64Buf_split_at {base : BitVec 64} {xs : List (BitVec 64)} {k : Nat}
    (hk : k < xs.length) :
    VkaxU64BufAt base xs =
      (VkaxU64BufAt base (xs.take k) ⋆
       cell64 (base + BitVec.ofNat 64 (8 * k)) (xs[k]'hk) ⋆
       VkaxU64BufAt (base + BitVec.ofNat 64 (8 * (k + 1))) (xs.drop (k + 1))) := by
  have hEq : xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
    rw [List.append_assoc, List.cons_append, List.nil_append, ← List.drop_eq_getElem_cons hk,
      List.take_append_drop]
  have hSp : VkaxU64BufAt base xs = VkaxU64BufAt base (xs.take k ++ [xs[k]'hk] ++
    xs.drop (k + 1)) :=
    congrArg (VkaxU64BufAt base) hEq
  rw [hSp]; unfold VkaxU64BufAt
  rw [vkax_arrayAt_append_list', vkax_arrayAt_append]
  simp only [List.length_append, List.length_take, List.length_singleton,
    Nat.min_eq_left (Nat.le_of_lt hk)]

private theorem vkax_u64Buf_set {base : BitVec 64} {xs : List (BitVec 64)} {k : Nat} {v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < xs.length)
    (h : (VkaxU64BufAt base (xs.take k) ⋆
          cell64 (base + BitVec.ofNat 64 (8 * k)) v ⋆
          VkaxU64BufAt (base + BitVec.ofNat 64 (8 * (k + 1))) (xs.drop (k + 1)) ⋆ R) m) :
    (VkaxU64BufAt base (xs.set k v) ⋆ R) m := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  rw [vkax_u64Buf_split_at hk']
  have h1 : (xs.set k v).take k = xs.take k := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp only [List.getElem_take]
    simp only [List.length_take] at hi1; rw [List.getElem_set_ne (by omega)]
  have h2 : (xs.set k v)[k]'hk' = v := List.getElem_set_self hk'
  have h3 : (xs.set k v).drop (k + 1) = xs.drop (k + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]
  rw [h1, h2, h3]; fperm h

private theorem vkax_u64Buf_load {base : BitVec 64} {xs : List (BitVec 64)} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < xs.length) (h : (VkaxU64BufAt base xs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * k)) = some (xs[k]'hk) := by
  rw [vkax_u64Buf_split_at hk] at h
  exact loadVal_cell64 (fperm% h : (cell64 (base + BitVec.ofNat 64 (8 * k)) (xs[k]'hk) ⋆ _) m)

private theorem vkax_promoteEdgesAux_eq (verts : List VkPolyVertModel) (sd : Int)
  (hes : List VkPolyHeModel)
    (h : Nat) (hh : h ≤ hes.length) (ne : Nat) :
    vkaxPromotePolyEdgesAux verts sd hes (hes.length - h) ne =
      (if h < hes.length then
        let he := hes.getD h default
        if h < he.twin then
          let v0 := verts.getD he.v0 default
          let v1 := verts.getD he.v1 default
          let dx0 := v1.x - v0.x; let dy0 := v1.y - v0.y; let dz0 := v1.z - v0.z
          let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
          let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
          let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
          let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
          let (rx, ry, rz) := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
          let ed : VkabStepEdgeModel :=
            { geomEdgeId := ne, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
              hePos := h, heNeg := he.twin
              bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
              pcStart := 0, pcCnt := 0
              frame := { orig := { xS := v0.x * sd, yS := v0.y * sd, zS := v0.z * sd }
                         ax := { xS := dx, yS := dy, zS := dz }
                         refDir := { xS := rx, yS := ry, zS := rz } }
              param0S := 1, param1S := 0 }
          ed :: vkaxPromotePolyEdgesAux verts sd hes (hes.length - (h + 1)) (ne + 1)
        else vkaxPromotePolyEdgesAux verts sd hes (hes.length - (h + 1)) ne
      else []) := by
  by_cases hlt : h < hes.length
  · simp only [hlt, ite_true]
    have hSub : hes.length - h = (hes.length - (h + 1)) + 1 := by omega
    rw [hSub, vkaxPromotePolyEdgesAux]
    have hIdx : hes.length - (hes.length - (h + 1) + 1) = h := by omega
    rw [hIdx]
  · simp only [hlt, ite_false]
    have h0 : hes.length - h = 0 := by omega
    rw [h0, vkaxPromotePolyEdgesAux]

private theorem vkax_stepVec3At_of_3cells_p {p : BitVec 64} {v : VkabStepVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hx : vkabInI64 v.xS) (hy : vkabInI64 v.yS) (hz : vkabInI64 v.zS)
    (hC : (cell64 p (BitVec.ofInt 64 v.xS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.yS) ⋆
           cell64 (p + 16#64) (BitVec.ofInt 64 v.zS) ⋆ R) m) :
    (VkaxStepVec3At p v ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _) ⋆ R) m)
    fun _ h => ⟨hx, hy, hz, h⟩

private theorem vkax_frame_eq_polyVert {p : BitVec 64} {v : VkPolyVertModel}
    {P : Mem 64 → Prop} {m mR : Mem 64} (h : (P ⋆ Eq mR) m) (hv : VkaxPolyVertRoAt p v mR) :
    VkaxPolyVertRoAt p v m := by
  rcases hv with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, vkax_load_from_eq h l0, vkax_load_from_eq h l1,
    vkax_load_from_eq h l2, vkax_load_from_eq h l3⟩

private theorem vkax_frame_eq_stepVert {p : BitVec 64} {v : VkabStepVertModel}
    {P : Mem 64 → Prop} {m mR : Mem 64} (h : (P ⋆ Eq mR) m) (hv : VkaxStepVertRoAt p v mR) :
    VkaxStepVertRoAt p v m := by
  rcases hv with ⟨h0, l0, h1, h2, h3, l1, l2, l3⟩
  exact ⟨h0, vkax_load_from_eq h l0, h1, h2, h3, vkax_load_from_eq h l1,
    vkax_load_from_eq h l2, vkax_load_from_eq h l3⟩

private theorem vkax_frame_eq_polyHe {p : BitVec 64} {he : VkPolyHeModel}
    {P : Mem 64 → Prop} {m mR : Mem 64} (h : (P ⋆ Eq mR) m) (hHe : VkaxPolyHeRoAt p he mR) :
    VkaxPolyHeRoAt p he m := by
  rcases hHe with ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩
  exact ⟨h0, h1, h2, h3, h4, h5, vkax_load_from_eq h l0, vkax_load_from_eq h l1,
    vkax_load_from_eq h l2, vkax_load_from_eq h l3, vkax_load_from_eq h l4,
    vkax_load_from_eq h l5⟩

private theorem vkax_frame_eq_promoteShellIn {p scrPtr : BitVec 64} {scrCap : Nat}
    {sh : VkPolyShellModel} {P : Mem 64 → Prop} {m mR : Mem 64}
    (h : (P ⋆ Eq mR) m) (hIn : VkaxPromoteShellInRoAt p scrPtr scrCap sh mR) :
    VkaxPromoteShellInRoAt p scrPtr scrCap sh m := by
  rcases hIn with ⟨hdrP, bufsP, vP, sP, fP, lP, hP, vC, sC, fC, lC, hC,
    n0, n1, n2, n3, n4, n5, n6, n7, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4,
    c0, c1, c2, c3, c4, c5, c6, c7, c8,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
    l20, l21, hV, hS, hF, hL, hH⟩
  refine ⟨hdrP, bufsP, vP, sP, fP, lP, hP, vC, sC, fC, lC, hC,
    n0, n1, n2, n3, n4, n5, n6, n7, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4,
    c0, c1, c2, c3, c4, c5, c6, c7, c8,
    vkax_load_from_eq h l0, vkax_load_from_eq h l1, vkax_load_from_eq h l2, vkax_load_from_eq h l3,
    vkax_load_from_eq h l4, vkax_load_from_eq h l5, vkax_load_from_eq h l6, vkax_load_from_eq h l7,
    vkax_load_from_eq h l8, vkax_load_from_eq h l9, vkax_load_from_eq h l10,
    vkax_load_from_eq h l11, vkax_load_from_eq h l12, vkax_load_from_eq h l13,
    vkax_load_from_eq h l14, vkax_load_from_eq h l15, vkax_load_from_eq h l16,
    vkax_load_from_eq h l17, vkax_load_from_eq h l18, vkax_load_from_eq h l19,
    vkax_load_from_eq h l20, vkax_load_from_eq h l21,
    fun i hi => vkax_frame_eq_polyVert h (hV i hi),
    fun i hi => by
      rcases hS i hi with ⟨q0, q1, q2, q3, q4, q5, q6, q7, r0, r1, r2, r3, r4, r5⟩
      exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, vkax_load_from_eq h r0, vkax_load_from_eq h r1,
        vkax_load_from_eq h r2, vkax_load_from_eq h r3, vkax_load_from_eq h r4,
        vkax_load_from_eq h r5⟩,
    fun i hi => by
      rcases hF i hi with ⟨q0, q1, q2, q3, r0, r1, r2⟩
      exact ⟨q0, q1, q2, q3, vkax_load_from_eq h r0, vkax_load_from_eq h r1,
        vkax_load_from_eq h r2⟩,
    fun i hi => by
      rcases hL i hi with ⟨q0, q1, q2, q3, r0, r1, r2, r3⟩
      exact ⟨q0, q1, q2, q3, vkax_load_from_eq h r0, vkax_load_from_eq h r1,
        vkax_load_from_eq h r2, vkax_load_from_eq h r3⟩,
    fun i hi => vkax_frame_eq_polyHe h (hH i hi)⟩

private def VkaxPolyHeTopoOkAt (sh : VkPolyShellModel) (nv nhe nl h : Nat)
    (hh : h < sh.hes.length) : Prop :=
  let he := sh.hes[h]'hh
  he.v0 < nv ∧ he.v1 < nv ∧ he.v0 ≠ he.v1 ∧ he.loopId < nl ∧
  he.twin < nhe ∧ he.twin ≠ h ∧ he.next < nhe ∧ he.next ≠ h ∧
  he.prev < nhe ∧ he.prev ≠ h ∧
  let tw := sh.hes.getD he.twin default
  let nx := sh.hes.getD he.next default
  let pv := sh.hes.getD he.prev default
  tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
  nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId

private theorem vkax_stepEdgeAt_of_stores_p {p : BitVec 64} {ed : VkabStepEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : ed.geomEdgeId < 2 ^ 32) (h1 : ed.curveKind < 2 ^ 32) (h2 : ed.vStart < 2 ^ 32)
    (h3 : ed.vEnd < 2 ^ 32) (h4 : ed.hePos < 2 ^ 32) (h5 : ed.heNeg < 2 ^ 32)
    (h6 : ed.bsDeg < 2 ^ 32) (h7 : ed.bsCtrlSt < 2 ^ 32) (h8 : ed.bsCtrlCnt < 2 ^ 32)
    (h9 : ed.bsKnotSt < 2 ^ 32) (h10 : ed.bsKnotCnt < 2 ^ 32) (h11 : ed.pcStart < 2 ^ 32)
    (h12 : ed.pcCnt < 2 ^ 32) (h13 : ed.param0S < 2 ^ 64) (h14 : ed.param1S < 2 ^ 64)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 ed.geomEdgeId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
           cell (t := i32) (p + 16#64) (BitVec.ofNat 32 ed.hePos) ⋆
           cell (t := i32) (p + 20#64) (BitVec.ofNat 32 ed.heNeg) ⋆
           cell (t := i32) (p + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
           cell (t := i32) (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
           cell (t := i32) (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
           cell (t := i32) (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
           cell (t := i32) (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
           cell (t := i32) (p + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
           cell (t := i32) (p + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
           cell (t := i32) (p + 52#64) 0#32 ⋆
           VkaxStepVec3At (p + 56#64) ed.frame.orig ⋆
           VkaxStepVec3At (p + 80#64) ed.frame.ax ⋆
           VkaxStepVec3At (p + 104#64) ed.frame.refDir ⋆
           cell64 (p + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
           cell64 (p + 136#64) (BitVec.ofNat 64 ed.param1S) ⋆ R) m) :
    (VkaxStepEdgeAt p ed ⋆ R) m := by
  have hFr : (cell (t := i32) p (BitVec.ofNat 32 ed.geomEdgeId) ⋆
      cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
      cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
      cell (t := i32) (p + 16#64) (BitVec.ofNat 32 ed.hePos) ⋆
      cell (t := i32) (p + 20#64) (BitVec.ofNat 32 ed.heNeg) ⋆
      cell (t := i32) (p + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      cell (t := i32) (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
      cell (t := i32) (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
      cell (t := i32) (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
      cell (t := i32) (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
      cell (t := i32) (p + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
      cell (t := i32) (p + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
      cell (t := i32) (p + 52#64) 0#32 ⋆
      VkaxStepFrameAt (p + 56#64) ed.frame ⋆
      cell64 (p + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
      cell64 (p + 136#64) (BitVec.ofNat 64 ed.param1S) ⋆ R) m := by
    unfold VkaxStepFrameAt
    rw [show p + 56#64 + 24#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
        show p + 56#64 + 48#64 = p + 104#64 by rw [BitVec.add_assoc]; rfl]; fperm hC
  exact vkax_sep_weaken_l' (fperm% hFr : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
    cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) _ ⋆
    cell (t := i32) (p + 24#64) _ ⋆ cell (t := i32) (p + 28#64) _ ⋆
    cell (t := i32) (p + 32#64) _ ⋆ cell (t := i32) (p + 36#64) _ ⋆
    cell (t := i32) (p + 40#64) _ ⋆ cell (t := i32) (p + 44#64) _ ⋆
    cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) 0#32 ⋆
    VkaxStepFrameAt (p + 56#64) ed.frame ⋆ cell64 (p + 128#64) _ ⋆ cell64 (p + 136#64) _) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hx⟩

private theorem vkax_stepHeAt_of_stores_p {p : BitVec 64} {he : VkabStepHeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : he.geomEdgeId < 2 ^ 32) (h1 : he.sense < 2 ^ 32) (h2 : he.loopId < 2 ^ 32)
    (h3 : he.twin < 2 ^ 32) (h4 : he.next < 2 ^ 32) (h5 : he.prev < 2 ^ 32)
    (h6 : he.shellId < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 he.geomEdgeId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 he.sense) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 he.loopId) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 he.twin) ⋆
           cell (t := i32) (p + 16#64) (BitVec.ofNat 32 he.next) ⋆
           cell (t := i32) (p + 20#64) (BitVec.ofNat 32 he.prev) ⋆
           cell (t := i32) (p + 24#64) (BitVec.ofNat 32 he.shellId) ⋆
           cell (t := i32) (p + 28#64) 0#32 ⋆ R) m) :
    (VkaxStepHeAt p he ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
    cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) _ ⋆
    cell (t := i32) (p + 24#64) _ ⋆ cell (t := i32) (p + 28#64) 0#32) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, h5, h6, hx⟩

private theorem vkax_edge_count_lt {n h : Nat} {tw : Nat → Nat}
    (hB : ∀ k < n, tw k < n ∧ tw k ≠ k ∧ tw (tw k) = k)
    (hh : h < n) (hlt : h < tw h) :
    ((List.range h).filter fun k => decide (k < tw k)).length < n / 2 := by
  have hTot := vkax_involution_half_count hB
  have hMono : ∀ a b, a ≤ b → ((List.range a).filter fun k => decide (k < tw k)).length ≤
      ((List.range b).filter fun k => decide (k < tw k)).length := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega, List.range_succ, List.filter_append,
        List.length_append]
      omega
  have hStep : ((List.range (h + 1)).filter fun k => decide (k < tw k)).length =
      ((List.range h).filter fun k => decide (k < tw k)).length + 1 := by
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    simp only [hlt, decide_true, ite_true, List.length_cons, List.length_nil]
  have hLe := hMono (h + 1) n (by omega)
  omega

private theorem vkax_promote_edges_prefix_step {verts : List VkPolyVertModel} {sd : Int}
    {hes : List VkPolyHeModel} {h ne : Nat} (hh : h < hes.length) (acc : List VkabStepEdgeModel) :
    (let he := hes.getD h default
     if h < he.twin then
       let v0 := verts.getD he.v0 default; let v1 := verts.getD he.v1 default
       let dx0 := v1.x - v0.x; let dy0 := v1.y - v0.y; let dz0 := v1.z - v0.z
       let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
       let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
       let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
       let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
       let (rx, ry, rz) := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
       let ed : VkabStepEdgeModel :=
         { geomEdgeId := ne, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
           hePos := h, heNeg := he.twin
           bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
           pcStart := 0, pcCnt := 0
           frame := { orig := { xS := v0.x * sd, yS := v0.y * sd, zS := v0.z * sd }
                      ax := { xS := dx, yS := dy, zS := dz }
                      refDir := { xS := rx, yS := ry, zS := rz } }
           param0S := 1, param1S := 0 }
       (acc ++ [ed]) ++ vkaxPromotePolyEdgesAux verts sd hes (hes.length - (h + 1)) (ne + 1)
     else acc ++ vkaxPromotePolyEdgesAux verts sd hes (hes.length - (h + 1)) ne) =
    acc ++ vkaxPromotePolyEdgesAux verts sd hes (hes.length - h) ne := by
  rw [vkax_promoteEdgesAux_eq verts sd hes h (Nat.le_of_lt hh) ne]
  simp only [hh, ite_true]
  split <;> simp [List.append_assoc]

private theorem vkax_promote_he_edgeId_eq {hes : List VkPolyHeModel} {n h : Nat}
    (_hLen : hes.length = n)
    (hB : ∀ k < n, (hes.getD k default).twin < n ∧ (hes.getD k default).twin ≠ k ∧
      (hes.getD (hes.getD k default).twin default).twin = k)
    (hh : h < n) (hlt : h < (hes.getD h default).twin) :
    vkaxPromoteHeEdgeId hes h = ((List.range h).filter fun k =>
      decide (k < (hes.getD k default).twin)).length ∧
    vkaxPromoteHeEdgeId hes (hes.getD h default).twin = ((List.range h).filter fun k =>
      decide (k < (hes.getD k default).twin)).length := by
  have hInv := (hB h hh).2.2
  unfold vkaxPromoteHeEdgeId; dsimp only
  have hMinDef : ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b := fun _ _ => rfl
  have hM1 : h.min (hes.getD h default).twin = h := by rw [hMinDef]; split <;> omega
  have hM2 : (hes.getD h default).twin.min h = h := by rw [hMinDef]; split <;> omega
  rw [hM1, hInv, hM2]
  exact ⟨rfl, rfl⟩

private theorem vkax_getD_eq' {α : Type} [Inhabited α] (xs : List α) {i : Nat} (hi : i <
  xs.length) :
    xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem vkax_bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem vkax_ite_t' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]

private theorem vkax_ite_f' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ite_false]

private theorem vkax_wp_trunc64_32' {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 32 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k) m := hk

private theorem vkax_wp_chk_lt4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Nat} {aB bB : BitVec 64} {eF : Expr Val Cont [i64]}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (haE : aB = BitVec.ofNat 64 a) (hbE : bB =
      BitVec.ofNat 64 b)
    (hBad : b ≤ a → Q (6#64, ()) m) (hk : a < b → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                   args := (Arg.var aB, Arg.var bB, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF) m := by
  subst haE; subst hbE
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb, wp_jnz]
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact hBad hT
  · dsimp only [Arg.val] at hF; rw [decide_eq_false_iff_not] at hF; exact hk (by omega)

private theorem vkax_wp_chk_ne4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Nat} {aB bB : BitVec 64} {eF : Expr Val Cont [i64]}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (haE : aB = BitVec.ofNat 64 a) (hbE : bB =
      BitVec.ofNat 64 b)
    (hBad : a = b → Q (6#64, ()) m) (hk : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var aB, Arg.var bB, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF) m := by
  subst haE; subst hbE
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT
    have hEq : a = b := by
      have := congrArg BitVec.toNat hT
      rw [vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb] at this; exact this
    exact hBad hEq
  · dsimp only [Arg.val] at hF; rw [decide_eq_false_iff_not] at hF
    exact hk fun h => hF (by rw [h])

private theorem vkax_bv64_eq_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, decide_eq_true rfl]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro heq; have := congrArg BitVec.toNat heq
    rw [vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb] at this; exact h this

private theorem vkax_bv64_ne_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_false (by intro hx; exact hx rfl),
      decide_eq_false (by intro hx; exact hx rfl)]
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb] at this; exact h this
    rw [decide_eq_true hne, decide_eq_true h]

private theorem vkax_wp_shr64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (a, b, ()) } k) m :=
      hk

private theorem vkax_wp_chk_ne6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Nat} {aB bB : BitVec 64} {eF : Expr Val Cont [i64]}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (haE : aB = BitVec.ofNat 64 a) (hbE : bB = BitVec.ofNat 64 b)
    (hBad : a ≠ b → Q (6#64, ()) m) (hk : a = b → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var aB, Arg.var bB, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF) m := by
  subst haE; subst hbE
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [vkax_bv64_ne_nat ha hb, wp_jnz]; refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact hBad hT
  · dsimp only [Arg.val] at hF; rw [decide_eq_false_iff_not, Classical.not_not] at hF
    exact hk hF

private theorem vkax_wp_promote_he_topo_checks {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {sh : VkPolyShellModel}
    {bufsPtr hP nvBv nheBv nlBv h : BitVec 64} {k : Expr Val Cont [i64]}
    (hNhe : sh.hes.length = nheBv.toNat) (hhLt : h.toNat < sh.hes.length)
    (hEqR : (P ⋆ Eq mR0) m) (lHP : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (hHeArr : ∀ (i : Nat) (hi : i < sh.hes.length),
      VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * i)) (sh.hes[i]'hi) mR0)
    (hFail : ¬ VkaxPolyHeTopoOkAt sh nvBv.toNat nheBv.toNat nlBv.toNat h.toNat hhLt →
      Q (6#64, ()) m)
    (hk : VkaxPolyHeTopoOkAt sh nvBv.toNat nheBv.toNat nlBv.toNat h.toNat hhLt →
      wp Γ Q X k m) :
    let loadHe0 (idxB : BitVec 64) (kn : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idxB, Arg.imm 48, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.load i64 (Arg.var p2.fst) kn
    let loadHe (idxB off : BitVec 64) (kn : Val i64 → Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idxB, Arg.imm 48, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kn
    let chkUge (a b : BitVec 64) (eF : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                  args := (Arg.var a, Arg.var b, ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF
    let chkEq (a b : BitVec 64) (eF : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var a, Arg.var b, ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF
    let chkNe (a b : BitVec 64) (eF : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var a, Arg.var b, ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 6, ())) eF
    wp Γ Q X
      (loadHe0 h fun v0 =>
       loadHe h 8 fun v1 =>
       loadHe h 16 fun tw =>
       loadHe h 24 fun nx =>
       loadHe h 32 fun pv =>
       loadHe h 40 fun lid =>
       chkUge v0 nvBv (chkUge v1 nvBv (chkEq v0 v1
       (chkUge lid nlBv
       (chkUge tw nheBv (chkEq tw h (chkUge nx nheBv (chkEq nx h
       (chkUge pv nheBv (chkEq pv h
       (loadHe tw 16 fun twtw => chkNe twtw h
       (loadHe0 tw fun twv0 => chkNe twv0 v1
       (loadHe tw 8 fun twv1 => chkNe twv1 v0
       (loadHe nx 32 fun nxpv => chkNe nxpv h
       (loadHe pv 24 fun pvnx => chkNe pvnx h
       (loadHe0 nx fun nxv0 => chkNe nxv0 v1
       (loadHe nx 40 fun nxlid => chkNe nxlid lid k))))))))))))))))) m := by
  have hNvBv : nvBv = BitVec.ofNat 64 nvBv.toNat := vkax_bv64_eq_ofNat_toNat nvBv
  have hNheBv : nheBv = BitVec.ofNat 64 nheBv.toNat := vkax_bv64_eq_ofNat_toNat nheBv
  have hNlBv : nlBv = BitVec.ofNat 64 nlBv.toNat := vkax_bv64_eq_ofNat_toNat nlBv
  have hhM := vkax_bv64_mul_stride_var h 48 (by decide)
  let he := sh.hes[h.toNat]'hhLt
  rcases hHeArr h.toNat hhLt with
    ⟨hv064, hv164, htw64, hnx64, hpv64, hlid64, lv0, lv1, ltw, lnx, lpv, llid⟩
  have hLd0 : ∀ {idxB : BitVec 64} {idx : Nat} {val : BitVec 64}
      {kn : Val i64 → Expr Val Cont [i64]},
      idxB * 48#64 = BitVec.ofNat 64 (48 * idx) →
      loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * idx)) = some val →
      wp Γ Q X (kn val) m →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var idxB, Arg.imm 48, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
         Expr.load i64 (Arg.var p2.fst) kn) m := by
    intro idxB idx val kn hM hl hkn
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hEqR lHP)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (idxB * 48 : BitVec 64) = idxB * 48#64 from rfl, hM]
    apply vkax_wp_load64 (vkax_load_from_eq hEqR hl); exact hkn
  have hLd : ∀ {idxB off : BitVec 64} {idx : Nat} {val : BitVec 64}
      {kn : Val i64 → Expr Val Cont [i64]},
      idxB * 48#64 = BitVec.ofNat 64 (48 * idx) →
      loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * idx) + off) = some val →
      wp Γ Q X (kn val) m →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var idxB, Arg.imm 48, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
         Expr.load i64 (Arg.var p3.fst) kn) m := by
    intro idxB off idx val kn hM hl hkn
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hEqR lHP)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (idxB * 48 : BitVec 64) = idxB * 48#64 from rfl, hM]
    apply vkax_wp_load64 (vkax_load_from_eq hEqR hl); exact hkn
  apply hLd0 hhM lv0; apply hLd hhM lv1; apply hLd hhM ltw
  apply hLd hhM lnx; apply hLd hhM lpv; apply hLd hhM llid
  apply vkax_wp_chk_lt4 hv064 nvBv.isLt rfl hNvBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr1
  apply vkax_wp_chk_lt4 hv164 nvBv.isLt rfl hNvBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr2
  apply vkax_wp_chk_ne4 hv064 hv164 rfl rfl (fun hN => hFail fun hT => hT.2.2.1 hN); intro hr3
  apply vkax_wp_chk_lt4 hlid64 nlBv.isLt rfl hNlBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr4
  apply vkax_wp_chk_lt4 htw64 nheBv.isLt rfl hNheBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr5
  apply vkax_wp_chk_ne4 htw64 h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hE => hFail fun hT => hT.2.2.2.2.2.1 hE); intro hr6
  apply vkax_wp_chk_lt4 hnx64 nheBv.isLt rfl hNheBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr7
  apply vkax_wp_chk_ne4 hnx64 h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hE => hFail fun hT => hT.2.2.2.2.2.2.2.1 hE); intro hr8
  apply vkax_wp_chk_lt4 hpv64 nheBv.isLt rfl hNheBv (fun hN => hFail fun hT => by
    unfold VkaxPolyHeTopoOkAt at hT; omega); intro hr9
  apply vkax_wp_chk_ne4 hpv64 h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hE => hFail fun hT => hT.2.2.2.2.2.2.2.2.2.1 hE); intro hr10
  have htwLt : he.twin < sh.hes.length := hNhe.symm ▸ hr5
  have hnxLt : he.next < sh.hes.length := hNhe.symm ▸ hr7
  have hpvLt : he.prev < sh.hes.length := hNhe.symm ▸ hr9
  have htwM : BitVec.ofNat 64 he.twin * 48#64 = BitVec.ofNat 64 (48 * he.twin) := by
    rw [vkax_bv64_mul_stride_var _ 48 (by decide), vkax_bv64_ofNat_toNat htw64]
  have hnxM : BitVec.ofNat 64 he.next * 48#64 = BitVec.ofNat 64 (48 * he.next) := by
    rw [vkax_bv64_mul_stride_var _ 48 (by decide), vkax_bv64_ofNat_toNat hnx64]
  have hpvM : BitVec.ofNat 64 he.prev * 48#64 = BitVec.ofNat 64 (48 * he.prev) := by
    rw [vkax_bv64_mul_stride_var _ 48 (by decide), vkax_bv64_ofNat_toNat hpv64]
  rcases hHeArr he.twin htwLt with ⟨htwv0, htwv1, htwtw, _, _, _, ltwv0, ltwv1, ltwtw, _, _, _⟩
  rcases hHeArr he.next hnxLt with ⟨hnxv0, _, _, _, hnxpv, hnxlid, lnxv0, _, _, _, lnxpv, lnxlid⟩
  rcases hHeArr he.prev hpvLt with ⟨_, _, _, hpvnx, _, _, _, _, _, lpvnx, _, _⟩
  have hTwGetD : sh.hes.getD he.twin default = sh.hes[he.twin]'htwLt := vkax_getD_eq' _ htwLt
  have hNxGetD : sh.hes.getD he.next default = sh.hes[he.next]'hnxLt := vkax_getD_eq' _ hnxLt
  have hPvGetD : sh.hes.getD he.prev default = sh.hes[he.prev]'hpvLt := vkax_getD_eq' _ hpvLt
  apply hLd htwM ltwtw
  apply vkax_wp_chk_ne6 htwtw h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hN => hFail fun hT => hN (hTwGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.1)); intro hC1
  apply hLd0 htwM ltwv0
  apply vkax_wp_chk_ne6 htwv0 hv164 rfl rfl
    (fun hN => hFail fun hT => hN (hTwGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.1)); intro hC2
  apply hLd htwM ltwv1
  apply vkax_wp_chk_ne6 htwv1 hv064 rfl rfl
    (fun hN => hFail fun hT => hN (hTwGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.2.1)); intro hC3
  apply hLd hnxM lnxpv
  apply vkax_wp_chk_ne6 hnxpv h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hN => hFail fun hT => hN (hNxGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1)); intro hC4
  apply hLd hpvM lpvnx
  apply vkax_wp_chk_ne6 hpvnx h.isLt rfl (vkax_bv64_eq_ofNat_toNat h)
    (fun hN => hFail fun hT => hN (hPvGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)); intro hC5
  apply hLd0 hnxM lnxv0
  apply vkax_wp_chk_ne6 hnxv0 hv164 rfl rfl
    (fun hN => hFail fun hT => hN (hNxGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)); intro hC6
  apply hLd hnxM lnxlid
  apply vkax_wp_chk_ne6 hnxlid hlid64 rfl rfl
    (fun hN => hFail fun hT => hN (hNxGetD ▸ hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)); intro hC7
  apply hk; unfold VkaxPolyHeTopoOkAt; dsimp only; rw [hTwGetD, hNxGetD, hPvGetD]
  exact ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

private theorem vkax_wp_promote_load_diff3 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {bufsPtr hP vP h : BitVec 64}
    {v0Idx v1Idx : Nat} {v0 v1 : VkPolyVertModel}
    {k : Val i64 → Val i64 → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hv064 : v0Idx < 2 ^ 64) (hv164 : v1Idx < 2 ^ 64)
    (lHP : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (lVP : loadVal mR0 i64 bufsPtr = some vP)
    (lv0 : loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * h.toNat)) = some (BitVec.ofNat 64 v0Idx))
    (lv1 : loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * h.toNat) + 8#64) =
      some (BitVec.ofNat 64 v1Idx))
    (hV0Ro : VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * v0Idx)) v0 mR0)
    (hV1Ro : VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * v1Idx)) v1 mR0)
    (hMem : (P ⋆ Eq mR0) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 v0Idx) (BitVec.ofNat 64 v1Idx)
      (BitVec.ofInt 64 (v1.x - v0.x), ())
      (BitVec.ofInt 64 (v1.y - v0.y), ())
      (BitVec.ofInt 64 (v1.z - v0.z), ())) m) :
    let ldV (vi : BitVec 64) (off : BitVec 64) (kn : Val i64 → Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.load i64 (Arg.var bufsPtr) fun vp =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var vi, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var vp, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kn
    let ldV0 (vi : BitVec 64) (kn : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.load i64 (Arg.var bufsPtr) fun vp =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var vi, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var vp, Arg.var p1.fst, ()) } fun p2 =>
      Expr.load i64 (Arg.var p2.fst) kn
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var h, Arg.imm 48, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun bv0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun ld2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var h, Arg.imm 48, ()) } fun p4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
       Expr.load i64 (Arg.var p6.fst) fun bv1 =>
       ldV0 bv1 fun x1 => ldV0 bv0 fun x0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var x1, Arg.var x0, ()) } fun dxp =>
       ldV bv1 8 fun y1 => ldV bv0 8 fun y0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var y1, Arg.var y0, ()) } fun dyp =>
       ldV bv1 16 fun z1 => ldV bv0 16 fun z0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var z1, Arg.var z0, ()) } fun dzp =>
       k bv0 bv1 dxp dyp dzp) m := by
  have hhM := vkax_bv64_mul_stride_var h 48 (by decide)
  have hv0M : BitVec.ofNat 64 v0Idx * 32#64 = BitVec.ofNat 64 (32 * v0Idx) := by
    rw [vkax_bv64_mul_stride_var _ 32 (by decide), vkax_bv64_ofNat_toNat hv064]
  have hv1M : BitVec.ofNat 64 v1Idx * 32#64 = BitVec.ofNat 64 (32 * v1Idx) := by
    rw [vkax_bv64_mul_stride_var _ 32 (by decide), vkax_bv64_ofNat_toNat hv164]
  rcases hV0Ro with ⟨_, _, _, _, lv0x, lv0y, lv0z, _⟩
  rcases hV1Ro with ⟨_, _, _, _, lv1x, lv1y, lv1z, _⟩
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lHP)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lHP)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM,
      show (hP + BitVec.ofNat 64 (48 * h.toNat) + 8 : BitVec 64) =
        hP + BitVec.ofNat 64 (48 * h.toNat) + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv1)
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v1Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v1Idx) from hv1M]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv1x)
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v0Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v0Idx) from hv0M]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv0x)
  apply vkax_wp_sub64
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v1Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v1Idx) from hv1M,
      show (vP + BitVec.ofNat 64 (32 * v1Idx) + 8 : BitVec 64) =
        vP + BitVec.ofNat 64 (32 * v1Idx) + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv1y)
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v0Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v0Idx) from hv0M,
      show (vP + BitVec.ofNat 64 (32 * v0Idx) + 8 : BitVec 64) =
        vP + BitVec.ofNat 64 (32 * v0Idx) + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv0y)
  apply vkax_wp_sub64
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v1Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v1Idx) from hv1M,
      show (vP + BitVec.ofNat 64 (32 * v1Idx) + 16 : BitVec 64) =
        vP + BitVec.ofNat 64 (32 * v1Idx) + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv1z)
  apply vkax_wp_load64 (vkax_load_from_eq hMem lVP); apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 v0Idx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * v0Idx) from hv0M,
      show (vP + BitVec.ofNat 64 (32 * v0Idx) + 16 : BitVec 64) =
        vP + BitVec.ofNat 64 (32 * v0Idx) + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv0z)
  apply vkax_wp_sub64; dsimp only [Arg.val]
  rw [vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub]
  exact hk

private theorem vkax_wp_promote_dir_gcd_rf {Γ : Env}
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    {Q : Post [i64]} {X : XPost} {m : Mem 64} {dx0 dy0 dz0 : Int}
    {k : Tup Val [i64, i64, i64] → Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (hdx0B : -32768 ≤ dx0 ∧ dx0 ≤ 32768)
    (hdy0B : -32768 ≤ dy0 ∧ dy0 ≤ 32768)
    (hdz0B : -32768 ≤ dz0 ∧ dz0 ≤ 32768)
    (hFailDeg : (dx0 = 0 ∧ dy0 = 0 ∧ dz0 = 0) → Q (3#64, ()) m)
    (hk : (dx0 ≠ 0 ∨ dy0 ≠ 0 ∨ dz0 ≠ 0) →
      let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
      let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
      let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
      let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
      let rf := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
      (-32768 ≤ dx ∧ dx ≤ 32768 ∧ -32768 ≤ dy ∧ dy ≤ 32768 ∧ -32768 ≤ dz ∧ dz ≤ 32768) →
      (-32768 ≤ rf.1 ∧ rf.1 ≤ 32768 ∧ -32768 ≤ rf.2.1 ∧ rf.2.1 ≤ 32768 ∧ rf.2.2 = 0) →
      wp Γ Q X (k (BitVec.ofInt 64 dx, BitVec.ofInt 64 dy, BitVec.ofInt 64 dz, ())
                  (BitVec.ofInt 64 rf.1, BitVec.ofInt 64 rf.2.1, BitVec.ofInt 64 rf.2.2, ())) m) :
    let dx0B := BitVec.ofInt 64 dx0
    let dy0B := BitVec.ofInt 64 dy0
    let dz0B := BitVec.ofInt 64 dz0
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_gcd_abs"
            (Arg.imm 0, Arg.var dx0B, ()) fun g1 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_gcd_abs"
            (Arg.var g1.fst, Arg.var dy0B, ()) fun g2 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_gcd_abs"
            (Arg.var g2.fst, Arg.var dz0B, ()) fun g =>
          Expr.group (sig := [[i64, i64, i64]])
            (fun _ => Blocks.cons (fun (pd : Tup Val [i64, i64, i64]) =>
              Expr.group (sig := [[i64, i64, i64]])
                (fun _ => Blocks.cons (fun (pr : Tup Val [i64, i64, i64]) =>
                  k pd pr) Blocks.nil)
                (fun Jb =>
                  Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.imm 0, Arg.var pd.snd.fst, ()) } fun ndy =>
                      Expr.jump Jb.fst (Arg.var ndy.fst, Arg.var pd.fst, Arg.imm 0, ()))
                      Blocks.nil)
                    (fun Jo =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                  args := (Arg.var pd.fst, Arg.imm 0, ()) } fun cx =>
                      Expr.jnz (Arg.var cx.fst) (Expr.jump Jo.fst PUnit.unit)
                        (Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var pd.snd.fst, Arg.imm 0, ()) } fun cy =>
                         Expr.jnz (Arg.var cy.fst) (Expr.jump Jo.fst PUnit.unit)
                           (Expr.jump Jb.fst (Arg.imm 1, Arg.imm 0, Arg.imm 0, ()))))))
              Blocks.nil)
            (fun Ja =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                          args := (Arg.var g.fst, Arg.imm 1, ()) } fun cg =>
              Expr.jnz (Arg.var cg.fst)
                (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_sdiv_pos"
                  (Arg.var dx0B, Arg.var g.fst, ()) fun dx1 =>
                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_sdiv_pos"
                  (Arg.var dy0B, Arg.var g.fst, ()) fun dy1 =>
                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkax_sdiv_pos"
                  (Arg.var dz0B, Arg.var g.fst, ()) fun dz1 =>
                 Expr.jump Ja.fst (Arg.var dx1.fst, Arg.var dy1.fst, Arg.var dz1.fst, ()))
                (Expr.jump Ja.fst (Arg.var dx0B, Arg.var dy0B, Arg.var dz0B, ())))) Blocks.nil)
        (fun Jdeg =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var dx0B, Arg.imm 0, ()) } fun c0 =>
          Expr.jnz (Arg.var c0.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var dy0B, Arg.imm 0, ()) } fun c1 =>
             Expr.jnz (Arg.var c1.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var dz0B, Arg.imm 0, ()) } fun c2 =>
                Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
                  (Expr.jump Jdeg.fst PUnit.unit))
               (Expr.jump Jdeg.fst PUnit.unit))
            (Expr.jump Jdeg.fst PUnit.unit))) m := by
  dsimp only
  have hdx0I : (BitVec.ofInt 64 dx0).toInt = dx0 :=
    vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
  have hdy0I : (BitVec.ofInt 64 dy0).toInt = dy0 :=
    vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
  have hdz0I : (BitVec.ofInt 64 dz0).toInt = dz0 :=
    vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
  apply wp_join_group (ts := []) (P := fun () mD => m = mD ∧ (dx0 ≠ 0 ∨ dy0 ≠ 0 ∨ dz0 ≠ 0))
  · rintro _Jdeg ⟨⟩ _ ⟨rfl, hNz⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hdx0I]; omega, by rw [hdx0I]; omega, ?_⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hdy0I]; omega, by rw [hdy0I]; omega, ?_⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hdz0I]; omega, by rw [hdz0I]; omega, ?_⟩
    let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
    have hG12Le : Nat.gcd dx0.natAbs dy0.natAbs ≤ 32768 := by
      by_cases h0 : dx0.natAbs > 0
      · exact Nat.le_trans (Nat.gcd_le_left dy0.natAbs h0) (by omega)
      · rw [show dx0.natAbs = 0 by omega, Nat.gcd_zero_left]; omega
    have hgE : Nat.gcd (BitVec.ofNat 64 (Nat.gcd (BitVec.ofNat 64
        (Nat.gcd (0 : BitVec 64).toNat (BitVec.ofInt 64 dx0).toInt.natAbs)).toNat
        (BitVec.ofInt 64 dy0).toInt.natAbs)).toNat (BitVec.ofInt 64 dz0).toInt.natAbs = g := by
      rw [hdx0I, hdy0I, hdz0I, show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_left,
          vkax_bv64_ofNat_toNat (n := dx0.natAbs) (by omega),
          vkax_bv64_ofNat_toNat (n := Nat.gcd dx0.natAbs dy0.natAbs) (by omega), Nat.gcd_assoc]
    rw [hgE]
    have hgLe : g ≤ 32768 := by
      dsimp only [g]
      by_cases h1 : dx0.natAbs > 0
      · exact Nat.le_trans (Nat.gcd_le_left _ h1) (by omega)
      · rw [show dx0.natAbs = 0 by omega, Nat.gcd_zero_left]
        by_cases h2 : dy0.natAbs > 0
        · exact Nat.le_trans (Nat.gcd_le_left _ h2) (by omega)
        · rw [show dy0.natAbs = 0 by omega, Nat.gcd_zero_left]; omega
    have hgTN : (BitVec.ofNat 64 g).toNat = g := vkax_bv64_ofNat_toNat (by omega)
    let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
    let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
    let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
    apply wp_join_group (ts := [i64, i64, i64])
      (P := fun (dxB, dyB, dzB, ()) mA => m = mA ∧
        dxB = BitVec.ofInt 64 dx ∧ dyB = BitVec.ofInt 64 dy ∧ dzB = BitVec.ofInt 64 dz)
    · rintro _Ja ⟨dxB, dyB, dzB, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
      have hdB : -32768 ≤ dx ∧ dx ≤ 32768 ∧ -32768 ≤ dy ∧ dy ≤ 32768 ∧
          -32768 ≤ dz ∧ dz ≤ 32768 := by
        have hSD32 : ∀ (x : Int), -32768 ≤ x ∧ x ≤ 32768 →
            -32768 ≤ vkaxSDivPos x g ∧ vkaxSDivPos x g ≤ 32768 := fun x hx => by
          have hxA : x.natAbs ≤ 32768 := by omega
          have hd1 : ((x.natAbs / g : Nat) : Int) ≤ 32768 :=
            Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hxA)
          have hd0 : (0 : Int) ≤ ((x.natAbs / g : Nat) : Int) := Int.natCast_nonneg _
          unfold vkaxSDivPos
          by_cases h : x < 0 <;> simp only [h, ite_true, ite_false] <;> omega
        have h1 := hSD32 dx0 hdx0B; have h2 := hSD32 dy0 hdy0B; have h3 := hSD32 dz0 hdz0B
        dsimp only [dx, dy, dz]
        by_cases hgt : 1 < g <;> simp only [hgt, ite_true, ite_false] <;> omega
      let rf := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (rxB, ryB, rzB, ()) mB => m = mB ∧
          rxB = BitVec.ofInt 64 rf.1 ∧ ryB = BitVec.ofInt 64 rf.2.1 ∧
          rzB = BitVec.ofInt 64 rf.2.2)
      · rintro _Jb ⟨rxB, ryB, rzB, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
        have hrfB : -32768 ≤ rf.1 ∧ rf.1 ≤ 32768 ∧ -32768 ≤ rf.2.1 ∧ rf.2.1 ≤ 32768 ∧
            rf.2.2 = 0 := by
          dsimp only [rf]
          by_cases h : dx ≠ 0 ∨ dy ≠ 0
          · rw [vkax_ite_t' h]; dsimp only; omega
          · rw [vkax_ite_f' h]; dsimp only; omega
        exact hk hNz hdB hrfB
      · intro _Jb _hJb
        apply wp_join_group (ts := []) (P := fun () mO => m = mO ∧ (dx ≠ 0 ∨ dy ≠ 0))
        · rintro _Jo ⟨⟩ _ ⟨rfl, hOr⟩
          apply vkax_wp_sub64; dsimp only [Arg.val]
          rw [wp_jump]; apply _hJb; dsimp only [vals, Arg.val, rf]
          rw [vkax_ite_t' hOr, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
              vkax_bv64_ofInt_sub, Int.zero_sub]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · intro _Jo _hJo
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun hDxNz => ?_, fun hDx0 => ?_⟩
          · dsimp only [Arg.val] at hDxNz; rw [decide_eq_true_iff] at hDxNz
            rw [wp_jump]
            exact _hJo () m ⟨rfl, Or.inl fun h =>
              hDxNz (by change BitVec.ofInt 64 dx = 0; rw [h]; rfl)⟩
          · dsimp only [Arg.val] at hDx0; rw [decide_eq_false_iff_not, Classical.not_not] at hDx0
            have hdxZ : dx = 0 := by
              have := congrArg BitVec.toInt hDx0
              rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)] at this; exact this
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
            refine ⟨fun hDyNz => ?_, fun hDy0 => ?_⟩
            · dsimp only [Arg.val] at hDyNz; rw [decide_eq_true_iff] at hDyNz
              rw [wp_jump]
              exact _hJo () m ⟨rfl, Or.inr fun h =>
                hDyNz (by change BitVec.ofInt 64 dy = 0; rw [h]; rfl)⟩
            · dsimp only [Arg.val] at hDy0; rw [decide_eq_false_iff_not, Classical.not_not] at hDy0
              have hdyZ : dy = 0 := by
                have := congrArg BitVec.toInt hDy0
                rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)] at this; exact this
              have hNot : ¬ (dx ≠ 0 ∨ dy ≠ 0) := by omega
              rw [wp_jump]; apply _hJb; dsimp only [vals, Arg.val, rf]
              rw [vkax_ite_f' hNot]; exact ⟨rfl, rfl, rfl, rfl⟩
    · intro _Ja _hJa
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, hgTN, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
      refine ⟨fun hGt => ?_, fun hLe => ?_⟩
      · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt
        apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
        refine ⟨by rw [hdx0I]; omega, by rw [hdx0I]; omega, by rw [hgTN]; omega, ?_⟩
        apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
        refine ⟨by rw [hdy0I]; omega, by rw [hdy0I]; omega, by rw [hgTN]; omega, ?_⟩
        apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
        refine ⟨by rw [hdz0I]; omega, by rw [hdz0I]; omega, by rw [hgTN]; omega, ?_⟩
        rw [hdx0I, hdy0I, hdz0I, hgTN, wp_jump]; apply _hJa; dsimp only [vals, Arg.val, dx, dy, dz]
        rw [vkax_ite_t' hGt, vkax_ite_t' hGt, vkax_ite_t' hGt]; exact ⟨rfl, rfl, rfl, rfl⟩
      · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
        rw [wp_jump]; apply _hJa; dsimp only [vals, Arg.val, dx, dy, dz]
        rw [vkax_ite_f' hLe, vkax_ite_f' hLe, vkax_ite_f' hLe]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro _Jdeg _hJdeg
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hX0 => ?_, fun hXNz => ?_⟩
    · dsimp only [Arg.val] at hX0; rw [decide_eq_true_iff] at hX0
      have hx0 : dx0 = 0 := by have := congrArg BitVec.toInt hX0; rw [hdx0I] at this; exact this
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hY0 => ?_, fun hYNz => ?_⟩
      · dsimp only [Arg.val] at hY0; rw [decide_eq_true_iff] at hY0
        have hy0 : dy0 = 0 := by have := congrArg BitVec.toInt hY0; rw [hdy0I] at this; exact this
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hZ0 => ?_, fun hZNz => ?_⟩
        · dsimp only [Arg.val] at hZ0; rw [decide_eq_true_iff] at hZ0
          have hz0 : dz0 = 0 := by
            have := congrArg BitVec.toInt hZ0; rw [hdz0I] at this; exact this
          exact hFailDeg ⟨hx0, hy0, hz0⟩
        · dsimp only [Arg.val] at hZNz; rw [decide_eq_false_iff_not] at hZNz
          rw [wp_jump]
          exact _hJdeg () m ⟨rfl, Or.inr (Or.inr fun h =>
            hZNz (by change BitVec.ofInt 64 dz0 = 0; rw [h]; rfl))⟩
      · dsimp only [Arg.val] at hYNz; rw [decide_eq_false_iff_not] at hYNz
        rw [wp_jump]
        exact _hJdeg () m ⟨rfl, Or.inr (Or.inl fun h =>
          hYNz (by change BitVec.ofInt 64 dy0 = 0; rw [h]; rfl))⟩
    · dsimp only [Arg.val] at hXNz; rw [decide_eq_false_iff_not] at hXNz
      rw [wp_jump]
      exact _hJdeg () m ⟨rfl, Or.inl fun h => hXNz (by change BitVec.ofInt 64 dx0 = 0; rw [h]; rfl)⟩

private theorem vkax_wp_store_scratch_pair {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {inPtr scrPtr h ne : BitVec 64}
    {twIdx : Nat} {scr : List (BitVec 64)} {k : Expr Val Cont [i64]}
    (htw64 : twIdx < 2 ^ 64) (hhLt : h.toNat < scr.length) (htwLt : twIdx < scr.length)
    (lScr : loadVal mR0 i64 (inPtr + 16#64) = some scrPtr)
    (hMem : (VkaxU64BufAt scrPtr scr ⋆ P ⋆ Eq mR0) m)
    (hk : ∀ m', (VkaxU64BufAt scrPtr ((scr.set h.toNat ne).set twIdx ne) ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inPtr, Arg.imm 16, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun s1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var h, Arg.imm 8, ()) } fun o1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var s1, Arg.var o1.fst, ()) } fun a1 =>
       Expr.store (t := i64) (Arg.var ne) (Arg.var a1.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var inPtr, Arg.imm 16, ()) } fun p2 =>
        Expr.load i64 (Arg.var p2.fst) fun s2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var (BitVec.ofNat 64 twIdx), Arg.imm 8, ()) } fun o2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var s2, Arg.var o2.fst, ()) } fun a2 =>
        Expr.store (t := i64) (Arg.var ne) (Arg.var a2.fst) k)) m := by
  have htwScrLt : twIdx < (scr.set h.toNat ne).length := by rw [List.length_set]; exact htwLt
  have hhM8 := vkax_bv64_mul_stride_var h 8 (by decide)
  have htwM8 : BitVec.ofNat 64 twIdx * 8#64 = BitVec.ofNat 64 (8 * twIdx) := by
    rw [vkax_bv64_mul_stride_var _ 8 (by decide), vkax_bv64_ofNat_toNat htw64]
  rw [vkax_u64Buf_split_at hhLt] at hMem
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) lScr)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 8 : BitVec 64) = h * 8#64 from rfl, hhM8]
  refine vkax_wp_store64_cell
    (fperm% hMem : (cell64 (scrPtr + BitVec.ofNat 64 (8 * h.toNat)) _ ⋆ _) m) fun ms1 hms1 => ?_
  have hms1' := vkax_u64Buf_set hhLt (fperm% hms1)
  rw [vkax_u64Buf_split_at htwScrLt] at hms1'
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms1') lScr)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 twIdx * 8 : BitVec 64) = BitVec.ofNat 64 (8 * twIdx) from htwM8]
  refine vkax_wp_store64_cell
    (fperm% hms1' : (cell64 (scrPtr + BitVec.ofNat 64 (8 * twIdx)) _ ⋆ _) ms1) fun ms2 hms2 => ?_
  have hms2' := vkax_u64Buf_set htwScrLt (fperm% hms2)
  exact hk ms2 (by fperm hms2')

private theorem vkax_promote_scr_inv_step {sh : VkPolyShellModel}
    {scr : List (BitVec 64)} {h ne : BitVec 64}
    (hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
      (sh.hes.getD k default).twin ≠ k ∧
      (sh.hes.getD (sh.hes.getD k default).twin default).twin = k)
    (hhLt : h.toNat < sh.hes.length) (hHLtTw : h.toNat < (sh.hes[h.toNat]'hhLt).twin)
    (hNeCnt : ne.toNat =
      ((List.range h.toNat).filter fun k => decide (k < (sh.hes.getD k default).twin)).length)
    (hScrLen : scr.length = sh.hes.length)
    (hScrInv : ∀ (k : Nat) (_ : k < sh.hes.length) (hks : k < scr.length),
      Nat.min k (sh.hes.getD k default).twin < h.toNat →
      scr[k]'hks = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k)) :
    let tw := (sh.hes[h.toNat]'hhLt).twin
    ∀ (k : Nat) (_ : k < sh.hes.length) (hks : k < ((scr.set h.toNat ne).set tw ne).length),
      Nat.min k (sh.hes.getD k default).twin < h.toNat + 1 →
      ((scr.set h.toNat ne).set tw ne)[k]'hks =
        BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k) := by
  intro tw k hk hks hMin
  have hHeGetD : sh.hes.getD h.toNat default = sh.hes[h.toNat]'hhLt := vkax_getD_eq' _ hhLt
  have hIdPair := vkax_promote_he_edgeId_eq (n := sh.hes.length) rfl hInvB hhLt
    (hHeGetD.symm ▸ hHLtTw)
  rw [hHeGetD] at hIdPair
  have hNeBvEq : ne = BitVec.ofNat 64 ne.toNat := vkax_bv64_eq_ofNat_toNat ne
  by_cases hkTw : k = tw
  · subst hkTw; rw [List.getElem_set_self, hIdPair.2, ← hNeCnt, ← hNeBvEq]
  · rw [List.getElem_set_ne (by omega)]
    by_cases hkH : k = h.toNat
    · subst hkH; rw [List.getElem_set_self, hIdPair.1, ← hNeCnt, ← hNeBvEq]
    · rw [List.getElem_set_ne (by omega)]
      have hMinLt : Nat.min k (sh.hes.getD k default).twin < h.toNat := by
        have hMinDef : ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b := fun _ _ => rfl
        have hne1' : Nat.min k (sh.hes.getD k default).twin ≠ h.toNat := fun heq => by
          rw [hMinDef] at heq
          by_cases hkt : k ≤ (sh.hes.getD k default).twin
          · rw [vkax_ite_t' hkt] at heq; exact hkH heq
          · rw [vkax_ite_f' hkt] at heq
            have hInvK := (hInvB k hk).2.2
            rw [heq, hHeGetD] at hInvK; exact hkTw hInvK.symm
        omega
      exact hScrInv k hk (by omega) hMinLt

private theorem vkax_promote_scr_inv_skip {sh : VkPolyShellModel}
    {scr : List (BitVec 64)} {h : Nat}
    (hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
      (sh.hes.getD k default).twin ≠ k ∧
      (sh.hes.getD (sh.hes.getD k default).twin default).twin = k)
    (hhLt : h < sh.hes.length) (hHGeTw : ¬ h < (sh.hes[h]'hhLt).twin)
    (hScrInv : ∀ (k : Nat) (_ : k < sh.hes.length) (hks : k < scr.length),
      Nat.min k (sh.hes.getD k default).twin < h →
      scr[k]'hks = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k)) :
    ∀ (k : Nat) (_ : k < sh.hes.length) (hks : k < scr.length),
      Nat.min k (sh.hes.getD k default).twin < h + 1 →
      scr[k]'hks = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k) := by
  intro k hk hks hMin
  have hHeGetD : sh.hes.getD h default = sh.hes[h]'hhLt := vkax_getD_eq' _ hhLt
  exact hScrInv k hk hks (by
    have hMinDef : ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b := fun _ _ => rfl
    have hne1' : Nat.min k (sh.hes.getD k default).twin ≠ h := fun heq => by
      have hNe := (hInvB k hk).2.1
      rw [hMinDef] at heq
      by_cases hkt : k ≤ (sh.hes.getD k default).twin
      · rw [vkax_ite_t' hkt] at heq; rw [heq, hHeGetD] at hkt hNe; omega
      · rw [vkax_ite_f' hkt] at heq
        have hInvK := (hInvB k hk).2.2
        rw [heq, hHeGetD] at hInvK; omega
    omega)

private theorem vkax_wp_store_poly_he {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {inPtr bufsPtr outBPtr hP hePtr scrPtr h : BitVec 64}
    {he : VkPolyHeModel} {eid snsNat : Nat} {k : Expr Val Cont [i64]}
    (hEid32 : eid < 2 ^ 32) (hSns32 : snsNat < 2 ^ 32) (hLid32 : he.loopId < 2 ^ 32)
    (hTw32 : he.twin < 2 ^ 32) (hNx32 : he.next < 2 ^ 32) (hPv32 : he.prev < 2 ^ 32)
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some hePtr)
    (lScr : loadVal mR0 i64 (inPtr + 16#64) = some scrPtr)
    (lHP : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (hScrLd : loadVal m i64 (scrPtr + BitVec.ofNat 64 (8 * h.toNat)) = some (BitVec.ofNat 64 eid))
    (llid : loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * h.toNat) + 40#64) =
      some (BitVec.ofNat 64 he.loopId))
    (lnx : loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * h.toNat) + 24#64) =
      some (BitVec.ofNat 64 he.next))
    (lpv : loadVal mR0 i64 (hP + BitVec.ofNat 64 (48 * h.toNat) + 32#64) =
      some (BitVec.ofNat 64 he.prev))
    (hMem : (VkaxStepHeSlot (hePtr + BitVec.ofNat 64 (32 * h.toNat)) ⋆ P ⋆ Eq mR0) m)
    (hk : ∀ m', (VkaxStepHeAt (hePtr + BitVec.ofNat 64 (32 * h.toNat))
      { geomEdgeId := eid, sense := snsNat, loopId := he.loopId,
        twin := he.twin, next := he.next, prev := he.prev, shellId := 0 } ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    let stC (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var h, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) vA (Arg.var p3.fst) nxt
    let stFld (offO offI : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var h, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ldH =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var h, Arg.imm 48, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ldH, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm offI, ()) } fun p6 =>
      Expr.load i64 (Arg.var p6.fst) fun ldV =>
      Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ldV, ()) } fun t =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm offO, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var t.fst) (Arg.var p7.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var h, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inPtr, Arg.imm 16, ()) } fun ps =>
       Expr.load i64 (Arg.var ps.fst) fun ldS =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var h, Arg.imm 8, ()) } fun os =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ldS, Arg.var os.fst, ()) } fun as_ =>
       Expr.load i64 (Arg.var as_.fst) fun eidV =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var eidV, ()) } fun t0 =>
       Expr.store (t := i32) (Arg.var t0.fst) (Arg.var p2.fst)
       (stC 4 (Arg.var (BitVec.ofNat 32 snsNat))
        (stFld 8 40
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outBPtr, Arg.imm 112, ()) } fun pt =>
          Expr.load i64 (Arg.var pt.fst) fun ldT =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var h, Arg.imm 32, ()) } fun pt1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ldT, Arg.var pt1.fst, ()) } fun pt2 =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                      args := (Arg.var (BitVec.ofNat 64 he.twin), ()) } fun tt =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pt2.fst, Arg.imm 12, ()) } fun pt3 =>
          Expr.store (t := i32) (Arg.var tt.fst) (Arg.var pt3.fst)
          (stFld 16 24 (stFld 20 32
           (stC 24 (Arg.imm (0 : BitVec 32)) (stC 28 (Arg.imm (0 : BitVec 32)) k)))))))) m := by
  let bp := hePtr + BitVec.ofNat 64 (32 * h.toNat)
  have hhM48 := vkax_bv64_mul_stride_var h 48 (by decide)
  have hhM32 := vkax_bv64_mul_stride_var h 32 (by decide)
  have hhM8 := vkax_bv64_mul_stride_var h 8 (by decide)
  have hTruncN : ∀ (n : Nat), n < 2 ^ 32 →
      BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := fun n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmH⟩ :=
    vkax_stepHeSlot_unpack (fperm% hMem : (VkaxStepHeSlot bp ⋆ (P ⋆ Eq mR0)) m)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmH) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmH) lScr)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 8 : BitVec 64) = h * 8#64 from rfl, hhM8]
  apply vkax_wp_load64 hScrLd; apply vkax_wp_trunc64_32'; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32, hTruncN _ hEid32]
  refine vkax_wp_store32_cell (fperm% hmH : (cell (t := i32) bp w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 4 : BitVec 64) = bp + 4#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm1 : (cell (t := i32) (bp + 4#64) w1 ⋆ _) m1) fun m2 hm2 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) lHP)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM48,
      show (hP + BitVec.ofNat 64 (48 * h.toNat) + 40 : BitVec 64) =
        hP + BitVec.ofNat 64 (48 * h.toNat) + 40#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) llid)
  apply vkax_wp_trunc64_32'; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 8 : BitVec 64) = bp + 8#64 from rfl, hTruncN _ hLid32]
  refine vkax_wp_store32_cell (fperm% hm2 : (cell (t := i32) (bp + 8#64) w2 ⋆ _) m2) fun m3 hm3 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm3) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_trunc64_32'; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 12 : BitVec 64) = bp + 12#64 from rfl, hTruncN _ hTw32]
  refine vkax_wp_store32_cell (fperm% hm3 : (cell (t := i32) (bp + 12#64) w3 ⋆ _) m3) fun m4 hm4 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm4) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm4) lHP)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM48,
      show (hP + BitVec.ofNat 64 (48 * h.toNat) + 24 : BitVec 64) =
        hP + BitVec.ofNat 64 (48 * h.toNat) + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm4) lnx)
  apply vkax_wp_trunc64_32'; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 16 : BitVec 64) = bp + 16#64 from rfl, hTruncN _ hNx32]
  refine vkax_wp_store32_cell (fperm% hm4 : (cell (t := i32) (bp + 16#64) w4 ⋆ _) m4) fun m5 hm5 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm5) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm5) lHP)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM48,
      show (hP + BitVec.ofNat 64 (48 * h.toNat) + 32 : BitVec 64) =
        hP + BitVec.ofNat 64 (48 * h.toNat) + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm5) lpv)
  apply vkax_wp_trunc64_32'; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 20 : BitVec 64) = bp + 20#64 from rfl, hTruncN _ hPv32]
  refine vkax_wp_store32_cell (fperm% hm5 : (cell (t := i32) (bp + 20#64) w5 ⋆ _) m5) fun m6 hm6 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm6) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 24 : BitVec 64) = bp + 24#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm6 : (cell (t := i32) (bp + 24#64) w6 ⋆ _) m6) fun m7 hm7 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 112 : BitVec 64) = outBPtr + 112#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm7) loHe)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM32,
      show (bp + 28 : BitVec 64) = bp + 28#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm7 : (cell (t := i32) (bp + 28#64) w7 ⋆ _) m7) fun m8 hm8 =>
    ?_
  have hHeAt := vkax_stepHeAt_of_stores_p (p := bp) (R := P ⋆ Eq mR0)
    (he := { geomEdgeId := eid, sense := snsNat, loopId := he.loopId,
             twin := he.twin, next := he.next, prev := he.prev, shellId := 0 })
    hEid32 hSns32 hLid32 hTw32 hNx32 hPv32 (by dsimp only; omega) (by fperm hm8)
  exact hk m8 (by fperm hHeAt)

private theorem vkax_promote_edgeOk_of_topo_deg {sh : VkPolyShellModel}
    {nv nhe nl : Nat}
    (hAllTopo : ∀ (k : Nat) (hk : k < sh.hes.length), VkaxPolyHeTopoOkAt sh nv nhe nl k hk)
    (hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
      (sh.hes.getD k default).twin ≠ k ∧
      (sh.hes.getD (sh.hes.getD k default).twin default).twin = k)
    (hDegAll : ∀ (k : Nat) (hk : k < sh.hes.length), k < (sh.hes.getD k default).twin →
      let he := sh.hes[k]'hk
      let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
      v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z) :
    ∀ (k : Nat) (hk : k < sh.hes.length),
      let he := sh.hes[k]'hk
      he.v0 < nv ∧ he.v1 < nv ∧ he.v0 ≠ he.v1 ∧ he.loopId < nl ∧
      he.twin < nhe ∧ he.twin ≠ k ∧ he.next < nhe ∧ he.next ≠ k ∧
      he.prev < nhe ∧ he.prev ≠ k ∧
      let tw := sh.hes.getD he.twin default
      let nx := sh.hes.getD he.next default
      let pv := sh.hes.getD he.prev default
      tw.twin = k ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
      nx.prev = k ∧ pv.next = k ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId ∧
      let v0 := sh.verts.getD he.v0 default
      let v1 := sh.verts.getD he.v1 default
      v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z := by
  intro k hk
  have hT := hAllTopo k hk
  have hD : let he := sh.hes[k]'hk
      let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
      v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z := by
    by_cases hlt : k < (sh.hes.getD k default).twin
    · exact hDegAll k hk hlt
    · have hTwLt : (sh.hes.getD k default).twin < sh.hes.length := (hInvB k hk).1
      have hInvK := (hInvB k hk).2.2
      have hTwLtK : (sh.hes.getD k default).twin <
          (sh.hes.getD (sh.hes.getD k default).twin default).twin := by
        have hNe := (hInvB k hk).2.1; omega
      have hD' := hDegAll (sh.hes.getD k default).twin hTwLt hTwLtK
      have hGetTw : sh.hes[(sh.hes.getD k default).twin]'hTwLt =
          sh.hes.getD (sh.hes[k]'hk).twin default := by
        rw [← vkax_getD_eq' _ hTwLt, vkax_getD_eq' _ hk]
      dsimp only at hD'
      rw [hGetTw, hT.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.1] at hD'
      rcases hD' with hx | hy | hz
      · exact Or.inl (Ne.symm hx)
      · exact Or.inr (Or.inl (Ne.symm hy))
      · exact Or.inr (Or.inr (Ne.symm hz))
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hD⟩

private theorem vkax_wp_promote_loop_hes {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {sh : VkPolyShellModel}
    {inPtr bufsPtr outBPtr hP hePtr scrPtr nheBv : BitVec 64} {heCap : Nat}
    (hNhe : sh.hes.length = nheBv.toNat) (hNheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hNlMax : sh.hdr.nLoops ≤ vkabMaxCount) (hnheLen : sh.hes.length = sh.hdr.nHes)
    (hHeCap : sh.hdr.nHes ≤ heCap)
    (hHeBnds : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.loopId < sh.hdr.nLoops ∧ he.twin < nheBv.toNat ∧
      he.next < nheBv.toNat ∧ he.prev < nheBv.toNat)
    (hScrRo : ∀ (k : Nat), k < sh.hes.length →
      loadVal mR0 i64 (scrPtr + BitVec.ofNat 64 (8 * k)) =
        some (BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k)))
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some hePtr)
    (lScr : loadVal mR0 i64 (inPtr + 16#64) = some scrPtr)
    (lHP : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (hHeArr : ∀ (i : Nat) (hi : i < sh.hes.length),
      VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * i)) (sh.hes[i]'hi) mR0)
    (hMem : (VkaxSlotArray 32 VkaxStepHeSlot hePtr heCap ⋆ P ⋆ Eq mR0) m)
    (hFin : ∀ m',
      (VkaxArrayAt 32 VkaxStepHeAt hePtr ((List.range sh.hes.length).map fun h =>
        let he := sh.hes.getD h default
        { geomEdgeId := vkaxPromoteHeEdgeId sh.hes h, sense := if h < he.twin then 1 else 0
          loopId := he.loopId, twin := he.twin, next := he.next, prev := he.prev,
          shellId := 0 }) ⋆
       VkaxSlotArray 32 VkaxStepHeSlot
        (hePtr + BitVec.ofNat 64 (32 * sh.hes.length)) (heCap - sh.hes.length) ⋆
       P ⋆ Eq mR0) m' → Q (1#64, ()) m') :
    let stC (hB off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var hB, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) vA (Arg.var p3.fst) nxt
    let stFld (hB offO offI : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var hB, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ldH =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var hB, Arg.imm 48, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ldH, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm offI, ()) } fun p6 =>
      Expr.load i64 (Arg.var p6.fst) fun ldV =>
      Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ldV, ()) } fun t =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm offO, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var t.fst) (Arg.var p7.fst) nxt
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (ph : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var ph.fst, Arg.var nheBv, ()) } fun c0 =>
          Expr.jnz (Arg.var c0.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var bufsPtr, Arg.imm 64, ()) } fun pa =>
             Expr.load i64 (Arg.var pa.fst) fun ldA =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var ph.fst, Arg.imm 48, ()) } fun pa1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ldA, Arg.var pa1.fst, ()) } fun pa2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pa2.fst, Arg.imm 16, ()) } fun pa3 =>
             Expr.load i64 (Arg.var pa3.fst) fun tw =>
             Expr.group (sig := [[i32]])
               (fun _ => Blocks.cons (fun (ps : Tup Val [i32]) =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
                 Expr.load i64 (Arg.var p.fst) fun ld =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var ph.fst, Arg.imm 32, ()) } fun p1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var inPtr, Arg.imm 16, ()) } fun ps0 =>
                 Expr.load i64 (Arg.var ps0.fst) fun ldS =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var ph.fst, Arg.imm 8, ()) } fun os =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ldS, Arg.var os.fst, ()) } fun as_ =>
                 Expr.load i64 (Arg.var as_.fst) fun eidV =>
                 Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                             args := (Arg.var eidV, ()) } fun t0 =>
                 Expr.store (t := i32) (Arg.var t0.fst) (Arg.var p2.fst)
                 (stC ph.fst 4 (Arg.var ps.fst)
                  (stFld ph.fst 8 40
                   (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var outBPtr, Arg.imm 112, ()) } fun pt =>
                    Expr.load i64 (Arg.var pt.fst) fun ldT =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ph.fst, Arg.imm 32, ()) } fun pt1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ldT, Arg.var pt1.fst, ()) } fun pt2 =>
                    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                args := (Arg.var tw, ()) } fun tt =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pt2.fst, Arg.imm 12, ()) } fun pt3 =>
                    Expr.store (t := i32) (Arg.var tt.fst) (Arg.var pt3.fst)
                    (stFld ph.fst 16 24 (stFld ph.fst 20 32
                     (stC ph.fst 24 (Arg.imm (0 : BitVec 32))
                      (stC ph.fst 28 (Arg.imm (0 : BitVec 32))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var ph.fst, Arg.imm 1, ()) } fun h1 =>
                        Expr.jump Js.fst (Arg.var h1.fst, ())))))))))) Blocks.nil)
               (fun Js2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                             args := (Arg.var ph.fst, Arg.var tw, ()) } fun c1 =>
                 Expr.jnz (Arg.var c1.fst)
                   (Expr.jump Js2.fst (Arg.imm (1 : BitVec 32), ()))
                   (Expr.jump Js2.fst (Arg.imm (0 : BitVec 32), ()))))
            (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  let fHe : Nat → VkabStepHeModel := fun h =>
    let he := sh.hes.getD h default
    { geomEdgeId := vkaxPromoteHeEdgeId sh.hes h, sense := if h < he.twin then 1 else 0
      loopId := he.loopId, twin := he.twin, next := he.next, prev := he.prev, shellId := 0 }
  dsimp only
  floop_inv
    (inv := fun (h, ()) ml => h.toNat ≤ sh.hes.length ∧
      (VkaxArrayAt 32 VkaxStepHeAt hePtr ((List.range h.toNat).map fHe) ⋆
       VkaxSlotArray 32 VkaxStepHeSlot
         (hePtr + BitVec.ofNat 64 (32 * h.toNat)) (heCap - h.toNat) ⋆ P ⋆ Eq mR0) ml)
    (μ := fun (h, ()) => sh.hes.length - h.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, ?_⟩
    rw [h0n]; simp only [List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show hePtr + BitVec.ofNat 64 0 = hePtr by simp]; fperm hMem
  rename_i ml3 hIH3 hh3Le hml3
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, wp_jnz]; refine ⟨fun hLt3 => ?_, fun hGe3 => ?_⟩
  · dsimp only [Arg.val] at hLt3; rw [decide_eq_true_iff] at hLt3
    have hhLt : h.toNat < sh.hes.length := hNhe.symm ▸ hLt3
    have hhCap : h.toNat < heCap := by omega
    have hhM48 := vkax_bv64_mul_stride_var h 48 (by decide)
    let he := sh.hes[h.toNat]'hhLt
    have hHeGetD : sh.hes.getD h.toNat default = he := vkax_getD_eq' _ hhLt
    have hBndH := hHeBnds h.toNat hhLt
    rcases hHeArr h.toNat hhLt with ⟨_, _, htw64, hnx64, hpv64, hlid64, _, _, ltw, lnx, lpv, llid⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lHP)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM48,
        show (hP + BitVec.ofNat 64 (48 * h.toNat) + 16 : BitVec 64) =
          hP + BitVec.ofNat 64 (48 * h.toNat) + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) ltw)
    let snsNat : Nat := if h.toNat < he.twin then 1 else 0
    apply wp_join_group (ts := [i32])
      (P := fun (snsB, ()) mS => ml3 = mS ∧ snsB = BitVec.ofNat 32 snsNat)
    · rintro _Js ⟨snsB, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      rw [vkax_slotArray_cons_at 32 VkaxStepHeSlot hePtr hhCap] at hml3
      have hScrLd : loadVal ml3 i64 (scrPtr + BitVec.ofNat 64 (8 * h.toNat)) =
          some (BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes h.toNat)) :=
        vkax_load_from_eq (fperm% hml3) (hScrRo h.toNat hhLt)
      have hEidLt : vkaxPromoteHeEdgeId sh.hes h.toNat < 2 ^ 32 := by
        unfold vkaxPromoteHeEdgeId; dsimp only
        have h1 := List.length_filter_le (fun k => decide (k < (sh.hes.getD k default).twin))
          (List.range (Nat.min h.toNat (sh.hes.getD h.toNat default).twin))
        have hMinLe : Nat.min h.toNat (sh.hes.getD h.toNat default).twin ≤ h.toNat := by
          rw [show ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b from fun _ _ => rfl]
          split <;> omega
        rw [List.length_range] at h1; unfold vkabMaxCount at hNheMax; omega
      refine vkax_wp_store_poly_he (he := he) hEidLt (by dsimp only [snsNat]; split <;> decide)
        (by dsimp only [he] at hBndH ⊢; unfold vkabMaxCount at hNlMax; omega)
        (by dsimp only [he] at hBndH ⊢; unfold vkabMaxCount at hNheMax; omega)
        (by dsimp only [he] at hBndH ⊢; unfold vkabMaxCount at hNheMax; omega)
        (by dsimp only [he] at hBndH ⊢; unfold vkabMaxCount at hNheMax; omega)
        loHe lScr lHP hScrLd llid lnx lpv (by fperm hml3) fun m8 hm8 => ?_
      have hfHeEq : fHe h.toNat =
          { geomEdgeId := vkaxPromoteHeEdgeId sh.hes h.toNat, sense := snsNat,
            loopId := he.loopId, twin := he.twin, next := he.next, prev := he.prev,
            shellId := 0 } := by
        dsimp only [fHe, snsNat]; rw [hHeGetD]
      rw [← hfHeEq] at hm8
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hh1 : (h + 1 : BitVec 64).toNat = h.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hNheMax; omega)]
      rw [wp_jump]; apply hIH3 (h + 1, ()) m8 (by rw [hh1]; omega)
      refine ⟨by rw [hh1]; omega, ?_⟩
      rw [hh1, List.range_succ, List.map_append, List.map_singleton,
          vkax_arrayAt_append 32 VkaxStepHeAt hePtr]
      simp only [List.length_map, List.length_range]; fperm hm8
    · intro _Js _hJs
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat htw64, wp_jnz]
      refine ⟨fun hLt => ?_, fun hGe => ?_⟩
      · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
        rw [wp_jump]; apply _hJs; dsimp only [vals, Arg.val, snsNat]
        rw [vkax_ite_t' hLt]; exact ⟨rfl, rfl⟩
      · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
        rw [wp_jump]; apply _hJs; dsimp only [vals, Arg.val, snsNat]
        rw [vkax_ite_f' hGe]; exact ⟨rfl, rfl⟩
  · dsimp only [Arg.val] at hGe3; rw [decide_eq_false_iff_not] at hGe3
    have hhEq : h.toNat = sh.hes.length := by omega
    rw [hhEq] at hml3; exact hFin ml3 (by fperm hml3)

/-! ## 2. Functions `17a..17`: Half-Edge Validation, LINE Edge Store, & Edge Promoter -/

/-- 17a. `brep_vkax_promote_check_hes`: read-only watertight half-edge topological validator. -/
public theorem vkax_promote_check_hes_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPromoteCheckHesSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_check_hes.body xs m Q X := by
  dsimp only [brep_vkax_promote_check_hes, vkaxPromoteCheckHesSpec]
  rintro ⟨bufsPtr, nvBv, nheBv, nlBv, ⟨⟩⟩ m Q X
    ⟨sh, hP, hNhe, hNheMax, hNvMax, hNlMax, lHP, hHeArr, hQ⟩
  dsimp only at hNhe hNheMax hNvMax hNlMax lHP hHeArr hQ
  have hEqR : (emp ⋆ Eq m) m := by rw [emp_sep]
  unfold Func.wp brep_vkax_promote_check_hes_body
  floop_inv
    (inv := fun (h, ()) ml => m = ml ∧ h.toNat ≤ sh.hes.length ∧
      ∀ (k : Nat) (hk : k < sh.hes.length), k < h.toNat →
        VkaxPolyHeTopoOkAt sh nvBv.toNat nheBv.toNat nlBv.toNat k hk)
    (μ := fun (h, ()) => sh.hes.length - h.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _, fun _ _ hk => by rw [h0n] at hk; omega⟩
  rename_i hIH1 hh1Le hTopoPrev
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, wp_jnz]; refine ⟨fun hLt1 => ?_, fun hGe1 => ?_⟩
  · dsimp only [Arg.val] at hLt1; rw [decide_eq_true_iff] at hLt1
    have hhLt : h.toNat < sh.hes.length := hNhe.symm ▸ hLt1
    have hFail1 : ¬ VkaxPolyHeTopoOkAt sh nvBv.toNat nheBv.toNat nlBv.toNat h.toNat hhLt →
        Q (6#64, ()) m := fun hN =>
      hQ 6#64 ⟨fun h => absurd h (by decide), fun hAll => False.elim (hN (hAll h.toNat hhLt))⟩
    refine vkax_wp_promote_he_topo_checks hNhe hhLt hEqR lHP hHeArr hFail1 fun hTopoH => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    have hh1 : (h + 1 : BitVec 64).toNat = h.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hNheMax; omega)]
    rw [wp_jump]; apply hIH1 (h + 1, ()) m (by rw [hh1]; omega)
    refine ⟨rfl, by rw [hh1]; omega, fun k hk hkl => ?_⟩
    rw [hh1] at hkl; by_cases hke : k < h.toNat
    · exact hTopoPrev k hk hke
    · have hkEq : k = h.toNat := by omega
      simp only [hkEq]; exact hTopoH
  · dsimp only [Arg.val] at hGe1; rw [decide_eq_false_iff_not] at hGe1
    have hhEq : h.toNat = sh.hes.length := by omega
    exact hQ 1#64 ⟨fun _ k hk => hTopoPrev k hk (hhEq ▸ hk), fun _ => rfl⟩

/-- 17b. `brep_vkax_promote_emit_hes`: emit `out_bufs->hes[0..n_hes)` from `sb->hes` & scratch. -/
public theorem vkax_promote_emit_hes_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPromoteEmitHesSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_emit_hes.body xs m Q X := by
  dsimp only [brep_vkax_promote_emit_hes, vkaxPromoteEmitHesSpec]
  rintro ⟨inPtr, outBPtr, nheBv, ⟨⟩⟩ m Q X
    ⟨sh, scrPtr, scrCap, outP, outC, R, hNheEq, hNheMax, hNlMax, hHeCap, hHeBnds, hMem, hR, hQ⟩
  dsimp only at hNheEq hNheMax hNlMax hHeCap hHeBnds hMem hR hQ
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ emp ⋆ Eq mR0) m := by
    have h1 : (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
    fperm h1
  rcases hR mR0 hR0 with ⟨hInRo0, hOutBRo0, hScrRo0⟩
  rcases hInRo0 with ⟨_, bufsPtr, _, _, _, _, hP, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hnheLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lSb, lScr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lHP, _, _, _, _, _, hHeArr⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, loHe, _⟩
  unfold Func.wp brep_vkax_promote_emit_hes_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lSb)
  refine vkax_wp_promote_loop_hes (by omega) (by omega) hNlMax hnheLen.symm (by omega)
    hHeBnds hScrRo0 loHe lScr lHP hHeArr hMem0 fun ml3 hml3 => ?_
  have hOutShHe : (vkaxPromotePolyShell sh).hes = (List.range sh.hes.length).map fun h =>
      let he := sh.hes.getD h default
      { geomEdgeId := vkaxPromoteHeEdgeId sh.hes h, sense := if h < he.twin then 1 else 0
        loopId := he.loopId, twin := he.twin, next := he.next, prev := he.prev, shellId := 0 } := by
    unfold vkaxPromotePolyShell; dsimp only; rw [← hnheLen]
  have hOutShHeLen : (vkaxPromotePolyShell sh).hes.length = sh.hes.length := by
    rw [hOutShHe, List.length_map, List.length_range]
  have hFin : ((VkaxArrayAt 32 VkaxStepHeAt outP.hes (vkaxPromotePolyShell sh).hes ⋆
      VkaxSlotArray 32 VkaxStepHeSlot
        (outP.hes + BitVec.ofNat 64 (32 * (vkaxPromotePolyShell sh).hes.length))
        (outC.hesCap - (vkaxPromotePolyShell sh).hes.length)) ⋆ Eq mR0) ml3 := by
    rw [hOutShHeLen, hOutShHe]; fperm hml3
  exact hQ ml3 (vkax_eq_to_frame hR0 hFin)

/-- 17c. `brep_vkax_store_line_edge`: emit one canonical LINE `BrepVkabStepEdge` at `edges[ne]`. -/
public theorem vkax_store_line_edge_wp (Γ : Env)
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec) :
    ∀ xs m Q X, vkaxStoreLineEdgeSpec xs m Q X →
      Func.wp Γ brep_vkax_store_line_edge.body xs m Q X := by
  dsimp only [brep_vkax_store_line_edge, vkaxStoreLineEdgeSpec]
  rintro ⟨bufsPtr, outBPtr, ne, h, tw, ⟨⟩⟩ m Q X
    ⟨sh, vP, hP, outP, outC, R, hhLt, hNeCap, hNvLen, hne32, hh32, htw32, hNvMax, hSdLo, hSdHi,
     hv0Lt, hv1Lt, hTwEq, hVertsB, hMem, hR, hQ⟩
  dsimp only at hhLt hNeCap hNvLen hne32 hh32 htw32 hNvMax hSdLo hSdHi
  dsimp only at hv0Lt hv1Lt hTwEq hVertsB hMem hR hQ
  let he := sh.hes.getD h.toNat default
  let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
  let dx0 := v1.x - v0.x; let dy0 := v1.y - v0.y; let dz0 := v1.z - v0.z
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  rcases hR mR0 hR0 with ⟨lVP, lHP, hOutBRo0, hHeRo, hV0Ro, hV1Ro, hOutV0⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    loV, _, _, _, _, _, _, _, _, _, _, _, loE, _⟩
  rcases hHeRo with ⟨hv064, hv164, _, _, _, _, lv0, lv1, _, _, _, _⟩
  have hv0GetD : sh.verts.getD he.v0 default = sh.verts[he.v0]'hv0Lt := vkax_getD_eq' _ hv0Lt
  have hv1GetD : sh.verts.getD he.v1 default = sh.verts[he.v1]'hv1Lt := vkax_getD_eq' _ hv1Lt
  have hv0B := hVertsB v0
    (by rw [show v0 = sh.verts[he.v0]'hv0Lt from hv0GetD]; exact List.getElem_mem _)
  have hv1B := hVertsB v1
    (by rw [show v1 = sh.verts[he.v1]'hv1Lt from hv1GetD]; exact List.getElem_mem _)
  have hdx0B : -32768 ≤ dx0 ∧ dx0 ≤ 32768 := by
    dsimp only [dx0]; unfold vkabInCoord vkabCoordBound at hv0B hv1B; omega
  have hdy0B : -32768 ≤ dy0 ∧ dy0 ≤ 32768 := by
    dsimp only [dy0]; unfold vkabInCoord vkabCoordBound at hv0B hv1B; omega
  have hdz0B : -32768 ≤ dz0 ∧ dz0 ≤ 32768 := by
    dsimp only [dz0]; unfold vkabInCoord vkabCoordBound at hv0B hv1B; omega
  have hOutV0Mod : (vkaxPromotePolyShell sh).verts.getD he.v0 default =
      { geomVertId := he.v0, pt := {
        xS := v0.x * sh.hdr.scaleDen, yS := v0.y * sh.hdr.scaleDen,
        zS := v0.z * sh.hdr.scaleDen } } := by
    unfold vkaxPromotePolyShell; dsimp only
    rw [vkax_getD_eq' _ (by rw [List.length_map, List.length_range, hNvLen]; exact hv0Lt),
        List.getElem_map, List.getElem_range]
  rw [hOutV0Mod] at hOutV0
  rcases hOutV0 with ⟨_, _, hox64, hoy64, hoz64, lox, loy, loz⟩
  rw [show outP.verts + BitVec.ofNat 64 (32 * he.v0) + 8#64 + 8#64 =
        outP.verts + BitVec.ofNat 64 (32 * he.v0) + 16#64 by rw [BitVec.add_assoc]; rfl] at loy
  rw [show outP.verts + BitVec.ofNat 64 (32 * he.v0) + 8#64 + 16#64 =
        outP.verts + BitVec.ofNat 64 (32 * he.v0) + 24#64 by rw [BitVec.add_assoc]; rfl] at loz
  unfold Func.wp brep_vkax_store_line_edge_body
  apply vkax_wp_promote_load_diff3 hv064 hv164 lHP lVP lv0 lv1 hV0Ro hV1Ro (by fperm hMem0)
  dsimp only
  refine vkax_wp_promote_dir_gcd_rf hGcdAbs hSDiv hdx0B hdy0B hdz0B
    (fun ⟨h1, h2, h3⟩ => hQ 3#64 m
      ⟨fun hc => absurd hc (by decide), fun hNz => by rcases hNz with h | h | h <;> omega⟩
      (fun hc => absurd hc (by decide)) (fun _ => hMem))
    fun hNz hdB hrfB => ?_
  dsimp only
  let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
  let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
  let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
  let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
  let rf := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
  let bp := outP.edges + BitVec.ofNat 64 (144 * ne.toNat)
  have hneM : ne * 144#64 = BitVec.ofNat 64 (144 * ne.toNat) :=
    vkax_bv64_mul_stride_var ne 144 (by decide)
  have hv0M : BitVec.ofNat 64 he.v0 * 32#64 = BitVec.ofNat 64 (32 * he.v0) := by
    rw [vkax_bv64_mul_stride_var _ 32 (by decide), vkax_bv64_ofNat_toNat hv064]
  have hTr : ∀ (x : BitVec 64), x.toNat < 2 ^ 32 →
      BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := fun x _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrN : ∀ (n : Nat), n < 2 ^ 32 →
      BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := fun n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, q0, q1, hmE⟩ :=
    vkax_stepEdgeSlot_unpack (fperm% hMem0 : (VkaxStepEdgeSlot bp ⋆ _) m)
  obtain ⟨u0, u1, u2, hmE⟩ :=
    vkax_word64Slots_3_unpack (fperm% hmE : (VkaxWord64Slots (bp + 56#64) 3 ⋆ _) m)
  obtain ⟨u3, u4, u5, hmE⟩ :=
    vkax_word64Slots_3_unpack (fperm% hmE : (VkaxWord64Slots (bp + 80#64) 3 ⋆ _) m)
  obtain ⟨u6, u7, u8, hmE⟩ :=
    vkax_word64Slots_3_unpack (fperm% hmE : (VkaxWord64Slots (bp + 104#64) 3 ⋆ _) m)
  rw [show bp + 56#64 + 8#64 = bp + 64#64 by rw [BitVec.add_assoc]; rfl,
      show bp + 56#64 + 16#64 = bp + 72#64 by rw [BitVec.add_assoc]; rfl,
      show bp + 80#64 + 8#64 = bp + 88#64 by rw [BitVec.add_assoc]; rfl,
      show bp + 80#64 + 16#64 = bp + 96#64 by rw [BitVec.add_assoc]; rfl,
      show bp + 104#64 + 8#64 = bp + 112#64 by rw [BitVec.add_assoc]; rfl,
      show bp + 104#64 + 16#64 = bp + 120#64 by rw [BitVec.add_assoc]; rfl] at hmE
  -- ed = &out_bufs->edges[ne]
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 96 : BitVec 64) = outBPtr + 96#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmE) loE)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (ne * 144 : BitVec 64) = BitVec.ofNat 64 (144 * ne.toNat) from hneM]
  -- 14 u32 fields of ed
  apply vkax_wp_trunc64_32'; dsimp only [Arg.val]; rw [hTr ne hne32]
  refine vkax_wp_store32_cell (fperm% hmE : (cell (t := i32) bp w0 ⋆ _) m) fun m1 hm1 => ?_
  have hS32 : ∀ {off : BitVec 64} {oldV v : BitVec 32} {P : Mem 64 → Prop} {mi : Mem 64}
      {k : Expr Val Cont [i64]}, (cell (t := i32) (bp + off) oldV ⋆ P) mi →
      (∀ m', (cell (t := i32) (bp + off) v ⋆ P) m' → wp Γ Q X k m') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var bp, Arg.imm off, ()) } fun p =>
        Expr.store (t := i32) (Arg.var v) (Arg.var p.fst) k) mi := fun hmi hk => by
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_store32_cell hmi hk
  have hS32I : ∀ {off : BitVec 64} {oldV v : BitVec 32} {P : Mem 64 → Prop} {mi : Mem 64}
      {k : Expr Val Cont [i64]}, (cell (t := i32) (bp + off) oldV ⋆ P) mi →
      (∀ m', (cell (t := i32) (bp + off) v ⋆ P) m' → wp Γ Q X k m') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var bp, Arg.imm off, ()) } fun p =>
        Expr.store (t := i32) (Arg.imm v) (Arg.var p.fst) k) mi := fun hmi hk => by
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_store32_cell hmi hk
  have hS64 : ∀ {off oldV v : BitVec 64} {P : Mem 64 → Prop} {mi : Mem 64}
      {k : Expr Val Cont [i64]}, (cell64 (bp + off) oldV ⋆ P) mi →
      (∀ m', (cell64 (bp + off) v ⋆ P) m' → wp Γ Q X k m') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var bp, Arg.imm off, ()) } fun p =>
        Expr.store (t := i64) (Arg.var v) (Arg.var p.fst) k) mi := fun hmi hk => by
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_store64_cell hmi hk
  have hS64I : ∀ {off oldV v : BitVec 64} {P : Mem 64 → Prop} {mi : Mem 64}
      {k : Expr Val Cont [i64]}, (cell64 (bp + off) oldV ⋆ P) mi →
      (∀ m', (cell64 (bp + off) v ⋆ P) m' → wp Γ Q X k m') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var bp, Arg.imm off, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm v) (Arg.var p.fst) k) mi := fun hmi hk => by
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_store64_cell hmi hk
  have hv0Lt' : he.v0 < sh.verts.length := hv0Lt
  have hv1Lt' : he.v1 < sh.verts.length := hv1Lt
  rcases hdB with ⟨hdxLo, hdxHi, hdyLo, hdyHi, hdzLo, hdzHi⟩
  rcases hrfB with ⟨hrxLo, hrxHi, hryLo, hryHi, hrzEq⟩
  refine hS32I (off := 4#64) (fperm% hm1) fun m2 hm2 => ?_
  apply vkax_wp_trunc64_32'; dsimp only [Arg.val]
  rw [hTrN he.v0 (by unfold vkabMaxCount at hNvMax; omega)]
  refine hS32 (off := 8#64) (fperm% hm2) fun m3 hm3 => ?_
  apply vkax_wp_trunc64_32'; dsimp only [Arg.val]
  rw [hTrN he.v1 (by unfold vkabMaxCount at hNvMax; omega)]
  refine hS32 (off := 12#64) (fperm% hm3) fun m4 hm4 => ?_
  apply vkax_wp_trunc64_32'; dsimp only [Arg.val]; rw [hTr h hh32]
  refine hS32 (off := 16#64) (fperm% hm4) fun m5 hm5 => ?_
  apply vkax_wp_trunc64_32'; dsimp only [Arg.val]; rw [hTr tw htw32]
  refine hS32 (off := 20#64) (fperm% hm5) fun m6 hm6 => ?_
  refine hS32I (off := 24#64) (fperm% hm6) fun m7 hm7 => ?_
  refine hS32I (off := 28#64) (fperm% hm7) fun m8 hm8 => ?_
  refine hS32I (off := 32#64) (fperm% hm8) fun m9 hm9 => ?_
  refine hS32I (off := 36#64) (fperm% hm9) fun m10 hm10 => ?_
  refine hS32I (off := 40#64) (fperm% hm10) fun m11 hm11 => ?_
  refine hS32I (off := 44#64) (fperm% hm11) fun m12 hm12 => ?_
  refine hS32I (off := 48#64) (fperm% hm12) fun m13 hm13 => ?_
  refine hS32I (off := 52#64) (fperm% hm13) fun m14 hm14 => ?_
  -- Copy frame.orig from out_bufs->verts[v0].pt
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm14) loV)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 he.v0 * 32 : BitVec 64) = BitVec.ofNat 64 (32 * he.v0) from hv0M,
      show (outP.verts + BitVec.ofNat 64 (32 * he.v0) + 8 : BitVec 64) =
        outP.verts + BitVec.ofNat 64 (32 * he.v0) + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm14) lox)
  refine hS64 (off := 56#64) (fperm% hm14) fun m15 hm15 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm15) loV)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 he.v0 * 32 : BitVec 64) = BitVec.ofNat 64 (32 * he.v0) from hv0M,
      show (outP.verts + BitVec.ofNat 64 (32 * he.v0) + 16 : BitVec 64) =
        outP.verts + BitVec.ofNat 64 (32 * he.v0) + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm15) loy)
  refine hS64 (off := 64#64) (fperm% hm15) fun m16 hm16 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm16) loV)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 he.v0 * 32 : BitVec 64) = BitVec.ofNat 64 (32 * he.v0) from hv0M,
      show (outP.verts + BitVec.ofNat 64 (32 * he.v0) + 24 : BitVec 64) =
        outP.verts + BitVec.ofNat 64 (32 * he.v0) + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm16) loz)
  refine hS64 (off := 72#64) (fperm% hm16) fun m17 hm17 => ?_
  -- ax, ref_dir, param0_s=1, param1_s=0
  refine hS64 (off := 80#64) (fperm% hm17) fun m18 hm18 => ?_
  refine hS64 (off := 88#64) (fperm% hm18) fun m19 hm19 => ?_
  refine hS64 (off := 96#64) (fperm% hm19) fun m20 hm20 => ?_
  refine hS64 (off := 104#64) (fperm% hm20) fun m21 hm21 => ?_
  refine hS64 (off := 112#64) (fperm% hm21) fun m22 hm22 => ?_
  refine hS64 (off := 120#64) (fperm% hm22) fun m23 hm23 => ?_
  refine hS64I (off := 128#64) (fperm% hm23) fun m24 hm24 => ?_
  refine hS64I (off := 136#64) (fperm% hm24) fun m25 hm25 => ?_
  let origV : VkabStepVec3Model :=
    { xS := v0.x * sh.hdr.scaleDen, yS := v0.y * sh.hdr.scaleDen, zS := v0.z * sh.hdr.scaleDen }
  let axV : VkabStepVec3Model := { xS := dx, yS := dy, zS := dz }
  let rfV : VkabStepVec3Model := { xS := rf.1, yS := rf.2.1, zS := rf.2.2 }
  have hmV1 := vkax_stepVec3At_of_3cells_p (p := bp + 56#64) (v := origV) hox64 hoy64 hoz64 (by
    rw [show bp + 56#64 + 8#64 = bp + 64#64 by rw [BitVec.add_assoc]; rfl,
        show bp + 56#64 + 16#64 = bp + 72#64 by rw [BitVec.add_assoc]; rfl]; fperm hm25)
  have hmV2 := vkax_stepVec3At_of_3cells_p (p := bp + 80#64) (v := axV)
    (by dsimp only [axV, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega)
    (by dsimp only [axV, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega)
    (by dsimp only [axV, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega) (by
    rw [show bp + 80#64 + 8#64 = bp + 88#64 by rw [BitVec.add_assoc]; rfl,
        show bp + 80#64 + 16#64 = bp + 96#64 by rw [BitVec.add_assoc]; rfl]; fperm hmV1)
  have hmV3 := vkax_stepVec3At_of_3cells_p (p := bp + 104#64) (v := rfV)
    (by dsimp only [rfV, rf, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega)
    (by dsimp only [rfV, rf, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega)
    (by dsimp only [rfV, rf, dx, dy, dz, g, dx0, dy0, dz0, v0, v1, he]; unfold vkabInI64; omega) (by
    rw [show bp + 104#64 + 8#64 = bp + 112#64 by rw [BitVec.add_assoc]; rfl,
        show bp + 104#64 + 16#64 = bp + 120#64 by rw [BitVec.add_assoc]; rfl]; fperm hmV2)
  have hAt := vkax_stepEdgeAt_of_stores_p (p := bp)
    (ed := { geomEdgeId := ne.toNat, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
             hePos := h.toNat, heNeg := tw.toNat
             bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
             pcStart := 0, pcCnt := 0
             frame := { orig := origV, ax := axV, refDir := rfV }
             param0S := 1, param1S := 0 })
    hne32 (by dsimp only; decide) (by dsimp only; unfold vkabMaxCount at hNvMax; omega)
    (by dsimp only; unfold vkabMaxCount at hNvMax; omega) hh32 htw32
    (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (by fperm hmV3)
  exact hQ 1#64 m25 ⟨fun _ => hNz, fun _ => rfl⟩
    (fun _ => vkax_eq_to_frame hR0 (by fperm hAt)) (fun hc => absurd rfl hc)

/-- 17. `brep_vkax_promote_poly_edges`: canonical LINE edge & half-edge promotion WP proof. -/
public theorem vkax_promote_poly_edges_wp (Γ : Env)
    (hChkHes : Γ.Has "brep_vkax_promote_check_hes" vkaxPromoteCheckHesSpec)
    (hStEdge : Γ.Has "brep_vkax_store_line_edge" vkaxStoreLineEdgeSpec)
    (hEmitHes : Γ.Has "brep_vkax_promote_emit_hes" vkaxPromoteEmitHesSpec) :
    ∀ xs m Q X, vkaxPromotePolyEdgesSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_poly_edges.body xs m Q X := by
  dsimp only [brep_vkax_promote_poly_edges, vkaxPromotePolyEdgesSpec]
  rintro ⟨inPtr, outBPtr, nvBv, nheBv, nlBv, ⟨⟩⟩ m Q X
    ⟨sh, scrPtr, scrCap, outP, outC, R, hNvEq, hNheEq, hNlEq,
     hNvPos, hNvMax, hNheGe2, hNheMax, hNheEven, hNlPos, hNlMax, hSdLo, hSdHi,
     hScrCap, hEdCap, hHeCap, hVertsB, hMem, hR, hPost⟩
  dsimp only at hNvEq hNheEq hNlEq hNvPos hNvMax hNheGe2 hNheMax hNheEven hNlPos hNlMax
  dsimp only at hSdLo hSdHi hScrCap hEdCap hHeCap hVertsB hMem hR hPost
  let edgeOk : Prop :=
    ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.v0 < nvBv.toNat ∧ he.v1 < nvBv.toNat ∧ he.v0 ≠ he.v1 ∧ he.loopId < nlBv.toNat ∧
      he.twin < nheBv.toNat ∧ he.twin ≠ h ∧ he.next < nheBv.toNat ∧ he.next ≠ h ∧
      he.prev < nheBv.toNat ∧ he.prev ≠ h ∧
      let tw := sh.hes.getD he.twin default
      let nx := sh.hes.getD he.next default
      let pv := sh.hes.getD he.prev default
      tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
      nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId ∧
      let v0 := sh.verts.getD he.v0 default
      let v1 := sh.verts.getD he.v1 default
      v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ edgeOk) →
      (rc = 1#64 → let outSh := vkaxPromotePolyShell sh
        ((VkaxWord64Slots scrPtr scrCap ⋆
          VkaxArrayAt 144 VkaxStepEdgeAt outP.edges outSh.edges ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges +
            BitVec.ofNat 64 (144 * outSh.edges.length)) (outC.edgesCap - outSh.edges.length) ⋆
          VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
          VkaxSlotArray 32 VkaxStepHeSlot (outP.hes +
            BitVec.ofNat 64 (32 * outSh.hes.length)) (outC.hesCap - outSh.hes.length)) ⋆ R) m') →
      (rc ≠ 1#64 → ((VkaxWord64Slots scrPtr scrCap ⋆
        VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
        VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap) ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  clear hPost
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hEqR : ((VkaxWord64Slots scrPtr scrCap ⋆
      VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
      VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap) ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hMem0 : (VkaxWord64Slots scrPtr scrCap ⋆
      VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
      VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) m := by fperm hEqR
  have hInRoSave := (hR mR0 hR0).1
  have hOutBRoSave := (hR mR0 hR0).2.1
  have hOutVRo0 := (hR mR0 hR0).2.2
  rcases hInRoSave with ⟨_, bufsPtr, vP, _, _, _, hP, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hnvLen, _, _, hnlLen, hnheLen,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lSb, lScr, _, _, _, _, _, _, _, _, _, lVP, _, _, _, _, _, _, _, lHP, _,
    hVArr, _, _, _, hHeArr⟩
  have hNv : sh.verts.length = nvBv.toNat := by omega
  have hNhe : sh.hes.length = nheBv.toNat := by omega
  have hNl : sh.loops.length = nlBv.toNat := by omega
  have hFail0 : ∀ (rc : BitVec 64), rc ≠ 1#64 → ¬ edgeOk → Q (rc, ()) m :=
    fun rc hNe hNot => hHold.val rc m ⟨fun h => absurd h hNe, fun h => absurd h hNot⟩
      (fun h => absurd h hNe) (fun _ => hMem)
  unfold Func.wp brep_vkax_promote_poly_edges_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hEqR lSb)
  apply vkax_wp_shr64; dsimp only [Arg.val]
  have hShrEq : nheBv >>> ((1 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (nheBv.toNat / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hNheMax; omega)]
  rw [hShrEq]
  let nEdges := nheBv.toNat / 2
  -- Call brep_vkax_promote_check_hes
  apply wp_call_of_spec; apply hChkHes; dsimp only [vals, Arg.val, vkaxPromoteCheckHesSpec]
  refine ⟨sh, hP, hNhe, hNheMax, hNvMax, hNlMax, vkax_load_from_eq hEqR lHP,
    fun i hi => vkax_frame_eq_polyHe (fperm% hEqR) (hHeArr i hi), fun crc hCrcIff => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hCNe => ?_, fun hCEq => ?_⟩
  · dsimp only [Arg.val] at hCNe; rw [decide_eq_true_iff] at hCNe
    exact hFail0 crc hCNe fun hE => hCNe (hCrcIff.mpr fun k hk => by
      have hEh := hE k hk
      exact ⟨hEh.1, hEh.2.1, hEh.2.2.1, hEh.2.2.2.1, hEh.2.2.2.2.1, hEh.2.2.2.2.2.1,
        hEh.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.1,
        hEh.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  · dsimp only [Arg.val] at hCEq; rw [decide_eq_false_iff_not, Classical.not_not] at hCEq
    have hAllTopo : ∀ (k : Nat) (hk : k < sh.hes.length),
        VkaxPolyHeTopoOkAt sh nvBv.toNat nheBv.toNat nlBv.toNat k hk := hCrcIff.mp hCEq
    have hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
        (sh.hes.getD k default).twin ≠ k ∧
        (sh.hes.getD (sh.hes.getD k default).twin default).twin = k := fun k hk => by
      have hT := hAllTopo k hk; rw [vkax_getD_eq' _ hk]
      exact ⟨hNhe.symm ▸ hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [vkax_word64Slots_split (k := nheBv.toNat) (cap := scrCap) hScrCap] at hMem0
    obtain ⟨scr0, hScr0Len, hMemScr⟩ :=
      vkax_word64Slots_to_u64Buf (fperm% hMem0 : (VkaxWord64Slots scrPtr nheBv.toNat ⋆ _) m)
    let twFn : Nat → Nat := fun k => (sh.hes.getD k default).twin
    floop_inv
      (inv := fun (ne, h, ()) ml =>
        h.toNat ≤ sh.hes.length ∧
        ne.toNat = ((List.range h.toNat).filter fun k => decide (k < twFn k)).length ∧
        (∀ (k : Nat) (hk : k < sh.hes.length), k < h.toNat → k < twFn k →
          let he := sh.hes[k]'hk
          let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
          v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z) ∧
        ∃ (eds : List VkabStepEdgeModel) (scr : List (BitVec 64)),
          eds.length = ne.toNat ∧
          eds ++ vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes
              (sh.hes.length - h.toNat) ne.toNat =
            vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0 ∧
          scr.length = sh.hes.length ∧
          (∀ (k : Nat) (hk : k < sh.hes.length) (hks : k < scr.length),
            Nat.min k (twFn k) < h.toNat →
            scr[k]'hks = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k)) ∧
          (VkaxU64BufAt scrPtr scr ⋆
           VkaxWord64Slots (scrPtr + BitVec.ofNat 64 (8 * nheBv.toNat)) (scrCap - nheBv.toNat) ⋆
           VkaxArrayAt 144 VkaxStepEdgeAt outP.edges eds ⋆
           VkaxSlotArray 144 VkaxStepEdgeSlot
             (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) (outC.edgesCap - ne.toNat) ⋆
           VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) ml)
      (μ := fun (_, h, ()) => sh.hes.length - h.toNat)
    · fjump
      have h0n : (0 : BitVec 64).toNat = 0 := rfl
      refine ⟨by rw [h0n]; exact Nat.zero_le _, by rw [h0n]; rfl,
        fun _ _ hk _ => by rw [h0n] at hk; omega,
        [], scr0, by rw [h0n]; rfl, by rw [h0n]; simp, by omega,
        fun _ _ _ hm => by rw [h0n] at hm; omega, ?_⟩
      rw [h0n]; simp only [VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
      rw [show outP.edges + BitVec.ofNat 64 0 = outP.edges by simp]; fperm hMemScr
    rename_i ml2 hIH2 hh2Le hNeCnt hDegPrev eds scr hEdsLen hEdsEq hScrLen hScrInv hml2
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, wp_jnz]; refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
    · dsimp only [Arg.val] at hLt2; rw [decide_eq_true_iff] at hLt2
      have hhLt : h.toNat < sh.hes.length := hNhe.symm ▸ hLt2
      have hhM := vkax_bv64_mul_stride_var h 48 (by decide)
      let he := sh.hes[h.toNat]'hhLt
      have hHeGetD : sh.hes.getD h.toNat default = he := vkax_getD_eq' _ hhLt
      have hTopoH := hAllTopo h.toNat hhLt
      rcases hHeArr h.toNat hhLt with ⟨_, _, htw64, _, _, _, _, _, ltw, _, _, _⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lHP)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (h * 48 : BitVec 64) = h * 48#64 from rfl, hhM,
          show (hP + BitVec.ofNat 64 (48 * h.toNat) + 16 : BitVec 64) =
            hP + BitVec.ofNat 64 (48 * h.toNat) + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) ltw)
      apply wp_join_group (ts := [i64])
        (P := fun (ne', ()) mJ =>
          ne'.toNat = ((List.range (h.toNat + 1)).filter fun k => decide (k < twFn k)).length ∧
          (h.toNat < twFn h.toNat →
            let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
            v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z) ∧
          ∃ (eds' : List VkabStepEdgeModel) (scr' : List (BitVec 64)),
            eds'.length = ne'.toNat ∧
            eds' ++ vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes
                (sh.hes.length - (h.toNat + 1)) ne'.toNat =
              vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0 ∧
            scr'.length = sh.hes.length ∧
            (∀ (k : Nat) (hk : k < sh.hes.length) (hks : k < scr'.length),
              Nat.min k (twFn k) < h.toNat + 1 →
              scr'[k]'hks = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k)) ∧
            (VkaxU64BufAt scrPtr scr' ⋆
             VkaxWord64Slots (scrPtr + BitVec.ofNat 64 (8 * nheBv.toNat)) (scrCap - nheBv.toNat) ⋆
             VkaxArrayAt 144 VkaxStepEdgeAt outP.edges eds' ⋆
             VkaxSlotArray 144 VkaxStepEdgeSlot
               (outP.edges + BitVec.ofNat 64 (144 * ne'.toNat)) (outC.edgesCap - ne'.toNat) ⋆
             VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) mJ)
      · rintro _J2 ⟨ne', ⟨⟩⟩ mJ ⟨hNe'Cnt, hDegH, eds', scr', hEds'L, hEds'E, hScr'L, hScr'I, hmJ⟩
        apply vkax_wp_add64; dsimp only [Arg.val]
        have hh1 : (h + 1 : BitVec 64).toNat = h.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by unfold vkabMaxCount at hNheMax; omega)]
        rw [wp_jump]; apply hIH2 (ne', h + 1, ()) mJ (by rw [hh1]; omega)
        refine ⟨by rw [hh1]; omega, by rw [hh1]; exact hNe'Cnt, fun k hk hkl hktw => ?_,
          eds', scr', hEds'L, by rw [hh1]; exact hEds'E, hScr'L, by rw [hh1]; exact hScr'I, hmJ⟩
        rw [hh1] at hkl; by_cases hke : k < h.toNat
        · exact hDegPrev k hk hke hktw
        · have hkEq : k = h.toNat := by omega
          simp only [hkEq] at hktw ⊢; exact hDegH hktw
      · intro _J2 _hJ2
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat htw64, wp_jnz]
        refine ⟨fun hHLtTw => ?_, fun hHGeTw => ?_⟩
        · dsimp only [Arg.val] at hHLtTw; rw [decide_eq_true_iff] at hHLtTw
          have hTwFnEq : twFn h.toNat = he.twin := by dsimp only [twFn]; rw [hHeGetD]
          have hNeLt : ne.toNat < nEdges := by
            have hLt' : h.toNat < twFn h.toNat := by rw [hTwFnEq]; exact hHLtTw
            rw [hNeCnt]; have hEc := vkax_edge_count_lt hInvB hhLt hLt'
            dsimp only [nEdges]; rw [← hNhe]; omega
          have hNeCap : ne.toNat < outC.edgesCap := by omega
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ule_eq_decide,
              vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hNheMax; omega), wp_jnz]
          refine ⟨fun hGeNe => by
            dsimp only [Arg.val] at hGeNe; rw [decide_eq_true_iff] at hGeNe; omega, fun _ => ?_⟩
          have hv0Lt : he.v0 < sh.verts.length := hNv.symm ▸ hTopoH.1
          have hv1Lt : he.v1 < sh.verts.length := hNv.symm ▸ hTopoH.2.1
          rw [vkax_slotArray_cons_at 144 VkaxStepEdgeSlot outP.edges hNeCap] at hml2
          apply wp_call_of_spec; apply hStEdge; dsimp only [vals, Arg.val, vkaxStoreLineEdgeSpec]
          refine ⟨sh, vP, hP, outP, outC, _, hhLt, hNeCap, hnvLen,
            by unfold vkabMaxCount at hNheMax; omega, by unfold vkabMaxCount at hNheMax; omega,
            by rw [vkax_bv64_ofNat_toNat htw64]; unfold VkaxPolyHeTopoOkAt at hTopoH
               unfold vkabMaxCount at hNheMax; omega,
            by omega, hSdLo, hSdHi, by rw [hHeGetD]; exact hv0Lt, by rw [hHeGetD]; exact hv1Lt,
            by rw [hHeGetD, vkax_bv64_ofNat_toNat htw64],
            fun v hv => ⟨(hVertsB v hv).2.1, (hVertsB v hv).2.2.1, (hVertsB v hv).2.2.2⟩,
            by fperm hml2, by intro mF hmF; exact
              ⟨vkax_load_from_eq (fperm% hmF) lVP, vkax_load_from_eq (fperm% hmF) lHP,
               vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.1,
               by rw [hHeGetD]; exact vkax_frame_eq_polyHe (fperm% hmF) (hHeArr h.toNat hhLt),
               by rw [hHeGetD, vkax_getD_eq' _ hv0Lt]
                  exact vkax_frame_eq_polyVert (fperm% hmF) (hVArr he.v0 hv0Lt),
               by rw [hHeGetD, vkax_getD_eq' _ hv1Lt]
                  exact vkax_frame_eq_polyVert (fperm% hmF) (hVArr he.v1 hv1Lt),
               by rw [hHeGetD]; exact vkax_frame_eq_stepVert (fperm% hmF) (hOutVRo0 he.v0 hv0Lt)⟩,
            fun erc mf hErcIff hErcOk hErcBad => ?_⟩
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun hENe => ?_, fun hEEq => ?_⟩
          · dsimp only [Arg.val] at hENe; rw [decide_eq_true_iff] at hENe
            have hmB := hErcBad hENe
            have hUn := vkax_slotArray_uncons_at 144 VkaxStepEdgeSlot outP.edges hNeCap (fperm% hmB)
            have hScrBack : (VkaxWord64Slots scrPtr scrCap ⋆
                VkaxArrayAt 144 VkaxStepEdgeAt outP.edges eds ⋆
                VkaxSlotArray 144 VkaxStepEdgeSlot
                  (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) (outC.edgesCap - ne.toNat) ⋆
                VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) mf := by
              have hA := vkax_u64Buf_to_word64Slots (fperm% hUn : (VkaxU64BufAt scrPtr scr ⋆ _) mf)
              rw [hScrLen, hNhe] at hA
              rw [vkax_word64Slots_split (k := nheBv.toNat) (cap := scrCap) hScrCap]; fperm hA
            have hEdBack := vkax_array_restore_slot (cap := outC.edgesCap)
              (fun _ _ _ hx => vkax_stepEdgeAt_to_slot hx) hEdsLen (by omega) (by fperm hScrBack)
            exact hHold.val erc mf
              ⟨fun h => absurd h hENe, fun hE => by
                have hDeg := (hE h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                refine False.elim (hENe (hErcIff.mpr ?_))
                rw [hHeGetD]; dsimp only [he]
                rcases hDeg with hx | hy | hz
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (by omega))⟩
              (fun h => absurd h hENe) (fun _ => vkax_eq_to_frame hR0 (by fperm hEdBack))
          · dsimp only [Arg.val] at hEEq; rw [decide_eq_false_iff_not, Classical.not_not] at hEEq
            have hNz := hErcIff.mp hEEq; rw [hHeGetD] at hNz
            have hme25 := hErcOk hEEq; rw [hHeGetD, vkax_bv64_ofNat_toNat htw64] at hme25
            refine vkax_wp_store_scratch_pair htw64 (hScrLen.symm ▸ hhLt)
              (hScrLen.symm ▸ hNhe.symm ▸ hTopoH.2.2.2.2.1) lScr (by fperm hme25)
              fun ms2 hms2 => ?_
            apply vkax_wp_add64; dsimp only [Arg.val]
            have hne1 : (ne + 1 : BitVec 64).toNat = ne.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by unfold vkabMaxCount at hNheMax; omega)]
            rw [wp_jump]; apply _hJ2; dsimp only [vals, Arg.val]
            let v0 := sh.verts.getD he.v0 default; let v1 := sh.verts.getD he.v1 default
            let dx0 := v1.x - v0.x; let dy0 := v1.y - v0.y; let dz0 := v1.z - v0.z
            let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
            let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
            let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
            let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
            let rf := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
            let edNew : VkabStepEdgeModel :=
              { geomEdgeId := ne.toNat, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
                hePos := h.toNat, heNeg := he.twin
                bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
                pcStart := 0, pcCnt := 0
                frame := { orig := { xS := v0.x * sh.hdr.scaleDen, yS := v0.y * sh.hdr.scaleDen,
                                     zS := v0.z * sh.hdr.scaleDen }
                           ax := { xS := dx, yS := dy, zS := dz }
                           refDir := { xS := rf.1, yS := rf.2.1, zS := rf.2.2 } }
                param0S := 1, param1S := 0 }
            refine ⟨by rw [hne1, hNeCnt, List.range_succ, List.filter_append, List.length_append,
                           List.filter_cons, List.filter_nil, hTwFnEq, decide_eq_true hHLtTw]
                       simp only [ite_true, List.length_cons, List.length_nil],
              fun _ => by
                rcases hNz with h | h | h
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (by omega)),
              eds ++ [edNew], (scr.set h.toNat ne).set he.twin ne,
              by rw [List.length_append, List.length_singleton, hEdsLen, hne1],
              by rw [hne1, ← hEdsEq]
                 have hStep := vkax_promote_edges_prefix_step (verts := sh.verts)
                   (sd := sh.hdr.scaleDen) (hes := sh.hes) (ne := ne.toNat) hhLt eds
                 dsimp only at hStep; rw [hHeGetD, vkax_ite_t' hHLtTw] at hStep; exact hStep,
              by simp [hScrLen],
              vkax_promote_scr_inv_step hInvB hhLt hHLtTw hNeCnt hScrLen hScrInv,
              by rw [hne1, vkax_arrayAt_append 144 VkaxStepEdgeAt outP.edges, hEdsLen]; fperm hms2⟩
        · dsimp only [Arg.val] at hHGeTw; rw [decide_eq_false_iff_not] at hHGeTw
          have hTwFnEq : twFn h.toNat = he.twin := by dsimp only [twFn]; rw [hHeGetD]
          rw [wp_jump]; apply _hJ2; dsimp only [vals, Arg.val]
          refine ⟨by rw [hNeCnt, List.range_succ, List.filter_append, List.length_append,
                         List.filter_cons, List.filter_nil, hTwFnEq, decide_eq_false hHGeTw]
                     simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero],
            fun hLt => absurd (hTwFnEq ▸ hLt) hHGeTw,
            eds, scr, hEdsLen,
            by rw [← hEdsEq]
               have hStep := vkax_promote_edges_prefix_step (verts := sh.verts)
                 (sd := sh.hdr.scaleDen) (hes := sh.hes) (ne := ne.toNat) hhLt eds
               dsimp only at hStep; rw [hHeGetD, vkax_ite_f' hHGeTw] at hStep; exact hStep,
            hScrLen,
            vkax_promote_scr_inv_skip hInvB hhLt hHGeTw hScrInv, hml2⟩
    · dsimp only [Arg.val] at hGe2; rw [decide_eq_false_iff_not] at hGe2
      have hhEq : h.toNat = sh.hes.length := by omega
      have hTot := vkax_involution_half_count hInvB
      have hNeEqNEdges : ne.toNat = nEdges := by
        rw [hNeCnt, hhEq]; dsimp only [nEdges, twFn]; rw [hNhe] at hTot ⊢; omega
      rw [hhEq, Nat.sub_self, vkaxPromotePolyEdgesAux, List.append_nil] at hEdsEq
      have hEdgeOkAll : edgeOk :=
        vkax_promote_edgeOk_of_topo_deg hAllTopo hInvB fun k hk hlt => hDegPrev k hk (hhEq ▸ hk) hlt
      have hAllScr : ∀ (k : Nat) (hk : k < sh.hes.length),
          scr[k]'(by omega) = BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes k) :=
        fun k hk => hScrInv k hk (by omega)
          (by rw [hhEq]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hk)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [show decide (ne ≠ BitVec.ofNat 64 nEdges) = false from by
          rw [decide_eq_false_iff_not, Classical.not_not]; apply BitVec.eq_of_toNat_eq
          rw [hNeEqNEdges, vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hNheMax; omega)],
            wp_jnz]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      -- Call brep_vkax_promote_emit_hes(inp, out_bufs, n_hes)
      apply wp_call_of_spec; apply hEmitHes; dsimp only [vals, Arg.val, vkaxPromoteEmitHesSpec]
      refine ⟨sh, scrPtr, scrCap, outP, outC, _, hNheEq.symm, hNheMax, by omega, hHeCap,
        fun k hk => by
          have hT := hAllTopo k hk; exact ⟨hNlEq ▸ hT.2.2.2.1, hT.2.2.2.2.1,
            hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1⟩,
        by fperm hml2, by intro mF hmF; exact
          ⟨vkax_frame_eq_promoteShellIn (fperm% hmF) (hR mR0 hR0).1,
           vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.1,
           fun k hk => by
             have hL := vkax_u64Buf_load (k := k) (by omega)
               (fperm% hmF : (VkaxU64BufAt scrPtr scr ⋆ _) mF)
             rwa [hAllScr k hk] at hL⟩,
        fun ml3 hml3 => ?_⟩
      have hA := vkax_u64Buf_to_word64Slots (fperm% hml3 : (VkaxU64BufAt scrPtr scr ⋆ _) ml3)
      rw [hScrLen, hNhe] at hA
      have hOutShE : (vkaxPromotePolyShell sh).edges = eds := hEdsEq.symm
      have hOutShELen : (vkaxPromotePolyShell sh).edges.length = nEdges := by
        rw [hOutShE, hEdsLen, hNeEqNEdges]
      have hFin : ((VkaxWord64Slots scrPtr scrCap ⋆
          VkaxArrayAt 144 VkaxStepEdgeAt outP.edges (vkaxPromotePolyShell sh).edges ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot
            (outP.edges + BitVec.ofNat 64 (144 * (vkaxPromotePolyShell sh).edges.length))
            (outC.edgesCap - (vkaxPromotePolyShell sh).edges.length) ⋆
          VkaxArrayAt 32 VkaxStepHeAt outP.hes (vkaxPromotePolyShell sh).hes ⋆
          VkaxSlotArray 32 VkaxStepHeSlot
            (outP.hes + BitVec.ofNat 64 (32 * (vkaxPromotePolyShell sh).hes.length))
            (outC.hesCap - (vkaxPromotePolyShell sh).hes.length)) ⋆ Eq mR0) ml3 := by
        rw [vkax_word64Slots_split (k := nheBv.toNat) (cap := scrCap) hScrCap,
            hOutShELen, hOutShE, ← hNeEqNEdges]; fperm hA
      exact hHold.val 1#64 ml3 ⟨fun _ => hEdgeOkAll, fun _ => rfl⟩
        (fun _ => vkax_eq_to_frame hR0 hFin) (fun h => absurd rfl h)

/-! ## 3. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_check_hes_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_emit_hes_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_store_line_edge_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_poly_edges_wp

end LeanQbe.T.Examples.BRep.Proofs
