/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Splitting, Sorting, Ray-Triangle, & Visibility WP Proofs
  (`BRep/Proofs/VKernelHlrVisWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `12`–`16` of
`BRep/Src/VKernelHlr.lean`:
- `brep_vkhlr_seg_cross_param_wp`
- `brep_vkhlr_sort_splits_wp`
- `brep_vkhlr_split_edge_by_occluders_wp`
- `brep_vkhlr_ray_hits_tri_front_wp`
- `brep_vkhlr_classify_segment_vis_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Split-Array, Projected-Triangle-Array, & Insertion-Sort Helpers -/

public theorem vkHlr_bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

public theorem vkHlr_bv64_mul16 (base i : BitVec 64) :
    base + i * (16 : BitVec 64) = base + BitVec.ofNat 64 (16 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

public theorem vkHlr_bv64_mul64 (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

public theorem vkHlr_bv64_mul96 (base i : BitVec 64) :
    base + i * (96 : BitVec 64) = base + BitVec.ofNat 64 (96 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (96 : BitVec 64).toNat = 96 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

public theorem vkHlr_bv64_inc {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hn)]

public theorem vkHlr_bv64_dec {i : BitVec 64} (hi : 0 < i.toNat) :
    (i - 1).toNat = i.toNat - 1 := by
  have h1 : (1 : BitVec 64).toNat ≤ i.toNat := hi
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]; rfl

public theorem vkHlr_loop_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (hi1 : (i + 1).toNat = i.toNat + 1) : n - (i + 1).toNat < n - i.toNat := by
  rw [hi1]; exact Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)

public theorem vkHlr_splitArrayAt_append {p : BitVec 64} (xs ys : List VkHlrSplitModel) :
    VkHlrSplitArrayAt p (xs ++ ys) =
      (VkHlrSplitArrayAt p xs ⋆ VkHlrSplitArrayAt (p + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkHlrSplitArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 16#64 + BitVec.ofNat 64 (16 * xs.length) =
        p + BitVec.ofNat 64 (16 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    simp only [List.cons_append, VkHlrSplitArrayAt, List.length_cons]
    rw [ih (p := p + 16#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkHlr_splitSlots_split_add {p : BitVec 64} (a b : Nat) :
    VkHlrSplitSlots p (a + b) =
      (VkHlrSplitSlots p a ⋆ VkHlrSplitSlots (p + BitVec.ofNat 64 (16 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkHlrSplitSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hptr : p + 16#64 + BitVec.ofNat 64 (16 * k) = p + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    rw [Nat.succ_add]; simp only [VkHlrSplitSlots]; rw [ih (p := p + 16#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkHlr_splitAt_weaken_slot {p : BitVec 64} {sp : VkHlrSplitModel} {m : Mem 64}
    (h : VkHlrSplitAt p sp m) : VkHlrSplitSlot p m :=
  ⟨[BitVec.ofNat 64 sp.p, BitVec.ofNat 64 sp.q], rfl, h.2.2⟩

public theorem vkHlr_splitArrayAt_weaken_slots {p : BitVec 64} (xs : List VkHlrSplitModel)
    {m : Mem 64} (h : VkHlrSplitArrayAt p xs m) : VkHlrSplitSlots p xs.length m := by
  induction xs generalizing p m with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_splitAt_weaken_slot h1, ih h2⟩

public theorem vkHlr_splitArrayAt_weaken_frame {p : BitVec 64} {xs : List VkHlrSplitModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkHlrSplitArrayAt p xs ⋆ VkHlrSplitSlots (p + BitVec.ofNat 64 (16 * xs.length)) rem ⋆
      R) m) : (VkHlrSplitSlots p (xs.length + rem) ⋆ R) m := by
  rw [vkHlr_splitSlots_split_add]
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  obtain ⟨m1a, m1b, hu1, hdj1, h1a, h1b⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    sep_iff.mpr ⟨m1a, m1b, hu1, hdj1, vkHlr_splitArrayAt_weaken_slots xs h1a, h1b⟩, h2⟩

private theorem vkHlr_drop_eq_cons {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), xs.drop k = xs[k]'hk :: xs.drop (k + 1)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => vkHlr_drop_eq_cons xs k (Nat.lt_of_succ_lt_succ hk)

public theorem vkHlr_splitArrayAt_split_elem {p : BitVec 64} (xs : List VkHlrSplitModel)
    {k : Nat} (hk : k < xs.length) :
    VkHlrSplitArrayAt p xs =
      (VkHlrSplitArrayAt p (xs.take k) ⋆
       VkHlrSplitAt (p + BitVec.ofNat 64 (16 * k)) (xs[k]'hk) ⋆
       VkHlrSplitArrayAt (p + BitVec.ofNat 64 (16 * (k + 1))) (xs.drop (k + 1))) := by
  have hLenTake : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hDecomp : xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← vkHlr_drop_eq_cons xs k hk,
      List.take_append_drop]
  conv => lhs; rw [hDecomp]
  rw [vkHlr_splitArrayAt_append, vkHlr_splitArrayAt_append, hLenTake]
  have hLen2 : (xs.take k ++ [xs[k]'hk]).length = k + 1 := by
    rw [List.length_append, hLenTake, List.length_singleton]
  rw [hLen2]
  funext m; simp only [VkHlrSplitArrayAt]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkHlr_splitArrayAt_load {p : BitVec 64} {xs : List VkHlrSplitModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrSplitArrayAt p xs ⋆ R) m)
    {k : Nat} (hk : k < xs.length) :
    let q := p + BitVec.ofNat 64 (16 * k)
    (xs[k]'hk).p < 2 ^ 64 ∧ (xs[k]'hk).q < 2 ^ 64 ∧
    loadVal m i64 q = some (BitVec.ofNat 64 (xs[k]'hk).p) ∧
    loadVal m i64 (q + 8#64) = some (BitVec.ofNat 64 (xs[k]'hk).q) := by
  rw [vkHlr_splitArrayAt_split_elem xs hk] at hm
  let Rest := VkHlrSplitArrayAt p (xs.take k) ⋆
    VkHlrSplitArrayAt (p + BitVec.ofNat 64 (16 * (k + 1))) (xs.drop (k + 1)) ⋆ R
  have hElem : (VkHlrSplitAt (p + BitVec.ofNat 64 (16 * k)) (xs[k]'hk) ⋆ Rest) m := by
    dsimp only [Rest]; fperm hm
  obtain ⟨ma, mb, hu, hdj, ⟨hp, hq, harr⟩, hmb⟩ := sep_iff.mp hElem
  rw [vkHlr_array64_two_eq] at harr
  have hCells : ((cell64 (p + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs[k]'hk).p) ⋆
      cell64 (p + BitVec.ofNat 64 (16 * k) + 8#64) (BitVec.ofNat 64 (xs[k]'hk).q)) ⋆ Rest) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  have hC0 : (cell64 (p + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs[k]'hk).p) ⋆
      (cell64 (p + BitVec.ofNat 64 (16 * k) + 8#64) (BitVec.ofNat 64 (xs[k]'hk).q) ⋆ Rest)) m := by
    fperm hCells
  have hC1 : (cell64 (p + BitVec.ofNat 64 (16 * k) + 8#64) (BitVec.ofNat 64 (xs[k]'hk).q) ⋆
      (cell64 (p + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs[k]'hk).p) ⋆ Rest)) m := by
    fperm hCells
  exact ⟨hp, hq, loadVal_cell64 hC0, loadVal_cell64 hC1⟩

public theorem vkHlr_splitArrayAt_ro {p : BitVec 64} {xs : List VkHlrSplitModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrSplitArrayAt p xs ⋆ R) m)
    {k : Nat} (hk : k < xs.length) :
    VkHlrSplitRoAt (p + BitVec.ofNat 64 (16 * k)) (xs[k]'hk) m :=
  vkHlr_splitArrayAt_load hm hk

public theorem vkHlr_splitArrayAt_set {p : BitVec 64} {xs : List VkHlrSplitModel}
    {k : Nat} (hk : k < xs.length) (sp : VkHlrSplitModel)
    (hp : sp.p < 2 ^ 64) (hq : sp.q < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrSplitArrayAt p xs ⋆ R) m) :
    let q := p + BitVec.ofNat 64 (16 * k)
    let m1 := storeMem m i64 q (BitVec.ofNat 64 sp.p)
    let m2 := storeMem m1 i64 (q + 8#64) (BitVec.ofNat 64 sp.q)
    storeOk m i64 q ∧ storeOk m1 i64 (q + 8#64) ∧
    (VkHlrSplitArrayAt p (xs.set k sp) ⋆ R) m2 := by
  dsimp only
  rw [vkHlr_splitArrayAt_split_elem xs hk] at hm
  have hSl : (VkHlrSplitSlot (p + BitVec.ofNat 64 (16 * k)) ⋆
      (VkHlrSplitArrayAt p (xs.take k) ⋆
       VkHlrSplitArrayAt (p + BitVec.ofNat 64 (16 * (k + 1))) (xs.drop (k + 1)) ⋆ R)) m := by
    have hm' : (VkHlrSplitAt (p + BitVec.ofNat 64 (16 * k)) (xs[k]'hk) ⋆
        (VkHlrSplitArrayAt p (xs.take k) ⋆
         VkHlrSplitArrayAt (p + BitVec.ofNat 64 (16 * (k + 1))) (xs.drop (k + 1)) ⋆ R)) m := by
      fperm hm
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_splitAt_weaken_slot h1, h2⟩
  obtain ⟨ok0, ok1, hm2⟩ := vkHlr_store_splitSlot sp hp hq hSl
  refine ⟨ok0, ok1, ?_⟩
  have hLenSet : (xs.set k sp).length = xs.length := List.length_set
  have hk' : k < (xs.set k sp).length := by omega
  rw [vkHlr_splitArrayAt_split_elem (xs.set k sp) hk']
  have hTk : (xs.set k sp).take k = xs.take k := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp only [List.getElem_take, List.getElem_set]
    have hne : k ≠ i := by simp at hi1; omega
    simp only [hne, ite_false]
  have hDr : (xs.set k sp).drop (k + 1) = xs.drop (k + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp only [List.getElem_drop, List.getElem_set]
    have hne : k ≠ k + 1 + i := by omega
    simp only [hne, ite_false]
  have hGet : (xs.set k sp)[k]'hk' = sp := List.getElem_set_self hk'
  rw [hTk, hDr, hGet]; fperm hm2

public theorem vkHlr_projTriRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {t : VkHlrProjTriModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrProjTriRoAt p t mR) :
    VkHlrProjTriRoAt p t m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
     l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11⟩

public theorem vkHlr_projTriRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {ts : List VkHlrProjTriModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrProjTriRoArrayAt base ts mR) :
    VkHlrProjTriRoArrayAt base ts m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hS : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  exact ⟨hRo.1, fun i hi => vkHlr_projTriRoAt_frame hS (fun _ h => h ▸ hRo.2 i hi)⟩

public theorem vkHlr_splitRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {sp : VkHlrSplitModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrSplitRoAt p sp mR) :
    VkHlrSplitRoAt p sp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, l0, l1⟩
  exact ⟨h0, h1, loadVal_frame hEq l0, loadVal_frame hEq l1⟩

private theorem vkHlr_ratEquiv_trans {xs ys zs : List VkHlrSplitModel}
    (h1 : VkHlrSplitsRatEquiv xs ys) (h2 : VkHlrSplitsRatEquiv ys zs)
    (hYsPos : ∀ (j : Nat) (hj : j < ys.length), 0 < (ys[j]'hj).q) :
    VkHlrSplitsRatEquiv xs zs := by
  have hRatTrans : ∀ a b c : VkHlrSplitModel, 0 < b.q →
      a.p * b.q = b.p * a.q → b.p * c.q = c.p * b.q → a.p * c.q = c.p * a.q :=
    fun a b c hb h12 h23 => by
      have hm : b.q * (a.p * c.q) = b.q * (c.p * a.q) := by
        calc b.q * (a.p * c.q) = (a.p * b.q) * c.q := by grind
          _ = (b.p * a.q) * c.q := by rw [h12]
          _ = (b.p * c.q) * a.q := by grind
          _ = (c.p * b.q) * a.q := by rw [h23]
          _ = b.q * (c.p * a.q) := by grind
      exact Nat.mul_left_cancel hb hm
  constructor
  · intro i hi
    obtain ⟨j, hj, h12⟩ := h1.1 i hi
    obtain ⟨k, hk, h23⟩ := h2.1 j hj
    exact ⟨k, hk, hRatTrans _ _ _ (hYsPos j hj) h12 h23⟩
  · intro k hk
    obtain ⟨j, hj, h23⟩ := h2.2 k hk
    obtain ⟨i, hi, h12⟩ := h1.2 j hj
    exact ⟨i, hi, hRatTrans _ _ _ (hYsPos j hj) h12 h23⟩

private theorem vkHlr_splitLe_trans {a b c : VkHlrSplitModel} (hb : 0 < b.q)
    (h1 : VkHlrSplitLe a b) (h2 : VkHlrSplitLe b c) : VkHlrSplitLe a c := by
  unfold VkHlrSplitLe at h1 h2 ⊢
  have hm : a.p * c.q * b.q ≤ c.p * a.q * b.q := by
    have t1 := Nat.mul_le_mul_right c.q h1
    have t2 := Nat.mul_le_mul_right a.q h2
    have e1 : a.p * b.q * c.q = a.p * c.q * b.q := by grind
    have e2 : b.p * a.q * c.q = b.p * c.q * a.q := by grind
    have e3 : c.p * b.q * a.q = c.p * a.q * b.q := by grind
    omega
  exact Nat.le_of_mul_le_mul_right hm hb

private theorem vkHlr_swap_ratEquiv {cur : List VkHlrSplitModel} {j : Nat}
    (hj0 : 0 < j) (hjLt : j < cur.length) :
    let a := cur[j - 1]'(by omega)
    let b := cur[j]'hjLt
    VkHlrSplitsRatEquiv cur ((cur.set (j - 1) b).set j a) := by
  intro a b
  have hLen : ((cur.set (j - 1) b).set j a).length = cur.length := by simp
  constructor
  · intro k hk
    by_cases h1 : k = j - 1
    · refine ⟨j, by omega, ?_⟩
      have hG : ((cur.set (j - 1) b).set j a)[j]'(by omega) = a :=
        List.getElem_set_self (by simp; omega)
      rw [hG]; subst h1; rfl
    · by_cases h2 : k = j
      · refine ⟨j - 1, by omega, ?_⟩
        have hG : ((cur.set (j - 1) b).set j a)[j - 1]'(by omega) = b := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]
        rw [hG]; subst h2; rfl
      · refine ⟨k, by omega, ?_⟩
        have hG : ((cur.set (j - 1) b).set j a)[k]'(by omega) = cur[k]'hk := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [hG]
  · intro k hk
    by_cases h1 : k = j - 1
    · refine ⟨j, by omega, ?_⟩
      have hG : ((cur.set (j - 1) b).set j a)[k]'hk = b := by
        subst h1; rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]
      rw [hG]
    · by_cases h2 : k = j
      · refine ⟨j - 1, by omega, ?_⟩
        have hG : ((cur.set (j - 1) b).set j a)[k]'hk = a := by
          subst h2; exact List.getElem_set_self (by simp; omega)
        rw [hG]
      · refine ⟨k, by omega, ?_⟩
        have hG : ((cur.set (j - 1) b).set j a)[k]'hk = cur[k]'(by omega) := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [hG]

private theorem vkHlr_cmpMul_eq1_iff {a b c d : Nat} :
    BitVec.ofNat 64 (vkHlrCmpMulNat a b c d) = 1#64 ↔ a * b < c * d := by
  constructor
  · intro h
    have hn : vkHlrCmpMulNat a b c d = 1 := by
      have h1 := congrArg BitVec.toNat h
      rw [vkHlr_bv64_ofNat_toNat (by unfold vkHlrCmpMulNat; split <;> (try split) <;> decide)] at h1
      exact h1
    unfold vkHlrCmpMulNat at hn; split at hn
    · assumption
    · split at hn <;> exact absurd hn (by decide)
  · intro h; unfold vkHlrCmpMulNat; simp only [h, ite_true]

/-! ## 2. WP Proof `12`: `brep_vkhlr_seg_cross_param` -/

private theorem vkHlr_segCross_fail6 {inDom : Prop} {res : Option VkHlrSplitModel}
    {outPtr : BitVec 64} {R : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64} (hBad : ¬ inDom)
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) → (rc = 6#64 ↔ ¬ inDom) →
      (rc = 6#64 → m' = m) →
      (inDom → (rc = 1#64 ↔ res.isSome = true) ∧
        (∀ sp, res = some sp → rc = 1#64 ∧ (VkHlrSplitAt outPtr sp ⋆ R) m') ∧
        (res = none → rc = 0#64 ∧ m' = m)) → Q (rc, ()) m')) : Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr (Or.inr rfl)) ⟨fun _ => hBad, fun _ => rfl⟩ (fun _ => rfl)
    (fun h => absurd h hBad)

private theorem vkHlr_segCross_ret0 {inDom : Prop} {res : Option VkHlrSplitModel}
    {outPtr : BitVec 64} {R : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hDom : inDom) (hNone : res = none)
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) → (rc = 6#64 ↔ ¬ inDom) →
      (rc = 6#64 → m' = m) →
      (inDom → (rc = 1#64 ↔ res.isSome = true) ∧
        (∀ sp, res = some sp → rc = 1#64 ∧ (VkHlrSplitAt outPtr sp ⋆ R) m') ∧
        (res = none → rc = 0#64 ∧ m' = m)) → Q (rc, ()) m')) : Q (0#64, ()) m :=
  hQ.val 0#64 m (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd hDom h⟩
    (fun h => absurd h (by decide))
    (fun _ => ⟨⟨fun h => absurd h (by decide),
        fun h => by rw [hNone] at h; exact absurd h (by decide)⟩,
      (fun _ h => by rw [hNone] at h; cases h), fun _ => ⟨rfl, rfl⟩⟩)

/-- 12. WP proof for `brep_vkhlr_seg_cross_param`. -/
public theorem brep_vkhlr_seg_cross_param_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrSegCrossParamSpec xs m Q X →
      Func.wp Γ brep_vkhlr_seg_cross_param.body xs m Q X := by
  dsimp only [brep_vkhlr_seg_cross_param]
  rintro ⟨edgePtr, cu0, cv0, cu1, cv1, outPtr, ⟨⟩⟩ m Q X ⟨e, R, hMem, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoE : VkHlrProjEdgeRoAt edgePtr e m := vkHlr_projEdgeRoAt_frame hMem hRoR
  rcases hRoE with ⟨hu0I, hv0I, _, hu1I, hv1I, _, _, _, lu0, lv0, _, lu1, lv1, _, _, _⟩
  have hcu0I := vkHlr_bv64_toInt_inI64 cu0; have hcv0I := vkHlr_bv64_toInt_inI64 cv0
  have hcu1I := vkHlr_bv64_toInt_inI64 cu1; have hcv1I := vkHlr_bv64_toInt_inI64 cv1
  have hcu0E := (BitVec.ofInt_toInt (x := cu0)).symm
  have hcv0E := (BitVec.ofInt_toInt (x := cv0)).symm
  have hcu1E := (BitVec.ofInt_toInt (x := cu1)).symm
  have hcv1E := (BitVec.ofInt_toInt (x := cv1)).symm
  dsimp only [Func.wp, brep_vkhlr_seg_cross_param_body]
  sym =>
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu1
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv1
    fsteps_nogrp
    · ftactic => exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hu0I hc h.1) hQ
    · ftactic => exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hv0I hc h.2.1) hQ
    · ftactic => exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hu1I hc h.2.2.1) hQ
    · ftactic => exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hv1I hc h.2.2.2.1) hQ
    · ftactic =>
        rw [hcu0E] at hc
        exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hcu0I hc h.2.2.2.2.1) hQ
    · ftactic =>
        rw [hcv0E] at hc
        exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hcv0I hc h.2.2.2.2.2.1) hQ
    · ftactic =>
        rw [hcu1E] at hc
        exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hcu1I hc h.2.2.2.2.2.2.1) hQ
    · ftactic =>
        rw [hcv1E] at hc
        exact vkHlr_segCross_fail6 (fun h => vkHlr_bv64_coord_fail hcv1I hc h.2.2.2.2.2.2.2) hQ
    ftactic =>
    rename_i hu0B hv0B hu1B hv1B hcu0B hcv0B hcu1B
    rw [hcu0E] at hcu0B; rw [hcv0E] at hcv0B; rw [hcu1E] at hcu1B; rw [hcv1E] at hc
    have hu0 := vkHlr_bv64_coord_ok hu0I hu0B; have hv0 := vkHlr_bv64_coord_ok hv0I hv0B
    have hu1 := vkHlr_bv64_coord_ok hu1I hu1B; have hv1 := vkHlr_bv64_coord_ok hv1I hv1B
    have hcu0 := vkHlr_bv64_coord_ok hcu0I hcu0B; have hcv0 := vkHlr_bv64_coord_ok hcv0I hcv0B
    have hcu1 := vkHlr_bv64_coord_ok hcu1I hcu1B; have hcv1 := vkHlr_bv64_coord_ok hcv1I hc
    clear hu0B hv0B hu1B hv1B hcu0B hcv0B hcu1B hc lu0 lv0 lu1 lv1
    have hDom : vkHlrInCoord e.u0 ∧ vkHlrInCoord e.v0 ∧ vkHlrInCoord e.u1 ∧ vkHlrInCoord e.v1 ∧
        vkHlrInCoord cu0.toInt ∧ vkHlrInCoord cv0.toInt ∧
        vkHlrInCoord cu1.toInt ∧ vkHlrInCoord cv1.toInt :=
      ⟨hu0, hv0, hu1, hv1, hcu0, hcv0, hcu1, hcv1⟩
    let e0 : VkHlrProjEdgeModel := { e with z0 := 0, z1 := 0 }
    have h0C : vkHlrInCoord 0 := ⟨by decide, by decide⟩
    have he0Wf : VkHlrProjEdgeWf e0 := ⟨hu0, hv0, h0C, hu1, hv1, h0C⟩
    let d1 := vkHlrOrient2d cu0.toInt cv0.toInt cu1.toInt cv1.toInt e.u0 e.v0
    let d2 := vkHlrOrient2d cu0.toInt cv0.toInt cu1.toInt cv1.toInt e.u1 e.v1
    let e1 := vkHlrOrient2d e.u0 e.v0 e.u1 e.v1 cu0.toInt cv0.toInt
    let e2 := vkHlrOrient2d e.u0 e.v0 e.u1 e.v1 cu1.toInt cv1.toInt
    have hd1B := vkHlr_orient2d_bound hcu0 hcv0 hcu1 hcv1 hu0 hv0
    have hd2B := vkHlr_orient2d_bound hcu0 hcv0 hcu1 hcv1 hu1 hv1
    have he1B := vkHlr_orient2d_bound hu0 hv0 hu1 hv1 hcu0 hcv0
    have he2B := vkHlr_orient2d_bound hu0 hv0 hu1 hv1 hcu1 hcv1
    have hd1I := vkHlr_inI64_of_bound hd1B (by decide)
    have hd2I := vkHlr_inI64_of_bound hd2B (by decide)
    have he1I := vkHlr_inI64_of_bound he1B (by decide)
    have he2I := vkHlr_inI64_of_bound he2B (by decide)
    have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
    let spansProp := (e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0)
    apply wp_join_group (ts := [i64])
      (P := fun (spBv, ()) m1 => m1 = m ∧ (spBv = 1#64 ∨ spBv = 0#64) ∧
        (spBv = 1#64 ↔ spansProp))
    · rintro _Jp ⟨spBv, ⟨⟩⟩ m1 ⟨rfl, hSpV, hSpIff⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hNotSp : ¬ spansProp := fun hs => by
              have h1 := hSpIff.mpr hs; rw [hc] at h1; exact absurd h1 (by decide)
            exact vkHlr_segCross_ret0 hDom (by
              dsimp only [spansProp, e1, e2] at hNotSp
              unfold vkHlrSegCrossParam; dsimp only
              have h1f : ¬ (0 < d1 ∧ d2 < 0 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                fun ⟨_, _, hs⟩ => hNotSp hs
              have h2f : ¬ (d1 < 0 ∧ 0 < d2 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                fun ⟨_, _, hs⟩ => hNotSp hs
              dsimp only [d1, d2, e1, e2] at h1f h2f
              simp only [h1f, h2f, ite_false]) hQ
        ftactic =>
        have hSp : spansProp := hSpIff.mp (hSpV.elim id (fun h => False.elim (hc h)))
        apply wp_join_group (ts := []) (P := fun () m2 => m2 = m1 ∧ ¬ (0 < d1 ∧ d2 < 0))
        · rintro _J2 ⟨⟩ m2 ⟨rfl, hNot1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hD1Bv
                have hD1Neg : d1 < 0 := by
                  try rw [hcu0E] at hD1Bv; try rw [hcv0E] at hD1Bv
                  try rw [hcu1E] at hD1Bv; try rw [hcv1E] at hD1Bv
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hD1Bv
                  exact (vkHlr_bv64_ofInt_slt_true_iff hd1I h0I).mp hD1Bv
                have hD2Pos : 0 < d2 := by
                  try rw [hcu0E] at hc; try rw [hcv0E] at hc
                  try rw [hcu1E] at hc; try rw [hcv1E] at hc
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                  exact (vkHlr_bv64_ofInt_slt_true_iff h0I hd2I).mp hc
                let sp : VkHlrSplitModel := ⟨(-d1).toNat, (d2 - d1).toNat⟩
                have hRes :
                    vkHlrSegCrossParam e cu0.toInt cv0.toInt cu1.toInt cv1.toInt = some sp := by
                  unfold vkHlrSegCrossParam; dsimp only
                  split
                  · omega
                  · split
                    · rfl
                    · next hC2 => exact False.elim (hC2 ⟨hD1Neg, hD2Pos, hSp⟩)
                have hPEq : 0#64 - BitVec.ofInt 64 d1 = BitVec.ofNat 64 sp.p := by
                  dsimp only [sp]
                  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                    vkHlr_bv64_ofInt_sub, Int.zero_sub, vkHlr_bv64_ofNat_eq_ofInt,
                    Int.toNat_of_nonneg (by omega)]
                have hQEq : BitVec.ofInt 64 (d2 - d1) = BitVec.ofNat 64 sp.q := by
                  dsimp only [sp]
                  rw [vkHlr_bv64_ofNat_eq_ofInt, Int.toNat_of_nonneg (by omega)]
                have hWfSp := (vkHlr_segCrossParam_wf he0Wf hcu0 hcv0 hcu1 hcv1 hRes).1
                have hpLt : sp.p < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt hWfSp.2.2 (Nat.lt_of_le_of_lt hWfSp.2.1 (by decide))
                have hqLt : sp.q < 2 ^ 64 := Nat.lt_of_le_of_lt hWfSp.2.1 (by decide)
                obtain ⟨ok0, ok1, hm2⟩ := vkHlr_store_splitSlot sp hpLt hqLt hMem
                sym =>
                  fsteps_nogrp; ftactic =>
                    apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 sp.p)
                      (by
                        try rw [hcu0E]; try rw [hcv0E]; try rw [hcu1E]; try rw [hcv1E]
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]; exact hPEq) ok0
                  fsteps_nogrp; ftactic =>
                    apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 sp.q)
                      (by
                        try rw [hcu0E]; try rw [hcv0E]; try rw [hcu1E]; try rw [hcv1E]
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]; exact hQEq) ok1
                  fsteps_nogrp
                  ftactic =>
                  exact hQ.val 1#64 _ (Or.inr (Or.inl rfl))
                    ⟨fun h => absurd h (by decide), fun h => absurd hDom h⟩
                    (fun h => absurd h (by decide))
                    (fun _ => ⟨⟨fun _ => by rw [hRes]; rfl, fun _ => rfl⟩,
                      fun sp' hsp' => by
                        rw [hRes] at hsp'; injection hsp' with hEq; subst hEq; exact ⟨rfl, hm2⟩,
                      fun h => by rw [hRes] at h; cases h⟩)
            · ftactic =>
                try rw [hcu0E] at hc; try rw [hcv0E] at hc
                try rw [hcu1E] at hc; try rw [hcv1E] at hc
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                have hD2Le := (vkHlr_bv64_ofInt_slt_false_iff h0I hd2I).mp hc
                have h1f : ¬ (0 < d1 ∧ d2 < 0 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                  fun ⟨a, b, _⟩ => hNot1 ⟨a, b⟩
                have h2f : ¬ (d1 < 0 ∧ 0 < d2 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                  fun ⟨_, b, _⟩ => by omega
                exact vkHlr_segCross_ret0 hDom (by
                  unfold vkHlrSegCrossParam; dsimp only
                  dsimp only [d1, d2, e1, e2] at h1f h2f; simp only [h1f, h2f, ite_false]) hQ
            · ftactic =>
                try rw [hcu0E] at hc; try rw [hcv0E] at hc
                try rw [hcu1E] at hc; try rw [hcv1E] at hc
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                have hD1Ge := (vkHlr_bv64_ofInt_slt_false_iff hd1I h0I).mp hc
                have h1f : ¬ (0 < d1 ∧ d2 < 0 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                  fun ⟨a, b, _⟩ => hNot1 ⟨a, b⟩
                have h2f : ¬ (d1 < 0 ∧ 0 < d2 ∧ ((e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0))) :=
                  fun ⟨a, _, _⟩ => by omega
                exact vkHlr_segCross_ret0 hDom (by
                  unfold vkHlrSegCrossParam; dsimp only
                  dsimp only [d1, d2, e1, e2] at h1f h2f; simp only [h1f, h2f, ite_false]) hQ
        · intro _J2 _hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hD1Bv
                have hD1Pos : 0 < d1 := by
                  try rw [hcu0E] at hD1Bv; try rw [hcv0E] at hD1Bv
                  try rw [hcu1E] at hD1Bv; try rw [hcv1E] at hD1Bv
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hD1Bv
                  exact (vkHlr_bv64_ofInt_slt_true_iff h0I hd1I).mp hD1Bv
                have hD2Neg : d2 < 0 := by
                  try rw [hcu0E] at hc; try rw [hcv0E] at hc
                  try rw [hcu1E] at hc; try rw [hcv1E] at hc
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                  exact (vkHlr_bv64_ofInt_slt_true_iff hd2I h0I).mp hc
                let sp : VkHlrSplitModel := ⟨d1.toNat, (d1 - d2).toNat⟩
                have hRes :
                    vkHlrSegCrossParam e cu0.toInt cv0.toInt cu1.toInt cv1.toInt = some sp := by
                  unfold vkHlrSegCrossParam; dsimp only
                  split
                  · rfl
                  · next hC1 => exact False.elim (hC1 ⟨hD1Pos, hD2Neg, hSp⟩)
                have hPEq : BitVec.ofInt 64 d1 = BitVec.ofNat 64 sp.p := by
                  dsimp only [sp]
                  rw [vkHlr_bv64_ofNat_eq_ofInt, Int.toNat_of_nonneg (Int.le_of_lt hD1Pos)]
                have hQEq : BitVec.ofInt 64 (d1 - d2) = BitVec.ofNat 64 sp.q := by
                  dsimp only [sp]; rw [vkHlr_bv64_ofNat_eq_ofInt, Int.toNat_of_nonneg (by omega)]
                have hWfSp := (vkHlr_segCrossParam_wf he0Wf hcu0 hcv0 hcu1 hcv1 hRes).1
                have hpLt : sp.p < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt hWfSp.2.2 (Nat.lt_of_le_of_lt hWfSp.2.1 (by decide))
                have hqLt : sp.q < 2 ^ 64 := Nat.lt_of_le_of_lt hWfSp.2.1 (by decide)
                obtain ⟨ok0, ok1, hm2⟩ := vkHlr_store_splitSlot sp hpLt hqLt hMem
                sym =>
                  fsteps_nogrp; ftactic =>
                    apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 sp.p)
                      (by
                        try rw [hcu0E]; try rw [hcv0E]; try rw [hcu1E]; try rw [hcv1E]
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]; exact hPEq) ok0
                  fsteps_nogrp; ftactic =>
                    apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 sp.q)
                      (by
                        try rw [hcu0E]; try rw [hcv0E]; try rw [hcu1E]; try rw [hcv1E]
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]; exact hQEq) ok1
                  fsteps_nogrp
                  ftactic =>
                  exact hQ.val 1#64 _ (Or.inr (Or.inl rfl))
                    ⟨fun h => absurd h (by decide), fun h => absurd hDom h⟩
                    (fun h => absurd h (by decide))
                    (fun _ => ⟨⟨fun _ => by rw [hRes]; rfl, fun _ => rfl⟩,
                      fun sp' hsp' => by
                        rw [hRes] at hsp'; injection hsp' with hEq; subst hEq; exact ⟨rfl, hm2⟩,
                      fun h => by rw [hRes] at h; cases h⟩)
            · ftactic =>
                exact ⟨rfl, fun ⟨_, h2⟩ => by
                  try rw [hcu0E] at hc; try rw [hcv0E] at hc
                  try rw [hcu1E] at hc; try rw [hcv1E] at hc
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                  have := (vkHlr_bv64_ofInt_slt_false_iff hd2I h0I).mp hc; omega⟩
            · ftactic =>
                exact ⟨rfl, fun ⟨h1, _⟩ => by
                  try rw [hcu0E] at hc; try rw [hcv0E] at hc
                  try rw [hcu1E] at hc; try rw [hcv1E] at hc
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                  have := (vkHlr_bv64_ofInt_slt_false_iff h0I hd1I).mp hc; omega⟩
    · intro _Jp _hJp
      apply wp_join_group (ts := []) (P := fun () m1 => m1 = m ∧ ¬ (e1 ≤ 0 ∧ 0 ≤ e2))
      · rintro _J2 ⟨⟩ m1 ⟨rfl, hNot1⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i he1Bv
              try rw [hcu0E] at he1Bv; try rw [hcv0E] at he1Bv
              try rw [hcu1E] at hc; try rw [hcv1E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at he1Bv hc
              have hSp : spansProp := Or.inr
                ⟨(vkHlr_bv64_ofInt_sle_true_iff h0I he1I).mp he1Bv,
                 (vkHlr_bv64_ofInt_sle_true_iff he2I h0I).mp hc⟩
              exact ⟨rfl, Or.inl rfl, ⟨fun _ => hSp, fun _ => rfl⟩⟩
          · ftactic =>
              try rw [hcu1E] at hc; try rw [hcv1E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
              have h2 := (vkHlr_bv64_ofInt_sle_false_iff he2I h0I).mp hc
              have hNotSp : ¬ spansProp := fun hs => hs.elim hNot1 (fun ⟨_, hle⟩ => by omega)
              exact ⟨rfl, Or.inr rfl,
                ⟨fun h => absurd h (by decide), fun h => False.elim (hNotSp h)⟩⟩
          · ftactic =>
              try rw [hcu0E] at hc; try rw [hcv0E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
              have h1 := (vkHlr_bv64_ofInt_sle_false_iff h0I he1I).mp hc
              have hNotSp : ¬ spansProp := fun hs => hs.elim hNot1 (fun ⟨hge, _⟩ => by omega)
              exact ⟨rfl, Or.inr rfl,
                ⟨fun h => absurd h (by decide), fun h => False.elim (hNotSp h)⟩⟩
      · intro _J2 _hJ2
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i he1Bv
              try rw [hcu0E] at he1Bv; try rw [hcv0E] at he1Bv
              try rw [hcu1E] at hc; try rw [hcv1E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at he1Bv hc
              have hSp : spansProp := Or.inl
                ⟨(vkHlr_bv64_ofInt_sle_true_iff he1I h0I).mp he1Bv,
                 (vkHlr_bv64_ofInt_sle_true_iff h0I he2I).mp hc⟩
              exact ⟨rfl, Or.inl rfl, ⟨fun _ => hSp, fun _ => rfl⟩⟩
          · ftactic =>
              try rw [hcu1E] at hc; try rw [hcv1E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
              have h2 := (vkHlr_bv64_ofInt_sle_false_iff h0I he2I).mp hc
              exact ⟨rfl, fun ⟨_, hge⟩ => by omega⟩
          · ftactic =>
              try rw [hcu0E] at hc; try rw [hcv0E] at hc
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
              have h1 := (vkHlr_bv64_ofInt_sle_false_iff he1I h0I).mp hc
              exact ⟨rfl, fun ⟨hle, _⟩ => by omega⟩

/-! ## 3. WP Proof `13`: `brep_vkhlr_sort_splits` -/

private def VkHlrSortedPrefix (xs : List VkHlrSplitModel) (hi : Nat) : Prop :=
  ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
    a ≤ b → b < hi → VkHlrSplitLe (xs[a]'ha) (xs[b]'hb)

private def VkHlrInsInnerInv (cur : List VkHlrSplitModel) (i j : Nat) : Prop :=
  j ≤ i ∧
  (j = 0 → VkHlrSortedPrefix cur (i + 1)) ∧
  (0 < j →
    VkHlrSortedPrefix cur j ∧
    (∀ (a b : Nat) (ha : a < cur.length) (hb : b < cur.length),
      j ≤ a → a ≤ b → b ≤ i → VkHlrSplitLe (cur[a]'ha) (cur[b]'hb)) ∧
    (∀ (hj1 : j - 1 < cur.length) (hjp1 : j + 1 < cur.length),
      j < i → VkHlrSplitLe (cur[j - 1]'hj1) (cur[j + 1]'hjp1)))

private theorem vkHlr_insInner_swap {cur : List VkHlrSplitModel} {i j : Nat}
    (hiLt : i < cur.length) (hjPos : 0 < j)
    (hAllWf : ∀ (k : Nat) (hk : k < cur.length), VkHlrSplitWf (cur[k]'hk))
    (hInv : VkHlrInsInnerInv cur i j)
    (hLt : VkHlrSplitLt (cur[j]'(by have := hInv.1; omega))
      (cur[j - 1]'(by have := hInv.1; omega))) :
    let a := cur[j - 1]'(by have := hInv.1; omega)
    let b := cur[j]'(by have := hInv.1; omega)
    VkHlrInsInnerInv ((cur.set (j - 1) b).set j a) i (j - 1) := by
  intro a b
  have hjLe : j ≤ i := hInv.1
  have hcur := hInv.2.2 hjPos
  let cur' := (cur.set (j - 1) b).set j a
  have hLen : cur'.length = cur.length := by simp [cur']
  have hAt : ∀ (k : Nat) (hk : k < cur'.length),
      cur'[k]'hk = if k = j then a else if k = j - 1 then b else cur[k]'(by omega) := by
    intro k hk; dsimp only [cur']
    by_cases hkj : k = j
    · subst hkj; simp only [ite_true]; exact List.getElem_set_self (by simp; omega)
    · simp only [hkj, ite_false]
      rw [List.getElem_set_ne (by omega)]
      by_cases hkj1 : k = j - 1
      · subst hkj1; simp only [ite_true]; exact List.getElem_set_self (by simp; omega)
      · simp only [hkj1, ite_false]; rw [List.getElem_set_ne (by omega)]
  have hLeAB : VkHlrSplitLe b a := Nat.le_of_lt hLt
  have hTail : ∀ (p q : Nat) (hp : p < cur'.length) (hq : q < cur'.length),
      j - 1 ≤ p → p ≤ q → q ≤ i → VkHlrSplitLe (cur'[p]'hp) (cur'[q]'hq) := by
    intro p q hp hq hpGe hpq hqi
    rw [hAt p hp, hAt q hq]
    by_cases hp1 : p = j - 1
    · have hpNj : p ≠ j := by omega
      simp only [hpNj, ite_false]; simp only [hp1, ite_true]
      by_cases hq1 : q = j - 1
      · have hqNj : q ≠ j := by omega
        simp only [hqNj, ite_false]; simp only [hq1, ite_true]; exact Nat.le_refl _
      · by_cases hqj : q = j
        · simp only [hqj, ite_true]; exact hLeAB
        · simp only [hqj, hq1, ite_false]
          have hqGt : j < q := by omega
          exact vkHlr_splitLe_trans (hAllWf (j - 1) (by omega)).1 hLeAB
            (vkHlr_splitLe_trans (hAllWf (j + 1) (by omega)).1
              (hcur.2.2 (by omega) (by omega) (by omega))
              (hcur.2.1 (j + 1) q (by omega) (by omega) (by omega) (by omega) hqi))
    · by_cases hpj : p = j
      · simp only [hpj, ite_true]
        by_cases hqj : q = j
        · simp only [hqj, ite_true]; exact Nat.le_refl _
        · have hqNj1 : q ≠ j - 1 := by omega
          simp only [hqj, hqNj1, ite_false]
          exact vkHlr_splitLe_trans (hAllWf (j + 1) (by omega)).1
            (hcur.2.2 (by omega) (by omega) (by omega))
            (hcur.2.1 (j + 1) q (by omega) (by omega) (by omega) (by omega) hqi)
      · have hqj : q ≠ j := by omega
        have hqj1 : q ≠ j - 1 := by omega
        simp only [hpj, hp1, hqj, hqj1, ite_false]
        exact hcur.2.1 p q (by omega) (by omega) (by omega) hpq hqi
  refine ⟨by omega, fun h0 => ?_, fun hPos => ?_⟩
  · intro p q hp hq hpq hqi
    exact hTail p q hp hq (by omega) hpq (by omega)
  · refine ⟨?_, hTail, ?_⟩
    · intro p q hp hq hpq hqLt
      rw [hAt p hp, hAt q hq]
      have hpNj : p ≠ j := by omega
      have hpNj1 : p ≠ j - 1 := by omega
      have hqNj : q ≠ j := by omega
      have hqNj1 : q ≠ j - 1 := by omega
      simp only [hpNj, hpNj1, hqNj, hqNj1, ite_false]
      exact hcur.1 p q (by omega) (by omega) hpq (by omega)
    · intro hj1 hjp1 _
      rw [hAt (j - 1 - 1) hj1, hAt (j - 1 + 1) hjp1]
      have h1 : j - 1 - 1 ≠ j := by omega
      have h2 : j - 1 - 1 ≠ j - 1 := by omega
      have h3 : j - 1 + 1 = j := by omega
      simp only [h1, h2, h3, ite_false, ite_true]
      exact hcur.1 (j - 1 - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)

private theorem vkHlr_insInner_stop {cur : List VkHlrSplitModel} {i j : Nat}
    (hiLt : i < cur.length) (hjPos : 0 < j)
    (hAllWf : ∀ (k : Nat) (hk : k < cur.length), VkHlrSplitWf (cur[k]'hk))
    (hInv : VkHlrInsInnerInv cur i j)
    (hLe : VkHlrSplitLe (cur[j - 1]'(by have := hInv.1; omega))
      (cur[j]'(by have := hInv.1; omega))) :
    VkHlrInsInnerInv cur i 0 := by
  have hjLe : j ≤ i := hInv.1
  have hcur := hInv.2.2 hjPos
  refine ⟨Nat.zero_le _, fun _ => ?_, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  intro p q hp hq hpq hqi
  by_cases hqLt : q < j
  · exact hcur.1 p q hp hq hpq hqLt
  · by_cases hpGe : j ≤ p
    · exact hcur.2.1 p q hp hq hpGe hpq (by omega)
    · exact vkHlr_splitLe_trans (hAllWf (j - 1) (by omega)).1
        (hcur.1 p (j - 1) hp (by omega) (by omega) (by omega))
        (vkHlr_splitLe_trans (hAllWf j (by omega)).1 hLe
          (hcur.2.1 j q (by omega) hq (Nat.le_refl j) (by omega) (by omega)))

private def VkHlrDedupInv (splPtr nPtr : BitVec 64) (xs cur : List VkHlrSplitModel)
    (R : Mem 64 → Prop) (outN k : BitVec 64) (mD : Mem 64) : Prop :=
  ∃ (hoGe : 1 ≤ outN.toNat) (hoLe : outN.toNat ≤ k.toNat) (hkLe : k.toNat ≤ xs.length)
    (curD : List VkHlrSplitModel) (hDLen : curD.length = xs.length)
    (hCurLen : cur.length = xs.length),
    (∀ (idx : Nat) (hidx : idx < curD.length), VkHlrSplitWf (curD[idx]'hidx)) ∧
    VkHlrSplitsStrictlyMono (curD.take outN.toNat) ∧
    (∀ (idx : Nat) (hidx : idx < k.toNat),
      ∃ (r : Nat) (hr : r < outN.toNat),
        (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
        (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q) ∧
    (∀ (r : Nat) (hr : r < outN.toNat),
      ∃ (idx : Nat) (hidx : idx < k.toNat),
        (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
        (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q) ∧
    (curD[outN.toNat - 1]'(by omega)).p * (cur[k.toNat - 1]'(by omega)).q =
      (cur[k.toNat - 1]'(by omega)).p * (curD[outN.toNat - 1]'(by omega)).q ∧
    (∀ (idx : Nat) (hidx : idx < xs.length), k.toNat ≤ idx →
      curD[idx]'(by omega) = cur[idx]'(by omega)) ∧
    (VkHlrSplitArrayAt splPtr curD ⋆
     cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mD

private theorem vkHlr_dedup_keep_step {splPtr nPtr : BitVec 64}
    {xs cur curD : List VkHlrSplitModel} {R : Mem 64 → Prop} {outN k : BitVec 64}
    {mD' : Mem 64} (hoGe : 1 ≤ outN.toNat) (hoLe : outN.toNat ≤ k.toNat)
    (hkLt : k.toNat < xs.length) (hDLen : curD.length = xs.length)
    (hCurLen : cur.length = xs.length)
    (hoInc : (outN + 1).toNat = outN.toNat + 1) (hk1 : (k + 1).toNat = k.toNat + 1)
    (hDWf : ∀ (idx : Nat) (hidx : idx < curD.length), VkHlrSplitWf (curD[idx]'hidx))
    (hDMono : VkHlrSplitsStrictlyMono (curD.take outN.toNat))
    (hDEq1 : ∀ (idx : Nat) (hidx : idx < k.toNat), ∃ (r : Nat) (hr : r < outN.toNat),
      (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
      (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q)
    (hDEq2 : ∀ (r : Nat) (hr : r < outN.toNat), ∃ (idx : Nat) (hidx : idx < k.toNat),
      (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
      (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q)
    (hDTail : ∀ (idx : Nat) (hidx : idx < xs.length), k.toNat ≤ idx →
      curD[idx]'(by omega) = cur[idx]'(by omega))
    (hLtP : VkHlrSplitLt (curD[outN.toNat - 1]'(by omega)) (curD[k.toNat]'(by omega)))
    (hmD' : (VkHlrSplitArrayAt splPtr (curD.set outN.toNat (curD[k.toNat]'(by omega))) ⋆
      cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mD') :
    VkHlrDedupInv splPtr nPtr xs cur R (outN + 1) (k + 1) mD' := by
  let cElem := curD[k.toNat]'(by omega)
  let curD' := curD.set outN.toNat cElem
  have hD'Len : curD'.length = xs.length := by simp [curD', hDLen]
  have hD'Wf : ∀ idx (hidx : idx < curD'.length), VkHlrSplitWf (curD'[idx]'hidx) := by
    intro idx hidx; dsimp only [curD']
    by_cases h1 : idx = outN.toNat
    · subst h1; rw [List.getElem_set_self (by simp; omega)]; exact hDWf k.toNat (by omega)
    · rw [List.getElem_set_ne (by omega)]; exact hDWf idx (by omega)
  have hD'Mono : VkHlrSplitsStrictlyMono (curD'.take (outN.toNat + 1)) := by
    refine ⟨fun idx hidx => by
      simp only [List.getElem_take]; exact hD'Wf idx (by simp at hidx; omega), ?_⟩
    intro idx hidx
    simp only [List.length_take, hD'Len,
      Nat.min_eq_left (by omega : outN.toNat + 1 ≤ xs.length)] at hidx
    simp only [List.getElem_take]
    by_cases hEnd : idx + 1 = outN.toNat
    · have hidxE : idx = outN.toNat - 1 := by omega
      have g1 : curD'[idx]'(by omega) = curD[outN.toNat - 1]'(by omega) := by
        dsimp only [curD']; rw [List.getElem_set_ne (by omega)]; simp [hidxE]
      have g2 : curD'[idx + 1]'(by omega) = cElem := by
        dsimp only [curD']; simp only [hEnd, List.getElem_set_self]
      rw [g1, g2]; exact hLtP
    · have g1 : curD'[idx]'(by omega) = curD[idx]'(by omega) := by
        dsimp only [curD']; exact List.getElem_set_ne (by omega) _
      have g2 : curD'[idx + 1]'(by omega) = curD[idx + 1]'(by omega) := by
        dsimp only [curD']; exact List.getElem_set_ne (by omega) _
      rw [g1, g2]
      have hprev := hDMono.2 idx (by simp [hDLen]; omega)
      simpa only [List.getElem_take] using hprev
  have hcEqCur : cElem = cur[k.toNat]'(by omega) := hDTail k.toNat hkLt (Nat.le_refl _)
  refine ⟨by omega, by omega, by omega, curD', hD'Len, hCurLen, hD'Wf,
    by rwa [hoInc], ?_, ?_, ?_, ?_, hmD'⟩
  · intro idx hidx
    rw [hk1] at hidx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hidx) with rfl | hlt
    · refine ⟨outN.toNat, by omega, ?_⟩
      have g : curD'[outN.toNat]'(by omega) = cElem := List.getElem_set_self (by simp; omega)
      rw [g, hcEqCur]
    · obtain ⟨r, hr, heq⟩ := hDEq1 idx hlt
      refine ⟨r, by omega, ?_⟩
      have g : curD'[r]'(by omega) = curD[r]'(by omega) := List.getElem_set_ne (by omega) _
      rw [g]; exact heq
  · intro r hr
    rw [hoInc] at hr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
    · refine ⟨k.toNat, by omega, ?_⟩
      have g : curD'[outN.toNat]'(by omega) = cElem := List.getElem_set_self (by simp; omega)
      rw [g, hcEqCur]
    · obtain ⟨idx, hidx, heq⟩ := hDEq2 r hlt
      refine ⟨idx, by omega, ?_⟩
      have g : curD'[r]'(by omega) = curD[r]'(by omega) := List.getElem_set_ne (by omega) _
      rw [g]; exact heq
  · have h1 : (outN + 1).toNat - 1 = outN.toNat := by omega
    have h2 : (k + 1).toNat - 1 = k.toNat := by omega
    have g : curD'[(outN + 1).toNat - 1]'(by omega) = cElem := by
      dsimp only [curD']; simp only [h1, List.getElem_set_self]
    have g2 : cur[(k + 1).toNat - 1]'(by omega) = cur[k.toNat]'(by omega) := by simp only [h2]
    rw [g, g2, hcEqCur]
  · intro idx hidx hge
    have g : curD'[idx]'(by omega) = curD[idx]'(by omega) := List.getElem_set_ne (by omega) _
    rw [g]; exact hDTail idx hidx (by omega)

private theorem vkHlr_dedup_skip_step {splPtr nPtr : BitVec 64}
    {xs cur curD : List VkHlrSplitModel} {R : Mem 64 → Prop} {outN k : BitVec 64}
    {mD : Mem 64} (hoGe : 1 ≤ outN.toNat) (hoLe : outN.toNat ≤ k.toNat)
    (hkLt : k.toNat < xs.length) (hDLen : curD.length = xs.length)
    (hCurLen : cur.length = xs.length) (hk1 : (k + 1).toNat = k.toNat + 1)
    (hCurWf : ∀ (idx : Nat) (hidx : idx < cur.length), VkHlrSplitWf (cur[idx]'hidx))
    (hSorted : VkHlrSortedPrefix cur cur.length)
    (hDWf : ∀ (idx : Nat) (hidx : idx < curD.length), VkHlrSplitWf (curD[idx]'hidx))
    (hDMono : VkHlrSplitsStrictlyMono (curD.take outN.toNat))
    (hDEq1 : ∀ (idx : Nat) (hidx : idx < k.toNat), ∃ (r : Nat) (hr : r < outN.toNat),
      (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
      (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q)
    (hDEq2 : ∀ (r : Nat) (hr : r < outN.toNat), ∃ (idx : Nat) (hidx : idx < k.toNat),
      (cur[idx]'(by omega)).p * (curD[r]'(by omega)).q =
      (curD[r]'(by omega)).p * (cur[idx]'(by omega)).q)
    (hDLast : (curD[outN.toNat - 1]'(by omega)).p * (cur[k.toNat - 1]'(by omega)).q =
      (cur[k.toNat - 1]'(by omega)).p * (curD[outN.toNat - 1]'(by omega)).q)
    (hDTail : ∀ (idx : Nat) (hidx : idx < xs.length), k.toNat ≤ idx →
      curD[idx]'(by omega) = cur[idx]'(by omega))
    (hNotLt : ¬ (curD[outN.toNat - 1]'(by omega)).p * (curD[k.toNat]'(by omega)).q <
      (curD[k.toNat]'(by omega)).p * (curD[outN.toNat - 1]'(by omega)).q)
    (hmD : (VkHlrSplitArrayAt splPtr curD ⋆
      cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mD) :
    VkHlrDedupInv splPtr nPtr xs cur R outN (k + 1) mD := by
  have hTailK : curD[k.toNat]'(by omega) = cur[k.toNat]'(by omega) :=
    hDTail k.toNat hkLt (Nat.le_refl _)
  have hLePrev : VkHlrSplitLe (cur[k.toNat - 1]'(by omega)) (cur[k.toNat]'(by omega)) :=
    hSorted (k.toNat - 1) k.toNat (by omega) (by omega) (by omega) (by omega)
  have hLeOut : VkHlrSplitLe (curD[outN.toNat - 1]'(by omega)) (cur[k.toNat]'(by omega)) :=
    vkHlr_splitLe_trans (hCurWf (k.toNat - 1) (by omega)).1 (Nat.le_of_eq hDLast) hLePrev
  rw [hTailK] at hNotLt
  have hEqK : (cur[k.toNat]'(by omega)).p * (curD[outN.toNat - 1]'(by omega)).q =
      (curD[outN.toNat - 1]'(by omega)).p * (cur[k.toNat]'(by omega)).q := by
    unfold VkHlrSplitLe at hLeOut; omega
  refine ⟨hoGe, by omega, by omega, curD, hDLen, hCurLen, hDWf, hDMono, ?_, ?_, ?_, ?_, hmD⟩
  · intro idx hidx
    rw [hk1] at hidx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hidx) with rfl | hlt
    · exact ⟨outN.toNat - 1, by omega, hEqK⟩
    · exact hDEq1 idx hlt
  · intro r hr
    obtain ⟨idx, hidx, heq⟩ := hDEq2 r hr
    exact ⟨idx, by omega, heq⟩
  · have h2 : (k + 1).toNat - 1 = k.toNat := by omega
    have g2 : cur[(k + 1).toNat - 1]'(by omega) = cur[k.toNat]'(by omega) := by simp only [h2]
    rw [g2]; exact hEqK.symm
  · intro idx hidx hge; exact hDTail idx hidx (by omega)

/-- 13. WP proof for `brep_vkhlr_sort_splits`. -/
public theorem brep_vkhlr_sort_splits_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec) :
    ∀ xs m Q X, brepVkHlrSortSplitsSpec xs m Q X →
      Func.wp Γ brep_vkhlr_sort_splits.body xs m Q X := by
  dsimp only [brep_vkhlr_sort_splits]
  rintro ⟨splPtr, nPtr, ⟨⟩⟩ m Q X ⟨xs, R, hLenLt, hm, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hLen64 : xs.length < 2 ^ 64 := Nat.lt_trans hLenLt (by decide)
  have hMod := Nat.mod_eq_of_lt hLen64
  have hMaxN : (0x03FFFFFF : BitVec 64).toNat = vkHlrMaxCount := rfl
  have hMaxDenN : (2305843009213693952 : BitVec 64).toNat = vkHlrSplitMaxDen := rfl
  dsimp only [Func.wp, brep_vkhlr_sort_splits_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hMaxN, hMod] at hc
        exact hQ.val 6#64 m (Or.inr rfl)
          (vkHlr_fail6_iff fun h => Nat.not_le_of_gt hc h.1)
          (fun h => absurd h (by decide)) (fun _ => rfl)
    ftactic =>
    rw [hMaxN, hMod] at hc
    have hLeMax : xs.length ≤ vkHlrMaxCount := Nat.not_lt.mp hc
    floop_inv
      (inv := fun (v, ()) ml =>
        ml = m ∧ v.toNat ≤ xs.length ∧
        ∀ (k : Nat) (hk : k < xs.length), k < v.toNat → VkHlrSplitWf (xs[k]'hk))
      (μ := fun (v, ()) => xs.length - v.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    · rename_i ml ih hvLe hPrev
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hvLt : v.toNat < xs.length := by rwa [hMod] at hc
            have hv1 := vkHlr_bv64_inc hvLt hLen64
            have hLd := vkHlr_splitArrayAt_load (R := cell64 nPtr _ ⋆ R)
              (by fperm hm) hvLt
            rw [← vkHlr_bv64_mul16] at hLd
            rcases hLd with ⟨hpLt, hqLt, lp, lq⟩
            sym =>
              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lp
              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lq
              fsteps_nogrp
              · ftactic =>
                  have hq0 : (xs[v.toNat]'hvLt).q = 0 := by
                    have h := congrArg BitVec.toNat hc
                    rwa [vkHlr_bv64_ofNat_toNat hqLt] at h
                  exact hQ.val 6#64 m (Or.inr rfl)
                    (vkHlr_fail6_iff fun h => by have := (h.2 v.toNat hvLt).1; omega)
                    (fun h => absurd h (by decide)) (fun _ => rfl)
              · ftactic =>
                  rw [hMaxDenN, Nat.mod_eq_of_lt hqLt] at hc
                  exact hQ.val 6#64 m (Or.inr rfl)
                    (vkHlr_fail6_iff fun h => by have := (h.2 v.toNat hvLt).2.1; omega)
                    (fun h => absurd h (by decide)) (fun _ => rfl)
              · ftactic =>
                  rw [Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt hqLt] at hc
                  exact hQ.val 6#64 m (Or.inr rfl)
                    (vkHlr_fail6_iff fun h => by have := (h.2 v.toNat hvLt).2.2; omega)
                    (fun h => absurd h (by decide)) (fun _ => rfl)
              · ftactic => exact vkHlr_loop_dec hvLt hv1
              · ftactic =>
                  rename_i hqNe0 hqLeBv
                  have hqPos : 1 ≤ (xs[v.toNat]'hvLt).q :=
                    Nat.pos_of_ne_zero fun h0 => hqNe0 (by rw [h0]; rfl)
                  have hqLe : (xs[v.toNat]'hvLt).q ≤ vkHlrSplitMaxDen := by
                    rw [hMaxDenN, Nat.mod_eq_of_lt hqLt] at hqLeBv; exact Nat.not_lt.mp hqLeBv
                  have hpLe : (xs[v.toNat]'hvLt).p ≤ (xs[v.toNat]'hvLt).q := by
                    rw [Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt hqLt] at hc
                    exact Nat.not_lt.mp hc
                  rw [hv1]
                  refine ⟨rfl, Nat.succ_le_of_lt hvLt, fun k hk hkv => ?_⟩
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkv) with rfl | hlt
                  · exact ⟨hqPos, hqLe, hpLe⟩
                  · exact hPrev k hk hlt
        · ftactic =>
            rename_i hvEnd
            rw [hMod] at hvEnd
            have hvEq : v.toNat = xs.length := Nat.le_antisymm hvLe (Nat.not_lt.mp hvEnd)
            have hAllWf : ∀ (k : Nat) (hk : k < xs.length), VkHlrSplitWf (xs[k]'hk) :=
              fun k hk => hPrev k hk (hvEq ▸ hk)
            rw [hMod, show (1 : BitVec 64).toNat = 1 from rfl] at hc
            have hMono : VkHlrSplitsStrictlyMono xs := ⟨hAllWf, fun i hi => by omega⟩
            have hEqRefl : VkHlrSplitsRatEquiv xs xs :=
              ⟨fun i hi => ⟨i, hi, rfl⟩, fun i hi => ⟨i, hi, rfl⟩⟩
            exact hQ.val 1#64 m (Or.inl rfl)
              ⟨fun _ => ⟨hLeMax, hAllWf⟩, fun _ => rfl⟩
              (fun _ => ⟨xs, Nat.le_refl _, hMono, hEqRefl, by
                rw [Nat.sub_self]; simp only [VkHlrSplitSlots]; fperm hm⟩)
              (fun h => absurd rfl h)
        · ftactic =>
            rename_i hvEnd
            rw [hMod] at hvEnd
            have hvEq : v.toNat = xs.length := Nat.le_antisymm hvLe (Nat.not_lt.mp hvEnd)
            have hAllWf : ∀ (k : Nat) (hk : k < xs.length), VkHlrSplitWf (xs[k]'hk) :=
              fun k hk => hPrev k hk (hvEq ▸ hk)
            rw [hMod, show (1 : BitVec 64).toNat = 1 from rfl] at hc
            have hGe2 : 2 ≤ xs.length := by omega
            floop_inv
              (inv := fun (i, ()) mOut =>
                1 ≤ i.toNat ∧ i.toNat ≤ xs.length ∧
                ∃ cur : List VkHlrSplitModel,
                  cur.length = xs.length ∧
                  (∀ (k : Nat) (hk : k < cur.length), VkHlrSplitWf (cur[k]'hk)) ∧
                  VkHlrSplitsRatEquiv xs cur ∧
                  VkHlrSortedPrefix cur i.toNat ∧
                  (VkHlrSplitArrayAt splPtr cur ⋆
                   cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mOut)
              (μ := fun (i, ()) => xs.length - i.toNat)
            · fjump
              refine ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
                xs, rfl, hAllWf,
                ⟨fun i hi => ⟨i, hi, rfl⟩, fun i hi => ⟨i, hi, rfl⟩⟩,
                fun a b ha hb hab hb1 => by
                  have h1N : (1 : BitVec 64).toNat = 1 := rfl; rw [h1N] at hb1
                  have ha0 : a = 0 := by omega
                  have hb0 : b = 0 := by omega
                  subst ha0 hb0; exact Nat.le_refl _, hm⟩
            · rename_i mOut ih hiGe hiLe cur hCurLen hCurWf hCurEq hCurSort hmOut
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < xs.length := by rwa [hMod] at hc
                    have hi1 := vkHlr_bv64_inc hiLt hLen64
                    floop_inv
                      (inv := fun (j, ()) mIn =>
                        ∃ curJ : List VkHlrSplitModel,
                          curJ.length = xs.length ∧
                          (∀ (k : Nat) (hk : k < curJ.length), VkHlrSplitWf (curJ[k]'hk)) ∧
                          VkHlrSplitsRatEquiv xs curJ ∧
                          VkHlrInsInnerInv curJ i.toNat j.toNat ∧
                          (VkHlrSplitArrayAt splPtr curJ ⋆
                           cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mIn)
                      (μ := fun (j, ()) => j.toNat)
                    · fjump
                      refine ⟨cur, hCurLen, hCurWf, hCurEq, ?_, hmOut⟩
                      refine ⟨Nat.le_refl _, fun h0 => by omega, fun _ =>
                        ⟨hCurSort, fun a b ha hb haGe hab hbi => by
                           have haE : a = i.toNat := by omega
                           have hbE : b = i.toNat := by omega
                           subst haE hbE; exact Nat.le_refl _,
                         fun _ _ hlt => False.elim (Nat.lt_irrefl _ hlt)⟩⟩
                    · rename_i mIn ihJ curJ hJLen hJWf hJEq hJInv hmIn
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hjPos : 0 < j.toNat := by
                              rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; exact hc
                            have hjLe : j.toNat ≤ i.toNat := hJInv.1
                            have hjLt : j.toNat < curJ.length := by omega
                            have hj1Lt : j.toNat - 1 < curJ.length := by omega
                            have hjDec := vkHlr_bv64_dec hjPos
                            have hAddr0 : splPtr + (j - 1) * 16#64 =
                                splPtr + BitVec.ofNat 64 (16 * (j.toNat - 1)) := by
                              rw [show (16#64 : BitVec 64) = (16 : BitVec 64) from rfl,
                                vkHlr_bv64_mul16, hjDec]
                            have hAddr1 : splPtr + j * 16#64 =
                                splPtr + BitVec.ofNat 64 (16 * j.toNat) := by
                              rw [show (16#64 : BitVec 64) = (16 : BitVec 64) from rfl,
                                vkHlr_bv64_mul16]
                            have hmIn' : (VkHlrSplitArrayAt splPtr curJ ⋆
                                (cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R)) mIn := by fperm hmIn
                            rcases vkHlr_splitArrayAt_load hmIn' hj1Lt with ⟨hp0Lt, hq0Lt, lp0, lq0⟩
                            rcases vkHlr_splitArrayAt_load hmIn' hjLt with ⟨hp1Lt, hq1Lt, lp1, lq1⟩
                            rw [← hAddr0] at lp0 lq0
                            rw [← hAddr1] at lp1 lq1
                            sym =>
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lp0
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lq0
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lp1
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lq1
                              fsteps_nogrp
                              ftactic =>
                              apply wp_join_group (ts := [i64])
                                (P := fun (jNext, ()) mNext =>
                                  jNext.toNat < j.toNat ∧
                                  ∃ curJ' : List VkHlrSplitModel,
                                    curJ'.length = xs.length ∧
                                    (∀ (k : Nat) (hk : k < curJ'.length),
                                      VkHlrSplitWf (curJ'[k]'hk)) ∧
                                    VkHlrSplitsRatEquiv xs curJ' ∧
                                    VkHlrInsInnerInv curJ' i.toNat jNext.toNat ∧
                                    (VkHlrSplitArrayAt splPtr curJ' ⋆
                                     cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) mNext)
                              · rintro _J1 ⟨jNext, ⟨⟩⟩ mNext ⟨hDec, hRest⟩
                                exact ihJ (jNext, ()) mNext hDec hRest
                              · intro _J1 _hJ1
                                apply wp_call_of_spec; apply hCmp
                                dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
                                rw [vkHlr_bv64_ofNat_toNat hp1Lt, vkHlr_bv64_ofNat_toNat hq0Lt,
                                  vkHlr_bv64_ofNat_toNat hp0Lt, vkHlr_bv64_ofNat_toNat hq1Lt]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hLtS : VkHlrSplitLt (curJ[j.toNat]'hjLt)
                                          (curJ[j.toNat - 1]'hj1Lt) := vkHlr_cmpMul_eq1_iff.mp hc
                                      let a := curJ[j.toNat - 1]'hj1Lt
                                      let b := curJ[j.toNat]'hjLt
                                      obtain ⟨ok0, ok1, hm1⟩ := vkHlr_splitArrayAt_set hj1Lt b
                                        hp1Lt hq1Lt hmIn'
                                      have hjLt' : j.toNat < (curJ.set (j.toNat - 1) b).length := by
                                        simp; omega
                                      obtain ⟨ok2, ok3, hm2⟩ := vkHlr_splitArrayAt_set hjLt' a
                                        hp0Lt hq0Lt hm1
                                      rw [← hAddr0] at ok0 ok1 hm1 ok2 ok3 hm2
                                      rw [← hAddr1] at ok2 ok3 hm2
                                      let curJ' := (curJ.set (j.toNat - 1) b).set j.toNat a
                                      have hSwapWf : ∀ (k : Nat) (hk : k < curJ'.length),
                                          VkHlrSplitWf (curJ'[k]'hk) := by
                                        intro k hk; dsimp only [curJ']
                                        by_cases h1 : k = j.toNat
                                        · subst h1; rw [List.getElem_set_self (by simp; omega)]
                                          exact hJWf (j.toNat - 1) hj1Lt
                                        · rw [List.getElem_set_ne (by omega)]
                                          by_cases h2 : k = j.toNat - 1
                                          · subst h2; rw [List.getElem_set_self (by simp; omega)]
                                            exact hJWf j.toNat hjLt
                                          · rw [List.getElem_set_ne (by omega)]
                                            exact hJWf k (by simp [curJ'] at hk; omega)
                                      have hSwapEq := vkHlr_ratEquiv_trans hJEq
                                        (vkHlr_swap_ratEquiv hjPos hjLt) (fun k hk => (hJWf k hk).1)
                                      have hNextInv :=
                                        vkHlr_insInner_swap (by omega) hjPos hJWf hJInv hLtS
                                      sym =>
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok0
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok1
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok2
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok3
                                        fsteps_nogrp
                                        ftactic =>
                                        rw [hjDec]
                                        exact ⟨by omega, curJ', by simp [curJ', hJLen],
                                          hSwapWf, hSwapEq, hNextInv, by fperm hm2⟩
                                  · ftactic =>
                                      have hLeS : VkHlrSplitLe (curJ[j.toNat - 1]'hj1Lt)
                                          (curJ[j.toNat]'hjLt) := by
                                        have hnl :
                                            ¬ (curJ[j.toNat]'hjLt).p *
                                                (curJ[j.toNat - 1]'hj1Lt).q <
                                              (curJ[j.toNat - 1]'hj1Lt).p *
                                                (curJ[j.toNat]'hjLt).q :=
                                          fun h => hc (vkHlr_cmpMul_eq1_iff.mpr h)
                                        unfold VkHlrSplitLe; omega
                                      have hStop :=
                                        vkHlr_insInner_stop (by omega) hjPos hJWf hJInv hLeS
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                        exact ⟨by
                                          rw [show (0 : BitVec 64).toNat = 0 from rfl]; exact hjPos,
                                          curJ, hJLen, hJWf, hJEq, hStop, hmIn⟩
                        · ftactic => exact vkHlr_loop_dec hiLt hi1
                        · ftactic =>
                            have hj0 : j.toNat = 0 := by
                              rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; omega
                            rw [hi1]
                            exact ⟨by omega, Nat.succ_le_of_lt hiLt, curJ, hJLen, hJWf,
                              hJEq, hJInv.2.1 hj0, hmIn⟩
                · ftactic =>
                    rw [hMod] at hc
                    have hiEq : i.toNat = xs.length := Nat.le_antisymm hiLe (Nat.not_lt.mp hc)
                    have hSorted : VkHlrSortedPrefix cur cur.length := by
                      rw [hCurLen, ← hiEq]; exact hCurSort
                    floop_inv
                      (inv := fun (outN, k, ()) mD =>
                        VkHlrDedupInv splPtr nPtr xs cur R outN k mD)
                      (μ := fun (_, k, ()) => xs.length - k.toNat)
                    · fjump
                      have h1N : (1 : BitVec 64).toNat = 1 := rfl
                      refine ⟨by decide, by decide, by rw [h1N]; omega, cur, hCurLen, hCurLen,
                        hCurWf,
                        ⟨fun idx hidx => by
                           simp only [List.getElem_take]; exact hCurWf idx (by simp at hidx; omega),
                         fun idx hidx => by simp at hidx; omega⟩,
                        fun idx hidx => ⟨0, by rw [h1N]; omega, by
                          have h0 : idx = 0 := by rw [h1N] at hidx; omega
                          subst h0; rfl⟩,
                        fun r hr => ⟨0, by rw [h1N]; omega, by
                          have h0 : r = 0 := by rw [h1N] at hr; omega
                          subst h0; rfl⟩,
                        by simp, fun _ _ _ => rfl, hmOut⟩
                    · rename_i mD hInvD ihD
                      rcases hInvD with ⟨hoGe, hoLe, hkLe, curD, hDLen, _, hDWf, hDMono,
                        hDEq1, hDEq2, hDLast, hDTail, hmD⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hkLt : k.toNat < xs.length := by rwa [hMod] at hc
                            have hk1 := vkHlr_bv64_inc hkLt hLen64
                            have hoDec := vkHlr_bv64_dec (by omega : 0 < outN.toNat)
                            have hAddrP : splPtr + (outN - 1) * 16#64 =
                                splPtr + BitVec.ofNat 64 (16 * (outN.toNat - 1)) := by
                              rw [show (16#64 : BitVec 64) = (16 : BitVec 64) from rfl,
                                vkHlr_bv64_mul16, hoDec]
                            have hAddrK : splPtr + k * 16#64 =
                                splPtr + BitVec.ofNat 64 (16 * k.toNat) := by
                              rw [show (16#64 : BitVec 64) = (16 : BitVec 64) from rfl,
                                vkHlr_bv64_mul16]
                            have hAddrO : splPtr + outN * 16#64 =
                                splPtr + BitVec.ofNat 64 (16 * outN.toNat) := by
                              rw [show (16#64 : BitVec 64) = (16 : BitVec 64) from rfl,
                                vkHlr_bv64_mul16]
                            have hmD'0 : (VkHlrSplitArrayAt splPtr curD ⋆
                                (cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R)) mD := by fperm hmD
                            rcases vkHlr_splitArrayAt_load hmD'0
                              (by omega : outN.toNat - 1 < curD.length) with
                              ⟨hppLt, hpqLt, lpp, lpq⟩
                            rcases vkHlr_splitArrayAt_load hmD'0
                              (by omega : k.toNat < curD.length) with ⟨hcpLt, hcqLt, lcp, lcq⟩
                            rw [← hAddrP] at lpp lpq
                            rw [← hAddrK] at lcp lcq
                            sym =>
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lpp
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lpq
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcp
                              fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcq
                              fsteps_nogrp
                              ftactic =>
                              apply wp_join_group (ts := [i64])
                                (P := fun (outN', ()) mNext =>
                                  VkHlrDedupInv splPtr nPtr xs cur R outN' (k + 1) mNext)
                              · rintro _J1 ⟨outN', ⟨⟩⟩ mNext hInvNext
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact vkHlr_loop_dec hkLt hk1
                                  · ftactic => exact hInvNext
                              · intro _J1 _hJ1
                                apply wp_call_of_spec; apply hCmp
                                dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
                                rw [vkHlr_bv64_ofNat_toNat hppLt, vkHlr_bv64_ofNat_toNat hcqLt,
                                  vkHlr_bv64_ofNat_toNat hcpLt, vkHlr_bv64_ofNat_toNat hpqLt]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hLtP : VkHlrSplitLt (curD[outN.toNat - 1]'(by omega))
                                          (curD[k.toNat]'(by omega)) := vkHlr_cmpMul_eq1_iff.mp hc
                                      have hoInc :=
                                        vkHlr_bv64_inc (by omega : outN.toNat < xs.length) hLen64
                                      let cElem := curD[k.toNat]'(by omega)
                                      obtain ⟨ok0, ok1, hmD'⟩ := vkHlr_splitArrayAt_set
                                        (by omega : outN.toNat < curD.length) cElem
                                        hcpLt hcqLt hmD'0
                                      rw [← hAddrO] at ok0 ok1 hmD'
                                      sym =>
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok0
                                        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok1
                                        fsteps_nogrp
                                        ftactic =>
                                        exact vkHlr_dedup_keep_step hoGe hoLe hkLt hDLen hCurLen
                                          hoInc hk1 hDWf hDMono hDEq1 hDEq2 hDTail hLtP
                                          (by fperm hmD')
                                  · ftactic =>
                                      have hNotLt :
                                          ¬ (curD[outN.toNat - 1]'(by omega)).p *
                                              (curD[k.toNat]'(by omega)).q <
                                            (curD[k.toNat]'(by omega)).p *
                                              (curD[outN.toNat - 1]'(by omega)).q :=
                                        fun h => hc (vkHlr_cmpMul_eq1_iff.mpr h)
                                      exact vkHlr_dedup_skip_step hoGe hoLe hkLt hDLen hCurLen hk1
                                        hCurWf hSorted hDWf hDMono hDEq1 hDEq2 hDLast hDTail
                                        hNotLt hmD
                        · ftactic =>
                            rename_i mFin hmFin
                            rw [hMod] at hc
                            have hkEq : k.toNat = xs.length :=
                              Nat.le_antisymm hkLe (Nat.not_lt.mp hc)
                            have hOutBv : BitVec.ofNat 64 outN.toNat = outN :=
                              BitVec.eq_of_toNat_eq (vkHlr_bv64_ofNat_toNat outN.isLt)
                            let ys := curD.take outN.toNat
                            have hYsLen : ys.length = outN.toNat :=
                              List.length_take_of_le (by omega)
                            have hCurYs : VkHlrSplitsRatEquiv cur ys := by
                              constructor
                              · intro idx hidx
                                obtain ⟨r, hr, heq⟩ := hDEq1 idx (by omega)
                                refine ⟨r, by omega, ?_⟩
                                simpa only [ys, List.getElem_take] using heq
                              · intro r hr
                                obtain ⟨idx, hidx, heq⟩ := hDEq2 r (by omega)
                                refine ⟨idx, by omega, ?_⟩
                                simpa only [ys, List.getElem_take] using heq
                            have hXsYs := vkHlr_ratEquiv_trans hCurEq hCurYs
                              (fun j hj => (hCurWf j hj).1)
                            have hSplitMem : (VkHlrSplitArrayAt splPtr ys ⋆
                                VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * ys.length))
                                  (xs.length - ys.length) ⋆
                                cell64 nPtr (BitVec.ofNat 64 ys.length) ⋆ R) mFin := by
                              have hDecomp : curD = ys ++ curD.drop outN.toNat :=
                                (List.take_append_drop outN.toNat curD).symm
                              have hDropLen :
                                  (curD.drop outN.toNat).length = xs.length - ys.length := by
                                simp [hDLen, hYsLen]
                              have hmA : (VkHlrSplitArrayAt splPtr curD ⋆
                                  (cell64 nPtr (BitVec.ofNat 64 ys.length) ⋆ R)) mFin := by
                                rw [hYsLen, hOutBv]; fperm hmFin
                              rw [hDecomp, vkHlr_splitArrayAt_append] at hmA
                              have hmA' :
                                  (VkHlrSplitArrayAt (splPtr + BitVec.ofNat 64 (16 * ys.length))
                                    (curD.drop outN.toNat) ⋆
                                   (VkHlrSplitArrayAt splPtr ys ⋆
                                    cell64 nPtr (BitVec.ofNat 64 ys.length) ⋆ R)) mFin := by
                                fperm hmA
                              obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hmA'
                              have hSl := vkHlr_splitArrayAt_weaken_slots (curD.drop outN.toNat) h1
                              rw [hDropLen] at hSl
                              have hmB :
                                  (VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * ys.length))
                                    (xs.length - ys.length) ⋆
                                   (VkHlrSplitArrayAt splPtr ys ⋆
                                    cell64 nPtr (BitVec.ofNat 64 ys.length) ⋆ R)) mFin :=
                                sep_iff.mpr ⟨m1, m2, hu, hdj, hSl, h2⟩
                              fperm hmB
                            exact hQ.val 1#64 mFin (Or.inl rfl)
                              ⟨fun _ => ⟨hLeMax, hAllWf⟩, fun _ => rfl⟩
                              (fun _ => ⟨ys, by omega, hDMono, hXsYs, hSplitMem⟩)
                              (fun h => absurd rfl h)

/-! ## 4. WP Proof `14`: `brep_vkhlr_split_edge_by_occluders` -/

private theorem vkHlr_splitEdge_fail_post {P : Prop} {OkM : Mem 64 → Prop}
    {splPtr nOutPtr nOut0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (rc : BitVec 64) (hRc : rc = 5#64 ∨ rc = 6#64)
    (hMem : (VkHlrSplitSlots splPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 → P ∧ OkM m') →
      (rc ≠ 1#64 → (VkHlrSplitSlots splPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m') →
      Q (rc, ()) m')) : Q (rc, ()) m' := by
  have hNe1 : rc ≠ 1#64 := by rcases hRc with rfl | rfl <;> decide
  exact hQ.val rc m' (Or.inr hRc) (fun h => absurd h hNe1) (fun _ => hMem)

private theorem vkHlr_splitEdge_one_edge {Γ : Env}
    (hCross : Γ.Has "brep_vkhlr_seg_cross_param" brepVkHlrSegCrossParamSpec)
    {edgePtr splPtr nOutPtr nOut0 : BitVec 64} {e : VkHlrProjEdgeModel}
    {cu0 cv0 cu1 cv1 : Int} {cur : List VkHlrSplitModel} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (heWf : VkHlrProjEdgeWf e)
    (hcu0 : vkHlrInCoord cu0) (hcv0 : vkHlrInCoord cv0)
    (hcu1 : vkHlrInCoord cu1) (hcv1 : vkHlrInCoord cv1)
    (hCapLt : cap < 2 ^ 59) (hLenPos : 0 < cur.length) (hLeCap : cur.length ≤ cap)
    (hm : (VkHlrSplitArrayAt splPtr cur ⋆
      VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆
      cell64 nOutPtr nOut0 ⋆ R) m)
    (hRoE : ∀ mR, R mR → VkHlrProjEdgeRoAt edgePtr e mR)
    (hRetCap : ∀ m', (VkHlrSplitSlots splPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m' → Q (5#64, ()) m')
    (kCont : Tup Val [i64] → Expr Val Cont [i64])
    (hCont : ∀ (cur' : List VkHlrSplitModel) (m' : Mem 64)
      (_hLe : cur.length ≤ cur'.length), cur'.length ≤ cap →
      (∀ (i : Nat) (hi : i < cur.length), cur'[i]'(by omega) = cur[i]'hi) →
      (∀ (i : Nat) (hi : i < cur'.length), VkHlrSplitWf (cur'[i]'hi) ∨
        ∃ (j : Nat) (hj : j < cur.length), cur'[i]'hi = cur[j]'hj) →
      (∀ sp, vkHlrSegCrossParam e cu0 cv0 cu1 cv1 = some sp →
        ∃ (j : Nat) (hj : j < cur'.length), cur'[j]'hj = sp) →
      (VkHlrSplitArrayAt splPtr cur' ⋆
        VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur'.length)) (cap - cur'.length) ⋆
        cell64 nOutPtr nOut0 ⋆ R) m' →
      wp Γ Q X (kCont (BitVec.ofNat 64 cur'.length, ())) m') :
    let cntBv := BitVec.ofNat 64 cur.length
    let capBv := BitVec.ofNat 64 cap
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _Js => Blocks.cons kCont Blocks.nil)
        fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)
              args := (Arg.var cntBv, Arg.var capBv, ()) }
            fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.group (sig := [[i64]])
                  (fun _Js1 => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                  fun Js1 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64
                        args := (Arg.var cntBv, Arg.imm (t := i64) 16, ()) }
                      fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64
                            args := (Arg.var splPtr, Arg.var p.1, ()) }
                          fun p =>
                            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                              "brep_vkhlr_seg_cross_param"
                              (Arg.var edgePtr, Arg.var (BitVec.ofInt 64 cu0),
                               Arg.var (BitVec.ofInt 64 cv0), Arg.var (BitVec.ofInt 64 cu1),
                               Arg.var (BitVec.ofInt 64 cv1), Arg.var p.1, ())
                              fun p =>
                                Expr.let_
                                  { sig := [i64, i64]
                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide)
                                    args := (Arg.var p.1, Arg.imm (t := i64) 1, ()) }
                                  fun p =>
                                    Expr.jnz (Arg.var p.1)
                                      (Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64
                                          args := (Arg.var cntBv, Arg.imm (t := i64) 1, ()) }
                                        fun p => Expr.jump Js1.1 (Arg.var p.1, ()))
                                      (Expr.jump Js1.1 (Arg.var cntBv, ())))
                (Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.sext 32 64
                    args := (Arg.imm (t := Ty.bits 32) 0, ()) }
                  fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64
                        args := (Arg.var p.1, Arg.imm (t := i64) 16, ()) }
                      fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64
                            args := (Arg.var splPtr, Arg.var p.1, ()) }
                          fun p =>
                            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                              "brep_vkhlr_seg_cross_param"
                              (Arg.var edgePtr, Arg.var (BitVec.ofInt 64 cu0),
                               Arg.var (BitVec.ofInt 64 cv0), Arg.var (BitVec.ofInt 64 cu1),
                               Arg.var (BitVec.ofInt 64 cv1), Arg.var p.1, ())
                              fun p =>
                                Expr.let_
                                  { sig := [i64, i64]
                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide)
                                    args := (Arg.var p.1, Arg.imm (t := i64) 1, ()) }
                                  fun p =>
                                    Expr.jnz (Arg.var p.1)
                                      (Expr.ret (Arg.imm (t := i64) 5, ()))
                                      (Expr.jump Js.1 (Arg.var cntBv, ())))) m := by
  dsimp only
  have hCap64 : cap < 2 ^ 64 := Nat.lt_trans hCapLt (by decide)
  have hCur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hLeCap hCap64
  have hModCur := vkHlr_bv64_ofNat_toNat hCur64
  have hModCap := vkHlr_bv64_ofNat_toNat hCap64
  have hcu0I := vkHlr_inI64_of_coord hcu0; have hcv0I := vkHlr_inI64_of_coord hcv0
  have hcu1I := vkHlr_inI64_of_coord hcu1; have hcv1I := vkHlr_inI64_of_coord hcv1
  have hcu0T := vkHlr_bv64_ofInt_toInt hcu0I; have hcv0T := vkHlr_bv64_ofInt_toInt hcv0I
  have hcu1T := vkHlr_bv64_ofInt_toInt hcu1I; have hcv1T := vkHlr_bv64_ofInt_toInt hcv1I
  let Post : Tup Val [i64] → Mem 64 → Prop := fun (cnt', ()) m' =>
    ∃ (cur' : List VkHlrSplitModel) (hLe : cur.length ≤ cur'.length),
      cnt' = BitVec.ofNat 64 cur'.length ∧
      cur'.length ≤ cap ∧
      (∀ (i : Nat) (hi : i < cur.length), cur'[i]'(Nat.lt_of_lt_of_le hi hLe) = cur[i]'hi) ∧
      (∀ (i : Nat) (hi : i < cur'.length), VkHlrSplitWf (cur'[i]'hi) ∨
        ∃ (j : Nat) (hj : j < cur.length), cur'[i]'hi = cur[j]'hj) ∧
      (∀ sp, vkHlrSegCrossParam e cu0 cv0 cu1 cv1 = some sp →
        ∃ (j : Nat) (hj : j < cur'.length), cur'[j]'hj = sp) ∧
      (VkHlrSplitArrayAt splPtr cur' ⋆
        VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur'.length)) (cap - cur'.length) ⋆
        cell64 nOutPtr nOut0 ⋆ R) m'
  apply wp_join_group (ts := [i64]) (P := Post)
  · rintro _Jp ⟨cnt', ⟨⟩⟩ m' ⟨cur', h0, rfl, h1, h2, h3, h4, h5⟩
    exact hCont cur' m' h0 h1 h2 h3 h4 h5
  · intro _Jp _hJp
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [Nat.mod_eq_of_lt hCur64, Nat.mod_eq_of_lt hCap64] at hc
          apply wp_join_group (ts := [i64]) (P := Post)
          · rintro _Jq ⟨cnt', ⟨⟩⟩ m' hP; exact _hJp (cnt', ()) m' hP
          · intro _Jq _hJq
            sym =>
              fsteps_nogrp
              ftactic =>
              have hPtr : splPtr + BitVec.ofNat 64 cur.length * (16 : BitVec 64) =
                  splPtr + BitVec.ofNat 64 (16 * cur.length) := by
                rw [vkHlr_bv64_mul16, hModCur]
              have hSplit : cap - cur.length = 1 + (cap - (cur.length + 1)) := by omega
              have hm1 : (VkHlrSplitSlot (splPtr + BitVec.ofNat 64 (16 * cur.length)) ⋆
                  (VkHlrSplitArrayAt splPtr cur ⋆
                   VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur.length) + 16#64)
                     (cap - (cur.length + 1)) ⋆ cell64 nOutPtr nOut0 ⋆ R)) m := by
                have hm' := hm; rw [hSplit, vkHlr_splitSlots_split_add] at hm'
                simp only [VkHlrSplitSlots] at hm'
                have h16 : (16 * 1 : Nat) = 16 := rfl
                rw [h16] at hm'; fperm hm'
              apply wp_call_of_spec; apply hCross
              dsimp only [vals, Arg.val, brepVkHlrSegCrossParamSpec]
              refine ⟨e, _, hPtr.symm ▸ hm1,
                fun mR hR => vkHlr_projEdgeRoAt_frame (P := VkHlrSplitArrayAt _ _ ⋆
                  VkHlrSplitSlots _ _ ⋆ cell64 _ _) (by fperm hR) hRoE,
                fun rc m' hRc _ _ hDomPost => ?_⟩
              have ⟨hIff, hSome, hNone⟩ := hDomPost
                ⟨heWf.1, heWf.2.1, heWf.2.2.2.1, heWf.2.2.2.2.1,
                 hcu0T.symm ▸ hcu0, hcv0T.symm ▸ hcv0, hcu1T.symm ▸ hcu1, hcv1T.symm ▸ hcv1⟩
              rw [hcu0T, hcv0T, hcu1T, hcv1T] at hIff hSome hNone
              sym =>
                fsteps_nogrp
                · ftactic =>
                    cases hRes : vkHlrSegCrossParam e cu0 cv0 cu1 cv1 with
                    | none =>
                        have := hIff.mp hc; rw [hRes] at this; exact absurd this (by decide)
                    | some sp =>
                        have ⟨_, hmSp⟩ := hSome sp hRes
                        rw [hPtr] at hmSp
                        have hAdd1 : BitVec.ofNat 64 cur.length + 1#64 =
                            BitVec.ofNat 64 (cur ++ [sp]).length := by
                          rw [List.length_append, List.length_singleton,
                            show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                            vkHlr_bv64_ofNat_add]
                        have hPtrNext : splPtr + BitVec.ofNat 64 (16 * cur.length) + 16#64 =
                            splPtr + BitVec.ofNat 64 (16 * (cur ++ [sp]).length) := by
                          rw [List.length_append, List.length_singleton, BitVec.add_assoc,
                            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
                            vkHlr_bv64_ofNat_add, ← Nat.mul_succ]
                        have hmNext : (VkHlrSplitArrayAt splPtr (cur ++ [sp]) ⋆
                            VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * (cur ++ [sp]).length))
                              (cap - (cur ++ [sp]).length) ⋆ cell64 nOutPtr nOut0 ⋆ R) m' := by
                          rw [vkHlr_splitArrayAt_append]; simp only [VkHlrSplitArrayAt]
                          rw [← hPtrNext, List.length_append, List.length_singleton]; fperm hmSp
                        refine ⟨cur ++ [sp], by simp, hAdd1, by simp; omega, ?_, ?_, ?_, hmNext⟩
                        · intro i hi; exact List.getElem_append_left hi
                        · intro i hi
                          by_cases hlt : i < cur.length
                          · exact Or.inr ⟨i, hlt, List.getElem_append_left hlt⟩
                          · have hiE : i = cur.length := by simp at hi; omega
                            left; subst hiE
                            have hG : (cur ++ [sp])[cur.length]'hi = sp := by simp
                            rw [hG]; exact (vkHlr_segCrossParam_wf heWf hcu0 hcv0 hcu1 hcv1 hRes).1
                        · intro sp' hsp'; rw [hRes] at hsp'; injection hsp' with hEq; subst hEq
                          exact ⟨cur.length, by simp, by simp⟩
                · ftactic =>
                    cases hRes : vkHlrSegCrossParam e cu0 cv0 cu1 cv1 with
                    | some sp =>
                        exact False.elim (hc (hIff.mpr (by rw [hRes]; rfl)))
                    | none =>
                        have ⟨_, hmEq⟩ := hNone hRes; subst hmEq
                        refine ⟨cur, Nat.le_refl _, rfl, hLeCap, fun _ _ => rfl,
                          fun i hi => Or.inr ⟨i, hi, rfl⟩,
                          (fun _ h => by rw [hRes] at h; cases h), hm⟩
      · ftactic =>
          rw [Nat.mod_eq_of_lt hCur64, Nat.mod_eq_of_lt hCap64] at hc
          have hFull : cur.length = cap := Nat.le_antisymm hLeCap (Nat.not_lt.mp hc)
          have hSub0 : cap - cur.length = 0 := by omega
          have hmSl0 : (VkHlrSplitSlot splPtr ⋆
              (VkHlrSplitArrayAt (splPtr + 16#64) cur.tail ⋆ cell64 nOutPtr nOut0 ⋆ R)) m := by
            match cur, hLenPos, hm with
            | c0 :: cs, _, hmC =>
              rw [hSub0] at hmC; simp only [VkHlrSplitSlots, VkHlrSplitArrayAt] at hmC
              have hmC' : (VkHlrSplitAt splPtr c0 ⋆
                  (VkHlrSplitArrayAt (splPtr + 16#64) cs ⋆ cell64 nOutPtr nOut0 ⋆ R)) m := by
                fperm hmC
              obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hmC'
              exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_splitAt_weaken_slot h1, h2⟩
          have hPtr0 : splPtr + (0#64 : BitVec 64) * (16 : BitVec 64) = splPtr := by simp
          apply wp_call_of_spec; apply hCross
          dsimp only [vals, Arg.val, brepVkHlrSegCrossParamSpec]
          refine ⟨e, _, hPtr0.symm ▸ hmSl0,
            fun mR hR => vkHlr_projEdgeRoAt_frame
              (P := VkHlrSplitArrayAt _ _ ⋆ cell64 _ _) (by fperm hR) hRoE,
            fun rc m' hRc _ _ hDomPost => ?_⟩
          have ⟨hIff, hSome, hNone⟩ := hDomPost
            ⟨heWf.1, heWf.2.1, heWf.2.2.2.1, heWf.2.2.2.2.1,
             hcu0T.symm ▸ hcu0, hcv0T.symm ▸ hcv0, hcu1T.symm ▸ hcu1, hcv1T.symm ▸ hcv1⟩
          rw [hcu0T, hcv0T, hcu1T, hcv1T] at hIff hSome hNone
          sym =>
            fsteps_nogrp
            · ftactic =>
                cases hRes : vkHlrSegCrossParam e cu0 cv0 cu1 cv1 with
                | none =>
                    have := hIff.mp hc; rw [hRes] at this; exact absurd this (by decide)
                | some sp =>
                    have ⟨_, hmSp⟩ := hSome sp hRes
                    rw [hPtr0] at hmSp
                    have hmSlots : (VkHlrSplitSlots splPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m' := by
                      have hTailLen : cur.tail.length = cap - 1 := by simp [hFull]
                      have hCapSucc : cap = 1 + cur.tail.length := by omega
                      rw [hCapSucc, vkHlr_splitSlots_split_add]
                      simp only [VkHlrSplitSlots]
                      have h16 : (16 * 1 : Nat) = 16 := rfl
                      rw [h16]
                      obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hmSp
                      have h2' : (VkHlrSplitArrayAt (splPtr + 16#64) cur.tail ⋆
                          (cell64 nOutPtr nOut0 ⋆ R)) m2 := by fperm h2
                      obtain ⟨m3, m4, hu2, hdj2, h3, h4⟩ := sep_iff.mp h2'
                      have hmA : (VkHlrSplitSlot splPtr ⋆
                          (VkHlrSplitSlots (splPtr + 16#64) cur.tail.length ⋆
                           (cell64 nOutPtr nOut0 ⋆ R))) m' :=
                        sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_splitAt_weaken_slot h1,
                          sep_iff.mpr ⟨m3, m4, hu2, hdj2,
                            vkHlr_splitArrayAt_weaken_slots cur.tail h3, h4⟩⟩
                      fperm hmA
                    exact hmSlots
            · ftactic =>
                cases hRes : vkHlrSegCrossParam e cu0 cv0 cu1 cv1 with
                | some sp =>
                    exact False.elim (hc (hIff.mpr (by rw [hRes]; rfl)))
                | none =>
                    have ⟨_, hmEq⟩ := hNone hRes; subst hmEq
                    refine ⟨cur, Nat.le_refl _, rfl, hLeCap, fun _ _ => rfl,
                      fun i hi => Or.inr ⟨i, hi, rfl⟩,
                      (fun _ h => by rw [hRes] at h; cases h), hm⟩

private theorem vkHlr_wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a p : BitVec 64} {k : Expr Val Cont rs}
    (ha : a = p) (hok : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (Expr.store (Arg.imm (t := i64) v) (Arg.var a) k) m := by
  subst ha; exact ⟨hok, hk⟩

/-- 14. WP proof for `brep_vkhlr_split_edge_by_occluders`. -/
public theorem brep_vkhlr_split_edge_by_occluders_wp (Γ : Env)
    (hCross : Γ.Has "brep_vkhlr_seg_cross_param" brepVkHlrSegCrossParamSpec)
    (hSort : Γ.Has "brep_vkhlr_sort_splits" brepVkHlrSortSplitsSpec) :
    ∀ xs m Q X, brepVkHlrSplitEdgeByOccludersSpec xs m Q X →
      Func.wp Γ brep_vkhlr_split_edge_by_occluders.body xs m Q X := by
  dsimp only [brep_vkhlr_split_edge_by_occluders]
  rintro ⟨edgePtr, trisPtr, nTrisBv, splPtr, capBv, nOutPtr, ⟨⟩⟩ m Q X
    ⟨e, tris, nOut0, R, rfl, hCapLt, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoE := vkHlr_projEdgeRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoT := vkHlr_projTriRoArrayAt_frame hm (fun mR h => (hRoR mR h).2)
  have hTLt : tris.length < 2 ^ 64 := Nat.lt_trans hRoT.1 (by decide)
  have hModT := Nat.mod_eq_of_lt hTLt
  have hMaxN : (0x03FFFFFF : BitVec 64).toNat = vkHlrMaxCount := rfl
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  rcases hRoE with ⟨hu0I, hv0I, hz0I, hu1I, hv1I, hz1I, _, _, lu0, lv0, lz0, lu1, lv1, lz1, _, _⟩
  dsimp only [Func.wp, brep_vkhlr_split_edge_by_occluders_body]
  sym =>
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu1
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv1
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
    fsteps_nogrp
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 5#64 (Or.inl rfl) hm hQ
    · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hm hQ
    ftactic =>
    rename_i hu0B hv0B hz0B hu1B hv1B hz1B hTMaxBv hCapGe2Bv
    have heWf : VkHlrProjEdgeWf e :=
      ⟨vkHlr_bv64_coord_ok hu0I hu0B, vkHlr_bv64_coord_ok hv0I hv0B, vkHlr_bv64_coord_ok hz0I hz0B,
       vkHlr_bv64_coord_ok hu1I hu1B, vkHlr_bv64_coord_ok hv1I hv1B, vkHlr_bv64_coord_ok hz1I hz1B⟩
    have hTLeMax : tris.length ≤ vkHlrMaxCount := by
      rw [hMaxN, hModT] at hTMaxBv; exact Nat.not_lt.mp hTMaxBv
    have hCapGe2 : 2 ≤ capBv.toNat := by
      rw [show (2 : BitVec 64).toNat = 2 from rfl] at hCapGe2Bv; exact Nat.not_lt.mp hCapGe2Bv
    have hCapLeMax : capBv.toNat ≤ vkHlrMaxCount := by
      rw [hMaxN] at hc; exact Nat.not_lt.mp hc
    have hSplit2 : capBv.toNat = 2 + (capBv.toNat - 2) := by omega
    have hm2Split : (VkHlrSplitSlot splPtr ⋆ VkHlrSplitSlot (splPtr + 16#64) ⋆
        VkHlrSplitSlots (splPtr + 32#64) (capBv.toNat - 2) ⋆ cell64 nOutPtr nOut0 ⋆ R) m := by
      have hm' := hm; rw [hSplit2, vkHlr_splitSlots_split_add] at hm'
      simp only [VkHlrSplitSlots] at hm'
      have h32 : BitVec.ofNat 64 (16 * 2) = 32#64 := rfl
      rw [h32] at hm'; fperm hm'
    obtain ⟨ok0, ok1, hmS0⟩ := vkHlr_store_splitSlot ⟨0, 1⟩ (by decide) (by decide)
      (by show (VkHlrSplitSlot splPtr ⋆ _) m; fperm hm2Split)
    let mS0 := storeMem (storeMem m i64 splPtr (BitVec.ofNat 64 0)) i64 (splPtr + 8#64)
      (BitVec.ofNat 64 1)
    obtain ⟨ok2, ok3, hmS1⟩ := vkHlr_store_splitSlot ⟨1, 1⟩ (by decide) (by decide)
      (by show (VkHlrSplitSlot (splPtr + 16#64) ⋆ _) mS0; fperm hmS0)
    let mS1 := storeMem (storeMem mS0 i64 (splPtr + 16#64) (BitVec.ofNat 64 1)) i64
      (splPtr + 16#64 + 8#64) (BitVec.ofNat 64 1)
    have hmInit : (VkHlrSplitArrayAt splPtr [⟨0, 1⟩, ⟨1, 1⟩] ⋆
        VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * 2)) (capBv.toNat - 2) ⋆
        cell64 nOutPtr nOut0 ⋆ R) mS1 := by
      simp only [VkHlrSplitArrayAt]
      have h32 : BitVec.ofNat 64 (16 * 2) = 32#64 := rfl
      rw [h32]; fperm hmS1
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_imm (by simp) ok0
      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_imm (by simp) ok1
      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_imm (by simp) ok2
      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_imm (by simp) ok3
      fsteps_nogrp
      ftactic =>
      floop_inv
        (inv := fun (cnt, j, ()) ml =>
          j.toNat ≤ tris.length ∧
          (∀ (r : Nat) (hr : r < tris.length), r < j.toNat → VkHlrProjTriWf (tris[r]'hr)) ∧
          ∃ (cur : List VkHlrSplitModel) (hCur2 : 2 ≤ cur.length),
            cnt = BitVec.ofNat 64 cur.length ∧
            cur.length ≤ capBv.toNat ∧
            cur[0]'(by omega) = ⟨0, 1⟩ ∧ cur[1]'(by omega) = ⟨1, 1⟩ ∧
            (∀ (k : Nat) (hk : k < cur.length), VkHlrSplitWf (cur[k]'hk)) ∧
            (∀ (r : Nat) (hr : r < tris.length), r < j.toNat →
              let t := tris[r]'hr
              (∀ sp, vkHlrSegCrossParam e t.ua t.va t.ub t.vb = some sp →
                ∃ (k : Nat) (hk : k < cur.length), cur[k]'hk = sp) ∧
              (∀ sp, vkHlrSegCrossParam e t.ub t.vb t.uc t.vc = some sp →
                ∃ (k : Nat) (hk : k < cur.length), cur[k]'hk = sp) ∧
              (∀ sp, vkHlrSegCrossParam e t.uc t.vc t.ua t.va = some sp →
                ∃ (k : Nat) (hk : k < cur.length), cur[k]'hk = sp)) ∧
            (VkHlrSplitArrayAt splPtr cur ⋆
             VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur.length))
               (capBv.toNat - cur.length) ⋆ cell64 nOutPtr nOut0 ⋆ R) ml)
        (μ := fun (_, j, ()) => tris.length - j.toNat)
      · fjump
        refine ⟨Nat.zero_le _, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr),
          [⟨0, 1⟩, ⟨1, 1⟩], Nat.le_refl _, rfl, hCapGe2, rfl, rfl, ?_,
          fun _ _ hr => False.elim (Nat.not_lt_zero _ hr), hmInit⟩
        intro k hk
        match k, hk with
        | 0, _ => dsimp only [List.getElem_cons_zero]; exact ⟨by decide, by decide, by decide⟩
        | 1, _ =>
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by decide, by decide, by decide⟩
      · rename_i ml ih hjLe hPrevWf cur hCur2 hCntEq hCurCap hC0 hC1 hCurWf hPrevCross hmL
        subst hCntEq
        have hWeakFail : (VkHlrSplitSlots splPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) ml := by
          have hmL' : (VkHlrSplitArrayAt splPtr cur ⋆
              VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur.length))
                (capBv.toNat - cur.length) ⋆ (cell64 nOutPtr nOut0 ⋆ R)) ml := by fperm hmL
          have h := vkHlr_splitArrayAt_weaken_frame (R := cell64 nOutPtr nOut0 ⋆ R) hmL'
          rw [Nat.add_sub_cancel' hCurCap] at h; fperm h
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hjLt : j.toNat < tris.length := by rwa [hModT] at hc
              have hj1 := vkHlr_bv64_inc hjLt hTLt
              have hRoT' := vkHlr_projTriRoArrayAt_frame
                (P := VkHlrSplitArrayAt _ _ ⋆ VkHlrSplitSlots _ _ ⋆ cell64 _ _)
                (by fperm hmL) (fun mR h => (hRoR mR h).2)
              have hTi := hRoT'.2 j.toNat hjLt
              rw [← vkHlr_bv64_mul96] at hTi
              rcases hTi with ⟨huaI, hvaI, hzaI, hubI, hvbI, hzbI, hucI, hvcI, hzcI, ha2I, _, _,
                lua, lva, lza, lub, lvb, lzb, luc, lvc, lzc, la2, _, _⟩
              sym =>
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lua
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lva
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lza
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lub
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvb
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lzb
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luc
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvc
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lzc
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 la2
                fsteps_nogrp
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                · ftactic => exact vkHlr_splitEdge_fail_post 6#64 (Or.inr rfl) hWeakFail hQ
                ftactic =>
                rename_i huaB hvaB hzaB hubB hvbB hzbB hucB hvcB hzcB ha2GtBv
                have hua := vkHlr_bv64_coord_ok huaI huaB; have hva := vkHlr_bv64_coord_ok hvaI hvaB
                have hza := vkHlr_bv64_coord_ok hzaI hzaB; have hub := vkHlr_bv64_coord_ok hubI hubB
                have hvb := vkHlr_bv64_coord_ok hvbI hvbB; have hzb := vkHlr_bv64_coord_ok hzbI hzbB
                have huc := vkHlr_bv64_coord_ok hucI hucB; have hvc := vkHlr_bv64_coord_ok hvcI hvcB
                have hzc := vkHlr_bv64_coord_ok hzcI hzcB
                have hCalcI :=
                  vkHlr_inI64_of_bound (vkHlr_orient2d_bound hua hva hub hvb huc hvc) (by decide)
                have ha2Pos : 0 < (tris[j.toNat]'hjLt).area2 :=
                  (vkHlr_bv64_ofInt_sle_false_iff ha2I h0I).mp ha2GtBv
                have ha2Eq : (tris[j.toNat]'hjLt).area2 = (tris[j.toNat]'hjLt).calcArea2 := by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                  exact (vkHlr_bv64_ofInt_eq_iff ha2I hCalcI).mp hc
                have hTriWfI : VkHlrProjTriWf (tris[j.toNat]'hjLt) :=
                  ⟨hua, hva, hza, hub, hvb, hzb, huc, hvc, hzc, ha2Eq, ha2Pos⟩
                have hCapBvEq : BitVec.ofNat 64 capBv.toNat = capBv :=
                  BitVec.eq_of_toNat_eq (vkHlr_bv64_ofNat_toNat capBv.isLt)
                rw [← hCapBvEq]
                dsimp only
                apply vkHlr_splitEdge_one_edge hCross heWf hua hva hub hvb hCapLt (by omega) hCurCap
                  hmL (fun mR h => (hRoR mR h).1)
                  (fun m' hM => vkHlr_splitEdge_fail_post 5#64 (Or.inl rfl) hM hQ)
                intro cur1 m1 hL01 hL1Cap hExt1 hWf1 hCr1 hm1
                dsimp only
                apply vkHlr_splitEdge_one_edge hCross heWf hub hvb huc hvc hCapLt (by omega) hL1Cap
                  hm1 (fun mR h => (hRoR mR h).1)
                  (fun m' hM => vkHlr_splitEdge_fail_post 5#64 (Or.inl rfl) hM hQ)
                intro cur2 m2 hL12 hL2Cap hExt2 hWf2 hCr2 hm2
                dsimp only
                apply vkHlr_splitEdge_one_edge hCross heWf huc hvc hua hva hCapLt (by omega) hL2Cap
                  hm2 (fun mR h => (hRoR mR h).1)
                  (fun m' hM => vkHlr_splitEdge_fail_post 5#64 (Or.inl rfl) hM hQ)
                intro cur3 m3 hL23 hL3Cap hExt3 hWf3 hCr3 hm3
                have hWfCur1 : ∀ k (hk : k < cur1.length), VkHlrSplitWf (cur1[k]'hk) := fun k hk =>
                  (hWf1 k hk).elim id (fun ⟨r, hr, hEq⟩ => hEq ▸ hCurWf r hr)
                have hWfCur2 : ∀ k (hk : k < cur2.length), VkHlrSplitWf (cur2[k]'hk) := fun k hk =>
                  (hWf2 k hk).elim id (fun ⟨r, hr, hEq⟩ => hEq ▸ hWfCur1 r hr)
                have hWfCur3 : ∀ k (hk : k < cur3.length), VkHlrSplitWf (cur3[k]'hk) := fun k hk =>
                  (hWf3 k hk).elim id (fun ⟨r, hr, hEq⟩ => hEq ▸ hWfCur2 r hr)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact vkHlr_loop_dec hjLt hj1
                  · ftactic =>
                      rw [hj1]
                      refine ⟨Nat.succ_le_of_lt hjLt, fun r hr hlt => ?_, cur3, by omega, rfl,
                        hL3Cap,
                        by rw [hExt3 0 (by omega), hExt2 0 (by omega), hExt1 0 (by omega), hC0],
                        by rw [hExt3 1 (by omega), hExt2 1 (by omega), hExt1 1 (by omega), hC1],
                        hWfCur3, ?_, hm3⟩
                      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                        · exact hTriWfI
                        · exact hPrevWf r hr hlt'
                      · intro r hr hlt
                        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                        · refine ⟨fun sp hsp => ?_, fun sp hsp => ?_, hCr3⟩
                          · obtain ⟨k, hk, hEq⟩ := hCr1 sp hsp
                            exact ⟨k, by omega, by rw [hExt3 k (by omega), hExt2 k hk, hEq]⟩
                          · obtain ⟨k, hk, hEq⟩ := hCr2 sp hsp
                            exact ⟨k, by omega, by rw [hExt3 k hk, hEq]⟩
                        · have ⟨p1, p2, p3⟩ := hPrevCross r hr hlt'
                          refine ⟨fun sp hsp => ?_, fun sp hsp => ?_, fun sp hsp => ?_⟩
                          · obtain ⟨k, hk, hEq⟩ := p1 sp hsp
                            exact ⟨k, by omega,
                              by rw [hExt3 k (by omega), hExt2 k (by omega), hExt1 k hk, hEq]⟩
                          · obtain ⟨k, hk, hEq⟩ := p2 sp hsp
                            exact ⟨k, by omega,
                              by rw [hExt3 k (by omega), hExt2 k (by omega), hExt1 k hk, hEq]⟩
                          · obtain ⟨k, hk, hEq⟩ := p3 sp hsp
                            exact ⟨k, by omega,
                              by rw [hExt3 k (by omega), hExt2 k (by omega), hExt1 k hk, hEq]⟩
          · ftactic =>
              rename_i hmN _
              rw [hModT] at hc
              have hjEq : j.toNat = tris.length := Nat.le_antisymm hjLe (Nat.not_lt.mp hc)
              have hAllTriWf : ∀ r (hr : r < tris.length), VkHlrProjTriWf (tris[r]'hr) :=
                fun r hr => hPrevWf r hr (hjEq ▸ hr)
              apply wp_call_of_spec; apply hSort
              dsimp only [vals, Arg.val, brepVkHlrSortSplitsSpec]
              refine ⟨cur, VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * cur.length))
                  (capBv.toNat - cur.length) ⋆ R,
                Nat.lt_of_le_of_lt hCurCap hCapLt, by fperm hmN,
                fun rcS mS hRcS hIffS hOkS hFailS => ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                obtain ⟨ys, hYsLe, hYsMono, hYsEq, hmYs⟩ := hOkS hc
                have hCovUnit : VkHlrSplitsCoverUnit ys :=
                  vkHlr_splitsCoverUnit_of_ratEquiv
                    ⟨0, by omega, by rw [hC0], by rw [hC0]; decide⟩
                    ⟨1, by omega, by rw [hC1], by rw [hC1]; decide⟩
                    hYsMono hYsEq
                have hCovCross : VkHlrSplitsCoverCrossings e tris ys := by
                  intro r hr
                  have ⟨p1, p2, p3⟩ := hPrevCross r hr (hjEq ▸ hr)
                  refine ⟨fun sp hsp => ?_, fun sp hsp => ?_, fun sp hsp => ?_⟩
                  · obtain ⟨k, hk, hEq⟩ := p1 sp hsp
                    obtain ⟨q, hq, hRat⟩ := hYsEq.1 k hk
                    exact ⟨q, hq, hEq ▸ hRat⟩
                  · obtain ⟨k, hk, hEq⟩ := p2 sp hsp
                    obtain ⟨q, hq, hRat⟩ := hYsEq.1 k hk
                    exact ⟨q, hq, hEq ▸ hRat⟩
                  · obtain ⟨k, hk, hEq⟩ := p3 sp hsp
                    obtain ⟨q, hq, hRat⟩ := hYsEq.1 k hk
                    exact ⟨q, hq, hEq ▸ hRat⟩
                have hmOut : (VkHlrSplitArrayAt splPtr ys ⋆
                    VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * ys.length))
                      (capBv.toNat - ys.length) ⋆
                    cell64 nOutPtr (BitVec.ofNat 64 ys.length) ⋆ R) mS := by
                  have hSubSplit : capBv.toNat - ys.length =
                      (cur.length - ys.length) + (capBv.toNat - cur.length) := by omega
                  rw [hSubSplit, vkHlr_splitSlots_split_add]
                  have hPtrAdd : splPtr + BitVec.ofNat 64 (16 * ys.length) +
                      BitVec.ofNat 64 (16 * (cur.length - ys.length)) =
                      splPtr + BitVec.ofNat 64 (16 * cur.length) := by
                    rw [BitVec.add_assoc, vkHlr_bv64_ofNat_add, ← Nat.mul_add,
                      Nat.add_sub_cancel' hYsLe]
                  rw [hPtrAdd]; fperm hmYs
                exact hQ.val 1#64 mS (Or.inl rfl)
                  (fun _ => ⟨heWf, hTLeMax, hCapGe2, hCapLeMax, hAllTriWf,
                    ys, Nat.le_trans hYsLe hCurCap, hCovUnit, hCovCross, hmOut⟩)
                  (fun h => absurd rfl h)

/-! ## 5. WP Proof `15`: `brep_vkhlr_ray_hits_tri_front` -/

private theorem vkHlr_fail6_ray_v {P : Prop} {b : Bool} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc, (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) → (rc = 6#64 ↔ ¬ P) →
      (P → (rc = 1#64 ↔ b = true) ∧ (rc = 0#64 ↔ b = false)) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr (Or.inr rfl)) ⟨fun _ => hN, fun _ => rfl⟩ (fun h => False.elim (hN h))

/-- 15. WP proof for `brep_vkhlr_ray_hits_tri_front`. -/
public theorem brep_vkhlr_ray_hits_tri_front_wp (Γ : Env)
    (hSign : Γ.Has "brep_vkhlr_sign_lin2" brepVkHlrSignLin2Spec) :
    ∀ xs m Q X, brepVkHlrRayHitsTriFrontSpec xs m Q X →
      Func.wp Γ brep_vkhlr_ray_hits_tri_front.body xs m Q X := by
  dsimp only [brep_vkhlr_ray_hits_tri_front]
  rintro ⟨edgePtr, pBv, qBv, triPtr, ⟨⟩⟩ m Q X ⟨e, tri, hRoE, hRoT, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hMaxDenN : (4611686018427387904 : BitVec 64).toNat = vkHlrMaxDen := rfl
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_ray_hits_tri_front_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_ray_v (fun h => by have := h.2.2.1; subst hc; simp at this) hQ
    · ftactic =>
        rw [hMaxDenN] at hc
        exact vkHlr_fail6_ray_v (fun h => by have := h.2.2.2.1; omega) hQ
    · ftactic => exact vkHlr_fail6_ray_v (fun h => by have := h.2.2.2.2; omega) hQ
    ftactic =>
    rename_i hne0 hqLeBv
    have hParam : VkHlrRayParamWf pBv.toNat qBv.toNat := by
      have hqPos : 1 ≤ qBv.toNat := Nat.pos_of_ne_zero fun h => hne0 (BitVec.eq_of_toNat_eq h)
      have hqLe : qBv.toNat ≤ vkHlrMaxDen := by rw [hMaxDenN] at hqLeBv; exact Nat.not_lt.mp hqLeBv
      have hpLe : pBv.toNat ≤ qBv.toNat := Nat.not_lt.mp hc
      exact ⟨hqPos, hqLe, hpLe⟩
    rcases hRoE with ⟨hu0I, hv0I, hz0I, hu1I, hv1I, hz1I, _, _, lu0, lv0, lz0, lu1, lv1, lz1, _, _⟩
    rcases hRoT with ⟨huaI, hvaI, hzaI, hubI, hvbI, hzbI, hucI, hvcI, hzcI, ha2I, _, _,
      lua, lva, lza, lub, lvb, lzb, luc, lvc, lzc, la2, _, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu1
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv1
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hu0I hc h.1.1) hQ
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hv0I hc h.1.2.1) hQ
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hz0I hc h.1.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hu1I hc h.1.2.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hv1I hc h.1.2.2.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hz1I hc h.1.2.2.2.2.2) hQ
      ftactic =>
      rename_i hu0B hv0B hz0B hu1B hv1B
      have heWf : VkHlrProjEdgeWf e :=
        ⟨vkHlr_bv64_coord_ok hu0I hu0B, vkHlr_bv64_coord_ok hv0I hv0B,
         vkHlr_bv64_coord_ok hz0I hz0B, vkHlr_bv64_coord_ok hu1I hu1B,
         vkHlr_bv64_coord_ok hv1I hv1B, vkHlr_bv64_coord_ok hz1I hc⟩
      sym =>
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lua
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lva
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lza
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lub
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvb
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lzb
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luc
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvc
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lzc
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 la2
        fsteps_nogrp
        · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail huaI hc h.2.1.1) hQ
        · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hvaI hc h.2.1.2.1) hQ
        · ftactic => exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hzaI hc h.2.1.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hubI hc h.2.1.2.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hvbI hc h.2.1.2.2.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hzbI hc h.2.1.2.2.2.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v (fun h => vkHlr_bv64_coord_fail hucI hc h.2.1.2.2.2.2.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v
              (fun h => vkHlr_bv64_coord_fail hvcI hc h.2.1.2.2.2.2.2.2.2.1) hQ
        · ftactic =>
            exact vkHlr_fail6_ray_v
              (fun h => vkHlr_bv64_coord_fail hzcI hc h.2.1.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ray_v (fun h => by
            have := (vkHlr_bv64_ofInt_sle_true_iff ha2I h0I).mp hc
            have := h.2.1.2.2.2.2.2.2.2.2.2.2; omega) hQ
        · ftactic =>
            rename_i huaB hvaB hzaB hubB hvbB hzbB hucB hvcB hzcB _
            have hua := vkHlr_bv64_coord_ok huaI huaB; have hva := vkHlr_bv64_coord_ok hvaI hvaB
            have hub := vkHlr_bv64_coord_ok hubI hubB; have hvb := vkHlr_bv64_coord_ok hvbI hvbB
            have huc := vkHlr_bv64_coord_ok hucI hucB; have hvc := vkHlr_bv64_coord_ok hvcI hvcB
            have hCalcI :=
              vkHlr_inI64_of_bound (vkHlr_orient2d_bound hua hva hub hvb huc hvc) (by decide)
            simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
            exact vkHlr_fail6_ray_v (fun h => hc ((vkHlr_bv64_ofInt_eq_iff ha2I hCalcI).mpr
              h.2.1.2.2.2.2.2.2.2.2.2.1)) hQ
        ftactic =>
        rename_i huaB hvaB hzaB hubB hvbB hzbB hucB hvcB hzcB hA2GtBv
        have hua := vkHlr_bv64_coord_ok huaI huaB; have hva := vkHlr_bv64_coord_ok hvaI hvaB
        have hza := vkHlr_bv64_coord_ok hzaI hzaB; have hub := vkHlr_bv64_coord_ok hubI hubB
        have hvb := vkHlr_bv64_coord_ok hvbI hvbB; have hzb := vkHlr_bv64_coord_ok hzbI hzbB
        have huc := vkHlr_bv64_coord_ok hucI hucB; have hvc := vkHlr_bv64_coord_ok hvcI hvcB
        have hzc := vkHlr_bv64_coord_ok hzcI hzcB
        have hCalcI :=
          vkHlr_inI64_of_bound (vkHlr_orient2d_bound hua hva hub hvb huc hvc) (by decide)
        have hA2Pos : 0 < tri.area2 := (vkHlr_bv64_ofInt_sle_false_iff ha2I h0I).mp hA2GtBv
        have hA2Eq : tri.area2 = tri.calcArea2 := by
          simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
          exact (vkHlr_bv64_ofInt_eq_iff ha2I hCalcI).mp hc
        have hTriWf : VkHlrProjTriWf tri :=
          ⟨hua, hva, hza, hub, hvb, hzb, huc, hvc, hzc, hA2Eq, hA2Pos⟩
        have hAllOk : VkHlrProjEdgeWf e ∧ VkHlrProjTriWf tri ∧
            VkHlrRayParamWf pBv.toNat qBv.toNat := ⟨heWf, hTriWf, hParam⟩
        have hSubToNat : (qBv - pBv).toNat = qBv.toNat - pBv.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hParam.2.2)]
        let w00 := (tri.uc - tri.ub) * (e.v0 - tri.vb) - (tri.vc - tri.vb) * (e.u0 - tri.ub)
        let w01 := (tri.uc - tri.ub) * (e.v1 - tri.vb) - (tri.vc - tri.vb) * (e.u1 - tri.ub)
        let w10 := (tri.ua - tri.uc) * (e.v0 - tri.vc) - (tri.va - tri.vc) * (e.u0 - tri.uc)
        let w11 := (tri.ua - tri.uc) * (e.v1 - tri.vc) - (tri.va - tri.vc) * (e.u1 - tri.uc)
        let w20 := (tri.ub - tri.ua) * (e.v0 - tri.va) - (tri.vb - tri.va) * (e.u0 - tri.ua)
        let w21 := (tri.ub - tri.ua) * (e.v1 - tri.va) - (tri.vb - tri.va) * (e.u1 - tri.ua)
        have hw00B := vkHlr_orient2d_bound hub hvb huc hvc heWf.1 heWf.2.1
        have hw01B := vkHlr_orient2d_bound hub hvb huc hvc heWf.2.2.2.1 heWf.2.2.2.2.1
        have hw10B := vkHlr_orient2d_bound huc hvc hua hva heWf.1 heWf.2.1
        have hw11B := vkHlr_orient2d_bound huc hvc hua hva heWf.2.2.2.1 heWf.2.2.2.2.1
        have hw20B := vkHlr_orient2d_bound hua hva hub hvb heWf.1 heWf.2.1
        have hw21B := vkHlr_orient2d_bound hua hva hub hvb heWf.2.2.2.1 heWf.2.2.2.2.1
        dsimp only [vkHlrOrient2d] at hw00B hw01B hw10B hw11B hw20B hw21B
        have hGtMin : ∀ v : Int, -(2 ^ 62 : Int) ≤ v ∧ v ≤ 2 ^ 62 →
            -(2 ^ 63 : Int) < (BitVec.ofInt 64 v).toInt := fun v hv => by
          rw [vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hv (by decide))]; omega
        apply wp_call_of_spec; apply hSign
        dsimp only [vals, Arg.val, brepVkHlrSignLin2Spec]
        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]
        refine ⟨hGtMin w00 ⟨by omega, by omega⟩, hGtMin w01 ⟨by omega, by omega⟩, ?_⟩
        rw [vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw00B (by decide)),
          vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw01B (by decide)), hSubToNat]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hs0 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w00 pBv.toNat w01 = 0 := by
                have h := congrArg BitVec.toNat hc
                rw [vkHlr_bv64_ofNat_toNat (by
                  unfold vkHlrSignLin2; dsimp only; split <;> (try split) <;> decide)] at h
                exact h
              have hF : vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = false := by
                unfold vkHlrRayHitsTriFront; dsimp only
                split
                · rfl
                · next h => exact False.elim (h (Or.inl hs0))
              exact hQ.val 0#64 (Or.inl rfl)
                ⟨fun h => absurd h (by decide), fun h => False.elim (h hAllOk)⟩
                (fun _ => ⟨⟨fun h => absurd h (by decide),
                  fun h => by rw [hF] at h; exact absurd h (by decide)⟩,
                  ⟨fun _ => hF, fun _ => rfl⟩⟩)
          ftactic =>
          have hs0 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w00 pBv.toNat w01 ≠ 0 :=
            fun h => hc (by rw [h]; rfl)
          apply wp_call_of_spec; apply hSign
          dsimp only [vals, Arg.val, brepVkHlrSignLin2Spec]
          simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]
          refine ⟨hGtMin w10 ⟨by omega, by omega⟩, hGtMin w11 ⟨by omega, by omega⟩, ?_⟩
          rw [vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw10B (by decide)),
            vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw11B (by decide)), hSubToNat]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hs1 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w10 pBv.toNat w11 = 0 := by
                  have h := congrArg BitVec.toNat hc
                  rw [vkHlr_bv64_ofNat_toNat (by
                    unfold vkHlrSignLin2; dsimp only; split <;> (try split) <;> decide)] at h
                  exact h
                have hF : vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = false := by
                  unfold vkHlrRayHitsTriFront; dsimp only
                  split
                  · rfl
                  · next h => exact False.elim (h (Or.inr (Or.inl hs1)))
                exact hQ.val 0#64 (Or.inl rfl)
                  ⟨fun h => absurd h (by decide), fun h => False.elim (h hAllOk)⟩
                  (fun _ => ⟨⟨fun h => absurd h (by decide),
                    fun h => by rw [hF] at h; exact absurd h (by decide)⟩,
                    ⟨fun _ => hF, fun _ => rfl⟩⟩)
            ftactic =>
            have hs1 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w10 pBv.toNat w11 ≠ 0 :=
              fun h => hc (by rw [h]; rfl)
            apply wp_call_of_spec; apply hSign
            dsimp only [vals, Arg.val, brepVkHlrSignLin2Spec]
            simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul]
            refine ⟨hGtMin w20 ⟨by omega, by omega⟩, hGtMin w21 ⟨by omega, by omega⟩, ?_⟩
            rw [vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw20B (by decide)),
              vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hw21B (by decide)), hSubToNat]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hs2 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w20 pBv.toNat w21 = 0 := by
                    have h := congrArg BitVec.toNat hc
                    rw [vkHlr_bv64_ofNat_toNat (by
                      unfold vkHlrSignLin2; dsimp only; split <;> (try split) <;> decide)] at h
                    exact h
                  have hF : vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = false := by
                    unfold vkHlrRayHitsTriFront; dsimp only
                    split
                    · rfl
                    · next h => exact False.elim (h (Or.inr (Or.inr hs2)))
                  exact hQ.val 0#64 (Or.inl rfl)
                    ⟨fun h => absurd h (by decide), fun h => False.elim (h hAllOk)⟩
                    (fun _ => ⟨⟨fun h => absurd h (by decide),
                      fun h => by rw [hF] at h; exact absurd h (by decide)⟩,
                      ⟨fun _ => hF, fun _ => rfl⟩⟩)
              ftactic =>
              have hs2 : vkHlrSignLin2 (qBv.toNat - pBv.toNat) w20 pBv.toNat w21 ≠ 0 :=
                fun h => hc (by rw [h]; rfl)
              let d0 := w00 * (tri.za - e.z0) + w10 * (tri.zb - e.z0) + w20 * (tri.zc - e.z0)
              let d1 := w01 * (tri.za - e.z1) + w11 * (tri.zb - e.z1) + w21 * (tri.zc - e.z1)
              have hd0B := vkHlr_depthExcess_bound hw00B hw10B hw20B hza hzb hzc heWf.2.2.1
              have hd1B := vkHlr_depthExcess_bound hw01B hw11B hw21B hza hzb hzc heWf.2.2.2.2.2
              apply wp_call_of_spec; apply hSign
              dsimp only [vals, Arg.val, brepVkHlrSignLin2Spec]
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              refine ⟨hGtMin d0 ⟨Int.le_trans (by decide) hd0B.1, Int.le_trans hd0B.2 (by decide)⟩,
                hGtMin d1 ⟨Int.le_trans (by decide) hd1B.1, Int.le_trans hd1B.2 (by decide)⟩, ?_⟩
              rw [vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hd0B (by decide)),
                vkHlr_bv64_ofInt_toInt (vkHlr_inI64_of_bound hd1B (by decide)), hSubToNat]
              have hCondF : ¬ (vkHlrSignLin2 (qBv.toNat - pBv.toNat) w00 pBv.toNat w01 = 0 ∨
                  vkHlrSignLin2 (qBv.toNat - pBv.toNat) w10 pBv.toNat w11 = 0 ∨
                  vkHlrSignLin2 (qBv.toNat - pBv.toNat) w20 pBv.toNat w21 = 0) := by
                rintro (h | h | h)
                · exact hs0 h
                · exact hs1 h
                · exact hs2 h
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsd : vkHlrSignLin2 (qBv.toNat - pBv.toNat) d0 pBv.toNat d1 = 2 := by
                      have h := congrArg BitVec.toNat hc
                      rw [vkHlr_bv64_ofNat_toNat (by
                        unfold vkHlrSignLin2; dsimp only; split <;> (try split) <;> decide)] at h
                      exact h
                    have hT : vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = true := by
                      unfold vkHlrRayHitsTriFront; dsimp only
                      split
                      · next h => exact False.elim (hCondF h)
                      · change (vkHlrSignLin2 (qBv.toNat - pBv.toNat) d0 pBv.toNat d1 == 2) = true
                        rw [hsd]; rfl
                    exact hQ.val 1#64 (Or.inr (Or.inl rfl))
                      ⟨fun h => absurd h (by decide), fun h => False.elim (h hAllOk)⟩
                      (fun _ => ⟨⟨fun _ => hT, fun _ => rfl⟩,
                        ⟨fun h => absurd h (by decide),
                         fun h => by rw [hT] at h; exact absurd h (by decide)⟩⟩)
                · ftactic =>
                    have hsd : vkHlrSignLin2 (qBv.toNat - pBv.toNat) d0 pBv.toNat d1 ≠ 2 :=
                      fun h => hc (by rw [h]; rfl)
                    have hF : vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = false := by
                      unfold vkHlrRayHitsTriFront; dsimp only
                      split
                      · next h => exact False.elim (hCondF h)
                      · exact beq_false_of_ne hsd
                    exact hQ.val 0#64 (Or.inl rfl)
                      ⟨fun h => absurd h (by decide), fun h => False.elim (h hAllOk)⟩
                      (fun _ => ⟨⟨fun h => absurd h (by decide),
                        fun h => by rw [hF] at h; exact absurd h (by decide)⟩,
                        ⟨fun _ => hF, fun _ => rfl⟩⟩)

/-! ## 6. WP Proof `16`: `brep_vkhlr_classify_segment_vis` -/

private theorem vkHlr_clsVis_fail6_post {P : Prop} {Ok1 Ok0 : Mem 64 → Prop}
    {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → Ok1 m') → (rc = 0#64 → Ok0 m') → (rc = 6#64 → ¬ P ∧ m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun _ => ⟨hN, rfl⟩)

/-- 16. WP proof for `brep_vkhlr_classify_segment_vis`. -/
public theorem brep_vkhlr_classify_segment_vis_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hRay : Γ.Has "brep_vkhlr_ray_hits_tri_front" brepVkHlrRayHitsTriFrontSpec) :
    ∀ xs m Q X, brepVkHlrClassifySegmentVisSpec xs m Q X →
      Func.wp Γ brep_vkhlr_classify_segment_vis.body xs m Q X := by
  dsimp only [brep_vkhlr_classify_segment_vis]
  rintro ⟨edgePtr, sp0Ptr, sp1Ptr, trisPtr, nTrisBv, occPtr, ⟨⟩⟩ m Q X
    ⟨e, sp0, sp1, tris, occ0, R, rfl, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoE := vkHlr_projEdgeRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoEKeep := hRoE
  have hRoS0 := vkHlr_splitRoAt_frame hm (fun mR h => (hRoR mR h).2.1)
  have hRoS1 := vkHlr_splitRoAt_frame hm (fun mR h => (hRoR mR h).2.2.1)
  have hRoT := vkHlr_projTriRoArrayAt_frame hm (fun mR h => (hRoR mR h).2.2.2)
  have hTLt : tris.length < 2 ^ 64 := Nat.lt_trans hRoT.1 (by decide)
  have hModT := Nat.mod_eq_of_lt hTLt
  have hMaxN : (0x03FFFFFF : BitVec 64).toNat = vkHlrMaxCount := rfl
  have hMaxDenN : (2305843009213693952 : BitVec 64).toNat = vkHlrSplitMaxDen := rfl
  have hMidLimN : (1073741824 : BitVec 64).toNat = vkHlrMidDenLimit := rfl
  rcases hRoE with ⟨hu0I, hv0I, hz0I, hu1I, hv1I, hz1I, _, _, lu0, lv0, lz0, lu1, lv1, lz1, _, _⟩
  rcases hRoS0 with ⟨hp0Lt, hq0Lt, lp0, lq0⟩
  rcases hRoS1 with ⟨hp1Lt, hq1Lt, lp1, lq1⟩
  dsimp only [Func.wp, brep_vkhlr_classify_segment_vis_body]
  sym =>
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lu1
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lv1
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
    fsteps_nogrp
    · ftactic => exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hu0I hc h.1.1) hQ
    · ftactic => exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hv0I hc h.1.2.1) hQ
    · ftactic => exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hz0I hc h.1.2.2.1) hQ
    · ftactic =>
        exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hu1I hc h.1.2.2.2.1) hQ
    · ftactic =>
        exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hv1I hc h.1.2.2.2.2.1) hQ
    · ftactic =>
        exact vkHlr_clsVis_fail6_post (fun h => vkHlr_bv64_coord_fail hz1I hc h.1.2.2.2.2.2) hQ
    ftactic =>
    rename_i hu0B hv0B hz0B hu1B hv1B
    have heWf : VkHlrProjEdgeWf e :=
      ⟨vkHlr_bv64_coord_ok hu0I hu0B, vkHlr_bv64_coord_ok hv0I hv0B, vkHlr_bv64_coord_ok hz0I hz0B,
       vkHlr_bv64_coord_ok hu1I hu1B, vkHlr_bv64_coord_ok hv1I hv1B, vkHlr_bv64_coord_ok hz1I hc⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lp0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lq0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lp1
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lq1
      fsteps_nogrp
      · ftactic =>
          have hq0 : sp0.q = 0 := by
            have h := congrArg BitVec.toNat hc; rwa [vkHlr_bv64_ofNat_toNat hq0Lt] at h
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.1.1; omega) hQ
      · ftactic =>
          rw [hMaxDenN, Nat.mod_eq_of_lt hq0Lt] at hc
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.1.2.1; omega) hQ
      · ftactic =>
          rw [Nat.mod_eq_of_lt hp0Lt, Nat.mod_eq_of_lt hq0Lt] at hc
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.1.2.2; omega) hQ
      · ftactic =>
          have hq1 : sp1.q = 0 := by
            have h := congrArg BitVec.toNat hc; rwa [vkHlr_bv64_ofNat_toNat hq1Lt] at h
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.2.1.1; omega) hQ
      · ftactic =>
          rw [hMaxDenN, Nat.mod_eq_of_lt hq1Lt] at hc
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.2.1.2.1; omega) hQ
      · ftactic =>
          rw [Nat.mod_eq_of_lt hp1Lt, Nat.mod_eq_of_lt hq1Lt] at hc
          exact vkHlr_clsVis_fail6_post (fun h => by have := h.2.2.1.2.2; omega) hQ
      ftactic =>
      rename_i hq0Ne hq0LeBv hp0LeBv hq1Ne hq1LeBv
      have hSp0Wf : VkHlrSplitWf sp0 :=
        ⟨Nat.pos_of_ne_zero fun h => hq0Ne (by rw [h]; rfl),
         by rw [hMaxDenN, Nat.mod_eq_of_lt hq0Lt] at hq0LeBv; exact Nat.not_lt.mp hq0LeBv,
         by rw [Nat.mod_eq_of_lt hp0Lt, Nat.mod_eq_of_lt hq0Lt] at hp0LeBv
            exact Nat.not_lt.mp hp0LeBv⟩
      have hSp1Wf : VkHlrSplitWf sp1 :=
        ⟨Nat.pos_of_ne_zero fun h => hq1Ne (by rw [h]; rfl),
         by rw [hMaxDenN, Nat.mod_eq_of_lt hq1Lt] at hq1LeBv; exact Nat.not_lt.mp hq1LeBv,
         by rw [Nat.mod_eq_of_lt hp1Lt, Nat.mod_eq_of_lt hq1Lt] at hc
            exact Nat.not_lt.mp hc⟩
      apply wp_call_of_spec; apply hCmp
      dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
      rw [vkHlr_bv64_ofNat_toNat hp0Lt, vkHlr_bv64_ofNat_toNat hq1Lt,
        vkHlr_bv64_ofNat_toNat hp1Lt, vkHlr_bv64_ofNat_toNat hq0Lt]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact vkHlr_clsVis_fail6_post (fun h => hc (vkHlr_cmpMul_eq1_iff.mpr h.2.2.2.1)) hQ
        · ftactic =>
            rw [hMaxN, hModT] at hc
            exact vkHlr_clsVis_fail6_post (fun h => Nat.not_le_of_gt hc h.2.2.2.2.1) hQ
        ftactic =>
        rename_i hCmp1
        have hLt01 : VkHlrSplitLt sp0 sp1 := vkHlr_cmpMul_eq1_iff.mp hCmp1
        have hTLeMax : tris.length ≤ vkHlrMaxCount := by
          rw [hMaxN, hModT] at hc; exact Nat.not_lt.mp hc
        let w := vkHlrInteriorWitness sp0 sp1
        have hwWf : VkHlrRayParamWf w.p w.q :=
          (vkHlr_interiorWitness_strict_between hSp0Wf hSp1Wf hLt01).1
        have hwPLt : w.p < 2 ^ 64 :=
          Nat.lt_of_le_of_lt hwWf.2.2 (Nat.lt_of_le_of_lt hwWf.2.1 (by decide))
        have hwQLt : w.q < 2 ^ 64 := Nat.lt_of_le_of_lt hwWf.2.1 (by decide)
        apply wp_join_group (ts := [i64, i64])
          (P := fun (pMid, qMid, ()) m1 =>
            m1 = m ∧ pMid = BitVec.ofNat 64 w.p ∧ qMid = BitVec.ofNat 64 w.q)
        · rintro _Jp ⟨pMid, qMid, ⟨⟩⟩ m1 ⟨hm1, rfl, rfl⟩
          subst m1
          sym =>
            fsteps_nogrp
            ftactic =>
            floop_inv
              (inv := fun (j, ()) ml =>
                ml = m ∧ j.toNat ≤ tris.length ∧
                ∀ (r : Nat) (hr : r < tris.length), r < j.toNat →
                  VkHlrProjTriWf (tris[r]'hr) ∧
                  vkHlrRayHitsTriFront e w.p w.q (tris[r]'hr) = false)
              (μ := fun (j, ()) => tris.length - j.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
            · rename_i ml ih hjLe hPrev
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjLt : j.toNat < tris.length := by rwa [hModT] at hc
                    have hj1 := vkHlr_bv64_inc hjLt hTLt
                    have hTj := hRoT.2 j.toNat hjLt
                    rw [← vkHlr_bv64_mul96] at hTj
                    apply wp_call_of_spec; apply hRay
                    dsimp only [vals, Arg.val, brepVkHlrRayHitsTriFrontSpec]
                    refine ⟨e, tris[j.toNat]'hjLt, hRoEKeep, hTj, fun rc hRc hFailIff hOk => ?_⟩
                    rw [vkHlr_bv64_ofNat_toNat hwPLt, vkHlr_bv64_ofNat_toNat hwQLt] at hFailIff hOk
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNotTri : ¬ VkHlrProjTriWf (tris[j.toNat]'hjLt) := fun ht =>
                            hFailIff.mp hc ⟨heWf, ht, hwWf⟩
                          exact hQ.val 6#64 m (Or.inr (Or.inr rfl))
                            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                            (fun _ => ⟨fun h => hNotTri (h.2.2.2.2.2 j.toNat hjLt), rfl⟩)
                      · ftactic =>
                          rename_i hNe6
                          have hAllTri : VkHlrProjEdgeWf e ∧ VkHlrProjTriWf (tris[j.toNat]'hjLt) ∧
                              VkHlrRayParamWf w.p w.q :=
                            Classical.byContradiction fun hn => hNe6 (hFailIff.mpr hn)
                          have hHitT : vkHlrRayHitsTriFront e w.p w.q (tris[j.toNat]'hjLt) = true :=
                            (hOk hAllTri).1.mp hc
                          have lFid : loadVal m i64 (trisPtr + j * 96#64 + 80#64) =
                              some (BitVec.ofNat 64 (tris[j.toNat]'hjLt).faceId) :=
                            hTj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          sym =>
                            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lFid
                            fsteps_nogrp
                            ftactic =>
                            rename_i hmO
                            exact hQ.val 0#64 _ (Or.inl rfl)
                              (fun h => absurd h (by decide))
                              (fun _ => ⟨heWf, hSp0Wf, hSp1Wf, hLt01, hTLeMax, j.toNat, hjLt,
                                hAllTri.2.1, hHitT, hmO⟩)
                              (fun h => absurd h (by decide))
                      · ftactic =>
                          rename_i hNe6
                          have hAllTri : VkHlrProjEdgeWf e ∧ VkHlrProjTriWf (tris[j.toNat]'hjLt) ∧
                              VkHlrRayParamWf w.p w.q :=
                            Classical.byContradiction fun hn => hNe6 (hFailIff.mpr hn)
                          exact vkHlr_loop_dec hjLt hj1
                      · ftactic =>
                          rename_i hNe6
                          have hAllTri : VkHlrProjEdgeWf e ∧ VkHlrProjTriWf (tris[j.toNat]'hjLt) ∧
                              VkHlrRayParamWf w.p w.q :=
                            Classical.byContradiction fun hn => hNe6 (hFailIff.mpr hn)
                          have hRc0 : rc = 0#64 := by
                            rcases hRc with rfl | rfl | rfl
                            · rfl
                            · exact False.elim (hc rfl)
                            · exact False.elim (hNe6 rfl)
                          have hHitF :
                              vkHlrRayHitsTriFront e w.p w.q (tris[j.toNat]'hjLt) = false :=
                            (hOk hAllTri).2.mp hRc0
                          rw [hj1]
                          refine ⟨rfl, Nat.succ_le_of_lt hjLt, fun r hr hlt => ?_⟩
                          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                          · exact ⟨hAllTri.2.1, hHitF⟩
                          · exact hPrev r hr hlt'
                · ftactic =>
                    rename_i hmO
                    rw [hModT] at hc
                    have hjEq : j.toNat = tris.length := Nat.le_antisymm hjLe (Nat.not_lt.mp hc)
                    exact hQ.val 1#64 _ (Or.inr (Or.inl rfl))
                      (fun _ => ⟨heWf, hSp0Wf, hSp1Wf, hLt01, hTLeMax,
                        fun r hr => hPrev r hr (hjEq ▸ hr), hmO⟩)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        · intro _Jp _hJp
          apply wp_join_group (ts := [])
            (P := fun () m2 => m2 = m ∧ ¬ (sp0.q ≤ vkHlrMidDenLimit ∧ sp1.q ≤ vkHlrMidDenLimit))
          · rintro _J2 ⟨⟩ m2 ⟨hm2, hNotMid⟩
            subst m2
            sym =>
              fsteps_nogrp
              ftactic =>
              have hwP : w.p = sp0.p + sp1.p := by
                dsimp only [w, vkHlrInteriorWitness]; simp only [hNotMid, ite_false]
              have hwQ : w.q = sp0.q + sp1.q := by
                dsimp only [w, vkHlrInteriorWitness]; simp only [hNotMid, ite_false]
              refine ⟨rfl, ?_, ?_⟩
              · rw [hwP, ← vkHlr_bv64_ofNat_add]
              · rw [hwQ, ← vkHlr_bv64_ofNat_add]
          · intro _J2 _hJ2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hq0Lim
                  rw [hMidLimN, Nat.mod_eq_of_lt hq0Lt] at hq0Lim
                  rw [hMidLimN, Nat.mod_eq_of_lt hq1Lt] at hc
                  have hMid : sp0.q ≤ vkHlrMidDenLimit ∧ sp1.q ≤ vkHlrMidDenLimit := ⟨hq0Lim, hc⟩
                  have hwP : w.p = sp0.p * sp1.q + sp1.p * sp0.q := by
                    dsimp only [w, vkHlrInteriorWitness]
                    simp only [hMid.1, hMid.2, and_self, ite_true]
                  have hwQ : w.q = 2 * sp0.q * sp1.q := by
                    dsimp only [w, vkHlrInteriorWitness]
                    simp only [hMid.1, hMid.2, and_self, ite_true]
                  refine ⟨rfl, ?_, ?_⟩
                  · rw [hwP, ← vkHlr_bv64_ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
                  · rw [hwQ, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                      ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
              · ftactic =>
                  rw [hMidLimN, Nat.mod_eq_of_lt hq1Lt] at hc
                  exact ⟨rfl, fun h => hc h.2⟩
              · ftactic =>
                  rw [hMidLimN, Nat.mod_eq_of_lt hq0Lt] at hc
                  exact ⟨rfl, fun h => hc h.1⟩

/-! ## 7. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 vkHlr_bv64_ofNat_add
#assert_std3 vkHlr_bv64_mul16
#assert_std3 vkHlr_bv64_mul64
#assert_std3 vkHlr_bv64_mul96
#assert_std3 vkHlr_bv64_inc
#assert_std3 vkHlr_bv64_dec
#assert_std3 vkHlr_loop_dec
#assert_std3 vkHlr_splitArrayAt_append
#assert_std3 vkHlr_splitSlots_split_add
#assert_std3 vkHlr_splitAt_weaken_slot
#assert_std3 vkHlr_splitArrayAt_weaken_slots
#assert_std3 vkHlr_splitArrayAt_weaken_frame
#assert_std3 vkHlr_splitArrayAt_split_elem
#assert_std3 vkHlr_splitArrayAt_load
#assert_std3 vkHlr_splitArrayAt_ro
#assert_std3 vkHlr_splitArrayAt_set
#assert_std3 vkHlr_projTriRoAt_frame
#assert_std3 vkHlr_projTriRoArrayAt_frame
#assert_std3 vkHlr_splitRoAt_frame
#assert_std3 brep_vkhlr_seg_cross_param_wp
#assert_std3 brep_vkhlr_sort_splits_wp
#assert_std3 brep_vkhlr_split_edge_by_occluders_wp
#assert_std3 brep_vkhlr_ray_hits_tri_front_wp
#assert_std3 brep_vkhlr_classify_segment_vis_wp

end LeanQbe.T.Examples.BRep.Proofs
