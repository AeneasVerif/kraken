/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrVisWp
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
# FrameCalc V2.10 Triangle Projection & Polyhedral Silhouette WP Proofs
  (`BRep/Proofs/VKernelHlrProdWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `7` & `8` of
`BRep/Src/VKernelHlr.lean` plus shared array/slot/header separation-logic helpers:
- `brep_vkhlr_project_front_tris_wp` (`7`)
- `brep_vkhlr_emit_poly_silh_edges_wp` (`8`)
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

/-! ## 1. Separation-Logic Array, Slot, & Header Helpers -/

private theorem vkHlr_bv64_dot3_sub_eq {x y z ox oy oz ux uy uz : Int} :
    BitVec.ofInt 64 ux * (BitVec.ofInt 64 x - BitVec.ofInt 64 ox) +
    BitVec.ofInt 64 uy * (BitVec.ofInt 64 y - BitVec.ofInt 64 oy) +
    BitVec.ofInt 64 uz * (BitVec.ofInt 64 z - BitVec.ofInt 64 oz) =
    BitVec.ofInt 64 (ux * (x - ox) + uy * (y - oy) + uz * (z - oz)) := by
  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]

private theorem vkHlr_wp_store64_imm_w {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a p : BitVec 64} {k : Expr Val Cont rs}
    (ha : a = p) (hok : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (Expr.store (Arg.imm (t := i64) v) (Arg.var a) k) m := by
  subst ha; exact ⟨hok, hk⟩

private theorem vkHlr_tri3RoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {t : VkHlrTri3Model}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrTri3RoAt p t mR) :
    VkHlrTri3RoAt p t m := by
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

private theorem vkHlr_tri3RoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {ts : List VkHlrTri3Model}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrTri3RoArrayAt base ts mR) :
    VkHlrTri3RoArrayAt base ts m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hS : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  exact ⟨hRo.1, fun i hi => vkHlr_tri3RoAt_frame hS (fun _ h => h ▸ hRo.2 i hi)⟩

private theorem vkHlr_polyEdgeRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {e : VkHlrPolyEdgeModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrPolyEdgeRoAt p e mR) :
    VkHlrPolyEdgeRoAt p e m := by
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

private theorem vkHlr_polyEdgeRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {es : List VkHlrPolyEdgeModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrPolyEdgeRoArrayAt base es mR) :
    VkHlrPolyEdgeRoArrayAt base es m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hS : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  exact ⟨hRo.1, fun i hi => vkHlr_polyEdgeRoAt_frame hS (fun _ h => h ▸ hRo.2 i hi)⟩

public theorem vkHlr_sceneInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {tris : List VkHlrTri3Model} {edges : List VkHlrPolyEdgeModel}
    {inclC inclH : Nat}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrSceneInRoAt p tris edges inclC inclH mR) :
    VkHlrSceneInRoAt p tris edges inclC inclH m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hS : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEq : (Eq mR ⋆ P) m := by fperm hS
  obtain ⟨tPtr, ePtr, p0, p1, hC, hH, hP0, hP1, l0, l1, l2, l3, l4, l5, l6, l7, hT, hE⟩ :=
    hR mR hRm
  exact ⟨tPtr, ePtr, p0, p1, hC, hH, hP0, hP1,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    vkHlr_tri3RoArrayAt_frame hS (fun _ h => h ▸ hT),
    vkHlr_polyEdgeRoArrayAt_frame hS (fun _ h => h ▸ hE)⟩

private theorem vkHlr_drop_cons {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), xs.drop k = xs[k]'hk :: xs.drop (k + 1)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => vkHlr_drop_cons xs k (Nat.lt_of_succ_lt_succ hk)

/-! ### `VkHlrProjTri` Arrays & Slots (stride `96`) -/

private theorem vkHlr_projTriArrayAt_append {p : BitVec 64} (xs ys : List VkHlrProjTriModel) :
    VkHlrProjTriArrayAt p (xs ++ ys) =
      (VkHlrProjTriArrayAt p xs ⋆
       VkHlrProjTriArrayAt (p + BitVec.ofNat 64 (96 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkHlrProjTriArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 96#64 + BitVec.ofNat 64 (96 * xs.length) =
        p + BitVec.ofNat 64 (96 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    simp only [List.cons_append, VkHlrProjTriArrayAt, List.length_cons]
    rw [ih (p := p + 96#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkHlr_projTriSlots_split_add {p : BitVec 64} (a b : Nat) :
    VkHlrProjTriSlots p (a + b) =
      (VkHlrProjTriSlots p a ⋆ VkHlrProjTriSlots (p + BitVec.ofNat 64 (96 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkHlrProjTriSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hptr : p + 96#64 + BitVec.ofNat 64 (96 * k) =
        p + BitVec.ofNat 64 (96 * (k + 1)) := by
      rw [BitVec.add_assoc, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    rw [Nat.succ_add]; simp only [VkHlrProjTriSlots]; rw [ih (p := p + 96#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkHlr_projTriAt_weaken_slot {p : BitVec 64} {t : VkHlrProjTriModel} {m : Mem 64}
    (h : VkHlrProjTriAt p t m) : VkHlrProjTriSlot p m :=
  ⟨_, rfl, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem vkHlr_projTriArrayAt_weaken_slots {p : BitVec 64} (xs : List VkHlrProjTriModel)
    {m : Mem 64} (h : VkHlrProjTriArrayAt p xs m) : VkHlrProjTriSlots p xs.length m := by
  induction xs generalizing p m with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_projTriAt_weaken_slot h1, ih h2⟩

public theorem vkHlr_projTriArrayAt_weaken_frame {p : BitVec 64} {xs : List VkHlrProjTriModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkHlrProjTriArrayAt p xs ⋆
      VkHlrProjTriSlots (p + BitVec.ofNat 64 (96 * xs.length)) rem ⋆ R) m) :
    (VkHlrProjTriSlots p (xs.length + rem) ⋆ R) m := by
  rw [vkHlr_projTriSlots_split_add]
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  obtain ⟨m1a, m1b, hu1, hdj1, h1a, h1b⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    sep_iff.mpr ⟨m1a, m1b, hu1, hdj1, vkHlr_projTriArrayAt_weaken_slots xs h1a, h1b⟩, h2⟩

private theorem vkHlr_load_of_sep {P R : Mem 64 → Prop} {m : Mem 64} {q v : BitVec 64}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → loadVal mR i64 q = some v) :
    loadVal m i64 q = some v := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  exact loadVal_frame hEq (hR mR hRm)

private theorem vkHlr_store_cell64_keep_R {a v0 : BitVec 64} (v : BitVec 64)
    {P R : Mem 64 → Prop} {m : Mem 64} (hm : ((cell64 a v0 ⋆ P) ⋆ R) m) :
    storeOk m i64 a ∧ ((cell64 a v ⋆ P) ⋆ R) (storeMem m i64 a v) := by
  obtain ⟨ok, hm'⟩ := store_cell64 v (by fperm hm : (cell64 a v0 ⋆ (P ⋆ R)) m)
  exact ⟨ok, by fperm hm'⟩

private theorem vkHlr_store_projTriSlot {p : BitVec 64} (t : VkHlrProjTriModel)
    (h0 : vkHlrInI64 t.ua) (h1 : vkHlrInI64 t.va) (h2 : vkHlrInI64 t.za)
    (h3 : vkHlrInI64 t.ub) (h4 : vkHlrInI64 t.vb) (h5 : vkHlrInI64 t.zb)
    (h6 : vkHlrInI64 t.uc) (h7 : vkHlrInI64 t.vc) (h8 : vkHlrInI64 t.zc)
    (h9 : vkHlrInI64 t.area2) (h10 : t.faceId < 2 ^ 64) (h11 : t.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrProjTriSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 t.ua)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 t.va)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 t.za)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 t.ub)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 t.vb)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 t.zb)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 t.uc)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 t.vc)
    let m9 := storeMem m8 i64 (p + 64#64) (BitVec.ofInt 64 t.zc)
    let m10 := storeMem m9 i64 (p + 72#64) (BitVec.ofInt 64 t.area2)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofNat 64 t.faceId)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofNat 64 t.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    (∀ q v, (∀ mR, R mR → loadVal mR i64 q = some v) → loadVal m10 i64 q = some v) ∧
    (VkHlrProjTriAt p t ⋆ R) m12 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _, harr =>
    rw [vkHlr_array64_twelve_eq] at harr
    have hC : ((cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11)) ⋆ R) m := by
      have h0' : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
          cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
          cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
          cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11) ⋆ R) m :=
        sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
      fperm h0'
    obtain ⟨ok0, s1⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.ua) hC
    obtain ⟨ok1, s2⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.va)
      (by fperm s1 : ((cell64 (p + 8#64) w1 ⋆ _) ⋆ R) _)
    obtain ⟨ok2, s3⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.za)
      (by fperm s2 : ((cell64 (p + 16#64) w2 ⋆ _) ⋆ R) _)
    obtain ⟨ok3, s4⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.ub)
      (by fperm s3 : ((cell64 (p + 24#64) w3 ⋆ _) ⋆ R) _)
    obtain ⟨ok4, s5⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.vb)
      (by fperm s4 : ((cell64 (p + 32#64) w4 ⋆ _) ⋆ R) _)
    obtain ⟨ok5, s6⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.zb)
      (by fperm s5 : ((cell64 (p + 40#64) w5 ⋆ _) ⋆ R) _)
    obtain ⟨ok6, s7⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.uc)
      (by fperm s6 : ((cell64 (p + 48#64) w6 ⋆ _) ⋆ R) _)
    obtain ⟨ok7, s8⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.vc)
      (by fperm s7 : ((cell64 (p + 56#64) w7 ⋆ _) ⋆ R) _)
    obtain ⟨ok8, s9⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.zc)
      (by fperm s8 : ((cell64 (p + 64#64) w8 ⋆ _) ⋆ R) _)
    obtain ⟨ok9, s10⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 t.area2)
      (by fperm s9 : ((cell64 (p + 72#64) w9 ⋆ _) ⋆ R) _)
    obtain ⟨ok10, s11⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 t.faceId)
      (by fperm s10 : ((cell64 (p + 80#64) w10 ⋆ _) ⋆ R) _)
    obtain ⟨ok11, s12⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 t.pad)
      (by fperm s11 : ((cell64 (p + 88#64) w11 ⋆ _) ⋆ R) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11,
      fun q v hR => vkHlr_load_of_sep s10 hR, ?_⟩
    obtain ⟨m1, m2, hu', hdj', hC12, hR'⟩ := sep_iff.mp s12
    have hCells : (cell64 p (BitVec.ofInt 64 t.ua) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 t.va) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 t.za) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 t.ub) ⋆
        cell64 (p + 32#64) (BitVec.ofInt 64 t.vb) ⋆ cell64 (p + 40#64) (BitVec.ofInt 64 t.zb) ⋆
        cell64 (p + 48#64) (BitVec.ofInt 64 t.uc) ⋆ cell64 (p + 56#64) (BitVec.ofInt 64 t.vc) ⋆
        cell64 (p + 64#64) (BitVec.ofInt 64 t.zc) ⋆ cell64 (p + 72#64) (BitVec.ofInt 64 t.area2) ⋆
        cell64 (p + 80#64) (BitVec.ofNat 64 t.faceId) ⋆
        cell64 (p + 88#64) (BitVec.ofNat 64 t.pad)) m1 := by fperm hC12
    rw [← vkHlr_array64_twelve_eq] at hCells
    exact sep_iff.mpr ⟨m1, m2, hu', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hCells⟩, hR'⟩

public theorem vkHlr_projTriArrayAt_to_roArray {base : BitVec 64} {ts : List VkHlrProjTriModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hLen : ts.length < 2 ^ 56)
    (hm : (VkHlrProjTriArrayAt base ts ⋆ R) m) :
    VkHlrProjTriRoArrayAt base ts m := by
  refine ⟨hLen, fun k hk => ?_⟩
  have hLenTake : (ts.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hDecomp : ts = ts.take k ++ [ts[k]'hk] ++ ts.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← vkHlr_drop_cons ts k hk, List.take_append_drop]
  have hm' := hm
  rw [hDecomp, vkHlr_projTriArrayAt_append, vkHlr_projTriArrayAt_append, hLenTake] at hm'
  simp only [VkHlrProjTriArrayAt] at hm'
  let Rest := VkHlrProjTriArrayAt base (ts.take k) ⋆
    VkHlrProjTriArrayAt (base + BitVec.ofNat 64 (96 * (ts.take k ++ [ts[k]'hk]).length))
      (ts.drop (k + 1)) ⋆ R
  have hElem : (VkHlrProjTriAt (base + BitVec.ofNat 64 (96 * k)) (ts[k]'hk) ⋆ Rest) m := by
    dsimp only [Rest]; fperm hm'
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, harr⟩, hmb⟩ :=
    sep_iff.mp hElem
  rw [vkHlr_array64_twelve_eq] at harr
  let q := base + BitVec.ofNat 64 (96 * k)
  let t := ts[k]'hk
  have hC : ((cell64 q (BitVec.ofInt 64 t.ua) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 t.va) ⋆
      cell64 (q + 16#64) (BitVec.ofInt 64 t.za) ⋆ cell64 (q + 24#64) (BitVec.ofInt 64 t.ub) ⋆
      cell64 (q + 32#64) (BitVec.ofInt 64 t.vb) ⋆ cell64 (q + 40#64) (BitVec.ofInt 64 t.zb) ⋆
      cell64 (q + 48#64) (BitVec.ofInt 64 t.uc) ⋆ cell64 (q + 56#64) (BitVec.ofInt 64 t.vc) ⋆
      cell64 (q + 64#64) (BitVec.ofInt 64 t.zc) ⋆ cell64 (q + 72#64) (BitVec.ofInt 64 t.area2) ⋆
      cell64 (q + 80#64) (BitVec.ofNat 64 t.faceId) ⋆
      cell64 (q + 88#64) (BitVec.ofNat 64 t.pad)) ⋆ Rest) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    loadVal_cell64 (by fperm hC : (cell64 q _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 8#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 16#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 24#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 32#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 40#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 48#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 56#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 64#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 72#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 80#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 88#64) _ ⋆ _) m)⟩

/-! ### `VkHlrProjEdge` Arrays & Slots (stride `64`) -/

private theorem vkHlr_projEdgeArrayAt_append {p : BitVec 64} (xs ys : List VkHlrProjEdgeModel) :
    VkHlrProjEdgeArrayAt p (xs ++ ys) =
      (VkHlrProjEdgeArrayAt p xs ⋆
       VkHlrProjEdgeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkHlrProjEdgeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    simp only [List.cons_append, VkHlrProjEdgeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkHlr_projEdgeSlots_split_add {p : BitVec 64} (a b : Nat) :
    VkHlrProjEdgeSlots p (a + b) =
      (VkHlrProjEdgeSlots p a ⋆ VkHlrProjEdgeSlots (p + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkHlrProjEdgeSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * k) =
        p + BitVec.ofNat 64 (64 * (k + 1)) := by
      rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    rw [Nat.succ_add]; simp only [VkHlrProjEdgeSlots]; rw [ih (p := p + 64#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkHlr_projEdgeAt_weaken_slot {p : BitVec 64} {e : VkHlrProjEdgeModel}
    {m : Mem 64} (h : VkHlrProjEdgeAt p e m) : VkHlrProjEdgeSlot p m :=
  ⟨_, rfl, h.2.2.2.2.2.2.2.2⟩

private theorem vkHlr_projEdgeArrayAt_weaken_slots {p : BitVec 64} (xs : List VkHlrProjEdgeModel)
    {m : Mem 64} (h : VkHlrProjEdgeArrayAt p xs m) : VkHlrProjEdgeSlots p xs.length m := by
  induction xs generalizing p m with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_projEdgeAt_weaken_slot h1, ih h2⟩

public theorem vkHlr_projEdgeArrayAt_weaken_frame {p : BitVec 64} {xs : List VkHlrProjEdgeModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkHlrProjEdgeArrayAt p xs ⋆
      VkHlrProjEdgeSlots (p + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    (VkHlrProjEdgeSlots p (xs.length + rem) ⋆ R) m := by
  rw [vkHlr_projEdgeSlots_split_add]
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  obtain ⟨m1a, m1b, hu1, hdj1, h1a, h1b⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    sep_iff.mpr ⟨m1a, m1b, hu1, hdj1, vkHlr_projEdgeArrayAt_weaken_slots xs h1a, h1b⟩, h2⟩

public theorem vkHlr_projEdgeArrayAt_roAt {base : BitVec 64} {es : List VkHlrProjEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrProjEdgeArrayAt base es ⋆ R) m)
    {k : Nat} (hk : k < es.length) :
    VkHlrProjEdgeRoAt (base + BitVec.ofNat 64 (64 * k)) (es[k]'hk) m := by
  have hLenTake : (es.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hDecomp : es = es.take k ++ [es[k]'hk] ++ es.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← vkHlr_drop_cons es k hk, List.take_append_drop]
  have hm' := hm
  rw [hDecomp, vkHlr_projEdgeArrayAt_append, vkHlr_projEdgeArrayAt_append, hLenTake] at hm'
  simp only [VkHlrProjEdgeArrayAt] at hm'
  let Rest := VkHlrProjEdgeArrayAt base (es.take k) ⋆
    VkHlrProjEdgeArrayAt (base + BitVec.ofNat 64 (64 * (es.take k ++ [es[k]'hk]).length))
      (es.drop (k + 1)) ⋆ R
  have hElem : (VkHlrProjEdgeAt (base + BitVec.ofNat 64 (64 * k)) (es[k]'hk) ⋆ Rest) m := by
    dsimp only [Rest]; fperm hm'
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, h6, h7, harr⟩, hmb⟩ := sep_iff.mp hElem
  rw [vkHlr_array64_eight_eq] at harr
  let q := base + BitVec.ofNat 64 (64 * k)
  let e := es[k]'hk
  have hC : ((cell64 q (BitVec.ofInt 64 e.u0) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 e.v0) ⋆
      cell64 (q + 16#64) (BitVec.ofInt 64 e.z0) ⋆ cell64 (q + 24#64) (BitVec.ofInt 64 e.u1) ⋆
      cell64 (q + 32#64) (BitVec.ofInt 64 e.v1) ⋆ cell64 (q + 40#64) (BitVec.ofInt 64 e.z1) ⋆
      cell64 (q + 48#64) (BitVec.ofNat 64 e.edgeKind) ⋆
      cell64 (q + 56#64) (BitVec.ofNat 64 e.srcEdgeId)) ⋆ Rest) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_cell64 (by fperm hC : (cell64 q _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 8#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 16#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 24#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 32#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 40#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 48#64) _ ⋆ _) m),
    loadVal_cell64 (by fperm hC : (cell64 (q + 56#64) _ ⋆ _) m)⟩

/-! ### `VkHlrOutSeg` Arrays & Slots (stride `96`) -/

public theorem vkHlr_outSegArrayAt_append {p : BitVec 64} (xs ys : List VkHlrOutSegModel) :
    VkHlrOutSegArrayAt p (xs ++ ys) =
      (VkHlrOutSegArrayAt p xs ⋆
       VkHlrOutSegArrayAt (p + BitVec.ofNat 64 (96 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkHlrOutSegArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 96#64 + BitVec.ofNat 64 (96 * xs.length) =
        p + BitVec.ofNat 64 (96 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    simp only [List.cons_append, VkHlrOutSegArrayAt, List.length_cons]
    rw [ih (p := p + 96#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkHlr_outSegSlots_split_add {p : BitVec 64} (a b : Nat) :
    VkHlrOutSegSlots p (a + b) =
      (VkHlrOutSegSlots p a ⋆ VkHlrOutSegSlots (p + BitVec.ofNat 64 (96 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkHlrOutSegSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hptr : p + 96#64 + BitVec.ofNat 64 (96 * k) =
        p + BitVec.ofNat 64 (96 * (k + 1)) := by
      rw [BitVec.add_assoc, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        vkHlr_bv64_ofNat_add, Nat.add_comm, ← Nat.mul_succ]
    rw [Nat.succ_add]; simp only [VkHlrOutSegSlots]; rw [ih (p := p + 96#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkHlr_outSegAt_weaken_slot {p : BitVec 64} {s : VkHlrOutSegModel} {m : Mem 64}
    (h : VkHlrOutSegAt p s m) : VkHlrOutSegSlot p m :=
  ⟨_, rfl, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem vkHlr_outSegArrayAt_weaken_slots {p : BitVec 64} (xs : List VkHlrOutSegModel)
    {m : Mem 64} (h : VkHlrOutSegArrayAt p xs m) : VkHlrOutSegSlots p xs.length m := by
  induction xs generalizing p m with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_outSegAt_weaken_slot h1, ih h2⟩

public theorem vkHlr_outSegArrayAt_weaken_frame {p : BitVec 64} {xs : List VkHlrOutSegModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkHlrOutSegArrayAt p xs ⋆
      VkHlrOutSegSlots (p + BitVec.ofNat 64 (96 * xs.length)) rem ⋆ R) m) :
    (VkHlrOutSegSlots p (xs.length + rem) ⋆ R) m := by
  rw [vkHlr_outSegSlots_split_add]
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  obtain ⟨m1a, m1b, hu1, hdj1, h1a, h1b⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    sep_iff.mpr ⟨m1a, m1b, hu1, hdj1, vkHlr_outSegArrayAt_weaken_slots xs h1a, h1b⟩, h2⟩

public theorem vkHlr_store_outSegSlot {p : BitVec 64} (s : VkHlrOutSegModel)
    (h0 : vkHlrInI64 s.u0) (h1 : vkHlrInI64 s.v0) (h2 : vkHlrInI64 s.u1) (h3 : vkHlrInI64 s.v1)
    (h4 : s.p0 < 2 ^ 64) (h5 : s.q0 < 2 ^ 64) (h6 : s.p1 < 2 ^ 64) (h7 : s.q1 < 2 ^ 64)
    (h8 : s.visFlag < 2 ^ 64) (h9 : s.edgeKind < 2 ^ 64)
    (h10 : s.occluderId < 2 ^ 64) (h11 : s.srcEdgeId < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrOutSegSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 s.u0)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 s.v0)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 s.u1)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 s.v1)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 s.p0)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 s.q0)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 s.p1)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 s.q1)
    let m9 := storeMem m8 i64 (p + 64#64) (BitVec.ofNat 64 s.visFlag)
    let m10 := storeMem m9 i64 (p + 72#64) (BitVec.ofNat 64 s.edgeKind)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofNat 64 s.occluderId)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofNat 64 s.srcEdgeId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    (∀ q v, (∀ mR, R mR → loadVal mR i64 q = some v) →
      loadVal m1 i64 q = some v ∧ loadVal m2 i64 q = some v ∧ loadVal m3 i64 q = some v ∧
      loadVal m4 i64 q = some v ∧ loadVal m5 i64 q = some v ∧ loadVal m6 i64 q = some v ∧
      loadVal m7 i64 q = some v ∧ loadVal m8 i64 q = some v ∧ loadVal m9 i64 q = some v ∧
      loadVal m10 i64 q = some v ∧ loadVal m11 i64 q = some v) ∧
    (VkHlrOutSegAt p s ⋆ R) m12 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _, harr =>
    rw [vkHlr_array64_twelve_eq] at harr
    have hC : ((cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11)) ⋆ R) m := by
      have h0' : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
          cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
          cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
          cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11) ⋆ R) m :=
        sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
      fperm h0'
    obtain ⟨ok0, s1⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 s.u0) hC
    obtain ⟨ok1, s2⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 s.v0)
      (by fperm s1 : ((cell64 (p + 8#64) w1 ⋆ _) ⋆ R) _)
    obtain ⟨ok2, s3⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 s.u1)
      (by fperm s2 : ((cell64 (p + 16#64) w2 ⋆ _) ⋆ R) _)
    obtain ⟨ok3, s4⟩ := vkHlr_store_cell64_keep_R (BitVec.ofInt 64 s.v1)
      (by fperm s3 : ((cell64 (p + 24#64) w3 ⋆ _) ⋆ R) _)
    obtain ⟨ok4, s5⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.p0)
      (by fperm s4 : ((cell64 (p + 32#64) w4 ⋆ _) ⋆ R) _)
    obtain ⟨ok5, s6⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.q0)
      (by fperm s5 : ((cell64 (p + 40#64) w5 ⋆ _) ⋆ R) _)
    obtain ⟨ok6, s7⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.p1)
      (by fperm s6 : ((cell64 (p + 48#64) w6 ⋆ _) ⋆ R) _)
    obtain ⟨ok7, s8⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.q1)
      (by fperm s7 : ((cell64 (p + 56#64) w7 ⋆ _) ⋆ R) _)
    obtain ⟨ok8, s9⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.visFlag)
      (by fperm s8 : ((cell64 (p + 64#64) w8 ⋆ _) ⋆ R) _)
    obtain ⟨ok9, s10⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.edgeKind)
      (by fperm s9 : ((cell64 (p + 72#64) w9 ⋆ _) ⋆ R) _)
    obtain ⟨ok10, s11⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.occluderId)
      (by fperm s10 : ((cell64 (p + 80#64) w10 ⋆ _) ⋆ R) _)
    obtain ⟨ok11, s12⟩ := vkHlr_store_cell64_keep_R (BitVec.ofNat 64 s.srcEdgeId)
      (by fperm s11 : ((cell64 (p + 88#64) w11 ⋆ _) ⋆ R) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11,
      fun q v hR => ⟨vkHlr_load_of_sep s1 hR, vkHlr_load_of_sep s2 hR,
        vkHlr_load_of_sep s3 hR, vkHlr_load_of_sep s4 hR, vkHlr_load_of_sep s5 hR,
        vkHlr_load_of_sep s6 hR, vkHlr_load_of_sep s7 hR, vkHlr_load_of_sep s8 hR,
        vkHlr_load_of_sep s9 hR, vkHlr_load_of_sep s10 hR, vkHlr_load_of_sep s11 hR⟩, ?_⟩
    obtain ⟨m1, m2, hu', hdj', hC12, hR'⟩ := sep_iff.mp s12
    have hCells : (cell64 p (BitVec.ofInt 64 s.u0) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 s.v0) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 s.u1) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 s.v1) ⋆
        cell64 (p + 32#64) (BitVec.ofNat 64 s.p0) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 s.q0) ⋆
        cell64 (p + 48#64) (BitVec.ofNat 64 s.p1) ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 s.q1) ⋆
        cell64 (p + 64#64) (BitVec.ofNat 64 s.visFlag) ⋆
        cell64 (p + 72#64) (BitVec.ofNat 64 s.edgeKind) ⋆
        cell64 (p + 80#64) (BitVec.ofNat 64 s.occluderId) ⋆
        cell64 (p + 88#64) (BitVec.ofNat 64 s.srcEdgeId)) m1 := by fperm hC12
    rw [← vkHlr_array64_twelve_eq] at hCells
    exact sep_iff.mpr ⟨m1, m2, hu', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hCells⟩, hR'⟩

/-! ### `VkHlrEdgeBufAt`, `VkHlrWorkspaceAt`, & `VkHlrOutBufAt` Unpacking -/

public theorem vkHlr_edgeBufAt_unfold {p dstPtr : BitVec 64} {cap cnt pad : Nat} {m : Mem 64}
    (h : VkHlrEdgeBufAt p dstPtr cap cnt pad m) :
    cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    (cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 cnt) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 pad)) m := by
  rcases h with ⟨h0, h1, h2, harr⟩
  rw [vkHlr_array64_four_eq] at harr; exact ⟨h0, h1, h2, harr⟩

public theorem vkHlr_edgeBufAt_fold {p dstPtr : BitVec 64} {cap cnt pad : Nat} {m : Mem 64}
    (h0 : cap < 2 ^ 64) (h1 : cnt < 2 ^ 64) (h2 : pad < 2 ^ 64)
    (hm : (cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cnt) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 pad)) m) :
    VkHlrEdgeBufAt p dstPtr cap cnt pad m := by
  refine ⟨h0, h1, h2, ?_⟩; rw [vkHlr_array64_four_eq]; exact hm

public theorem vkHlr_outBufAt_unfold {p segPtr : BitVec 64} {cap nS nV : Nat} {m : Mem 64}
    (h : VkHlrOutBufAt p segPtr cap nS nV m) :
    cap < 2 ^ 64 ∧ nS < 2 ^ 64 ∧ nV < 2 ^ 64 ∧
    (cell64 p segPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 nS) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 nV)) m := by
  rcases h with ⟨h0, h1, h2, harr⟩
  rw [vkHlr_array64_four_eq] at harr; exact ⟨h0, h1, h2, harr⟩

public theorem vkHlr_outBufAt_fold {p segPtr : BitVec 64} {cap nS nV : Nat} {m : Mem 64}
    (h0 : cap < 2 ^ 64) (h1 : nS < 2 ^ 64) (h2 : nV < 2 ^ 64)
    (hm : (cell64 p segPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nS) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 nV)) m) :
    VkHlrOutBufAt p segPtr cap nS nV m := by
  refine ⟨h0, h1, h2, ?_⟩; rw [vkHlr_array64_four_eq]; exact hm

public theorem vkHlr_workspaceAt_unfold {p tPtr ePtr sPtr : BitVec 64}
    {capT nF sN capE nE eP capS sO wP : Nat} {m : Mem 64}
    (h : VkHlrWorkspaceAt p tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP m) :
    capT < 2 ^ 64 ∧ nF < 2 ^ 64 ∧ sN < 2 ^ 64 ∧ capE < 2 ^ 64 ∧ nE < 2 ^ 64 ∧
    eP < 2 ^ 64 ∧ capS < 2 ^ 64 ∧ sO < 2 ^ 64 ∧ wP < 2 ^ 64 ∧
    (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
     VkHlrEdgeBufAt (p + 32#64) ePtr capE nE eP ⋆
     cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
     cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP)) m := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, harr⟩
  rw [vkHlr_array64_twelve_eq] at harr
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have h1' : ((cell64 (p + 32#64) ePtr ⋆ cell64 (p + 32#64 + 8#64) (BitVec.ofNat 64 capE) ⋆
      cell64 (p + 32#64 + 16#64) (BitVec.ofNat 64 nE) ⋆
      cell64 (p + 32#64 + 24#64) (BitVec.ofNat 64 eP)) ⋆
      (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
       cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP))) m := by
    have ha40 : p + 32#64 + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
    have ha56 : p + 32#64 + 24#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha40, ha48, ha56]; fperm harr
  obtain ⟨ma, mb, hu, hdj, ha, hb⟩ := sep_iff.mp h1'
  have h2' : (VkHlrEdgeBufAt (p + 32#64) ePtr capE nE eP ⋆
      (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
       cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP))) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, vkHlr_edgeBufAt_fold h3 h4 h5 ha, hb⟩
  fperm h2'

public theorem vkHlr_workspaceAt_fold {p tPtr ePtr sPtr : BitVec 64}
    {capT nF sN capE nE eP capS sO wP : Nat} {m : Mem 64}
    (h0 : capT < 2 ^ 64) (h1 : nF < 2 ^ 64) (h2 : sN < 2 ^ 64)
    (h3 : capE < 2 ^ 64) (h4 : nE < 2 ^ 64) (h5 : eP < 2 ^ 64)
    (h6 : capS < 2 ^ 64) (h7 : sO < 2 ^ 64) (h8 : wP < 2 ^ 64)
    (hm : (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
      VkHlrEdgeBufAt (p + 32#64) ePtr capE nE eP ⋆
      cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
      cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP)) m) :
    VkHlrWorkspaceAt p tPtr ePtr sPtr capT nF sN capE nE eP capS sO wP m := by
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rw [vkHlr_array64_twelve_eq]
  have hm' : (VkHlrEdgeBufAt (p + 32#64) ePtr capE nE eP ⋆
      (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
       cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP))) m := by
    fperm hm
  obtain ⟨ma, mb, hu, hdj, ha, hb⟩ := sep_iff.mp hm'
  have ha' := (vkHlr_edgeBufAt_unfold ha).2.2.2
  have ha40 : p + 32#64 + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha48 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha56 : p + 32#64 + 24#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha40, ha48, ha56] at ha'
  have hAll : ((cell64 (p + 32#64) ePtr ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 capE) ⋆
      cell64 (p + 48#64) (BitVec.ofNat 64 nE) ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 eP)) ⋆
      (cell64 p tPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capT) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 sN) ⋆
       cell64 (p + 64#64) sPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 capS) ⋆
       cell64 (p + 80#64) (BitVec.ofNat 64 sO) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 wP))) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ha', hb⟩
  fperm hAll

/-! ### Prefix & Well-Formedness Lemmas for `projectFrontTris` & `emitPolySilhEdges` -/

private theorem vkHlr_projectFrontTris_append (c : VkHlrCameraModel)
    (xs ys : List VkHlrTri3Model) :
    vkHlrProjectFrontTris c (xs ++ ys) =
      vkHlrProjectFrontTris c xs ++ vkHlrProjectFrontTris c ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, vkHlrProjectFrontTris]
    split <;> simp [ih]

public theorem vkHlr_projectFrontTris_length_le (c : VkHlrCameraModel)
    (xs : List VkHlrTri3Model) : (vkHlrProjectFrontTris c xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [vkHlrProjectFrontTris, List.length_cons]
    split
    · simp only [List.length_cons]; omega
    · omega

private theorem vkHlr_projectFrontTris_take_le (c : VkHlrCameraModel)
    (xs : List VkHlrTri3Model) (k : Nat) :
    (vkHlrProjectFrontTris c (xs.take k)).length ≤ (vkHlrProjectFrontTris c xs).length := by
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [vkHlr_projectFrontTris_append, List.length_append]; omega

public theorem vkHlr_projectFrontTris_all_wf {c : VkHlrCameraModel}
    (xs : List VkHlrTri3Model)
    (hWf : ∀ (i : Nat) (hi : i < xs.length), VkHlrTri3Wf c (xs[i]'hi)) :
    ∀ (j : Nat) (hj : j < (vkHlrProjectFrontTris c xs).length),
      VkHlrProjTriWf ((vkHlrProjectFrontTris c xs)[j]'hj) := by
  induction xs with
  | nil => intro j hj; simp [vkHlrProjectFrontTris] at hj
  | cons x xs ih =>
    have hxWf : VkHlrTri3Wf c x := hWf 0 (by simp)
    have hRest := ih (fun i hi => hWf (i + 1) (Nat.succ_lt_succ hi))
    simp only [vkHlrProjectFrontTris]
    split
    · next hPos =>
      intro j hj
      match j with
      | 0 =>
        dsimp only [List.getElem_cons_zero, VkHlrProjTriWf, vkHlrProjectTri,
          VkHlrProjTriModel.calcArea2]
        exact ⟨hxWf.2.2.2.2.2.2.2.2.2.1.1, hxWf.2.2.2.2.2.2.2.2.2.1.2.1,
          hxWf.2.2.2.2.2.2.2.2.2.1.2.2, hxWf.2.2.2.2.2.2.2.2.2.2.1.1,
          hxWf.2.2.2.2.2.2.2.2.2.2.1.2.1, hxWf.2.2.2.2.2.2.2.2.2.2.1.2.2,
          hxWf.2.2.2.2.2.2.2.2.2.2.2.1, hxWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hxWf.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl, hPos⟩
      | j + 1 => exact hRest j (Nat.lt_of_succ_lt_succ hj)
    · exact hRest

private theorem vkHlr_emitPolySilhEdgesAux_append (c : VkHlrCameraModel) (mode idx : Nat)
    (xs ys : List VkHlrPolyEdgeModel) :
    vkHlrEmitPolySilhEdgesAux c mode idx (xs ++ ys) =
      vkHlrEmitPolySilhEdgesAux c mode idx xs ++
      vkHlrEmitPolySilhEdgesAux c mode (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [vkHlrEmitPolySilhEdgesAux]
  | cons x xs ih =>
    simp only [List.cons_append, vkHlrEmitPolySilhEdgesAux, List.length_cons]
    have hIdx : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [ih (idx + 1), hIdx]
    split <;> simp

public theorem vkHlr_emitPolySilhEdgesAux_length_le (c : VkHlrCameraModel) (mode idx : Nat)
    (xs : List VkHlrPolyEdgeModel) :
    (vkHlrEmitPolySilhEdgesAux c mode idx xs).length ≤ xs.length := by
  induction xs generalizing idx with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [vkHlrEmitPolySilhEdgesAux, List.length_cons]
    have h := ih (idx + 1)
    split
    · omega
    · simp only [List.length_cons]; omega

private theorem vkHlr_emitPolySilhEdges_take_le (c : VkHlrCameraModel) (mode : Nat)
    (xs : List VkHlrPolyEdgeModel) (k : Nat) :
    (vkHlrEmitPolySilhEdges c mode (xs.take k)).length ≤
      (vkHlrEmitPolySilhEdges c mode xs).length := by
  unfold vkHlrEmitPolySilhEdges
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [vkHlr_emitPolySilhEdgesAux_append, List.length_append]; omega

public theorem vkHlr_emitPolySilhEdgesAux_all_wf {c : VkHlrCameraModel} {mode : Nat}
    (idx : Nat) (xs : List VkHlrPolyEdgeModel)
    (hWf : ∀ (i : Nat) (hi : i < xs.length), VkHlrPolyEdgeWf c (xs[i]'hi)) :
    ∀ (j : Nat) (hj : j < (vkHlrEmitPolySilhEdgesAux c mode idx xs).length),
      VkHlrProjEdgeWf ((vkHlrEmitPolySilhEdgesAux c mode idx xs)[j]'hj) := by
  induction xs generalizing idx with
  | nil => intro j hj; simp [vkHlrEmitPolySilhEdgesAux] at hj
  | cons x xs ih =>
    have hxWf : VkHlrPolyEdgeWf c x := hWf 0 (by simp)
    have hRest := ih (idx + 1) (fun i hi => hWf (i + 1) (Nat.succ_lt_succ hi))
    simp only [vkHlrEmitPolySilhEdgesAux]
    split
    · exact hRest
    · intro j hj
      match j with
      | 0 =>
        dsimp only [List.getElem_cons_zero, VkHlrProjEdgeWf]
        exact ⟨hxWf.2.2.2.2.2.2.2.2.1.1, hxWf.2.2.2.2.2.2.2.2.1.2.1,
          hxWf.2.2.2.2.2.2.2.2.1.2.2, hxWf.2.2.2.2.2.2.2.2.2.1,
          hxWf.2.2.2.2.2.2.2.2.2.2.1, hxWf.2.2.2.2.2.2.2.2.2.2.2⟩
      | j + 1 => exact hRest j (Nat.lt_of_succ_lt_succ hj)

/-! ## 2. WP Proof `7`: `brep_vkhlr_project_front_tris` -/

private theorem vkHlr_projTris_fail {P : Prop} {OkM : Mem 64 → Prop}
    {outPtr nOutPtr nOut0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (rc : BitVec 64) (hRc : rc = 5#64 ∨ rc = 6#64)
    (hNotP : ¬ P) (hMem : (VkHlrProjTriSlots outPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') →
      (rc ≠ 1#64 → (VkHlrProjTriSlots outPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m') →
      Q (rc, ()) m')) : Q (rc, ()) m' := by
  have hNe1 : rc ≠ 1#64 := by rcases hRc with rfl | rfl <;> decide
  exact hQ.val rc m' (Or.inr hRc)
    ⟨fun h => absurd h hNe1, fun hp => False.elim (hNotP hp)⟩
    (fun h => absurd h hNe1) (fun _ => hMem)

private theorem vkHlr_projTris_fail6 {P : Prop} {OkM : Mem 64 → Prop}
    {outPtr nOutPtr nOut0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (hNotP : ¬ P)
    (hMem : (VkHlrProjTriSlots outPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') →
      (rc ≠ 1#64 → (VkHlrProjTriSlots outPtr cap ⋆ cell64 nOutPtr nOut0 ⋆ R) m') →
      Q (rc, ()) m')) : Q (6#64, ()) m' :=
  vkHlr_projTris_fail 6#64 (Or.inr rfl) hNotP hMem hQ

private theorem vkHlr_projTris_step_proj_ok {c : VkHlrCameraModel} {x y z : Int}
    (hCam : VkHlrCameraOk c) (hx : vkHlrInCoord x) (hy : vkHlrInCoord y) (hz : vkHlrInCoord z) :
    let pp := vkHlrProjectPt c x y z
    vkHlrInI64 pp.u ∧ vkHlrInI64 pp.v ∧ vkHlrInI64 pp.depth := by
  have hb := vkHlr_projectPt_bound hCam.1 hx hy hz
  exact ⟨vkHlr_inI64_of_bound hb.1 (by decide), vkHlr_inI64_of_bound hb.2.1 (by decide),
    vkHlr_inI64_of_bound hb.2.2 (by decide)⟩

/-- 7. WP proof for `brep_vkhlr_project_front_tris`. -/
public theorem brep_vkhlr_project_front_tris_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrProjectFrontTrisSpec xs m Q X →
      Func.wp Γ brep_vkhlr_project_front_tris.body xs m Q X := by
  dsimp only [brep_vkhlr_project_front_tris]
  rintro ⟨camPtr, trisPtr, nTrisBv, outPtr, capBv, nOutPtr, ⟨⟩⟩ m Q X
    ⟨cam, tris, nOut0, R, rfl, hCapLt, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame (P := VkHlrProjTriSlots _ _ ⋆ cell64 _ _)
    (by fperm hm) (fun mR h => (hRoR mR h).1)
  have hRoT := vkHlr_tri3RoArrayAt_frame (P := VkHlrProjTriSlots _ _ ⋆ cell64 _ _)
    (by fperm hm) (fun mR h => (hRoR mR h).2)
  have hTLt : tris.length < 2 ^ 64 := Nat.lt_trans hRoT.1 (by decide)
  have hCap64 : capBv.toNat < 2 ^ 64 := Nat.lt_trans hCapLt (by decide)
  have hModT := Nat.mod_eq_of_lt hTLt
  have hMaxN : (0x03FFFFFF : BitVec 64).toNat = vkHlrMaxCount := rfl
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_project_front_tris_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rcC hRcC hIffC => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact vkHlr_projTris_fail6 (fun h => hc (hIffC.mpr h.1)) hm hQ
    · ftactic =>
        rw [hMaxN, hModT] at hc
        exact vkHlr_projTris_fail6 (fun h => Nat.not_le_of_gt hc h.2.1) hm hQ
    ftactic =>
    rename_i hCam1Bv
    have hCamOk : VkHlrCameraOk cam := hIffC.mp hCam1Bv
    have hTLeMax : tris.length ≤ vkHlrMaxCount := by
      rw [hMaxN, hModT] at hc; exact Nat.not_lt.mp hc
    rcases hRoC with ⟨_, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, _, _, _, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lox
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 loy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 loz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lux
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldz
      fsteps_nogrp
      ftactic =>
      clear lox loy loz lux luy luz lvx lvy lvz ldx ldy ldz hRoT
      floop_inv
        (inv := fun (cnt, i, ()) ml =>
          let cur := vkHlrProjectFrontTris cam (tris.take i.toNat)
          i.toNat ≤ tris.length ∧
          cnt = BitVec.ofNat 64 cur.length ∧
          cur.length ≤ capBv.toNat ∧
          (∀ (r : Nat) (hr : r < tris.length), r < i.toNat → VkHlrTri3Wf cam (tris[r]'hr)) ∧
          (VkHlrProjTriArrayAt outPtr cur ⋆
           VkHlrProjTriSlots (outPtr + BitVec.ofNat 64 (96 * cur.length))
             (capBv.toNat - cur.length) ⋆ cell64 nOutPtr nOut0 ⋆ R) ml)
        (μ := fun (_, i, ()) => tris.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hr => False.elim (Nat.not_lt_zero _ hr), ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, vkHlrProjectFrontTris,
          VkHlrProjTriArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        fperm hm
      · rename_i ml ih hiLe hCntEq hCurCap hPrevWf hmL
        subst hCntEq
        let cur := vkHlrProjectFrontTris cam (tris.take i.toNat)
        have hCur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hCurCap hCap64
        have hWeakFail : (VkHlrProjTriSlots outPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) ml := by
          have hmL' : (VkHlrProjTriArrayAt outPtr cur ⋆
              VkHlrProjTriSlots (outPtr + BitVec.ofNat 64 (96 * cur.length))
                (capBv.toNat - cur.length) ⋆ (cell64 nOutPtr nOut0 ⋆ R)) ml := by fperm hmL
          have h := vkHlr_projTriArrayAt_weaken_frame (R := cell64 nOutPtr nOut0 ⋆ R) hmL'
          rw [Nat.add_sub_cancel' hCurCap] at h; fperm h
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < tris.length := by rwa [hModT] at hc
              have hi1 := vkHlr_bv64_inc hiLt hTLt
              have hRoT' := vkHlr_tri3RoArrayAt_frame
                (P := VkHlrProjTriArrayAt _ _ ⋆ VkHlrProjTriSlots _ _ ⋆ cell64 _ _)
                (by fperm hmL) (fun mR h => (hRoR mR h).2)
              have hTi := hRoT'.2 i.toNat hiLt
              rw [← vkHlr_bv64_mul96] at hTi
              let t := tris[i.toNat]'hiLt
              rcases hTi with ⟨hx0I, hy0I, hz0I, hx1I, hy1I, hz1I, hx2I, hy2I, hz2I, hfI, _, _,
                lx0, ly0, lz0, lx1, ly1, lz1, lx2, ly2, lz2, lfid, _, _⟩
              sym =>
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx2
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly2
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz2
                ftactic => clear lx0 ly0 lz0 lx1 ly1 lz1 lx2 ly2 lz2 lfid hRoT'
                fsteps_nogrp
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hx0I hc (h.2.2.1 i.toNat hiLt).1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hy0I hc (h.2.2.1 i.toNat hiLt).2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hz0I hc (h.2.2.1 i.toNat hiLt).2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hx1I hc (h.2.2.1 i.toNat hiLt).2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hy1I hc (h.2.2.1 i.toNat hiLt).2.2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hz1I hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hx2I hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hy2I hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    exact vkHlr_projTris_fail6
                      (fun h => vkHlr_bv64_coord_fail hz2I hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.1)
                      hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx0I hx0B) (vkHlr_bv64_coord_ok hy0I hy0B)
                      (vkHlr_bv64_coord_ok hz0I hz0B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx0I hx0B) (vkHlr_bv64_coord_ok hy0I hy0B)
                      (vkHlr_bv64_coord_ok hz0I hz0B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1.2.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx0I hx0B) (vkHlr_bv64_coord_ok hy0I hy0B)
                      (vkHlr_bv64_coord_ok hz0I hz0B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.2.2 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1.2.2) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx1I hx1B) (vkHlr_bv64_coord_ok hy1I hy1B)
                      (vkHlr_bv64_coord_ok hz1I hz1B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx1I hx1B) (vkHlr_bv64_coord_ok hy1I hy1B)
                      (vkHlr_bv64_coord_ok hz1I hz1B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1.2.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx1I hx1B) (vkHlr_bv64_coord_ok hy1I hy1B)
                      (vkHlr_bv64_coord_ok hz1I hz1B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.2.2 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1.2.2) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _ _ _ _
                    have hp2 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx2I hx2B) (vkHlr_bv64_coord_ok hy2I hy2B)
                      (vkHlr_bv64_coord_ok hz2I hz2B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _ _ _ _ _
                    have hp2 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx2I hx2B) (vkHlr_bv64_coord_ok hy2I hy2B)
                      (vkHlr_bv64_coord_ok hz2I hz2B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp2.2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1) hWeakFail hQ
                · ftactic =>
                    rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B _ _ _ _ _ _ _ _
                    have hp2 := vkHlr_projTris_step_proj_ok hCamOk
                      (vkHlr_bv64_coord_ok hx2I hx2B) (vkHlr_bv64_coord_ok hy2I hy2B)
                      (vkHlr_bv64_coord_ok hz2I hz2B)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc
                    exact vkHlr_projTris_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp2.2.2 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2) hWeakFail hQ
                ftactic =>
                rename_i hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B
                  huaB hvaB hzaB hubB hvbB hzbB hucB hvcB
                have hx0 := vkHlr_bv64_coord_ok hx0I hx0B
                have hy0 := vkHlr_bv64_coord_ok hy0I hy0B
                have hz0 := vkHlr_bv64_coord_ok hz0I hz0B
                have hx1 := vkHlr_bv64_coord_ok hx1I hx1B
                have hy1 := vkHlr_bv64_coord_ok hy1I hy1B
                have hz1 := vkHlr_bv64_coord_ok hz1I hz1B
                have hx2 := vkHlr_bv64_coord_ok hx2I hx2B
                have hy2 := vkHlr_bv64_coord_ok hy2I hy2B
                have hz2 := vkHlr_bv64_coord_ok hz2I hz2B
                have hp0 := vkHlr_projTris_step_proj_ok hCamOk hx0 hy0 hz0
                have hp1 := vkHlr_projTris_step_proj_ok hCamOk hx1 hy1 hz1
                have hp2 := vkHlr_projTris_step_proj_ok hCamOk hx2 hy2 hz2
                rw [vkHlr_bv64_dot3_sub_toNat] at huaB hvaB hzaB hubB hvbB hzbB hucB hvcB hc
                have hua := vkHlr_bv64_coord_ok hp0.1 huaB
                have hva := vkHlr_bv64_coord_ok hp0.2.1 hvaB
                have hza := vkHlr_bv64_coord_ok hp0.2.2 hzaB
                have hub := vkHlr_bv64_coord_ok hp1.1 hubB
                have hvb := vkHlr_bv64_coord_ok hp1.2.1 hvbB
                have hzb := vkHlr_bv64_coord_ok hp1.2.2 hzbB
                have huc := vkHlr_bv64_coord_ok hp2.1 hucB
                have hvc := vkHlr_bv64_coord_ok hp2.2.1 hvcB
                have hzc := vkHlr_bv64_coord_ok hp2.2.2 hc
                have hTriWf : VkHlrTri3Wf cam t :=
                  ⟨hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2,
                   ⟨hua, hva, hza⟩, ⟨hub, hvb, hzb⟩, ⟨huc, hvc, hzc⟩⟩
                clear hx0B hy0B hz0B hx1B hy1B hz1B hx2B hy2B hz2B
                  huaB hvaB hzaB hubB hvbB hzbB hucB hvcB hc
                  hx0I hy0I hz0I hx1I hy1I hz1I hx2I hy2I hz2I
                let pt := vkHlrProjectTri cam t
                have hAreaI := vkHlr_inI64_of_bound
                  (vkHlr_orient2d_bound hua hva hub hvb huc hvc) (by decide)
                let curNext := vkHlrProjectFrontTris cam (tris.take (i.toNat + 1))
                have hTakeSucc : curNext =
                    cur ++ (if 0 < pt.area2 then [pt] else []) := by
                  dsimp only [curNext, cur, pt, t]
                  rw [List.take_succ_eq_append_getElem hiLt, vkHlr_projectFrontTris_append]
                  simp only [vkHlrProjectFrontTris]
                apply wp_join_group (ts := [i64])
                  (P := fun (cnt', ()) m' =>
                    cnt' = BitVec.ofNat 64 curNext.length ∧
                    curNext.length ≤ capBv.toNat ∧
                    (VkHlrProjTriArrayAt outPtr curNext ⋆
                     VkHlrProjTriSlots (outPtr + BitVec.ofNat 64 (96 * curNext.length))
                       (capBv.toNat - curNext.length) ⋆ cell64 nOutPtr nOut0 ⋆ R) m')
                · rintro _Jp ⟨cnt', ⟨⟩⟩ m' ⟨rfl, hCapN, hmN⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact vkHlr_loop_dec hiLt hi1
                    · ftactic =>
                        rw [hi1]
                        refine ⟨Nat.succ_le_of_lt hiLt, rfl, hCapN, fun r hr hlt => ?_, hmN⟩
                        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                        · exact hTriWf
                        · exact hPrevWf r hr hlt'
                · intro _Jp _hJp
                  clear hTriWf hx0 hy0 hz0 hx1 hy1 hz1 hx2 hy2 hz2
                    hua hva hza hub hvb hzb huc hvc hzc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hAreaPosBv
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                          vkHlr_bv64_ofInt_add] at hAreaPosBv
                        have hPos : 0 < pt.area2 :=
                          (vkHlr_bv64_ofInt_slt_true_iff h0I hAreaI).mp hAreaPosBv
                        rw [Nat.mod_eq_of_lt hCur64] at hc
                        have hNextGt : capBv.toNat < curNext.length := by
                          rw [hTakeSucc]; simp only [hPos, ite_true, List.length_append,
                            List.length_singleton]; omega
                        have hTotGt : capBv.toNat < (vkHlrProjectFrontTris cam tris).length :=
                          Nat.lt_of_lt_of_le hNextGt
                            (vkHlr_projectFrontTris_take_le cam tris (i.toNat + 1))
                        exact vkHlr_projTris_fail 5#64 (Or.inl rfl)
                          (fun h => Nat.not_le_of_gt hTotGt h.2.2.2) hWeakFail hQ
                    · ftactic =>
                        rename_i hAreaPosBv
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                          vkHlr_bv64_ofInt_add] at hAreaPosBv
                        have hPos : 0 < pt.area2 :=
                          (vkHlr_bv64_ofInt_slt_true_iff h0I hAreaI).mp hAreaPosBv
                        rw [Nat.mod_eq_of_lt hCur64] at hc
                        have hLtCap : cur.length < capBv.toNat := Nat.lt_of_not_ge hc
                        have hNextEq : curNext = cur ++ [pt] := by
                          rw [hTakeSucc]; simp only [hPos, ite_true]
                        have hSplit1 : capBv.toNat - cur.length =
                            1 + (capBv.toNat - (cur.length + 1)) := by omega
                        have hPtr : outPtr + BitVec.ofNat 64 cur.length * (96 : BitVec 64) =
                            outPtr + BitVec.ofNat 64 (96 * cur.length) := by
                          rw [vkHlr_bv64_mul96, vkHlr_bv64_ofNat_toNat hCur64]
                        have hm1 : (VkHlrProjTriSlot (outPtr + BitVec.ofNat 64 (96 * cur.length)) ⋆
                            (VkHlrProjTriArrayAt outPtr cur ⋆
                             VkHlrProjTriSlots
                               (outPtr + BitVec.ofNat 64 (96 * cur.length) + 96#64)
                               (capBv.toNat - (cur.length + 1)) ⋆
                             cell64 nOutPtr nOut0 ⋆ R)) ml := by
                          have hm' := hmL
                          rw [hSplit1, vkHlr_projTriSlots_split_add] at hm'
                          simp only [VkHlrProjTriSlots] at hm'
                          have h96 : (96 * 1 : Nat) = 96 := rfl
                          rw [h96] at hm'; fperm hm'
                        have hPadLt : pt.pad < 2 ^ 64 := by dsimp only [pt, vkHlrProjectTri]; decide
                        obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11,
                            hLd10, hmS⟩ :=
                          vkHlr_store_projTriSlot pt hp0.1 hp0.2.1 hp0.2.2 hp1.1 hp1.2.1 hp1.2.2
                            hp2.1 hp2.2.1 hp2.2.2 hAreaI hfI hPadLt hm1
                        have hmS0 := hmS
                        rw [← hPtr] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11 hLd10
                        have hAdd1 : BitVec.ofNat 64 cur.length + 1#64 =
                            BitVec.ofNat 64 curNext.length := by
                          rw [hNextEq, List.length_append, List.length_singleton,
                            show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                            vkHlr_bv64_ofNat_add]
                        have hPtrNext : outPtr + BitVec.ofNat 64 (96 * cur.length) + 96#64 =
                            outPtr + BitVec.ofNat 64 (96 * curNext.length) := by
                          rw [hNextEq, List.length_append, List.length_singleton, BitVec.add_assoc,
                            show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
                            vkHlr_bv64_ofNat_add, ← Nat.mul_succ]
                        have lfid' : loadVal _ i64 (trisPtr + i * 96#64 + 72#64) =
                            some (BitVec.ofNat 64 t.faceId) :=
                          hLd10 _ _ fun mR hR => by
                            rw [hPtr] at hR
                            have hT' := vkHlr_tri3RoArrayAt_frame
                              (P := VkHlrProjTriArrayAt outPtr cur ⋆
                                VkHlrProjTriSlots
                                  (outPtr + BitVec.ofNat 64 (96 * cur.length) + 96#64)
                                  (capBv.toNat - (cur.length + 1)) ⋆ cell64 nOutPtr nOut0)
                              (by fperm hR) (fun m0 h0 => (hRoR m0 h0).2)
                            have h1 :=
                              (hT'.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            rwa [← vkHlr_bv64_mul96] at h1
                        have hd := @vkHlr_bv64_dot3_sub_eq
                        sym =>
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok0
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok1
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok2
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok3
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok4
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok5
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok6
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok7
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok8
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq (by
                            simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                              vkHlr_bv64_ofInt_add]; rfl) ok9
                          fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lfid'
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok10
                          fsteps_nogrp; ftactic => apply vkHlr_wp_store64_imm_w rfl ok11
                          fsteps_nogrp
                          ftactic =>
                          refine ⟨hAdd1,
                            by rw [hNextEq, List.length_append, List.length_singleton]; omega, ?_⟩
                          rw [hPtr, show (0 : BitVec 64) = BitVec.ofNat 64 pt.pad from rfl]
                          rw [hNextEq, vkHlr_projTriArrayAt_append]; simp only [VkHlrProjTriArrayAt]
                          rw [← hNextEq, ← hPtrNext, hNextEq, List.length_append,
                            List.length_singleton]
                          fperm hmS0
                    · ftactic =>
                        simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                          vkHlr_bv64_ofInt_add] at hc
                        have hNotPos : ¬ (0 < pt.area2) := by
                          have h := (vkHlr_bv64_ofInt_slt_false_iff h0I hAreaI).mp hc
                          dsimp only [pt, t, vkHlrProjectTri, vkHlrOrient2d, vkHlrProjectPt] at h ⊢
                          omega
                        have hNextEq : curNext = cur := by
                          rw [hTakeSucc]; simp only [hNotPos, ite_false, List.append_nil]
                        rw [hNextEq]; exact ⟨rfl, hCurCap, hmL⟩
          · ftactic =>
              rename_i hmFin _
              rw [hModT] at hc
              have hiEq : i.toNat = tris.length := Nat.le_antisymm hiLe (Nat.not_lt.mp hc)
              have hCurAll : cur = vkHlrProjectFrontTris cam tris := by
                dsimp only [cur]; rw [hiEq, List.take_length]
              have hAllWf : ∀ r (hr : r < tris.length), VkHlrTri3Wf cam (tris[r]'hr) :=
                fun r hr => hPrevWf r hr (hiEq ▸ hr)
              exact hQ.val 1#64 _ (Or.inl rfl)
                ⟨fun _ => ⟨hCamOk, hTLeMax, hAllWf, hCurAll ▸ hCurCap⟩, fun _ => rfl⟩
                (fun _ => by rw [← hCurAll]; fperm hmFin)
                (fun h => absurd rfl h)

/-! ## 3. WP Proof `8`: `brep_vkhlr_emit_poly_silh_edges` -/

private theorem vkHlr_emitPoly_fail {P : Prop} {OkM : Mem 64 → Prop}
    {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat} {R : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (rc : BitVec 64) (hRc : rc = 5#64 ∨ rc = 6#64)
    (hNotP : ¬ P)
    (hMem : (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') →
      (rc ≠ 1#64 →
        (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m') →
      Q (rc, ()) m')) : Q (rc, ()) m' := by
  have hNe1 : rc ≠ 1#64 := by rcases hRc with rfl | rfl <;> decide
  exact hQ.val rc m' (Or.inr hRc)
    ⟨fun h => absurd h hNe1, fun hp => False.elim (hNotP hp)⟩
    (fun h => absurd h hNe1) (fun _ => hMem)

private theorem vkHlr_emitPoly_fail6 {P : Prop} {OkM : Mem 64 → Prop}
    {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat} {R : Mem 64 → Prop}
    {Q : Cont [i64]} {m' : Mem 64} (hNotP : ¬ P)
    (hMem : (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m')
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') →
      (rc ≠ 1#64 →
        (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m') →
      Q (rc, ()) m')) : Q (6#64, ()) m' :=
  vkHlr_emitPoly_fail 6#64 (Or.inr rfl) hNotP hMem hQ

private theorem vkHlr_dot3_inI64 {a b c x y z : Int}
    (ha : vkHlrInCoord a) (hb : vkHlrInCoord b) (hc : vkHlrInCoord c)
    (hx : vkHlrInCoord x) (hy : vkHlrInCoord y) (hz : vkHlrInCoord z) :
    vkHlrInI64 (a * x + b * y + c * z) := by
  have h1 := vkHlr_abs_mul_le ha hx
  have h2 := vkHlr_abs_mul_le hb hy
  have h3 := vkHlr_abs_mul_le hc hz
  unfold vkHlrCoordBound at h1 h2 h3
  exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 36) ⟨by omega, by omega⟩ (by decide)

private theorem vkHlr_cross_comp_inI64 {a b c d : Int}
    (ha : vkHlrInCoord a) (hb : vkHlrInCoord b) (hc : vkHlrInCoord c) (hd : vkHlrInCoord d) :
    vkHlrInI64 (a * b - c * d) := by
  have h1 := vkHlr_abs_mul_le ha hb
  have h2 := vkHlr_abs_mul_le hc hd
  unfold vkHlrCoordBound at h1 h2
  exact vkHlr_inI64_of_bound (A := 2 * 2 ^ 36) ⟨by omega, by omega⟩ (by decide)

private theorem vkHlr_classify_coplanar {c : VkHlrCameraModel} {e : VkHlrPolyEdgeModel}
    {mode : Nat}
    (hcx : e.nly * e.nrz - e.nlz * e.nry = 0) (hcy : e.nlz * e.nrx - e.nlx * e.nrz = 0)
    (hcz : e.nlx * e.nry - e.nly * e.nrx = 0)
    (hDot : 0 < e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz) :
    vkHlrClassifyPolyEdge c e mode = 0 := by
  unfold vkHlrClassifyPolyEdge; dsimp only
  simp only [hcx, hcy, hcz, hDot, and_self, ite_true]

private theorem vkHlr_classify_silh {c : VkHlrCameraModel} {e : VkHlrPolyEdgeModel} {mode : Nat}
    (hNotCopl : ¬ (e.nly * e.nrz - e.nlz * e.nry = 0 ∧ e.nlz * e.nrx - e.nlx * e.nrz = 0 ∧
      e.nlx * e.nry - e.nly * e.nrx = 0 ∧
      0 < e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz))
    (h : vkHlrSignInt (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) *
      vkHlrSignInt (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz) ≤ 0) :
    vkHlrClassifyPolyEdge c e mode = vkHlrEdgeSilhouette := by
  unfold vkHlrClassifyPolyEdge; dsimp only
  simp only [hNotCopl, h, ite_false, ite_true]

private theorem vkHlr_classify_mode0 {c : VkHlrCameraModel} {e : VkHlrPolyEdgeModel} {mode : Nat}
    (hNotCopl : ¬ (e.nly * e.nrz - e.nlz * e.nry = 0 ∧ e.nlz * e.nrx - e.nlx * e.nrz = 0 ∧
      e.nlx * e.nry - e.nly * e.nrx = 0 ∧
      0 < e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz))
    (h1 : 0 < vkHlrSignInt (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) *
      vkHlrSignInt (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz)) (h2 : mode = 0) :
    vkHlrClassifyPolyEdge c e mode = 0 := by
  unfold vkHlrClassifyPolyEdge; dsimp only
  have h1' : ¬ (vkHlrSignInt (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) *
      vkHlrSignInt (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz) ≤ 0) := by omega
  simp only [hNotCopl, h1', h2, ite_false, ite_true]

private theorem vkHlr_classify_crease {c : VkHlrCameraModel} {e : VkHlrPolyEdgeModel}
    {mode : Nat}
    (hNotCopl : ¬ (e.nly * e.nrz - e.nlz * e.nry = 0 ∧ e.nlz * e.nrx - e.nlx * e.nrz = 0 ∧
      e.nlx * e.nry - e.nly * e.nrx = 0 ∧
      0 < e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz))
    (h1 : 0 < vkHlrSignInt (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) *
      vkHlrSignInt (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz)) (h2 : mode ≠ 0) :
    vkHlrClassifyPolyEdge c e mode =
      if 0 < e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz then vkHlrEdgeCreaseFront
      else vkHlrEdgeCreaseBack := by
  unfold vkHlrClassifyPolyEdge; dsimp only
  have h1' : ¬ (vkHlrSignInt (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) *
      vkHlrSignInt (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz) ≤ 0) := by omega
  simp only [hNotCopl, h1', h2, ite_false]

private theorem vkHlr_signInt_prod_inI64 (dL dR : Int) :
    vkHlrInI64 (vkHlrSignInt dL * vkHlrSignInt dR) := by
  have h1 : -1 ≤ vkHlrSignInt dL ∧ vkHlrSignInt dL ≤ 1 := by
    unfold vkHlrSignInt; split <;> (try split) <;> omega
  have h2 : -1 ≤ vkHlrSignInt dR ∧ vkHlrSignInt dR ≤ 1 := by
    unfold vkHlrSignInt; split <;> (try split) <;> omega
  exact vkHlr_inI64_of_bound (vkHlr_abs_mul_le (A := 1) (B := 1) h1 h2) (by decide)

private theorem vkHlr_signInt_eq_of_pos {d : Int} (h : 0 < d) :
    BitVec.ofInt 64 (vkHlrSignInt d) = 1#64 := by
  unfold vkHlrSignInt; simp only [h, ite_true]; rfl

private theorem vkHlr_signInt_eq_of_neg {d : Int} (h : d < 0) :
    BitVec.ofInt 64 (vkHlrSignInt d) = 0#64 - 1#64 := by
  unfold vkHlrSignInt
  have hn : ¬ (0 < d) := by omega
  simp only [hn, h, ite_false, ite_true]; rfl

private theorem vkHlr_signInt_eq_of_zero {d : Int} (h1 : d ≤ 0) (h2 : 0 ≤ d) :
    BitVec.ofInt 64 (vkHlrSignInt d) = 0#64 := by
  unfold vkHlrSignInt
  have hn1 : ¬ (0 < d) := by omega
  have hn2 : ¬ (d < 0) := by omega
  simp only [hn1, hn2, ite_false]; rfl

private theorem vkHlr_emitPoly_unpack {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m) :
    cap < 2 ^ 64 ∧ cnt0 < 2 ^ 64 ∧ pad0 < 2 ^ 64 ∧
    (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
     cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆
     VkHlrProjEdgeSlots dstPtr cap ⋆ R) m := by
  have hmBuf : (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆
      (VkHlrProjEdgeSlots dstPtr cap ⋆ R)) m := by fperm hm
  obtain ⟨mB, mRest, huB, hdjB, hBuf, hRest⟩ := sep_iff.mp hmBuf
  obtain ⟨h0, h1, h2, hCells⟩ := vkHlr_edgeBufAt_unfold hBuf
  refine ⟨h0, h1, h2, ?_⟩
  have hS : ((cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0)) ⋆
      (VkHlrProjEdgeSlots dstPtr cap ⋆ R)) m := sep_iff.mpr ⟨mB, mRest, huB, hdjB, hCells, hRest⟩
  fperm hS

private theorem vkHlr_emitPoly_weaken {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {cur : List VkHlrProjEdgeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : cap < 2 ^ 64) (h1 : cnt0 < 2 ^ 64) (h2 : pad0 < 2 ^ 64) (hLe : cur.length ≤ cap)
    (hm : (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
      VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆ R) m) :
    (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m := by
  have hm' : (VkHlrProjEdgeArrayAt dstPtr cur ⋆
      VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆
      ((cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
        cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
        cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0)) ⋆ R)) m := by fperm hm
  have hw := vkHlr_projEdgeArrayAt_weaken_frame hm'
  rw [Nat.add_sub_cancel' hLe] at hw
  have hS : ((cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0)) ⋆
      (VkHlrProjEdgeSlots dstPtr cap ⋆ R)) m := by fperm hw
  obtain ⟨m1, m2, hu, hdj, ha, hb⟩ := sep_iff.mp hS
  have h3 : (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆
      (VkHlrProjEdgeSlots dstPtr cap ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_edgeBufAt_fold h0 h1 h2 ha, hb⟩
  fperm h3

private theorem vkHlr_emitPoly_pack_out {bufPtr dstPtr : BitVec 64} {cap pad0 : Nat}
    {cur : List VkHlrProjEdgeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : cap < 2 ^ 64) (h1 : cur.length < 2 ^ 64) (h2 : pad0 < 2 ^ 64)
    (hm : (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cur.length) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
      VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆ R) m) :
    (VkHlrEdgeBufAt bufPtr dstPtr cap cur.length pad0 ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
      VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆ R)
      m := by
  have hm2 : ((cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cur.length) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0)) ⋆
      (VkHlrProjEdgeArrayAt dstPtr cur ⋆
       VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length))
         (cap - cur.length) ⋆ R)) m := by fperm hm
  obtain ⟨m1, m2, hu, hdj, ha, hb⟩ := sep_iff.mp hm2
  have h3 : (VkHlrEdgeBufAt bufPtr dstPtr cap cur.length pad0 ⋆
      (VkHlrProjEdgeArrayAt dstPtr cur ⋆
       VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length))
         (cap - cur.length) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, vkHlr_edgeBufAt_fold h0 h1 h2 ha, hb⟩
  fperm h3

private theorem vkHlr_emitPoly_fail_or3 {a b c : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b)
    (hc : vkHlrInI64 c)
    (hOr : (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b ||| BitVec.ofInt 64 c) = 0) :
    ¬ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) := by
  have h0 := (vkHlr_bv64_or3_eq_zero_iff _ _ _).mp hOr
  rintro (h | h | h)
  · exact h ((vkHlr_bv64_ofInt_eq_zero_iff ha).mp h0.1)
  · exact h ((vkHlr_bv64_ofInt_eq_zero_iff hb).mp h0.2.1)
  · exact h ((vkHlr_bv64_ofInt_eq_zero_iff hc).mp h0.2.2)

private theorem vkHlr_classifyPolyEdge_lt64 (c : VkHlrCameraModel) (e : VkHlrPolyEdgeModel)
    (mode : Nat) : vkHlrClassifyPolyEdge c e mode < 2 ^ 64 := by
  unfold vkHlrClassifyPolyEdge; dsimp only
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split <;> decide

private theorem vkHlr_emitPoly_split_slot {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {cur : List VkHlrProjEdgeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLt : cur.length < cap)
    (hmL : (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
      cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
      VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆ R) m) :
    (VkHlrProjEdgeSlot (dstPtr + BitVec.ofNat 64 (64 * cur.length)) ⋆
      (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
       cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
       VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length) + 64#64)
         (cap - (cur.length + 1)) ⋆ R)) m := by
  have hSplit1 : cap - cur.length = 1 + (cap - (cur.length + 1)) := by omega
  rw [hSplit1, vkHlr_projEdgeSlots_split_add] at hmL
  simp only [VkHlrProjEdgeSlots] at hmL
  have h64 : (64 * 1 : Nat) = 64 := rfl
  rw [h64] at hmL; fperm hmL

private theorem vkHlr_emitPoly_step_frame {bufPtr dstPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {cur : List VkHlrProjEdgeModel} {outE : VkHlrProjEdgeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hmS : (VkHlrProjEdgeAt (dstPtr + BitVec.ofNat 64 (64 * cur.length)) outE ⋆
      (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
       cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
       VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length) + 64#64)
         (cap - (cur.length + 1)) ⋆ R)) m) :
    (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
     cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr (cur ++ [outE]) ⋆
     VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * (cur ++ [outE]).length))
       (cap - (cur ++ [outE]).length) ⋆ R) m := by
  have hPtrNext : dstPtr + BitVec.ofNat 64 (64 * cur.length) + 64#64 =
      dstPtr + BitVec.ofNat 64 (64 * (cur ++ [outE]).length) := by
    rw [List.length_append, List.length_singleton, BitVec.add_assoc,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      vkHlr_bv64_ofNat_add, ← Nat.mul_succ]
  rw [vkHlr_projEdgeArrayAt_append]; simp only [VkHlrProjEdgeArrayAt]
  rw [← hPtrNext, List.length_append, List.length_singleton]; fperm hmS

private theorem vkHlr_emitPoly_geom_inI64 {c : VkHlrCameraModel} {e : VkHlrPolyEdgeModel}
    (hCam : VkHlrCameraOk c) (hEdge : VkHlrPolyEdgeWf c e) :
    vkHlrInI64 (e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz) ∧
    vkHlrInI64 (e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz) ∧
    vkHlrInI64 (e.nly * e.nrz - e.nlz * e.nry) ∧
    vkHlrInI64 (e.nlz * e.nrx - e.nlx * e.nrz) ∧
    vkHlrInI64 (e.nlx * e.nry - e.nly * e.nrx) ∧
    vkHlrInI64 (e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz) :=
  ⟨vkHlr_dot3_inI64 hEdge.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.1.2.2.1
     hCam.1.2.2.2.2.2.2.2.2.2.2.1 hCam.1.2.2.2.2.2.2.2.2.2.2.2.1 hCam.1.2.2.2.2.2.2.2.2.2.2.2.2,
   vkHlr_dot3_inI64 hEdge.2.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.2.1.2.2.1
     hCam.1.2.2.2.2.2.2.2.2.2.2.1 hCam.1.2.2.2.2.2.2.2.2.2.2.2.1 hCam.1.2.2.2.2.2.2.2.2.2.2.2.2,
   vkHlr_cross_comp_inI64 hEdge.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.2.1.2.2.1
     hEdge.2.2.2.2.2.2.1.2.2.1 hEdge.2.2.2.2.2.2.2.1.2.1,
   vkHlr_cross_comp_inI64 hEdge.2.2.2.2.2.2.1.2.2.1 hEdge.2.2.2.2.2.2.2.1.1
     hEdge.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.2.1.2.2.1,
   vkHlr_cross_comp_inI64 hEdge.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.2.1.2.1
     hEdge.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.2.1.1,
   vkHlr_dot3_inI64 hEdge.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.1.2.2.1
     hEdge.2.2.2.2.2.2.2.1.1 hEdge.2.2.2.2.2.2.2.1.2.1 hEdge.2.2.2.2.2.2.2.1.2.2.1⟩

private theorem vkHlr_emitPoly_dot3_pos {a b c d e f : Int}
    (hI : vkHlrInI64 (a * d + b * e + c * f))
    (hc : (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 a * BitVec.ofInt 64 d +
      BitVec.ofInt 64 b * BitVec.ofInt 64 e + BitVec.ofInt 64 c * BitVec.ofInt 64 f) = true) :
    0 < a * d + b * e + c * f := by
  simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
  exact (vkHlr_bv64_ofInt_slt_true_iff ⟨by decide, by decide⟩ hI).mp hc

private theorem vkHlr_emitPoly_dot3_le {a b c d e f : Int}
    (hI : vkHlrInI64 (a * d + b * e + c * f))
    (hc : (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 a * BitVec.ofInt 64 d +
      BitVec.ofInt 64 b * BitVec.ofInt 64 e + BitVec.ofInt 64 c * BitVec.ofInt 64 f) = false) :
    a * d + b * e + c * f ≤ 0 := by
  simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
  exact (vkHlr_bv64_ofInt_slt_false_iff ⟨by decide, by decide⟩ hI).mp hc

private theorem vkHlr_emitPoly_dot3_neg {a b c d e f : Int}
    (hI : vkHlrInI64 (a * d + b * e + c * f))
    (hc : (BitVec.ofInt 64 a * BitVec.ofInt 64 d + BitVec.ofInt 64 b * BitVec.ofInt 64 e +
      BitVec.ofInt 64 c * BitVec.ofInt 64 f).slt (BitVec.ofInt 64 0) = true) :
    a * d + b * e + c * f < 0 := by
  simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
  exact (vkHlr_bv64_ofInt_slt_true_iff hI ⟨by decide, by decide⟩).mp hc

private theorem vkHlr_emitPoly_dot3_ge {a b c d e f : Int}
    (hI : vkHlrInI64 (a * d + b * e + c * f))
    (hc : (BitVec.ofInt 64 a * BitVec.ofInt 64 d + BitVec.ofInt 64 b * BitVec.ofInt 64 e +
      BitVec.ofInt 64 c * BitVec.ofInt 64 f).slt (BitVec.ofInt 64 0) = false) :
    0 ≤ a * d + b * e + c * f := by
  simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
  exact (vkHlr_bv64_ofInt_slt_false_iff hI ⟨by decide, by decide⟩).mp hc

/-- 8. WP proof for `brep_vkhlr_emit_poly_silh_edges`. -/
public theorem brep_vkhlr_emit_poly_silh_edges_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrEmitPolySilhEdgesSpec xs m Q X →
      Func.wp Γ brep_vkhlr_emit_poly_silh_edges.body xs m Q X := by
  dsimp only [brep_vkhlr_emit_poly_silh_edges]
  rintro ⟨camPtr, esPtr, nEsBv, modeBv, bufPtr, ⟨⟩⟩ m Q X
    ⟨cam, es, dstPtr, cap, cnt0, pad0, R, rfl, hCapLt, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame (P := VkHlrEdgeBufAt _ _ _ _ _ ⋆ VkHlrProjEdgeSlots _ _)
    (by fperm hm) (fun mR h => (hRoR mR h).1)
  have hRoE := vkHlr_polyEdgeRoArrayAt_frame
    (P := VkHlrEdgeBufAt _ _ _ _ _ ⋆ VkHlrProjEdgeSlots _ _)
    (by fperm hm) (fun mR h => (hRoR mR h).2)
  have hELt : es.length < 2 ^ 64 := Nat.lt_trans hRoE.1 (by decide)
  have hCap64 : cap < 2 ^ 64 := Nat.lt_trans hCapLt (by decide)
  have hModE := Nat.mod_eq_of_lt hELt; have hModCap := Nat.mod_eq_of_lt hCap64
  have hMaxN : (0x03FFFFFF : BitVec 64).toNat = vkHlrMaxCount := rfl
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_emit_poly_silh_edges_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rcC hRcC hIffC => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_emitPoly_fail6 (fun h => hc (hIffC.mpr h.1)) hm hQ
    · ftactic =>
        rw [hMaxN, hModE] at hc
        exact vkHlr_emitPoly_fail6 (fun h => Nat.not_le_of_gt hc h.2.1) hm hQ
    ftactic =>
    rename_i hCam1Bv
    have hCamOk : VkHlrCameraOk cam := hIffC.mp hCam1Bv
    have hELeMax : es.length ≤ vkHlrMaxCount := by rw [hMaxN, hModE] at hc; exact Nat.not_lt.mp hc
    obtain ⟨hCap64', hCnt064, hPad064, hmCells⟩ := vkHlr_emitPoly_unpack hm
    clear hRoE
    rcases hRoC with ⟨_, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, _, _, _, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lox
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 loy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 loz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lux
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldz
      fsteps_nogrp
      ftactic =>
      clear lox loy loz lux luy luz lvx lvy lvz ldx ldy ldz
      floop_inv
        (inv := fun (cnt, i, ()) ml =>
          let cur := vkHlrEmitPolySilhEdges cam modeBv.toNat (es.take i.toNat)
          i.toNat ≤ es.length ∧ cnt = BitVec.ofNat 64 cur.length ∧ cur.length ≤ cap ∧
          (∀ (r : Nat) (hr : r < es.length), r < i.toNat → VkHlrPolyEdgeWf cam (es[r]'hr)) ∧
          (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
           cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
           cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆ VkHlrProjEdgeArrayAt dstPtr cur ⋆
           VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (cap - cur.length) ⋆
           R) ml)
        (μ := fun (_, i, ()) => es.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hr => False.elim (Nat.not_lt_zero _ hr), ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, vkHlrEmitPolySilhEdges,
          vkHlrEmitPolySilhEdgesAux, VkHlrProjEdgeArrayAt, List.length_nil, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]
        fperm hmCells
      · rename_i ml ih hiLe hCntEq hCurCap hPrevWf hmL
        subst hCntEq
        let cur := vkHlrEmitPolySilhEdges cam modeBv.toNat (es.take i.toNat)
        have hCur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hCurCap hCap64
        have hWF := vkHlr_emitPoly_weaken hCap64' hCnt064 hPad064 hCurCap hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < es.length := by rwa [hModE] at hc
              have hi1 := vkHlr_bv64_inc hiLt hELt
              have hRoE' := vkHlr_polyEdgeRoArrayAt_frame
                (P := cell64 bufPtr _ ⋆ cell64 (bufPtr + 8#64) _ ⋆ cell64 (bufPtr + 16#64) _ ⋆
                  cell64 (bufPtr + 24#64) _ ⋆ VkHlrProjEdgeArrayAt _ _ ⋆ VkHlrProjEdgeSlots _ _)
                (by fperm hmL) (fun mR h => (hRoR mR h).2)
              have hEi := hRoE'.2 i.toNat hiLt
              rw [← vkHlr_bv64_mul96] at hEi
              let e := es[i.toNat]'hiLt
              rcases hEi with ⟨hx0I, hy0I, hz0I, hx1I, hy1I, hz1I, hnlxI, hnlyI, hnlzI,
                hnrxI, hnryI, hnrzI, lx0, ly0, lz0, lx1, ly1, lz1,
                lnlx, lnly, lnlz, lnrx, lnry, lnrz⟩
              sym =>
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnlx
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnly
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnlz
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnrx
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnry
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lnrz
                ftactic =>
                  clear lx0 ly0 lz0 lx1 ly1 lz1 lnlx lnly lnlz lnrx lnry lnrz hRoE'
                fsteps_nogrp
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hx0I hc (h.2.2.1 i.toNat hiLt).1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hy0I hc (h.2.2.1 i.toNat hiLt).2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hz0I hc (h.2.2.1 i.toNat hiLt).2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hx1I hc (h.2.2.1 i.toNat hiLt).2.2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hy1I hc (h.2.2.1 i.toNat hiLt).2.2.2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hz1I hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hnlxI hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.1.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hnlyI hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.1.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                  vkHlr_bv64_coord_fail hnlzI hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.1.2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hnrxI hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.1.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                  vkHlr_bv64_coord_fail hnryI hc (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.1.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_bv64_coord_fail hnrzI hc
                      (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.1.2.2.1) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_emitPoly_fail_or3 hnlxI hnlyI hnlzI hc
                      (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.1.2.2.2) hWF hQ
                · ftactic => exact vkHlr_emitPoly_fail6 (fun h =>
                    vkHlr_emitPoly_fail_or3 hnrxI hnryI hnrzI hc
                      (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.1.2.2.2) hWF hQ
                · ftactic =>
                    rename_i a b q _ _ _ _ _ _ _ _ _ _ _
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx0I a)
                      (vkHlr_bv64_coord_ok hy0I b) (vkHlr_bv64_coord_ok hz0I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.1.1) hWF hQ
                · ftactic =>
                    rename_i a b q _ _ _ _ _ _ _ _ _ _ _ _
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx0I a)
                      (vkHlr_bv64_coord_ok hy0I b) (vkHlr_bv64_coord_ok hz0I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.1.2.1) hWF hQ
                · ftactic =>
                    rename_i a b q _ _ _ _ _ _ _ _ _ _ _ _ _
                    have hp0 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx0I a)
                      (vkHlr_bv64_coord_ok hy0I b) (vkHlr_bv64_coord_ok hz0I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp0.2.2 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.1.2.2) hWF hQ
                · ftactic =>
                    rename_i _ _ _ a b q _ _ _ _ _ _ _ _ _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx1I a)
                      (vkHlr_bv64_coord_ok hy1I b) (vkHlr_bv64_coord_ok hz1I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1) hWF hQ
                · ftactic =>
                    rename_i _ _ _ a b q _ _ _ _ _ _ _ _ _ _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx1I a)
                      (vkHlr_bv64_coord_ok hy1I b) (vkHlr_bv64_coord_ok hz1I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.2.1 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1) hWF hQ
                · ftactic =>
                    rename_i _ _ _ a b q _ _ _ _ _ _ _ _ _ _ _ _ _
                    have hp1 := vkHlr_projTris_step_proj_ok hCamOk (vkHlr_bv64_coord_ok hx1I a)
                      (vkHlr_bv64_coord_ok hy1I b) (vkHlr_bv64_coord_ok hz1I q)
                    rw [vkHlr_bv64_dot3_sub_toNat] at hc; exact vkHlr_emitPoly_fail6 (fun h =>
                      vkHlr_bv64_coord_fail hp1.2.2 hc
                        (h.2.2.1 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2) hWF hQ
                ftactic =>
                rename_i hx0B hy0B hz0B hx1B hy1B hz1B hnlxB hnlyB hnlzB hnrxB hnryB hnrzB
                  hnlNz hnrNz hu0B hv0B hd0B hu1B hv1B
                have hx0 := vkHlr_bv64_coord_ok hx0I hx0B; have hy0 := vkHlr_bv64_coord_ok hy0I hy0B
                have hz0 := vkHlr_bv64_coord_ok hz0I hz0B; have hx1 := vkHlr_bv64_coord_ok hx1I hx1B
                have hy1 := vkHlr_bv64_coord_ok hy1I hy1B; have hz1 := vkHlr_bv64_coord_ok hz1I hz1B
                have hp0 := vkHlr_projTris_step_proj_ok hCamOk hx0 hy0 hz0
                have hp1 := vkHlr_projTris_step_proj_ok hCamOk hx1 hy1 hz1
                rw [vkHlr_bv64_dot3_sub_toNat] at hu0B hv0B hd0B hu1B hv1B hc
                have hEdgeWf : VkHlrPolyEdgeWf cam e := ⟨hx0, hy0, hz0, hx1, hy1, hz1,
                  ⟨vkHlr_bv64_coord_ok hnlxI hnlxB, vkHlr_bv64_coord_ok hnlyI hnlyB,
                   vkHlr_bv64_coord_ok hnlzI hnlzB, vkHlr_nz3_of_or3_ne hnlxI hnlyI hnlzI hnlNz⟩,
                  ⟨vkHlr_bv64_coord_ok hnrxI hnrxB, vkHlr_bv64_coord_ok hnryI hnryB,
                   vkHlr_bv64_coord_ok hnrzI hnrzB, vkHlr_nz3_of_or3_ne hnrxI hnryI hnrzI hnrNz⟩,
                  ⟨vkHlr_bv64_coord_ok hp0.1 hu0B, vkHlr_bv64_coord_ok hp0.2.1 hv0B,
                   vkHlr_bv64_coord_ok hp0.2.2 hd0B⟩,
                  ⟨vkHlr_bv64_coord_ok hp1.1 hu1B, vkHlr_bv64_coord_ok hp1.2.1 hv1B,
                   vkHlr_bv64_coord_ok hp1.2.2 hc⟩⟩
                obtain ⟨hdL_I, hdR_I, hcxI, hcyI, hczI, hdotNN_I⟩ :=
                  vkHlr_emitPoly_geom_inI64 hCamOk hEdgeWf
                clear hx0B hy0B hz0B hx1B hy1B hz1B hnlxB hnlyB hnlzB hnrxB hnryB hnrzB hnlNz hnrNz
                  hu0B hv0B hd0B hu1B hv1B hc hx0I hy0I hz0I hx1I hy1I hz1I hnlxI hnlyI hnlzI hnrxI
                  hnryI hnrzI hx0 hy0 hz0 hx1 hy1 hz1
                let dL := e.nlx * cam.dx + e.nly * cam.dy + e.nlz * cam.dz
                let dR := e.nrx * cam.dx + e.nry * cam.dy + e.nrz * cam.dz
                let sL := vkHlrSignInt dL; let sR := vkHlrSignInt dR
                let kind := vkHlrClassifyPolyEdge cam e modeBv.toNat
                let q0 := vkHlrProjectPt cam e.x0 e.y0 e.z0
                let q1 := vkHlrProjectPt cam e.x1 e.y1 e.z1
                let outE : VkHlrProjEdgeModel :=
                  { u0 := q0.u, v0 := q0.v, z0 := q0.depth, u1 := q1.u, v1 := q1.v, z1 := q1.depth
                    edgeKind := kind, srcEdgeId := i.toNat }
                let curNext := vkHlrEmitPolySilhEdges cam modeBv.toNat (es.take (i.toNat + 1))
                have hTakeSucc : curNext = cur ++ (if kind = 0 then [] else [outE]) := by
                  dsimp only [curNext, cur, vkHlrEmitPolySilhEdges, kind, outE, q0, q1, e]
                  rw [List.take_succ_eq_append_getElem hiLt, vkHlr_emitPolySilhEdgesAux_append,
                    List.length_take_of_le (Nat.le_of_lt hiLt), Nat.zero_add]
                  simp only [vkHlrEmitPolySilhEdgesAux]
                have hKindLt := vkHlr_classifyPolyEdge_lt64 cam e modeBv.toNat
                apply wp_join_group (ts := [i64])
                  (P := fun (slBv, ()) m1 => m1 = ml ∧ slBv = BitVec.ofInt 64 sL)
                · rintro _Jsl ⟨slBv, ⟨⟩⟩ m1 ⟨hm1, rfl⟩; subst m1
                  apply wp_join_group (ts := [i64])
                    (P := fun (srBv, ()) m2 => m2 = ml ∧ srBv = BitVec.ofInt 64 sR)
                  · rintro _Jsr ⟨srBv, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2
                    sym =>
                    fsteps_nogrp; ftactic =>
                    let coplProp :=
                      e.nly * e.nrz - e.nlz * e.nry = 0 ∧ e.nlz * e.nrx - e.nlx * e.nrz = 0 ∧
                      e.nlx * e.nry - e.nly * e.nrx = 0 ∧
                      0 < e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz
                    apply wp_join_group (ts := [i64])
                      (P := fun (coplBv, ()) mC => mC = ml ∧ (coplBv = 0#64 ∨ coplBv = 1#64) ∧
                        (coplBv = 1#64 ↔ coplProp))
                    · rintro _Jcopl ⟨coplBv, ⟨⟩⟩ mC ⟨hmC, hCoplV, hCoplIff⟩; subst mC
                      apply wp_join_group (ts := [i64])
                        (P := fun (kindBv, ()) m3 => m3 = ml ∧ kindBv = BitVec.ofNat 64 kind)
                      · rintro _Jk ⟨kindBv, ⟨⟩⟩ m3 ⟨hm3, rfl⟩; subst m3
                        apply wp_join_group (ts := [i64])
                          (P := fun (cnt', ()) m4 =>
                            cnt' = BitVec.ofNat 64 curNext.length ∧ curNext.length ≤ cap ∧
                            (cell64 bufPtr dstPtr ⋆ cell64 (bufPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
                             cell64 (bufPtr + 16#64) (BitVec.ofNat 64 cnt0) ⋆
                             cell64 (bufPtr + 24#64) (BitVec.ofNat 64 pad0) ⋆
                             VkHlrProjEdgeArrayAt dstPtr curNext ⋆
                             VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * curNext.length))
                               (cap - curNext.length) ⋆ R) m4)
                        · rintro _Jc ⟨cnt', ⟨⟩⟩ m4 ⟨rfl, hCapN, hmN⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact vkHlr_loop_dec hiLt hi1
                            · ftactic =>
                                rw [hi1]
                                refine ⟨Nat.succ_le_of_lt hiLt, rfl, hCapN, fun r hr hlt => ?_, hmN⟩
                                rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                                · exact hEdgeWf
                                · exact hPrevWf r hr hlt'
                        · intro _Jc _hJc
                          clear hEdgeWf
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i hKNe
                                have hK : kind ≠ 0 := fun h0 => hKNe (by rw [h0]; rfl)
                                rw [Nat.mod_eq_of_lt hCur64, hModCap] at hc
                                have hNextGt : cap < curNext.length := by
                                  rw [hTakeSucc]; simp only [hK, ite_false, List.length_append,
                                    List.length_singleton]; omega
                                have hTotGt := Nat.lt_of_lt_of_le hNextGt
                                  (vkHlr_emitPolySilhEdges_take_le cam modeBv.toNat es
                                    (i.toNat + 1))
                                exact vkHlr_emitPoly_fail 5#64 (Or.inl rfl)
                                  (fun h => Nat.not_le_of_gt hTotGt h.2.2.2) hWF hQ
                            · ftactic =>
                                rename_i hKNe
                                have hK : kind ≠ 0 := fun h0 => hKNe (by rw [h0]; rfl)
                                rw [Nat.mod_eq_of_lt hCur64, hModCap] at hc
                                have hLtCap : cur.length < cap := Nat.lt_of_not_ge hc
                                have hNextEq : curNext = cur ++ [outE] := by
                                  rw [hTakeSucc]; simp only [hK, ite_false]
                                have hPtr : dstPtr + BitVec.ofNat 64 cur.length * (64 : BitVec 64) =
                                    dstPtr + BitVec.ofNat 64 (64 * cur.length) := by
                                  rw [vkHlr_bv64_mul64, vkHlr_bv64_ofNat_toNat hCur64]
                                obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmS⟩ :=
                                  vkHlr_store_projEdgeSlot outE hp0.1 hp0.2.1 hp0.2.2
                                    hp1.1 hp1.2.1 hp1.2.2 hKindLt i.isLt
                                    (vkHlr_emitPoly_split_slot hLtCap hmL)
                                have hmS0 := hmS
                                rw [← hPtr] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7
                                have hAdd1 : BitVec.ofNat 64 cur.length + 1#64 =
                                    BitVec.ofNat 64 curNext.length := by
                                  rw [hNextEq, List.length_append, List.length_singleton,
                                    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                                    vkHlr_bv64_ofNat_add]
                                have hiBvEq : i = BitVec.ofNat 64 i.toNat :=
                                  BitVec.eq_of_toNat_eq (vkHlr_bv64_ofNat_toNat i.isLt).symm
                                have hd := @vkHlr_bv64_dot3_sub_eq
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok0
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok1
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok2
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok3
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok4
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hd ok5
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok6
                                  fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hiBvEq ok7
                                  fsteps_nogrp
                                  ftactic =>
                                  refine ⟨hAdd1,
                                    by rw [hNextEq, List.length_append, List.length_singleton]
                                       omega,
                                    by rw [hPtr, hNextEq]; exact vkHlr_emitPoly_step_frame hmS0⟩
                            · ftactic =>
                                have hK0 : kind = 0 := by
                                  have h := congrArg BitVec.toNat hc
                                  rwa [vkHlr_bv64_ofNat_toNat hKindLt] at h
                                have hNextEq : curNext = cur := by
                                  rw [hTakeSucc]; simp only [hK0, ite_true, List.append_nil]
                                rw [hNextEq]; exact ⟨rfl, hCurCap, hmL⟩
                      · intro _Jk _hJk
                        clear hPrevWf hRoR hWF hmL hQ hCap64' hCnt064 hPad064 hModE hModCap hMaxN
                          hELt hCap64 hCur64 hCamOk hELeMax hTakeSucc hKindLt hp0 hp1 hEdgeWf
                        have hsProdI := vkHlr_signInt_prod_inI64 dL dR; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hNotCopl : ¬ coplProp := fun h => by
                                have h1 := hCoplIff.mpr h; rw [hc] at h1
                                exact absurd h1 (by decide)
                              apply wp_join_group (ts := [i64])
                                (P := fun (kv, ()) m' => m' = ml ∧ kv = BitVec.ofNat 64 kind)
                              · rintro _Jk2 ⟨kv, ⟨⟩⟩ m' h; exact _hJk (kv, ()) m' h
                              · intro _Jk2 _hJk2; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rw [vkHlr_bv64_ofInt_mul] at hc
                                      have hLe := (vkHlr_bv64_ofInt_sle_true_iff hsProdI h0I).mp hc
                                      exact ⟨rfl, by dsimp only [kind]; rw [vkHlr_classify_silh
                                        hNotCopl hLe]; rfl⟩
                                  · ftactic =>
                                      rw [vkHlr_bv64_ofInt_mul] at hc
                                      have hGt := (vkHlr_bv64_ofInt_sle_false_iff hsProdI h0I).mp hc
                                      apply wp_join_group (ts := [i64]) (P := fun (kv, ()) m' =>
                                        m' = ml ∧ kv = BitVec.ofNat 64 kind)
                                      · rintro _Jk3 ⟨kv, ⟨⟩⟩ m' h; exact _hJk2 (kv, ()) m' h
                                      · intro _Jk3 _hJk3; sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hMN : modeBv.toNat ≠ 0 :=
                                                fun h0 => hc (BitVec.eq_of_toNat_eq h0)
                                              apply wp_join_group (ts := [i64])
                                                (P := fun (kv, ()) m' =>
                                                  m' = ml ∧ kv = BitVec.ofNat 64 kind)
                                              · rintro _Jk4 ⟨kv, ⟨⟩⟩ m' h; exact _hJk3 (kv, ()) m' h
                                              · intro _Jk4 _hJk4; sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hP := vkHlr_emitPoly_dot3_pos hdL_I hc
                                                      exact ⟨rfl, by
                                                        dsimp only [kind]
                                                        rw [vkHlr_classify_crease hNotCopl hGt hMN]
                                                        simp only [hP, ite_true]; rfl⟩
                                                  · ftactic =>
                                                      have hL := vkHlr_emitPoly_dot3_le hdL_I hc
                                                      exact ⟨rfl, by
                                                        dsimp only [kind]
                                                        rw [vkHlr_classify_crease hNotCopl hGt hMN]
                                                        have hn : ¬ (0 < dL) := by omega
                                                        dsimp only [dL] at hn
                                                        simp only [hn, ite_false]; rfl⟩
                                          · ftactic => exact ⟨rfl, by
                                              dsimp only [kind]
                                              rw [vkHlr_classify_mode0 hNotCopl hGt
                                                (by rw [hc]; rfl)]; rfl⟩
                          · ftactic =>
                              have hC1 : coplBv = 1#64 := hCoplV.elim (fun h => absurd h hc) id
                              obtain ⟨hcx0, hcy0, hcz0, hDotP⟩ := hCoplIff.mp hC1
                              exact ⟨rfl, by
                                dsimp only [kind]
                                rw [vkHlr_classify_coplanar hcx0 hcy0 hcz0 hDotP]; rfl⟩
                    · intro _Jcopl _hJcopl
                      clear hPrevWf hRoR hWF hmL hQ hCap64' hCnt064 hPad064 hModE hModCap hMaxN
                        hELt hCap64 hCur64 hCamOk hELeMax hTakeSucc hKindLt hp0 hp1 hEdgeWf
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                            have ⟨h0x, h0y, h0z⟩ := (vkHlr_bv64_or3_eq_zero_iff _ _ _).mp hc
                            have hcx0 := (vkHlr_bv64_ofInt_eq_zero_iff hcxI).mp h0x
                            have hcy0 := (vkHlr_bv64_ofInt_eq_zero_iff hcyI).mp h0y
                            have hcz0 := (vkHlr_bv64_ofInt_eq_zero_iff hczI).mp h0z
                            apply wp_join_group (ts := [i64]) (P := fun (cv, ()) m' =>
                              m' = ml ∧ (cv = 0#64 ∨ cv = 1#64) ∧ (cv = 1#64 ↔ coplProp))
                            · rintro _Jcopl2 ⟨cv, ⟨⟩⟩ m' h; exact _hJcopl (cv, ()) m' h
                            · intro _Jcopl2 _hJcopl2; sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, Or.inr rfl, ⟨fun _ => ⟨hcx0, hcy0, hcz0,
                                    vkHlr_emitPoly_dot3_pos hdotNN_I hc⟩, fun _ => rfl⟩⟩
                                · ftactic => exact ⟨rfl, Or.inl rfl, ⟨fun h => absurd h (by decide),
                                    fun h => by have := vkHlr_emitPoly_dot3_le hdotNN_I hc
                                                have := h.2.2.2; omega⟩⟩
                        · ftactic =>
                            simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul] at hc
                            have hCr := vkHlr_nz3_of_or3_ne hcxI hcyI hczI hc
                            refine ⟨rfl, Or.inl rfl, ⟨fun h => absurd h (by decide), fun h => ?_⟩⟩
                            rcases hCr with hne | hne | hne <;>
                              (first | exact absurd h.1 hne | exact absurd h.2.1 hne |
                                exact absurd h.2.2.1 hne)
                  · intro _Jsr _hJsr; sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_pos
                          (vkHlr_emitPoly_dot3_pos hdR_I hc)).symm⟩
                      · ftactic =>
                          have hLe := vkHlr_emitPoly_dot3_le hdR_I hc
                          apply wp_join_group (ts := [i64]) (P := fun (v, ()) m' =>
                            m' = ml ∧ v = BitVec.ofInt 64 sR)
                          · rintro _Jsr2 ⟨v, ⟨⟩⟩ m' h; exact _hJsr (v, ()) m' h
                          · intro _Jsr2 _hJsr2; sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_neg
                                  (vkHlr_emitPoly_dot3_neg hdR_I hc)).symm⟩
                              · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_zero hLe
                                  (vkHlr_emitPoly_dot3_ge hdR_I hc)).symm⟩
                · intro _Jsl _hJsl; sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_pos
                        (vkHlr_emitPoly_dot3_pos hdL_I hc)).symm⟩
                    · ftactic =>
                        have hLe := vkHlr_emitPoly_dot3_le hdL_I hc
                        apply wp_join_group (ts := [i64]) (P := fun (v, ()) m' =>
                          m' = ml ∧ v = BitVec.ofInt 64 sL)
                        · rintro _Jsl2 ⟨v, ⟨⟩⟩ m' h; exact _hJsl (v, ()) m' h
                        · intro _Jsl2 _hJsl2; sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_neg
                                (vkHlr_emitPoly_dot3_neg hdL_I hc)).symm⟩
                            · ftactic => exact ⟨rfl, (vkHlr_signInt_eq_of_zero hLe
                                (vkHlr_emitPoly_dot3_ge hdL_I hc)).symm⟩
          · ftactic =>
              rename_i mFin hmFin
              rw [hModE] at hc
              have hiEq : i.toNat = es.length := Nat.le_antisymm hiLe (Nat.not_lt.mp hc)
              have hCurAll : cur = vkHlrEmitPolySilhEdges cam modeBv.toNat es := by
                dsimp only [cur]; rw [hiEq, List.take_length]
              have hAllWf : ∀ r (hr : r < es.length), VkHlrPolyEdgeWf cam (es[r]'hr) :=
                fun r hr => hPrevWf r hr (hiEq ▸ hr)
              exact hQ.val 1#64 mFin (Or.inl rfl)
                ⟨fun _ => ⟨hCamOk, hELeMax, hAllWf, hCurAll ▸ hCurCap⟩, fun _ => rfl⟩
                (fun _ => hCurAll ▸ vkHlr_emitPoly_pack_out hCap64' hCur64 hPad064 (by fperm hmFin))
                (fun h => absurd rfl h)

/-! ## 4. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 vkHlr_sceneInRoAt_frame
#assert_std3 vkHlr_projTriArrayAt_weaken_frame
#assert_std3 vkHlr_projTriArrayAt_to_roArray
#assert_std3 vkHlr_projEdgeArrayAt_weaken_frame
#assert_std3 vkHlr_projEdgeArrayAt_roAt
#assert_std3 vkHlr_outSegArrayAt_append
#assert_std3 vkHlr_outSegSlots_split_add
#assert_std3 vkHlr_outSegArrayAt_weaken_frame
#assert_std3 vkHlr_store_outSegSlot
#assert_std3 vkHlr_edgeBufAt_unfold
#assert_std3 vkHlr_edgeBufAt_fold
#assert_std3 vkHlr_outBufAt_unfold
#assert_std3 vkHlr_outBufAt_fold
#assert_std3 vkHlr_workspaceAt_unfold
#assert_std3 vkHlr_workspaceAt_fold
#assert_std3 vkHlr_projectFrontTris_length_le
#assert_std3 vkHlr_projectFrontTris_all_wf
#assert_std3 vkHlr_emitPolySilhEdgesAux_length_le
#assert_std3 vkHlr_emitPolySilhEdgesAux_all_wf
#assert_std3 brep_vkhlr_project_front_tris_wp
#assert_std3 brep_vkhlr_emit_poly_silh_edges_wp

end LeanQbe.T.Examples.BRep.Proofs
