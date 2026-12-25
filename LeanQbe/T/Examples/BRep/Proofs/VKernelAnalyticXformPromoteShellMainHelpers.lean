/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellMainWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteShellWp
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
# Factored Pure, Store, & Sub-Loop WP Helpers for Polyhedral Shell Promotion
  (`BRep/Proofs/VKernelAnalyticXformPromoteShellMainHelpers.lean`)

Factored `<= std3` helpers for `vkax_promote_poly_shell_wp`
(`BRep/Proofs/VKernelAnalyticXformPromoteShellMainWp.lean`).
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

/-! ## 1. Pure-Core Pigeonhole Cycle & Foldl Helpers -/

public theorem vkax_nodup_filter_s {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at h; rw [List.filter_cons]
    cases p a
    · exact ih h.2
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

public theorem vkax_nodup_map_on_s {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm =>
      ?_, ih (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) h.2⟩
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact h.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab.symm ▸ hb)

public theorem vkax_getD_eq_s {α : Type} [Inhabited α] (xs : List α) (i : Nat) (h : i < xs.length) :
    xs.getD i default = xs[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

public theorem vkax_bv64_eq_ofNat_toNat_s (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

public theorem vkax_wp_sext32_64_s {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.signExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (a, ()) } k) m := hk

public theorem vkax_wp_trunc64_32_s {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 32 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k) m := hk

public theorem vkax_nodup_subset_len {a b : List Nat} (hnd : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxB : x ∈ b := hsub x List.mem_cons_self
    have hLe := ih hnd.2 (b := b.erase x) fun y hy =>
      (List.mem_erase_of_ne (fun (heq : y = x) =>
        hnd.1 (heq ▸ hy))).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hEr := List.length_erase_of_mem hxB
    have hPos := List.length_pos_of_mem hxB
    simp only [List.length_cons]; omega

public theorem vkax_nodup_subset_surj {a b : List Nat} (hndA : a.Nodup)
    (hLen : a.length = b.length) (hsub : ∀ x ∈ a, x ∈ b) : ∀ y ∈ b, y ∈ a := by
  intro y hy
  apply Classical.byContradiction; intro hNotA
  have hSubEr : ∀ x ∈ a, x ∈ b.erase y := fun x hx =>
    (List.mem_erase_of_ne (fun (heq : x = y) => hNotA (heq ▸ hx))).mpr (hsub x hx)
  have hLe := vkax_nodup_subset_len hndA hSubEr
  have hEr := List.length_erase_of_mem hy
  have hPos := List.length_pos_of_mem hy
  omega

/-- A single `next`-cycle of length `nhc` inside `[fhe, fhe + nhc)` (under bijective `next`)
visits EVERY half-edge `fhe + j` (`j < nhc`), hence all carry `loopId = l`. -/
public theorem vkax_cycle_covers_slice {hes : List VkPolyHeModel} {nHes fhe nhc l : Nat}
    (hSlice : fhe + nhc ≤ nHes)
    (hInj : ∀ a b, a < nHes → b < nHes →
      (hes.getD a default).next = (hes.getD b default).next → a = b)
    (hInR : ∀ k < nhc, fhe ≤ vkPolyHeWalk hes fhe k ∧ vkPolyHeWalk hes fhe k < fhe + nhc)
    (hNoE : ∀ k, 0 < k → k < nhc → vkPolyHeWalk hes fhe k ≠ fhe)
    (hLid : ∀ k < nhc, (hes.getD (vkPolyHeWalk hes fhe k) default).loopId = l) :
    ∀ j < nhc, (hes.getD (fhe + j) default).loopId = l := by
  have hWalkInj : ∀ a b, a < nhc → b < nhc → vkPolyHeWalk hes fhe a = vkPolyHeWalk hes fhe b →
    a = b := by
    intro a; induction a with
    | zero =>
      intro b _ hb heq
      by_cases hb0 : b = 0
      · exact hb0.symm
      · exact absurd heq.symm (hNoE b (by omega) hb)
    | succ a ih =>
      intro b ha hb heq
      cases b with
      | zero => exact absurd heq (hNoE (a + 1) (by omega) ha)
      | succ b =>
        have hRa := hInR a (by omega); have hRb := hInR b (by omega)
        have hPrevEq :=
          hInj (vkPolyHeWalk hes fhe a) (vkPolyHeWalk hes fhe b) (by omega) (by omega) heq
        exact congrArg Nat.succ (ih b (by omega) (by omega) hPrevEq)
  let L := (List.range nhc).map (vkPolyHeWalk hes fhe)
  let R := (List.range nhc).map (fhe + ·)
  have hNdMap : ∀ (xs : List Nat), (∀ x ∈ xs, x < nhc) → xs.Nodup →
    (xs.map (vkPolyHeWalk hes fhe)).Nodup := by
    intro xs; induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons a tl ih =>
      intro hlt hnd; rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hMem =>
        ?_, ih (fun x hx => hlt x (List.mem_cons_of_mem a hx)) hnd.2⟩
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp hMem
      have hEq := hWalkInj a b (hlt a List.mem_cons_self) (hlt b (List.mem_cons_of_mem a hb))
        hab.symm
      exact hnd.1 (hEq ▸ hb)
  have hNdL : L.Nodup := hNdMap (List.range nhc) (fun _ hx => List.mem_range.mp hx) List.nodup_range
  have hSub : ∀ x ∈ L, x ∈ R := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hRk := hInR k (List.mem_range.mp hk)
    exact List.mem_map.mpr ⟨vkPolyHeWalk hes fhe k - fhe, List.mem_range.mpr (by omega), by omega⟩
  have hSurj := vkax_nodup_subset_surj hNdL (by simp [L, R]) hSub
  intro j hj
  have hMem := hSurj (fhe + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp hMem
  rw [← hkEq]; exact hLid k (List.mem_range.mp hk)

public theorem vkax_foldl_add_take_succ {α : Type} (f : α → Nat) (xs : List α)
    {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).foldl (fun acc x => acc + f x) 0 =
      (xs.take i).foldl (fun acc x => acc + f x) 0 + f (xs[i]'hi) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

public theorem vkax_scanVerts_of_all_valid (verts : List VkPolyVertModel) (a b c d : Int)
    (hAll : ∀ v ∈ verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)
    {i : Nat} (hi : i < verts.length) :
    vkaxScanVertsOrig? (verts.drop i) a b c d =
      let v := verts[i]'hi
      if a * v.x + b * v.y + c * v.z + d = 0 then some (v.x, v.y, v.z)
      else vkaxScanVertsOrig? (verts.drop (i + 1)) a b c d := by
  rw [List.drop_eq_getElem_cons hi]; dsimp only [vkaxScanVertsOrig?]
  have hv := hAll (verts[i]'hi) (List.getElem_mem hi)
  unfold vkabInCoord at hv
  by_cases h0 : a * (verts[i]'hi).x + b * (verts[i]'hi).y + c * (verts[i]'hi).z + d = 0
  · simp only [hv.1, hv.2.1.1, hv.2.1.2, hv.2.2.1.1, hv.2.2.1.2, hv.2.2.2.1, hv.2.2.2.2, h0,
      and_self, ite_true]
  · simp only [h0, and_false, ite_false]

public theorem vkax_frame_eq_promoteIn {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {inPtr scrPtr : BitVec 64} {scrCap : Nat} {sh : VkPolyShellModel}
    (h : (P ⋆ Eq mR0) m) (h0 : VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR0) :
    VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨hp, bp, vp, sp, fp, lp, hep, vc, sc, fc, lc, hc,
    p0, p1, p2, p3, p4, p5, p6, p7, n0, n1, n2, n3, n4, c0, c1, c2, c3, c4,
    b0, b1, b2, b3, b4, b5, b6, b7, b8,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20,
      l21,
    av, asu, af, al, ahe⟩
  refine ⟨hp, bp, vp, sp, fp, lp, hep, vc, sc, fc, lc, hc,
    p0, p1, p2, p3, p4, p5, p6, p7, n0, n1, n2, n3, n4, c0, c1, c2, c3, c4,
    b0, b1, b2, b3, b4, b5, b6, b7, b8,
    hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7, hm l8, hm l9, hm l10, hm l11,
    hm l12, hm l13, hm l14, hm l15, hm l16, hm l17, hm l18, hm l19, hm l20, hm l21,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases av i hi with ⟨q0, q1, q2, q3, r0, r1, r2, r3⟩
    exact ⟨q0, q1, q2, q3, hm r0, hm r1, hm r2, hm r3⟩
  · intro i hi; rcases asu i hi with ⟨q0, q1, q2, q3, q4, q5, q6, q7, r0, r1, r2, r3, r4, r5⟩
    exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, hm r0, hm r1, hm r2, hm r3, hm r4, hm r5⟩
  · intro i hi; rcases af i hi with ⟨q0, q1, q2, q3, r0, r1, r2⟩
    exact ⟨q0, q1, q2, q3, hm r0, hm r1, hm r2⟩
  · intro i hi; rcases al i hi with ⟨q0, q1, q2, q3, r0, r1, r2, r3⟩
    exact ⟨q0, q1, q2, q3, hm r0, hm r1, hm r2, hm r3⟩
  · intro i hi; rcases ahe i hi with ⟨q0, q1, q2, q3, q4, q5, r0, r1, r2, r3, r4, r5⟩
    exact ⟨q0, q1, q2, q3, q4, q5, hm r0, hm r1, hm r2, hm r3, hm r4, hm r5⟩

public theorem vkax_stepVertAt_array_ro {base : BitVec 64} {vs : List VkabStepVertModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkaxArrayAt 32 VkaxStepVertAt base vs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < vs.length),
      VkaxStepVertRoAt (base + BitVec.ofNat 64 (32 * i)) (vs[i]'hi) m := by
  induction vs generalizing base R m with
  | nil => intro i hi; simp at hi
  | cons v tl ih =>
    intro i hi
    unfold VkaxArrayAt at h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.getElem_cons_zero]
      rw [show base + BitVec.ofNat 64 0 = base by simp]
      obtain ⟨m1, m2, hu, hdj, hv, _⟩ := sep_iff.mp (fperm% h : (VkaxStepVertAt base v ⋆ _) m)
      rcases hv with ⟨hid, hvC⟩
      obtain ⟨m1a, m1b, hu1, hdj1, hc0, hv3⟩ := sep_iff.mp hvC
      rcases hv3 with ⟨hx, hy, hz, hv3C⟩
      have hSub : (cell64 base (BitVec.ofNat 64 v.geomVertId) ⋆
          cell64 (base + 8#64) (BitVec.ofInt 64 v.pt.xS) ⋆
          cell64 (base + 8#64 + 8#64) (BitVec.ofInt 64 v.pt.yS) ⋆
          cell64 (base + 8#64 + 16#64) (BitVec.ofInt 64 v.pt.zS) ⋆ Eq m2) m := by
        have h1 : ((cell64 base _ ⋆
          (cell64 (base + 8#64) _ ⋆ cell64 (base + 8#64 + 8#64) _ ⋆
            cell64 (base + 8#64 + 16#64) _)) ⋆ Eq m2) m :=
          sep_iff.mpr ⟨m1, m2, hu, hdj, sep_iff.mpr ⟨m1a, m1b, hu1, hdj1, hc0, hv3C⟩, rfl⟩
        fperm h1
      exact ⟨hid, loadVal_cell64 (fperm% hSub : (cell64 base _ ⋆ _) m),
        hx, hy, hz,
        loadVal_cell64 (fperm% hSub : (cell64 (base + 8#64) _ ⋆ _) m),
        loadVal_cell64 (fperm% hSub : (cell64 (base + 8#64 + 8#64) _ ⋆ _) m),
        loadVal_cell64 (fperm% hSub : (cell64 (base + 8#64 + 16#64) _ ⋆ _) m)⟩
    | succ j =>
      have hRec := ih (base :=
        base + 32#64) (fperm% h : (VkaxArrayAt 32 VkaxStepVertAt (base + 32#64) tl ⋆
          _) m) j (Nat.lt_of_succ_lt_succ hi)
      rw [show base + 32#64 + BitVec.ofNat 64 (32 * j) = base + BitVec.ofNat 64 (32 * (j + 1)) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))] at hRec
      exact hRec

public theorem vkax_stepVertAt_of_stores_s {p : BitVec 64} {v : VkabStepVertModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hid : v.geomVertId < 2 ^ 64)
    (hx : vkabInI64 v.pt.xS) (hy : vkabInI64 v.pt.yS) (hz : vkabInI64 v.pt.zS)
    (hC : (cell64 p (BitVec.ofNat 64 v.geomVertId) ⋆
           cell64 (p + 8#64) (BitVec.ofInt 64 v.pt.xS) ⋆
           cell64 (p + 16#64) (BitVec.ofInt 64 v.pt.yS) ⋆
           cell64 (p + 24#64) (BitVec.ofInt 64 v.pt.zS) ⋆ R) m) :
    (VkaxStepVertAt p v ⋆ R) m := by
  have hv3 := vkax_stepVec3_of_stores (p := p + 8#64) (v := v.pt) hx hy hz (by
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 8#64 + 16#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]; fperm hC)
  exact vkax_sep_weaken_l' (fperm% hv3 : ((cell64 p _ ⋆ VkaxStepVec3At (p + 8#64) v.pt) ⋆ R) m)
    fun _ hx => ⟨hid, hx⟩

public theorem vkax_stepLoopAt_of_stores_s {p : BitVec 64} {lp : VkabStepLoopModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : lp.heStart < 2 ^ 32) (h1 : lp.heCnt < 2 ^ 32)
    (h2 : lp.isOuter < 2 ^ 32) (h3 : lp.faceId < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 lp.heStart) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 lp.heCnt) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 lp.isOuter) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 lp.faceId) ⋆ R) m) :
    (VkaxStepLoopAt p lp ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, hx⟩

public theorem vkax_faceAt_of_stores_s {p : BitVec 64} {fc : VkabFaceModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : fc.faceId < 2 ^ 64) (h1 : fc.shellId < 2 ^ 64) (h2 : fc.surfId < 2 ^ 64)
    (h3 : fc.orient < 2 ^ 64) (h4 : fc.loopStart < 2 ^ 64) (h5 : fc.loopCnt < 2 ^ 64)
    (h6 : fc.coneROrigS < 2 ^ 64) (h7 : fc.coneSemiS < 2 ^ 64)
    (hC : (cell64 p (BitVec.ofNat 64 fc.faceId) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 fc.shellId) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 fc.surfId) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 fc.orient) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 fc.loopStart) ⋆
           cell64 (p + 40#64) (BitVec.ofNat 64 fc.loopCnt) ⋆
           cell64 (p + 48#64) (BitVec.ofNat 64 fc.coneROrigS) ⋆
           cell64 (p + 56#64) (BitVec.ofNat 64 fc.coneSemiS) ⋆ R) m) :
    (VkaxFaceAt p fc ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
    cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
    cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, h5, h6, h7, hx⟩

public theorem vkax_stepShellAt_of_stores_s {p : BitVec 64} {sh : VkabStepShellModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : sh.shellId < 2 ^ 32) (h1 : sh.solidId < 2 ^ 32) (h2 : sh.isVoid < 2 ^ 32)
    (h3 : sh.faceStart < 2 ^ 32) (h4 : sh.faceCnt < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 sh.shellId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 sh.solidId) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 sh.isVoid) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 sh.faceStart) ⋆
           cell (t := i32) (p + 16#64) (BitVec.ofNat 32 sh.faceCnt) ⋆
           cell (t := i32) (p + 20#64) 0#32 ⋆ cell64 (p + 24#64) 0#64 ⋆ R) m) :
    (VkaxStepShellAt p sh ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
    cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) 0#32 ⋆ cell64 (p + 24#64) 0#64) ⋆
      R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, hx⟩

public theorem vkax_stepSolidAt_of_stores_s {p : BitVec 64} {so : VkabStepSolidModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : so.solidId < 2 ^ 32) (h1 : so.shellStart < 2 ^ 32) (h2 : so.shellCnt < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 so.solidId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 so.shellStart) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 so.shellCnt) ⋆
           cell (t := i32) (p + 12#64) 0#32 ⋆ R) m) :
    (VkaxStepSolidAt p so ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) 0#32) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, hx⟩

public theorem vkax_shellHdrAt_of_stores_s {p : BitVec 64} {h : VkabShellHdrModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hR : h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nCtrlPts < 2 ^ 64 ∧ h.nKnots < 2 ^ 64 ∧
          h.nPcurvePts < 2 ^ 64 ∧ h.nPcurves < 2 ^ 64 ∧ h.nEdges < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧
          h.nLoops < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧ h.nShells < 2 ^ 64 ∧ h.nSolids < 2 ^ 64 ∧
          h.coordScale < 2 ^ 64 ∧ h.flags < 2 ^ 64)
    (hC : (cell64 p (BitVec.ofNat 64 h.nVerts) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 h.nSurfs) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 h.nCtrlPts) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 h.nKnots) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 h.nPcurvePts) ⋆
           cell64 (p + 40#64) (BitVec.ofNat 64 h.nPcurves) ⋆
           cell64 (p + 48#64) (BitVec.ofNat 64 h.nEdges) ⋆
           cell64 (p + 56#64) (BitVec.ofNat 64 h.nHes) ⋆
           cell64 (p + 64#64) (BitVec.ofNat 64 h.nLoops) ⋆
           cell64 (p + 72#64) (BitVec.ofNat 64 h.nFaces) ⋆
           cell64 (p + 80#64) (BitVec.ofNat 64 h.nShells) ⋆
           cell64 (p + 88#64) (BitVec.ofNat 64 h.nSolids) ⋆
           cell64 (p + 96#64) (BitVec.ofNat 64 h.coordScale) ⋆
           cell64 (p + 104#64) (BitVec.ofNat 64 h.flags) ⋆ R) m) :
    (VkaxShellHdrAt p h ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
    cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
    cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _ ⋆ cell64 (p + 64#64) _ ⋆
    cell64 (p + 72#64) _ ⋆ cell64 (p + 80#64) _ ⋆ cell64 (p + 88#64) _ ⋆
    cell64 (p + 96#64) _ ⋆ cell64 (p + 104#64) _) ⋆ R) m)
    fun _ hx => ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.2.2.2.2.2, hx⟩

public theorem vkax_int_mul_bound_s {x y : Int} {bx by_ : Nat}
    (hx : -(bx : Int) ≤ x ∧ x ≤ bx) (hy : -(by_ : Int) ≤ y ∧ y ≤ by_) :
    -((bx * by_ : Nat) : Int) ≤ x * y ∧ x * y ≤ (bx * by_ : Nat) := by
  have h1 : x.natAbs ≤ bx := by omega
  have h2 : y.natAbs ≤ by_ := by omega
  have h3 : (x * y).natAbs ≤ bx * by_ := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  omega

public theorem vkax_bv64_eq_nat_s {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, decide_eq_true rfl]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro heq; have := congrArg BitVec.toNat heq
    rw [vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb] at this; exact h this

public theorem vkax_wp_shr64_s {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (a, b, ()) } k) m :=
      hk

public theorem vkax_wp_and64_s {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.and i64, args := (a, b, ()) } k) m := hk

public theorem vkax_even_and1_eq {n : Nat} (hn : n < 2 ^ 64) :
    decide ((BitVec.ofNat 64 n &&& (1 : BitVec 64)) = (0 : BitVec 64)) = decide (n % 2 = 0) := by
  have hMod : (BitVec.ofNat 64 n &&& (1 : BitVec 64)).toNat = n % 2 := by
    rw [BitVec.toNat_and, vkax_bv64_ofNat_toNat hn, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod]
  by_cases h : n % 2 = 0
  · simp only [h, decide_true, decide_eq_true_iff]
    apply BitVec.eq_of_toNat_eq; rw [hMod, h]; rfl
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro heq; have := congrArg BitVec.toNat heq; rw [hMod] at this; exact h this

public theorem vkax_promote_shell_restore_geom {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {vs : List VkabStepVertModel} {ss : List VkabSurfModel} {kv ks : Nat}
    {P : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxArrayAt 32 VkaxStepVertAt outP.verts vs ⋆
          VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * kv)) (outC.vertsCap - kv) ⋆
          VkaxArrayAt 128 VkaxSurfAt outP.surfs ss ⋆
          VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * ks)) (outC.surfsCap - ks) ⋆
          VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆
          VkaxArraySlots 2 outP.knots outC.knotsCap ⋆
          VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
          VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ P) m)
    (hvL : vs.length = kv) (hvC : kv ≤ outC.vertsCap)
    (hsL : ss.length = ks) (hsC : ks ≤ outC.surfsCap) :
    (VkaxShellGeomSlots outP outC ⋆ P) m := by
  have h1 := vkax_array_restore_words (cap := outC.vertsCap) (fun _ _ _ =>
    vkax_stepVertAt_to_slots) hvL hvC (by fperm h)
  have h2 := vkax_array_restore_surf (cap := outC.surfsCap) hsL hsC (by fperm h1)
  unfold VkaxShellGeomSlots; fperm h2

public theorem vkax_promote_shell_restore_full {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {vs : List VkabStepVertModel} {ss : List VkabSurfModel}
    {es : List VkabStepEdgeModel} {hs : List VkabStepHeModel}
    {ls : List VkabStepLoopModel} {fs : List VkabFaceModel}
    {kv ks ke kh kl kf : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxArrayAt 32 VkaxStepVertAt outP.verts vs ⋆
          VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * kv)) (outC.vertsCap - kv) ⋆
          VkaxArrayAt 128 VkaxSurfAt outP.surfs ss ⋆
          VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * ks)) (outC.surfsCap - ks) ⋆
          VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆
          VkaxArraySlots 2 outP.knots outC.knotsCap ⋆
          VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
          VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
          VkaxArrayAt 144 VkaxStepEdgeAt outP.edges es ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges +
            BitVec.ofNat 64 (144 * ke)) (outC.edgesCap - ke) ⋆
          VkaxArrayAt 32 VkaxStepHeAt outP.hes hs ⋆
          VkaxSlotArray 32 VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * kh)) (outC.hesCap -
            kh) ⋆
          VkaxArrayAt 16 VkaxStepLoopAt outP.loops ls ⋆
          VkaxSlotArray 16 VkaxStepLoopSlot (outP.loops +
            BitVec.ofNat 64 (16 * kl)) (outC.loopsCap - kl) ⋆
          VkaxArrayAt 64 VkaxFaceAt outP.faces fs ⋆
          VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * kf)) (outC.facesCap - kf) ⋆
          VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
          VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆ P) m)
    (hvL : vs.length = kv) (hvC : kv ≤ outC.vertsCap)
    (hsL : ss.length = ks) (hsC : ks ≤ outC.surfsCap)
    (heL : es.length = ke) (heC : ke ≤ outC.edgesCap)
    (hhL : hs.length = kh) (hhC : kh ≤ outC.hesCap)
    (hlL : ls.length = kl) (hlC : kl ≤ outC.loopsCap)
    (hfL : fs.length = kf) (hfC : kf ≤ outC.facesCap) :
    ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC) ⋆ P) m := by
  have h1 := vkax_array_restore_slot (cap := outC.edgesCap) (fun _ _ _ hx =>
    vkax_stepEdgeAt_to_slot hx) heL heC (by fperm h)
  have h2 := vkax_array_restore_slot (cap := outC.hesCap) (fun _ _ _ hx =>
    vkax_stepHeAt_to_slot hx) hhL hhC (by fperm h1)
  have h3 := vkax_array_restore_slot (cap := outC.loopsCap) (fun _ _ _ hx =>
    vkax_stepLoopAt_to_slot hx) hlL hlC (by fperm h2)
  have h4 := vkax_array_restore_words (cap := outC.facesCap) (fun _ _ _ hx =>
    vkax_faceAt_to_slots hx) hfL hfC (by fperm h3)
  have h5 := vkax_promote_shell_restore_geom (by fperm h4) hvL hvC hsL hsC
  unfold VkaxShellTopoSlots; fperm h5

public theorem vkax_ite_t_s {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ite_true]

public theorem vkax_ite_f_s {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp only [h, ite_false]

public theorem vkax_buildPlaneFrame_with_orig_s (a b c : Int) (sid : Nat) (ox oy oz : Int) :
    { vkaxBuildPlaneFrame a b c sid 0 0 0 with cx := ox, cy := oy, cz := oz } =
      vkaxBuildPlaneFrame a b c sid ox oy oz := by
  unfold vkaxBuildPlaneFrame
  cases hR : vkaxReduceNormal a b c with
  | mk na p =>
    cases p with
    | mk nb nc =>
      dsimp only
      let n2 := (na * na + nb * nb + nc * nc).toNat
      let sr := vkaxIsqrt n2
      by_cases h1 : sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax
      · rw [vkax_ite_t_s h1, vkax_ite_t_s h1]
        let si : Int := (sr : Int)
        let pv : Int := if nc < 0 then si - nc else si + nc
        let sp : Int := si * pv
        let u0x := if nc < 0 then sp - na * na else na * na - sp
        let u0y := if nc < 0 then -(na * nb) else na * nb
        let u0z := na * pv
        let v0x := na * nb
        let v0y := nb * nb - sp
        let v0z := if nc < 0 then -(nb * pv) else nb * pv
        let w0x := pv * na; let w0y := pv * nb; let w0z := pv * nc
        let gf := Nat.gcd
          (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd sp.natAbs
          u0x.natAbs) u0y.natAbs) u0z.natAbs) v0x.natAbs) v0y.natAbs) v0z.natAbs) w0x.natAbs)
            w0y.natAbs) w0z.natAbs
        by_cases h2 : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
        · rw [vkax_ite_t_s h2, vkax_ite_t_s h2]
        · rw [vkax_ite_f_s h2, vkax_ite_f_s h2]
      · rw [vkax_ite_f_s h1, vkax_ite_f_s h1]

public theorem vkax_promote_edges_len (sh : VkPolyShellModel)
    (hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
      (sh.hes.getD k default).twin ≠ k ∧
        (sh.hes.getD (sh.hes.getD k default).twin default).twin = k) :
    (vkaxPromotePolyShell sh).edges.length * 2 = sh.hes.length := by
  have hAuxLen : ∀ (h ne0 : Nat), h ≤ sh.hes.length →
      (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes (sh.hes.length - h) ne0).length =
        ((List.range sh.hes.length).filter fun k =>
          decide (k < (sh.hes.getD k default).twin)).length -
        ((List.range h).filter fun k => decide (k < (sh.hes.getD k default).twin)).length := by
    intro h ne0 hh
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hh
    induction d generalizing h ne0 with
    | zero =>
      have heq : h = sh.hes.length := by omega
      subst heq; simp [vkaxPromotePolyEdgesAux]
    | succ d ih =>
      have hlt : h < sh.hes.length := by omega
      have hsub : sh.hes.length - h = (sh.hes.length - (h + 1)) + 1 := by omega
      rw [hsub, vkaxPromotePolyEdgesAux]
      have hIdx : sh.hes.length - (sh.hes.length - (h + 1) + 1) = h := by omega
      rw [hIdx]
      have hR : ((List.range (h + 1)).filter fun k =>
        decide (k < (sh.hes.getD k default).twin)).length =
          ((List.range h).filter fun k => decide (k < (sh.hes.getD k default).twin)).length +
            if h < (sh.hes.getD h default).twin then 1 else 0 := by
        rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil]
        by_cases htw : h < (sh.hes.getD h default).twin
        · rw [decide_eq_true htw]; simp only [htw, ite_true, List.length_cons, List.length_nil]
        · rw [decide_eq_false htw]; simp only [htw, ite_false, Bool.false_eq_true, List.length_nil,
            Nat.add_zero]
      have hMono : ((List.range (h + 1)).filter fun k =>
        decide (k < (sh.hes.getD k default).twin)).length ≤
          ((List.range sh.hes.length).filter fun k =>
            decide (k < (sh.hes.getD k default).twin)).length := by
        have hS : List.range sh.hes.length = List.range (h + 1) ++
          (List.range (sh.hes.length - (h + 1))).map ((h + 1) + ·) := by
          apply List.ext_getElem (by simp; omega)
          intro k hk1 hk2
          by_cases hk : k < h + 1
          · rw [List.getElem_append_left (by simp [hk]), List.getElem_range, List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range,
              List.getElem_range]; simp; omega
        rw [hS, List.filter_append, List.length_append]; omega
      by_cases htw : h < (sh.hes.getD h default).twin
      · simp only [htw, ite_true, List.length_cons]
        have hRec := ih (h + 1) (ne0 + 1) (by omega) (by omega)
        rw [hR] at hMono; simp only [htw, ite_true] at hMono
        rw [hRec, hR]; simp only [htw, ite_true]; omega
      · simp only [htw, ite_false]
        have hRec := ih (h + 1) ne0 (by omega) (by omega)
        rw [hRec, hR]; simp only [htw, ite_false, Nat.add_zero]
  have h0 := hAuxLen 0 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, List.range_zero, List.filter_nil, List.length_nil] at h0
  let p : Nat → Bool := fun k => decide (k < (sh.hes.getD k default).twin)
  let lo := (List.range sh.hes.length).filter p
  let hi := (List.range sh.hes.length).filter fun k => !p k
  have hSum : lo.length + hi.length = sh.hes.length := by
    have hL : ∀ xs : List Nat, (xs.filter p).length + (xs.filter fun k =>
      !p k).length = xs.length := by
      intro xs; induction xs with | nil => simp | cons a tl ih =>
        simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega
    simpa only [List.length_range] using hL (List.range sh.hes.length)
  have hMap : ∀ xs : List Nat, (∀ x ∈ xs, x < sh.hes.length) → xs.Nodup → (xs.map fun k =>
    (sh.hes.getD k default).twin).Nodup :=
    fun xs hlt hnd => vkax_nodup_map_on_s (fun a ha b hb hab => by
      have ha' := (hInvB a (hlt a ha)).2.2; have hb' := (hInvB b (hlt b hb)).2.2
      rw [← ha', hab, hb']) hnd
  have h1 : (lo.map fun k => (sh.hes.getD k default).twin).length ≤ hi.length :=
    vkax_nodup_subset_len (hMap lo (fun x hx =>
      List.mem_range.mp (List.mem_filter.mp hx).1) (vkax_nodup_filter_s _ List.nodup_range)) fun y
        hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have ⟨hxR, hxP⟩ := List.mem_filter.mp hx; have hxn := List.mem_range.mp hxR
      have ⟨htwLt, _, hInv⟩ := hInvB x hxn; simp only [p, decide_eq_true_eq] at hxP
      exact List.mem_filter.mpr ⟨List.mem_range.mpr htwLt,
        by simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, hInv]; omega⟩
  have h2 : (hi.map fun k => (sh.hes.getD k default).twin).length ≤ lo.length :=
    vkax_nodup_subset_len (hMap hi (fun x hx =>
      List.mem_range.mp (List.mem_filter.mp hx).1) (vkax_nodup_filter_s _ List.nodup_range)) fun y
        hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have ⟨hxR, hxP⟩ := List.mem_filter.mp hx; have hxn := List.mem_range.mp hxR
      have ⟨htwLt, hNe, hInv⟩ := hInvB x hxn
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hxP
      exact List.mem_filter.mpr ⟨List.mem_range.mpr htwLt,
        by simp only [p, decide_eq_true_eq, hInv]; omega⟩
  rw [List.length_map] at h1 h2
  dsimp only [vkaxPromotePolyShell]; rw [h0]; change lo.length * 2 = sh.hes.length; omega

public theorem vkax_wp_store_promote_epilogue {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hdrPtr outBPtr outHPtr shPtr soPtr : BitVec 64} {nv nsu ne nhe nl nf sd : Nat}
    {P : Mem 64 → Prop} {mR0 m : Mem 64}
    (hnv64 : nv < 2 ^ 64) (hnsu64 : nsu < 2 ^ 64) (hne64 : ne < 2 ^ 64) (hnhe64 : nhe < 2 ^ 64)
    (hnl64 : nl < 2 ^ 64) (hnf32 : nf < 2 ^ 32) (hsd64 : sd < 2 ^ 64)
    (hMem : (VkaxStepShellSlot shPtr ⋆ VkaxStepLoopSlot soPtr ⋆ VkaxWord64Slots outHPtr 14 ⋆ P ⋆
      Eq mR0) m)
    (loSh : loadVal mR0 i64 (outBPtr + 160#64) = some shPtr)
    (loSo : loadVal mR0 i64 (outBPtr + 176#64) = some soPtr)
    (lhSd : loadVal mR0 i64 (hdrPtr + 40#64) = some (BitVec.ofNat 64 sd))
    (hk : ∀ m',
      (VkaxStepShellAt shPtr { shellId := 0, solidId := 0, isVoid := 0, faceStart := 0, faceCnt :=
        nf } ⋆
       VkaxStepSolidAt soPtr { solidId := 0, shellStart := 0, shellCnt := 1 } ⋆
       VkaxShellHdrAt outHPtr
         { nVerts := nv, nSurfs := nsu, nCtrlPts := 0, nKnots := 0, nPcurvePts := 0, nPcurves := 0,
           nEdges := ne, nHes := nhe, nLoops := nl, nFaces := nf, nShells := 1, nSolids := 1,
           coordScale := sd, flags := 0 } ⋆ P ⋆ Eq mR0) m' → Q (1#64, ()) m') :
    let stSh (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p0.fst, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store vA (Arg.var p3.fst) nxt
    let stSo (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p0.fst, Arg.imm 16, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store vA (Arg.var p3.fst) nxt
    let stH (off : BitVec 64) (vA : Arg Val i64) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outHPtr, Arg.imm off, ()) } fun p =>
      Expr.store vA (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var p0.fst, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store (t := i32) (Arg.imm (0 : BitVec 32)) (Arg.var p2.fst)
       (stSh 4 (Arg.imm (0 : BitVec 32))
         (stSh 8 (Arg.imm (0 : BitVec 32)) (stSh 12 (Arg.imm (0 : BitVec 32))
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var p0.fst, Arg.imm 32, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args :=
          (Arg.var (BitVec.ofNat 64 nf), ()) } fun t =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm 16, ()) } fun p3 =>
        Expr.store (t := i32) (Arg.var t.fst) (Arg.var p3.fst)
        (stSh 20 (Arg.imm (0 : BitVec 32))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var p0.fst, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var p2.fst, Arg.imm 24, ()) } fun p3 =>
         Expr.store (t := i64) (Arg.imm (0 : BitVec 64)) (Arg.var p3.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var p0.fst, Arg.imm 16, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
          Expr.store (t := i32) (Arg.imm (0 : BitVec 32)) (Arg.var p2.fst)
          (stSo 4 (Arg.imm (0 : BitVec 32))
            (stSo 8 (Arg.imm (1 : BitVec 32)) (stSo 12 (Arg.imm (0 : BitVec 32))
          (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var outHPtr)
           (stH 8 (Arg.var (BitVec.ofNat 64 nsu)) (stH 16 (Arg.imm 0) (stH 24 (Arg.imm 0)
            (stH 32 (Arg.imm 0) (stH 40 (Arg.imm 0) (stH 48 (Arg.var (BitVec.ofNat 64 ne))
            (stH 56 (Arg.var (BitVec.ofNat 64 nhe)) (stH 64 (Arg.var (BitVec.ofNat 64 nl))
            (stH 72 (Arg.var (BitVec.ofNat 64 nf)) (stH 80 (Arg.imm 1) (stH 88 (Arg.imm 1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hdrPtr, Arg.imm 40, ()) } fun ps =>
             Expr.load i64 (Arg.var ps.fst) fun sdV =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outHPtr, Arg.imm 96, ()) } fun po =>
             Expr.store (Arg.var sdV) (Arg.var po.fst)
               (stH 104 (Arg.imm 0) (Expr.ret (Arg.imm 1, ()))))))))))))))))))))))))))) m := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hmS⟩ :=
    vkax_stepShellSlot_unpack (fperm% hMem : (VkaxStepShellSlot shPtr ⋆ _) m)
  obtain ⟨t0, t1, t2, t3, hmS⟩ :=
    vkax_stepLoopSlot_unpack (fperm% hmS : (VkaxStepLoopSlot soPtr ⋆ _) m)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, hmS⟩ :=
    vkax_word64Slots_14_unpack (fperm% hmS : (VkaxWord64Slots outHPtr 14 ⋆ _) m)
  have hStSh : ∀ {off : BitVec 64} {oldV : BitVec 32} {vA : Arg Val i32} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell (t := i32) (shPtr + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell (t := i32) (shPtr + off) vA.val ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var p0.fst, Arg.imm 32, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
        Expr.store vA (Arg.var p3.fst) kc) mc := by
    intro off oldV vA Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 160 : BitVec 64) = outBPtr + 160#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hmc loSh)
    apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
    dsimp only [Arg.val]
    rw [show shPtr + BitVec.signExtend 64 (0 : BitVec 32) * 32 = shPtr by simp]
    exact vkax_wp_store32_cell (fperm% hmc : (cell (t := i32) (shPtr + off) oldV ⋆
      (Q1 ⋆ Eq mR0)) mc) fun mc' hmc' => hkc mc' (by fperm hmc')
  have hStSo : ∀ {off : BitVec 64} {oldV : BitVec 32} {vA : Arg Val i32} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell (t := i32) (soPtr + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell (t := i32) (soPtr + off) vA.val ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var p0.fst, Arg.imm 16, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
        Expr.store vA (Arg.var p3.fst) kc) mc := by
    intro off oldV vA Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 176 : BitVec 64) = outBPtr + 176#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hmc loSo)
    apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
    dsimp only [Arg.val]
    rw [show soPtr + BitVec.signExtend 64 (0 : BitVec 32) * 16 = soPtr by simp]
    exact vkax_wp_store32_cell (fperm% hmc : (cell (t := i32) (soPtr + off) oldV ⋆
      (Q1 ⋆ Eq mR0)) mc) fun mc' hmc' => hkc mc' (by fperm hmc')
  have hStH : ∀ {off : BitVec 64} {oldV : BitVec 64} {vA : Arg Val i64} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell64 (outHPtr + off) oldV ⋆ Q1) mc →
      (∀ mc', (cell64 (outHPtr + off) vA.val ⋆ Q1) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outHPtr, Arg.imm off, ()) } fun p =>
        Expr.store vA (Arg.var p.fst) kc) mc := by
    intro off oldV vA Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_store64_cell hmc hkc
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 160 : BitVec 64) = outBPtr + 160#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmS) loSh)
  apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show shPtr + BitVec.signExtend 64 (0 : BitVec 32) * 32 = shPtr by simp]
  refine vkax_wp_store32_cell (fperm% hmS : (cell (t := i32) shPtr s0 ⋆ _) m) fun ms1 hms1 => ?_
  refine hStSh (fperm% hms1) fun ms2 hms2 => ?_
  refine hStSh (fperm% hms2) fun ms3 hms3 => ?_
  refine hStSh (fperm% hms3) fun ms4 hms4 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 160 : BitVec 64) = outBPtr + 160#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hms4 loSh)
  apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_trunc64_32_s
  apply vkax_wp_add64; dsimp only [Arg.val]
  have hNfTrunc : BitVec.setWidth 32 (BitVec.ofNat 64 nf) = BitVec.ofNat 32 nf := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [show shPtr + BitVec.signExtend 64 (0 : BitVec 32) * 32 = shPtr by simp,
      show (shPtr + 16 : BitVec 64) = shPtr + 16#64 from rfl, hNfTrunc]
  refine vkax_wp_store32_cell (fperm% hms4 : (cell (t := i32) (shPtr + 16#64) s4 ⋆
    _) ms4) fun ms5 hms5 => ?_
  refine hStSh (fperm% hms5) fun ms6 hms6 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 160 : BitVec 64) = outBPtr + 160#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hms6 loSh)
  apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show shPtr + BitVec.signExtend 64 (0 : BitVec 32) * 32 = shPtr by simp,
      show (shPtr + 24 : BitVec 64) = shPtr + 24#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hms6 : (cell64 (shPtr + 24#64) s6 ⋆ _) ms6) fun ms7 hms7 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 176 : BitVec 64) = outBPtr + 176#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms7) loSo)
  apply vkax_wp_sext32_64_s; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show soPtr + BitVec.signExtend 64 (0 : BitVec 32) * 16 = soPtr by simp]
  refine vkax_wp_store32_cell (fperm% hms7 : (cell (t := i32) soPtr t0 ⋆ _) ms7) fun mo1 hmo1 => ?_
  refine hStSo (fperm% hmo1) fun mo2 hmo2 => ?_
  refine hStSo (fperm% hmo2) fun mo3 hmo3 => ?_
  refine hStSo (fperm% hmo3) fun mo4 hmo4 => ?_
  refine vkax_wp_store64_cell (fperm% hmo4 : (cell64 outHPtr u0 ⋆ _) mo4) fun mh1 hmh1 => ?_
  refine hStH (fperm% hmh1) fun mh2 hmh2 => ?_
  refine hStH (fperm% hmh2) fun mh3 hmh3 => ?_
  refine hStH (fperm% hmh3) fun mh4 hmh4 => ?_
  refine hStH (fperm% hmh4) fun mh5 hmh5 => ?_
  refine hStH (fperm% hmh5) fun mh6 hmh6 => ?_
  refine hStH (fperm% hmh6) fun mh7 hmh7 => ?_
  refine hStH (fperm% hmh7) fun mh8 hmh8 => ?_
  refine hStH (fperm% hmh8) fun mh9 hmh9 => ?_
  refine hStH (fperm% hmh9) fun mh10 hmh10 => ?_
  refine hStH (fperm% hmh10) fun mh11 hmh11 => ?_
  refine hStH (fperm% hmh11) fun mh12 hmh12 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 40 : BitVec 64) = hdrPtr + 40#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmh12) lhSd)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outHPtr + 96 : BitVec 64) = outHPtr + 96#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hmh12 : (cell64 (outHPtr + 96#64) u12 ⋆ _) mh12)
    fun mh13 hmh13 => ?_
  refine hStH (fperm% hmh13) fun mh14 hmh14 => ?_
  dsimp only [Arg.val] at hmh14
  have hShAt :=
    vkax_stepShellAt_of_stores_s (p := shPtr) (sh :=
      { shellId := 0, solidId := 0, isVoid := 0, faceStart := 0, faceCnt := nf })
    (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
      hnf32 (by fperm hmh14)
  have hSoAt :=
    vkax_stepSolidAt_of_stores_s (p := soPtr) (so :=
      { solidId := 0, shellStart := 0, shellCnt := 1 })
    (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by fperm hShAt)
  have hHdrAt := vkax_shellHdrAt_of_stores_s (p := outHPtr)
    (h := { nVerts := nv, nSurfs := nsu, nCtrlPts := 0, nKnots := 0, nPcurvePts := 0, nPcurves := 0,
            nEdges := ne, nHes := nhe, nLoops := nl, nFaces := nf, nShells := 1, nSolids := 1,
            coordScale := sd, flags := 0 })
    ⟨hnv64, hnsu64, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
      by dsimp only; decide,
     hne64, hnhe64, hnl64, by dsimp only; omega, by dsimp only; decide, by dsimp only; decide,
       hsd64, by dsimp only; decide⟩
    (by fperm hSoAt)
  exact hk mh14 (by fperm hHdrAt)

public theorem vkax_wp_store_poly_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr lPtr i : BitVec 64} {fhe nhc ih fid : Nat}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hfhe32 : fhe < 2 ^ 32) (hnhc32 : nhc < 2 ^ 32) (hih1 : ih ≤ 1) (hfid32 : fid < 2 ^ 32)
    (hMem : (VkaxStepLoopSlot (lPtr + BitVec.ofNat 64 (16 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (loL : loadVal mR0 i64 (outBPtr + 128#64) = some lPtr)
    (hk : ∀ m', (VkaxStepLoopAt (lPtr + BitVec.ofNat 64 (16 * i.toNat))
        { heStart := fhe, heCnt := nhc, isOuter := 1 - ih, faceId := fid } ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 128, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 16, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args :=
         (Arg.var (BitVec.ofNat 64 fhe), ()) } fun t0 =>
       Expr.store (t := i32) (Arg.var t0.fst) (Arg.var p2.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var outBPtr, Arg.imm 128, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var i, Arg.imm 16, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args :=
          (Arg.var (BitVec.ofNat 64 nhc), ()) } fun t1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm 4, ()) } fun p3 =>
        Expr.store (t := i32) (Arg.var t1.fst) (Arg.var p3.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var outBPtr, Arg.imm 128, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var i, Arg.imm 16, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
           (Arg.imm 1, Arg.var (BitVec.ofNat 64 ih), ()) } fun s =>
         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args :=
           (Arg.var s.fst, ()) } fun t2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
         Expr.store (t := i32) (Arg.var t2.fst) (Arg.var p3.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var outBPtr, Arg.imm 128, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var i, Arg.imm 16, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args :=
            (Arg.var (BitVec.ofNat 64 fid), ()) } fun t3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var p2.fst, Arg.imm 12, ()) } fun p3 =>
          Expr.store (t := i32) (Arg.var t3.fst) (Arg.var p3.fst) k)))) m := by
  let bp := lPtr + BitVec.ofNat 64 (16 * i.toNat)
  have hiM16 := vkax_bv64_mul_stride_var i 16 (by decide)
  have hTruncN : ∀ (n : Nat), n < 2 ^ 32 →
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := fun n hn => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hSub1 : BitVec.setWidth 32 ((1 : BitVec 64) - BitVec.ofNat 64 ih) =
    BitVec.ofNat 32 (1 - ih) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl,
      vkax_bv64_ofNat_toNat (by omega), BitVec.toNat_ofNat]; omega
  obtain ⟨w0, w1, w2, w3, hmL⟩ :=
    vkax_stepLoopSlot_unpack (fperm% hMem : (VkaxStepLoopSlot bp ⋆ _) m)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 128 : BitVec 64) = outBPtr + 128#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmL) loL)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_trunc64_32_s; dsimp only [Arg.val]
  rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM16, hTruncN _ hfhe32]
  refine vkax_wp_store32_cell (fperm% hmL : (cell (t := i32) bp w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 128 : BitVec 64) = outBPtr + 128#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loL)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_trunc64_32_s; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM16,
    show (bp + 4 : BitVec 64) = bp + 4#64 from rfl, hTruncN _ hnhc32]
  refine vkax_wp_store32_cell (fperm% hm1 : (cell (t := i32) (bp + 4#64) w1 ⋆ _) m1) fun m2 hm2 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 128 : BitVec 64) = outBPtr + 128#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) loL)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_sub64; apply vkax_wp_trunc64_32_s
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM16,
    show (bp + 8 : BitVec 64) = bp + 8#64 from rfl, hSub1]
  refine vkax_wp_store32_cell (fperm% hm2 : (cell (t := i32) (bp + 8#64) w2 ⋆ _) m2) fun m3 hm3 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 128 : BitVec 64) = outBPtr + 128#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm3) loL)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_trunc64_32_s; apply vkax_wp_add64
  dsimp only [Arg.val]
  rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM16,
    show (bp + 12 : BitVec 64) = bp + 12#64 from rfl, hTruncN _ hfid32]
  refine vkax_wp_store32_cell (fperm% hm3 : (cell (t := i32) (bp + 12#64) w3 ⋆ _) m3) fun m4 hm4 =>
    ?_
  have hLpAt := vkax_stepLoopAt_of_stores_s (p := bp)
    (lp := { heStart := fhe, heCnt := nhc, isOuter := 1 - ih, faceId := fid })
    hfhe32 hnhc32 (by dsimp only; omega) hfid32 (by dsimp only; fperm hm4)
  exact hk m4 (by fperm hLpAt)

public theorem vkax_wp_store_poly_vert {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr vPtr i : BitVec 64} {vx vy vz sd : Int}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hi64 : i.toNat < 2 ^ 64)
    (hx : vkabInI64 (vx * sd)) (hy : vkabInI64 (vy * sd)) (hz : vkabInI64 (vz * sd))
    (hMem : (VkaxWord64Slots (vPtr + BitVec.ofNat 64 (32 * i.toNat)) 4 ⋆ P ⋆ Eq mR0) m)
    (loV : loadVal mR0 i64 outBPtr = some vPtr)
    (hk : ∀ m', (VkaxStepVertAt (vPtr + BitVec.ofNat 64 (32 * i.toNat))
        { geomVertId := i.toNat, pt := { xS := vx * sd, yS := vy * sd, zS := vz * sd } } ⋆ P ⋆
          Eq mR0) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var outBPtr) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store (t := i64) (Arg.var i) (Arg.var p2.fst)
       (Expr.load i64 (Arg.var outBPtr) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var i, Arg.imm 32, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var (BitVec.ofInt 64 vx), Arg.var (BitVec.ofInt 64 sd), ()) } fun mx =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
        Expr.store (t := i64) (Arg.var mx.fst) (Arg.var p3.fst)
        (Expr.load i64 (Arg.var outBPtr) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var i, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var (BitVec.ofInt 64 vy), Arg.var (BitVec.ofInt 64 sd), ()) } fun my =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var p2.fst, Arg.imm 16, ()) } fun p3 =>
         Expr.store (t := i64) (Arg.var my.fst) (Arg.var p3.fst)
         (Expr.load i64 (Arg.var outBPtr) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var i, Arg.imm 32, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var (BitVec.ofInt 64 vz), Arg.var (BitVec.ofInt 64 sd), ()) } fun mz =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var p2.fst, Arg.imm 24, ()) } fun p3 =>
          Expr.store (t := i64) (Arg.var mz.fst) (Arg.var p3.fst) k)))) m := by
  let bp := vPtr + BitVec.ofNat 64 (32 * i.toNat)
  have hiM := vkax_bv64_mul_stride_var i 32 (by decide)
  obtain ⟨q0, q1, q2, q3, hmV⟩ :=
    vkax_word64Slots_4_unpack (fperm% hMem : (VkaxWord64Slots bp 4 ⋆ _) m)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmV) loV); apply vkax_wp_mul64
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
  refine vkax_wp_store64_cell (fperm% hmV : (cell64 bp q0 ⋆ _) m) fun mv1 hmv1 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv1) loV); apply vkax_wp_mul64
  apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
    show (bp + 8 : BitVec 64) = bp + 8#64 from rfl, vkax_bv64_ofInt_mul]
  refine vkax_wp_store64_cell (fperm% hmv1 : (cell64 (bp + 8#64) q1 ⋆ _) mv1) fun mv2 hmv2 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv2) loV); apply vkax_wp_mul64
  apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
    show (bp + 16 : BitVec 64) = bp + 16#64 from rfl, vkax_bv64_ofInt_mul]
  refine vkax_wp_store64_cell (fperm% hmv2 : (cell64 (bp + 16#64) q2 ⋆ _) mv2) fun mv3 hmv3 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv3) loV); apply vkax_wp_mul64
  apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
    show (bp + 24 : BitVec 64) = bp + 24#64 from rfl, vkax_bv64_ofInt_mul]
  refine vkax_wp_store64_cell (fperm% hmv3 : (cell64 (bp + 24#64) q3 ⋆ _) mv3) fun mv4 hmv4 => ?_
  have hmVAt := vkax_stepVertAt_of_stores_s (p := bp)
    (v := { geomVertId := i.toNat, pt := { xS := vx * sd, yS := vy * sd, zS := vz * sd } })
    hi64 hx hy hz (by dsimp only; rw [← vkax_bv64_eq_ofNat_toNat_s i]; fperm hmv4)
  exact hk mv4 (by fperm hmVAt)

public theorem vkax_wp_store_poly_face {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr fPtr i : BitVec 64} {sid flp nlc : Nat}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hi64 : i.toNat < 2 ^ 64) (hsid64 : sid < 2 ^ 64) (hflp64 : flp < 2 ^ 64) (hnlc64 : nlc <
      2 ^ 64)
    (hMem : (VkaxWord64Slots (fPtr + BitVec.ofNat 64 (64 * i.toNat)) 8 ⋆ P ⋆ Eq mR0) m)
    (loF : loadVal mR0 i64 (outBPtr + 144#64) = some fPtr)
    (hk : ∀ m', (VkaxFaceAt (fPtr + BitVec.ofNat 64 (64 * i.toNat))
        { faceId := i.toNat, shellId := 0, surfId := sid, orient := 1,
          loopStart := flp, loopCnt := nlc, coneROrigS := 0, coneSemiS := 0 } ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    let stF (off : BitVec 64) (vA : Arg Val i64) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 144, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 64, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store vA (Arg.var p3.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 144, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store (t := i64) (Arg.var i) (Arg.var p2.fst)
       (stF 8 (Arg.imm 0) (stF 16 (Arg.var (BitVec.ofNat 64 sid)) (stF 24 (Arg.imm 1)
        (stF 32 (Arg.var (BitVec.ofNat 64 flp)) (stF 40 (Arg.var (BitVec.ofNat 64 nlc))
        (stF 48 (Arg.imm 0) (stF 56 (Arg.imm 0) k)))))))) m := by
  let bp := fPtr + BitVec.ofNat 64 (64 * i.toNat)
  have hiM64 := vkax_bv64_mul_stride_var i 64 (by decide)
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hmF⟩ :=
    vkax_word64Slots_8_unpack (fperm% hMem : (VkaxWord64Slots bp 8 ⋆ _) m)
  have hStF : ∀ {off : BitVec 64} {oldV : BitVec 64} {vA : Arg Val i64} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell64 (bp + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell64 (bp + off) vA.val ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm 144, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var i, Arg.imm 64, ()) } fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
        Expr.store vA (Arg.var p3.fst) kc) mc := by
    intro off oldV vA Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 144 : BitVec 64) = outBPtr + 144#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hmc loF)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64]
    exact vkax_wp_store64_cell (fperm% hmc : (cell64 (bp + off) oldV ⋆
      (Q1 ⋆ Eq mR0)) mc) fun mc' hmc' => hkc mc' (by fperm hmc')
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 144 : BitVec 64) = outBPtr + 144#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmF) loF)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64]
  refine vkax_wp_store64_cell (fperm% hmF : (cell64 bp q0 ⋆ _) m) fun mf1 hmf1 => ?_
  refine hStF (fperm% hmf1) fun mf2 hmf2 => ?_
  refine hStF (fperm% hmf2) fun mf3 hmf3 => ?_
  refine hStF (fperm% hmf3) fun mf4 hmf4 => ?_
  refine hStF (fperm% hmf4) fun mf5 hmf5 => ?_
  refine hStF (fperm% hmf5) fun mf6 hmf6 => ?_
  refine hStF (fperm% hmf6) fun mf7 hmf7 => ?_
  refine hStF (fperm% hmf7) fun mf8 hmf8 => ?_
  dsimp only [Arg.val] at hmf8
  have hFcAt := vkax_faceAt_of_stores_s (p := bp)
    (fc := {
      faceId := i.toNat, shellId := 0, surfId := sid, orient := 1,
      loopStart := flp, loopCnt := nlc, coneROrigS := 0, coneSemiS := 0 })
    hi64 (by dsimp only; decide) hsid64 (by dsimp only; decide) hflp64 hnlc64
      (by dsimp only; decide) (by dsimp only; decide)
    (by dsimp only; rw [← vkax_bv64_eq_ofNat_toNat_s i]; fperm hmf8)
  exact hk mf8 (by fperm hFcAt)

public theorem vkax_promote_shell_ok_of_loops {sh : VkPolyShellModel} {scrCap : Nat}
  {outC : VkaxShellCaps}
    (hnvLen : sh.hdr.nVerts = sh.verts.length) (hnsuLen : sh.hdr.nSurfs = sh.surfs.length)
    (hnfLen : sh.hdr.nFaces = sh.faces.length) (hnlLen : sh.hdr.nLoops = sh.loops.length)
    (hnheLen : sh.hdr.nHes = sh.hes.length)
    (hnvPos : 1 ≤ sh.hdr.nVerts) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hnsuPos : 1 ≤ sh.hdr.nSurfs) (hnsuMax : sh.hdr.nSurfs ≤ vkabMaxCount)
    (hnfPos : 1 ≤ sh.hdr.nFaces) (hnfMax : sh.hdr.nFaces ≤ vkabMaxCount)
    (hnlPos : 1 ≤ sh.hdr.nLoops) (hnlMax : sh.hdr.nLoops ≤ vkabMaxCount)
    (hnhePos : 1 ≤ sh.hdr.nHes) (hnheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hnheEven : sh.hdr.nHes % 2 = 0)
    (hSdLo : 1 ≤ sh.hdr.scaleDen) (hSdHi : sh.hdr.scaleDen ≤ 262144)
    (hNsh1 : sh.hdr.nShells = 1) (hFlLe : sh.hdr.flags ≤ 1)
    (hScrOk : sh.hdr.nHes ≤ scrCap)
    (hOutCapsOk : VkaxShellCapsOk (vkaxPromotePolyShell sh).hdr outC)
    (hAllV : ∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)
    (hAllSu : ∀ (j : Nat) (hj : j < sh.surfs.length),
      let sf := sh.surfs[j]'hj
      sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
        VkaxPlanePromotable sh.verts sf.toPlane3D)
    (hSuTags : ∀ (j : Nat) (hj : j < sh.surfs.length), (sh.surfs[j]'hj).tag0 < 2 ^ 64 ∧
      (sh.surfs[j]'hj).tag1 < 2 ^ 64)
    (hEdgeOk : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧ he.loopId < sh.hdr.nLoops ∧
      he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧ he.next < sh.hdr.nHes ∧ he.next ≠ h ∧
      he.prev < sh.hdr.nHes ∧ he.prev ≠ h ∧
      let tw := sh.hes.getD he.twin default
      let nx := sh.hes.getD he.next default
      let pv := sh.hes.getD he.prev default
      tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
      nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId ∧
      let v0 := sh.verts.getD he.v0 default
      let v1 := sh.verts.getD he.v1 default
      v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z)
    (hAllLp : ∀ (l : Nat) (hl : l < sh.loops.length),
      let lp := sh.loops[l]'hl
      lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧
      lp.firstHe = (sh.loops.take l).foldl (fun a x => a + x.nHes) 0 ∧
      lp.firstHe ≤ sh.hdr.nHes ∧ lp.nHes ≤ sh.hdr.nHes - lp.firstHe ∧ lp.isHole ≤ 1 ∧
      (∀ k, k < lp.nHes →
        let cur := vkPolyHeWalk sh.hes lp.firstHe k
        lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧ (0 < k → cur ≠ lp.firstHe) ∧
        (sh.hes.getD cur default).next < sh.hdr.nHes) ∧
      vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe ∧
      (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = l))
    (hAllFc : ∀ (f : Nat) (hf : f < sh.faces.length),
      let fc := sh.faces[f]'hf
      fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧
      fc.firstLoop = (sh.faces.take f).foldl (fun a x => a + x.nLoops) 0 ∧
      fc.firstLoop ≤ sh.hdr.nLoops ∧ fc.nLoops ≤ sh.hdr.nLoops - fc.firstLoop ∧
      fc.topoTag < 2 ^ 64 ∧ (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
      (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f) ∧
      (∀ k, 1 ≤ k → k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1))
    (hSumFaceLoops : vkPolySumFaceLoops sh.faces = sh.hdr.nLoops)
    (hSumLoopHes : vkPolySumLoopHes sh.loops = sh.hdr.nHes) :
    VkaxPromoteShellOk sh scrCap outC := by
  have hWf : VkPolyShellWf sh := by
    refine ⟨hnvLen.symm, hnsuLen.symm, hnfLen.symm, hnlLen.symm, hnheLen.symm,
      hnvPos, by unfold vkPolyMaxCount; unfold vkabMaxCount at hnvMax; omega,
      hnsuPos, by unfold vkPolyMaxCount; unfold vkabMaxCount at hnsuMax; omega,
      hnfPos, by unfold vkPolyMaxCount; unfold vkabMaxCount at hnfMax; omega,
      hnlPos, by unfold vkPolyMaxCount; unfold vkabMaxCount at hnlMax; omega,
      hnhePos, by unfold vkPolyMaxHes; unfold vkabMaxCount at hnheMax; omega,
      hSdLo, by unfold vkPolyCoordBound; omega,
      by omega, by omega, hFlLe,
      fun k hk => by
        have ⟨hw, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ :=
          hAllV (sh.verts[k]'hk) (List.getElem_mem hk)
        unfold vkabCoordBound at hx1 hx2 hy1 hy2 hz1 hz2
        unfold VkPolyVertModel.Wf vkPolyHomBound; omega,
      fun k hk => by
        have hS := hAllSu k hk
        have ⟨ht0, ht1⟩ := hSuTags k hk
        unfold VkPolySurfModel.Wf; refine ⟨by rw [hS.1]; decide, hS.2.1, ht0, ht1, fun h =>
          by omega, fun _ => ?_⟩
        have hB := hS.2.2.1; dsimp only [VkPolySurfModel.toPlane3D] at hB
        unfold Plane3D.Bounded bsp3dCoordBound bsp3dPlaneDBound at hB
        unfold vkPolyCoordBound vkPolyPlaneDBound
        rcases hS.2.1 with h1 | hm1
        · simp only [h1, show ¬ ((1 : Int) < 0) by omega, ite_false] at hB
          exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
            hB.2.2.2.2.2.2.2.2, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩
        · simp only [hm1, show ((-1 : Int) < 0) by omega, ite_true] at hB
          rcases hB with ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hnz⟩
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega,
            by omega⟩
          rcases hnz with h | h | h
          · exact Or.inl (by change -(sh.surfs[k]'hk).p0 ≠ 0 at h; omega)
          · exact Or.inr (Or.inl (by change -(sh.surfs[k]'hk).p1 ≠ 0 at h; omega))
          · exact Or.inr (Or.inr (by change -(sh.surfs[k]'hk).p2 ≠ 0 at h; omega)),
      fun f hf => by
        have hF := hAllFc f hf
        exact ⟨hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
          hF.2.2.2.2.2.2.2.1⟩,
      fun l hl => by
        have hL := hAllLp l hl
        exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2,
          ⟨fun k hk =>
            ⟨(hL.2.2.2.2.2.2.1 k hk).2.2.1, (hL.2.2.2.2.2.2.1 k hk).2.2.2⟩, hL.2.2.2.2.2.2.2.1⟩⟩,
      fun h hh => by
        have hH := hEdgeOk h hh
        exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1,
          hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.1,
            hH.2.2.2.2.2.2.2.2.2.2.1,
          hH.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      hSumFaceLoops, hSumLoopHes⟩
  refine ⟨⟨hWf, hNsh1, fun k hk => by
      have ⟨hw, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ := hAllV (sh.verts[k]'hk) (List.getElem_mem hk)
      unfold vkabCoordBound at hx1 hx2 hy1 hy2 hz1 hz2
      unfold VkPolyVertModel.IsIntGrid vkPolyCoordBound; omega,
    fun f hf => by
      have hsId := (hAllFc f hf).1
      rw [vkax_getD_eq_s _ _ (hnsuLen ▸ hsId)]; exact (hAllSu _ (hnsuLen ▸ hsId)).1⟩,
    hnvMax, hnsuMax, hnfMax, hnlMax, hnheMax, hnheEven, by unfold vkabMaxScaleMul; omega,
    hScrOk, hOutCapsOk, fun v hv => (hAllV v hv).2,
    fun sf hsf =>
      by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf; exact ⟨(hAllSu j hj).1, (hAllSu j hj).2.2⟩,
    fun he hhe =>
      by obtain ⟨j, hj, rfl⟩ :=
        List.getElem_of_mem hhe; exact (hEdgeOk j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun l hl =>
      ⟨(hAllLp l hl).2.2.1, fun k hk =>
        ⟨((hAllLp l hl).2.2.2.2.2.2.1 k hk).1, ((hAllLp l hl).2.2.2.2.2.2.1 k hk).2.1⟩⟩,
    fun f hf => ⟨(hAllFc f hf).2.2.1, (hAllFc f hf).2.2.2.2.2.2.2.2⟩⟩

/-! ## 2. Factored Header, Pointer/Capacity, & Vertex-Loop WP Helpers -/

public abbrev vkaxHOp2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64) :
    Op Val [i64] :=
  { sig := [i64, i64], code := c, args := (a, b, ()) }

public abbrev vkaxHCmp (op : CmpOp) (a b : Arg Val i64) : Op Val [Ty.bool] :=
  { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl, args := (a, b, ()) }

public theorem vkax_promote_shell_hdr_checks_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hdrPtr : BitVec 64} {sh : VkPolyShellModel} {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hMem0 : (P ⋆ Eq mR0) m)
    (hnv64 : sh.hdr.nVerts < 2 ^ 64) (hnsu64 : sh.hdr.nSurfs < 2 ^ 64)
    (hnf64 : sh.hdr.nFaces < 2 ^ 64) (hnl64 : sh.hdr.nLoops < 2 ^ 64)
    (hnhe64 : sh.hdr.nHes < 2 ^ 64) (hSd64 : vkabInI64 sh.hdr.scaleDen)
    (hNsh64 : sh.hdr.nShells < 2 ^ 64) (hFl64 : sh.hdr.flags < 2 ^ 64)
    (lhNSh : loadVal mR0 i64 (hdrPtr + 48#64) = some (BitVec.ofNat 64 sh.hdr.nShells))
    (lhFl : loadVal mR0 i64 (hdrPtr + 56#64) = some (BitVec.ofNat 64 sh.hdr.flags))
    (hFail3H : ¬ (1 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkabMaxCount ∧ sh.hdr.nHes % 2 = 0 ∧
        1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkPolyCoordBound ∧
        sh.hdr.nShells = 1 ∧ sh.hdr.flags ≤ 1) → Q (3#64, ()) m)
    (hk : (1 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
        1 ≤ sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkabMaxCount ∧ sh.hdr.nHes % 2 = 0 ∧
        1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkPolyCoordBound ∧
        sh.hdr.nShells = 1 ∧ sh.hdr.flags ≤ 1) → wp Γ Q X k m) :
    let chkCnt (n : Nat) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ (vkaxHCmp CmpOp.eq (Arg.var (BitVec.ofNat 64 n)) (Arg.imm 0)) fun c1 =>
      Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var (BitVec.ofNat 64 n)) (Arg.imm 16384)) fun c2 =>
         Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ())) nxt)
    wp Γ Q X
      (chkCnt sh.hdr.nVerts (chkCnt sh.hdr.nSurfs (chkCnt sh.hdr.nFaces (chkCnt sh.hdr.nLoops
        (chkCnt sh.hdr.nHes
          (Expr.let_ (vkaxHOp2 (OpCode.and i64) (Arg.var (BitVec.ofNat 64 sh.hdr.nHes))
             (Arg.imm 1)) fun a =>
           Expr.let_ (vkaxHCmp CmpOp.ne (Arg.var a.fst) (Arg.imm 0)) fun cOdd =>
           Expr.jnz (Arg.var cOdd.fst) (Expr.ret (Arg.imm 3, ()))
             (Expr.let_ (vkaxHCmp CmpOp.slt (Arg.var (BitVec.ofInt 64 sh.hdr.scaleDen))
                (Arg.imm 1)) fun cLo =>
              Expr.jnz (Arg.var cLo.fst) (Expr.ret (Arg.imm 3, ()))
                (Expr.let_ (vkaxHCmp CmpOp.sgt (Arg.var (BitVec.ofInt 64 sh.hdr.scaleDen))
                   (Arg.imm 262144)) fun cHi =>
                 Expr.jnz (Arg.var cHi.fst) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var hdrPtr) (Arg.imm 48)) fun p1 =>
                    Expr.load i64 (Arg.var p1.fst) fun nsh =>
                    Expr.let_ (vkaxHCmp CmpOp.ne (Arg.var nsh) (Arg.imm 1)) fun cNs =>
                    Expr.jnz (Arg.var cNs.fst) (Expr.ret (Arg.imm 3, ()))
                      (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var hdrPtr) (Arg.imm 56))
                         fun p2 =>
                       Expr.load i64 (Arg.var p2.fst) fun fl =>
                       Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var fl) (Arg.imm 1)) fun cFl =>
                       Expr.jnz (Arg.var cFl.fst) (Expr.ret (Arg.imm 3, ())) k)))))))))) m := by
  have hChkCnt : ∀ {n : Nat} {eF : Expr Val Cont [i64]},
      n < 2 ^ 64 → (n = 0 ∨ vkabMaxCount < n → Q (3#64, ()) m) →
      (1 ≤ n ∧ n ≤ vkabMaxCount → wp Γ Q X eF m) →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var (BitVec.ofNat 64 n), Arg.imm 0, ()) } fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofNat 64 n), Arg.imm 16384, ()) } fun c2 =>
            Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ())) eF)) m := by
    intro n eF hn64 hBad hCont
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h0 => ?_, fun hPos => ?_⟩
    · dsimp only [Arg.val] at h0; rw [decide_eq_true_iff] at h0
      have : n = 0 := by
        have := congrArg BitVec.toNat h0; rw [vkax_bv64_ofNat_toNat hn64] at this; exact this
      exact hBad (Or.inl this)
    · dsimp only [Arg.val] at hPos; rw [decide_eq_false_iff_not] at hPos
      have hNPos : 1 ≤ n := by
        by_cases h0 : n = 0
        · subst h0; exact absurd rfl hPos
        · omega
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hn64,
          show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
      refine ⟨fun hGt => ?_, fun hLe => ?_⟩
      · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt; exact hBad (Or.inr hGt)
      · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
        exact hCont ⟨hNPos, by unfold vkabMaxCount; omega⟩
  apply hChkCnt hnv64 (fun h => hFail3H fun x => by omega); intro ⟨hnvPos, hnvMax⟩
  apply hChkCnt hnsu64 (fun h => hFail3H fun x => by omega); intro ⟨hnsuPos, hnsuMax⟩
  apply hChkCnt hnf64 (fun h => hFail3H fun x => by omega); intro ⟨hnfPos, hnfMax⟩
  apply hChkCnt hnl64 (fun h => hFail3H fun x => by omega); intro ⟨hnlPos, hnlMax⟩
  apply hChkCnt hnhe64 (fun h => hFail3H fun x => by omega); intro ⟨hnhePos, hnheMax⟩
  apply vkax_wp_and64_s; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hOdd => ?_, fun hEven => ?_⟩
  · dsimp only [Arg.val] at hOdd; rw [decide_eq_true_iff] at hOdd
    have hMod : sh.hdr.nHes % 2 ≠ 0 := fun h0 => hOdd (decide_eq_true_eq.mp (by
      rw [vkax_even_and1_eq hnhe64, decide_eq_true h0]))
    exact hFail3H fun x => hMod x.2.2.2.2.2.2.2.2.2.2.1
  · dsimp only [Arg.val] at hEven; rw [decide_eq_false_iff_not, Classical.not_not] at hEven
    have hnheEven : sh.hdr.nHes % 2 = 0 := by
      have := vkax_even_and1_eq hnhe64; rw [hEven, decide_eq_true rfl] at this
      exact decide_eq_true_eq.mp this.symm
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hSd64,
        show (1 : BitVec 64).toInt = 1 from rfl, wp_jnz]
    refine ⟨fun hSdLt => by
        dsimp only [Arg.val] at hSdLt; rw [decide_eq_true_iff] at hSdLt
        exact hFail3H fun x => by omega,
      fun hSdGe => ?_⟩
    dsimp only [Arg.val] at hSdGe; rw [decide_eq_false_iff_not] at hSdGe
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hSd64,
        show (262144 : BitVec 64).toInt = 262144 from rfl, wp_jnz]
    refine ⟨fun hSdGt => by
        dsimp only [Arg.val] at hSdGt; rw [decide_eq_true_iff] at hSdGt
        exact hFail3H fun x => by unfold vkPolyCoordBound at x; omega,
      fun hSdLe => ?_⟩
    dsimp only [Arg.val] at hSdLe; rw [decide_eq_false_iff_not] at hSdLe
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 48 : BitVec 64) = hdrPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNSh)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hNsNe => ?_, fun hNsEq1 => ?_⟩
    · dsimp only [Arg.val] at hNsNe; rw [decide_eq_true_iff] at hNsNe
      exact hFail3H fun x => hNsNe (by rw [x.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    · dsimp only [Arg.val] at hNsEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hNsEq1
      have hNsh1 : sh.hdr.nShells = 1 := by
        have := congrArg BitVec.toNat hNsEq1; rw [vkax_bv64_ofNat_toNat hNsh64] at this; exact this
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (hdrPtr + 56 : BitVec 64) = hdrPtr + 56#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhFl)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hFl64,
          show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
      refine ⟨fun hFlGt => by
          dsimp only [Arg.val] at hFlGt; rw [decide_eq_true_iff] at hFlGt
          exact hFail3H fun x => by omega,
        fun hFlLe => ?_⟩
      dsimp only [Arg.val] at hFlLe; rw [decide_eq_false_iff_not] at hFlLe
      exact hk ⟨hnvPos, hnvMax, hnsuPos, hnsuMax, hnfPos, hnfMax, hnlPos, hnlMax,
        hnhePos, hnheMax, hnheEven, by omega, by unfold vkPolyCoordBound; omega, hNsh1, by omega⟩

public theorem vkax_promote_shell_ptr_cap_checks_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr bufsPtr outBPtr vP sP fP lP hP : BitVec 64}
    {vCap sCap fCap lCap hCap scrCap : Nat} {sh : VkPolyShellModel}
    {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hMem0 : (P ⋆ Eq mR0) m)
    (hnv64 : sh.hdr.nVerts < 2 ^ 64) (hnsu64 : sh.hdr.nSurfs < 2 ^ 64)
    (hnf64 : sh.hdr.nFaces < 2 ^ 64) (hnl64 : sh.hdr.nLoops < 2 ^ 64)
    (hnhe64 : sh.hdr.nHes < 2 ^ 64)
    (hnvCap : sh.hdr.nVerts ≤ vCap) (hnsuCap : sh.hdr.nSurfs ≤ sCap)
    (hnfCap : sh.hdr.nFaces ≤ fCap) (hnlCap : sh.hdr.nLoops ≤ lCap)
    (hnheCap : sh.hdr.nHes ≤ hCap)
    (hvC56 : vCap < 2 ^ 56) (hsC56 : sCap < 2 ^ 56) (hfC56 : fCap < 2 ^ 56)
    (hlC56 : lCap < 2 ^ 56) (hhC56 : hCap < 2 ^ 56) (hScrC56 : scrCap < 2 ^ 56)
    (hvPNe : vP ≠ 0#64) (hsPNe : sP ≠ 0#64) (hfPNe : fP ≠ 0#64)
    (hlPNe : lP ≠ 0#64) (hhPNe : hP ≠ 0#64)
    (hoVNe : outP.verts ≠ 0#64) (hoSuNe : outP.surfs ≠ 0#64) (hoENe : outP.edges ≠ 0#64)
    (hoHeNe : outP.hes ≠ 0#64) (hoLNe : outP.loops ≠ 0#64) (hoFNe : outP.faces ≠ 0#64)
    (hoShNe : outP.shells ≠ 0#64) (hoSoNe : outP.solids ≠ 0#64)
    (hoVC56 : outC.vertsCap < 2 ^ 56) (hoSuC56 : outC.surfsCap < 2 ^ 56)
    (hoEC56 : outC.edgesCap < 2 ^ 56) (hoHeC56 : outC.hesCap < 2 ^ 56)
    (hoLC56 : outC.loopsCap < 2 ^ 56) (hoFC56 : outC.facesCap < 2 ^ 56)
    (hoShC56 : outC.shellsCap < 2 ^ 56) (hoSoC56 : outC.solidsCap < 2 ^ 56)
    (lScrC : loadVal mR0 i64 (inPtr + 24#64) = some (BitVec.ofNat 64 scrCap))
    (lbV : loadVal mR0 i64 bufsPtr = some vP)
    (lbVC : loadVal mR0 i64 (bufsPtr + 8#64) = some (BitVec.ofNat 64 vCap))
    (lbSu : loadVal mR0 i64 (bufsPtr + 16#64) = some sP)
    (lbSuC : loadVal mR0 i64 (bufsPtr + 24#64) = some (BitVec.ofNat 64 sCap))
    (lbF : loadVal mR0 i64 (bufsPtr + 32#64) = some fP)
    (lbFC : loadVal mR0 i64 (bufsPtr + 40#64) = some (BitVec.ofNat 64 fCap))
    (lbL : loadVal mR0 i64 (bufsPtr + 48#64) = some lP)
    (lbLC : loadVal mR0 i64 (bufsPtr + 56#64) = some (BitVec.ofNat 64 lCap))
    (lbHe : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (lbHeC : loadVal mR0 i64 (bufsPtr + 72#64) = some (BitVec.ofNat 64 hCap))
    (loV : loadVal mR0 i64 outBPtr = some outP.verts)
    (loVC : loadVal mR0 i64 (outBPtr + 8#64) = some (BitVec.ofNat 64 outC.vertsCap))
    (loSu : loadVal mR0 i64 (outBPtr + 16#64) = some outP.surfs)
    (loSuC : loadVal mR0 i64 (outBPtr + 24#64) = some (BitVec.ofNat 64 outC.surfsCap))
    (loE : loadVal mR0 i64 (outBPtr + 96#64) = some outP.edges)
    (loEC : loadVal mR0 i64 (outBPtr + 104#64) = some (BitVec.ofNat 64 outC.edgesCap))
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some outP.hes)
    (loHeC : loadVal mR0 i64 (outBPtr + 120#64) = some (BitVec.ofNat 64 outC.hesCap))
    (loL : loadVal mR0 i64 (outBPtr + 128#64) = some outP.loops)
    (loLC : loadVal mR0 i64 (outBPtr + 136#64) = some (BitVec.ofNat 64 outC.loopsCap))
    (loF : loadVal mR0 i64 (outBPtr + 144#64) = some outP.faces)
    (loFC : loadVal mR0 i64 (outBPtr + 152#64) = some (BitVec.ofNat 64 outC.facesCap))
    (loSh : loadVal mR0 i64 (outBPtr + 160#64) = some outP.shells)
    (loShC : loadVal mR0 i64 (outBPtr + 168#64) = some (BitVec.ofNat 64 outC.shellsCap))
    (loSo : loadVal mR0 i64 (outBPtr + 176#64) = some outP.solids)
    (loSoC : loadVal mR0 i64 (outBPtr + 184#64) = some (BitVec.ofNat 64 outC.solidsCap))
    (hFail5 : ¬ (sh.hdr.nHes ≤ scrCap ∧ VkaxShellCapsOk (vkaxPromotePolyShell sh).hdr outC) →
      Q (5#64, ()) m)
    (hk : (sh.hdr.nHes ≤ scrCap ∧ sh.hdr.nVerts ≤ outC.vertsCap ∧ sh.hdr.nSurfs ≤ outC.surfsCap ∧
        sh.hdr.nHes / 2 ≤ outC.edgesCap ∧ sh.hdr.nHes ≤ outC.hesCap ∧
        sh.hdr.nLoops ≤ outC.loopsCap ∧ sh.hdr.nFaces ≤ outC.facesCap ∧
        1 ≤ outC.shellsCap ∧ 1 ≤ outC.solidsCap ∧
        VkaxShellCapsOk (vkaxPromotePolyShell sh).hdr outC) → wp Γ Q X k m) :
    let ptrChk (base off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var base) (Arg.imm off)) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ (vkaxHCmp CmpOp.eq (Arg.var ld) (Arg.imm 0)) fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) nxt
    let capChk (cnt : Nat) (base off : BitVec 64) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var base) (Arg.imm off)) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var (BitVec.ofNat 64 cnt)) (Arg.var ld)) fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ())) nxt
    wp Γ Q X
      (Expr.load i64 (Arg.var bufsPtr) fun ld0 =>
       Expr.let_ (vkaxHCmp CmpOp.eq (Arg.var ld0) (Arg.imm 0)) fun c0 =>
       Expr.jnz (Arg.var c0.fst) (Expr.ret (Arg.imm 3, ()))
         (ptrChk bufsPtr 16 (ptrChk bufsPtr 32 (ptrChk bufsPtr 48 (ptrChk bufsPtr 64
          (Expr.load i64 (Arg.var outBPtr) fun ld1 =>
           Expr.let_ (vkaxHCmp CmpOp.eq (Arg.var ld1) (Arg.imm 0)) fun c1 =>
           Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
             (ptrChk outBPtr 16 (ptrChk outBPtr 96 (ptrChk outBPtr 112 (ptrChk outBPtr 128
              (ptrChk outBPtr 144 (ptrChk outBPtr 160 (ptrChk outBPtr 176
               (capChk sh.hdr.nVerts bufsPtr 8 (capChk sh.hdr.nSurfs bufsPtr 24
                (capChk sh.hdr.nFaces bufsPtr 40 (capChk sh.hdr.nLoops bufsPtr 56
                 (capChk sh.hdr.nHes bufsPtr 72 (capChk sh.hdr.nHes inPtr 24
                  (capChk sh.hdr.nVerts outBPtr 8 (capChk sh.hdr.nSurfs outBPtr 24
                   (capChk (sh.hdr.nHes / 2) outBPtr 104 (capChk sh.hdr.nHes outBPtr 120
                    (capChk sh.hdr.nLoops outBPtr 136 (capChk sh.hdr.nFaces outBPtr 152
                     (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 168))
                        fun pSh =>
                      Expr.load i64 (Arg.var pSh.fst) fun ldSh =>
                      Expr.let_ (vkaxHCmp CmpOp.ult (Arg.var ldSh) (Arg.imm 1)) fun cSh =>
                      Expr.jnz (Arg.var cSh.fst) (Expr.ret (Arg.imm 5, ()))
                        (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 184))
                           fun pSo =>
                         Expr.load i64 (Arg.var pSo.fst) fun ldSo =>
                         Expr.let_ (vkaxHCmp CmpOp.ult (Arg.var ldSo) (Arg.imm 1)) fun cSo =>
                         Expr.jnz (Arg.var cSo.fst) (Expr.ret (Arg.imm 5, ())) k))
                    ))))))))))))))))))))))))) m := by
  have hPtrNz : ∀ {base off ptr : BitVec 64} {eT eF : Expr Val Cont [i64]},
      loadVal mR0 i64 (base + off) = some ptr → ptr ≠ 0#64 → wp Γ Q X eF m →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var base, Arg.imm off, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) eT eF) m := by
    intro base off ptr eT eF hl hne hCont
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem0 hl)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hT => by
        dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact absurd hT hne,
      fun _ => hCont⟩
  have hCapUgt : ∀ {cnt cap : Nat} {base off : BitVec 64} {eF : Expr Val Cont [i64]},
      cnt < 2 ^ 64 → cap < 2 ^ 56 → loadVal mR0 i64 (base + off) = some (BitVec.ofNat 64 cap) →
      (cap < cnt → Q (5#64, ()) m) → (cnt ≤ cap → wp Γ Q X eF m) →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var base, Arg.imm off, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 64 cnt), Arg.var ld, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ())) eF) m := by
    intro cnt cap base off eF hc64 hcap56 hl hBad hCont
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem0 hl)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hc64,
        vkax_bv64_ofNat_toNat (by omega), wp_jnz]
    refine ⟨fun hT => by dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact hBad hT,
      fun hF => by dsimp only [Arg.val] at hF; rw [decide_eq_false_iff_not] at hF
                   exact hCont (by omega)⟩
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lbV)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hT => by
      dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact absurd hT hvPNe,
    fun _ => ?_⟩
  apply hPtrNz lbSu hsPNe; apply hPtrNz lbF hfPNe; apply hPtrNz lbL hlPNe; apply hPtrNz lbHe hhPNe
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 loV)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hT => by
      dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact absurd hT hoVNe,
    fun _ => ?_⟩
  apply hPtrNz loSu hoSuNe; apply hPtrNz loE hoENe; apply hPtrNz loHe hoHeNe
  apply hPtrNz loL hoLNe; apply hPtrNz loF hoFNe; apply hPtrNz loSh hoShNe; apply hPtrNz loSo hoSoNe
  apply hCapUgt hnv64 hvC56 lbVC (fun h => by omega); intro _
  apply hCapUgt hnsu64 hsC56 lbSuC (fun h => by omega); intro _
  apply hCapUgt hnf64 hfC56 lbFC (fun h => by omega); intro _
  apply hCapUgt hnl64 hlC56 lbLC (fun h => by omega); intro _
  apply hCapUgt hnhe64 hhC56 lbHeC (fun h => by omega); intro _
  apply hCapUgt hnhe64 hScrC56 lScrC (fun h => hFail5 fun hO => by omega); intro hScrOk
  apply hCapUgt hnv64 hoVC56 loVC
    (fun h => hFail5 fun hO => by have := hO.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoVOk
  apply hCapUgt hnsu64 hoSuC56 loSuC
    (fun h => hFail5 fun hO => by
      have := hO.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoSuOk
  apply hCapUgt (by omega) hoEC56 loEC
    (fun h => hFail5 fun hO => by
      have := hO.2.2.2.2.2.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoEOk
  apply hCapUgt hnhe64 hoHeC56 loHeC
    (fun h => hFail5 fun hO => by
      have := hO.2.2.2.2.2.2.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoHeOk
  apply hCapUgt hnl64 hoLC56 loLC
    (fun h => hFail5 fun hO => by
      have := hO.2.2.2.2.2.2.2.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoLOk
  apply hCapUgt hnf64 hoFC56 loFC
    (fun h => hFail5 fun hO => by
      have := hO.2.2.2.2.2.2.2.2.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega)
  intro hoFOk
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 168 : BitVec 64) = outBPtr + 168#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 loShC)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
      show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
  refine ⟨fun hSh0 => by
      dsimp only [Arg.val] at hSh0; rw [decide_eq_true_iff] at hSh0
      exact hFail5 fun hO => by
        have := hO.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [vkaxPromotePolyShell] at this; omega,
    fun hShGe1 => ?_⟩
  dsimp only [Arg.val] at hShGe1; rw [decide_eq_false_iff_not] at hShGe1
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outBPtr + 184 : BitVec 64) = outBPtr + 184#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 loSoC)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
      show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
  refine ⟨fun hSo0 => by
      dsimp only [Arg.val] at hSo0; rw [decide_eq_true_iff] at hSo0
      exact hFail5 fun hO => by
        have := hO.2.2.2.2.2.2.2.2.2.2.2.2; dsimp only [vkaxPromotePolyShell] at this; omega,
    fun hSoGe1 => ?_⟩
  dsimp only [Arg.val] at hSoGe1; rw [decide_eq_false_iff_not] at hSoGe1
  have hOutCapsOk : VkaxShellCapsOk (vkaxPromotePolyShell sh).hdr outC := by
    unfold VkaxShellCapsOk vkaxPromotePolyShell; dsimp only
    exact ⟨hoVOk, hoSuOk, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      hoEOk, hoHeOk, hoLOk, hoFOk, by omega, by omega⟩
  exact hk ⟨hScrOk, hoVOk, hoSuOk, hoEOk, hoHeOk, hoLOk, hoFOk, by omega, by omega, hOutCapsOk⟩

public theorem vkax_promote_shell_verts_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufsPtr outBPtr vP : BitVec 64} {sh : VkPolyShellModel}
    {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hnvLen : sh.hdr.nVerts = sh.verts.length) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hoVOk : sh.hdr.nVerts ≤ outC.vertsCap)
    (hSdLo : 1 ≤ sh.hdr.scaleDen) (hSdHi : sh.hdr.scaleDen ≤ vkabMaxScaleMul)
    (lbV : loadVal mR0 i64 bufsPtr = some vP)
    (loV : loadVal mR0 i64 outBPtr = some outP.verts)
    (hVArr : ∀ (i : Nat) (hi : i < sh.verts.length),
      VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * i)) (sh.verts[i]'hi) mR0)
    (hMem : (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆ P ⋆ Eq mR0) m)
    (hFailV : ∀ (i : Nat) (hi : i < sh.verts.length) (mF : Mem 64),
      (let v := sh.verts[i]'hi; ¬ (v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)) →
      (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆ P ⋆ Eq mR0) mF → Q (3#64, ()) mF)
    (hk : ∀ ml1,
      (∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) →
      (let fV : Nat → VkabStepVertModel := fun i =>
         let v := sh.verts.getD i default
         { geomVertId := i,
           pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                   zS := v.z * sh.hdr.scaleDen } }
       VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range sh.verts.length).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
         (outC.vertsCap - sh.verts.length) ⋆ P ⋆ Eq mR0) ml1 → wp Γ Q X k ml1) :
    let ldV (iv off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.load i64 (Arg.var bufsPtr) fun ld =>
      Expr.let_ (vkaxHOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 32)) fun p1 =>
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kf
    let stCoord (iv vVal off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.load i64 (Arg.var outBPtr) fun ld =>
      Expr.let_ (vkaxHOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 32)) fun p1 =>
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
      Expr.let_ (vkaxHOp2 (OpCode.mul i64) (Arg.var vVal)
        (Arg.var (BitVec.ofInt 64 sh.hdr.scaleDen))) fun mx =>
      Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
      Expr.store (t := i64) (Arg.var mx.fst) (Arg.var p3.fst) nxt
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J1 => Blocks.cons (fun pi =>
          Expr.let_ (vkaxHCmp CmpOp.ult (Arg.var pi.fst) (Arg.var (BitVec.ofNat 64 sh.hdr.nVerts)))
            fun cL =>
          Expr.jnz (Arg.var cL.fst)
            (ldV pi.fst 24 fun vw =>
             Expr.let_ (vkaxHCmp CmpOp.ne (Arg.var vw) (Arg.imm 1)) fun cw =>
             Expr.jnz (Arg.var cw.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.load i64 (Arg.var bufsPtr) fun ld0 =>
                Expr.let_ (vkaxHOp2 (OpCode.mul i64) (Arg.var pi.fst) (Arg.imm 32)) fun px1 =>
                Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var ld0) (Arg.var px1.fst)) fun px2 =>
                Expr.load i64 (Arg.var px2.fst) fun vx =>
                ldV pi.fst 8 fun vy => ldV pi.fst 16 fun vz =>
                Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var vx) (Arg.imm 16384)) fun sx =>
                Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var sx.fst) (Arg.imm 32768)) fun cx =>
                Expr.jnz (Arg.var cx.fst) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var vy) (Arg.imm 16384)) fun sy =>
                   Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var sy.fst) (Arg.imm 32768)) fun cy =>
                   Expr.jnz (Arg.var cy.fst) (Expr.ret (Arg.imm 3, ()))
                     (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var vz) (Arg.imm 16384)) fun sz =>
                      Expr.let_ (vkaxHCmp CmpOp.ugt (Arg.var sz.fst) (Arg.imm 32768)) fun cz =>
                      Expr.jnz (Arg.var cz.fst) (Expr.ret (Arg.imm 3, ()))
                        (Expr.load i64 (Arg.var outBPtr) fun ldS =>
                         Expr.let_ (vkaxHOp2 (OpCode.mul i64) (Arg.var pi.fst) (Arg.imm 32))
                           fun ps1 =>
                         Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var ldS) (Arg.var ps1.fst))
                           fun ps2 =>
                         Expr.store (t := i64) (Arg.var pi.fst) (Arg.var ps2.fst)
                         (stCoord pi.fst vx 8 (stCoord pi.fst vy 16 (stCoord pi.fst vz 24
                           (Expr.let_ (vkaxHOp2 (OpCode.add i64) (Arg.var pi.fst) (Arg.imm 1))
                              fun pN =>
                            Expr.jump J1.fst (Arg.var pN.fst, ()))))))))))
            k) Blocks.nil)
        (fun J1 => Expr.jump J1.fst (Arg.imm 0, ()))) m := by
  have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by unfold vkabMaxCount at hnvMax; omega
  let fV : Nat → VkabStepVertModel := fun i =>
    let v := sh.verts.getD i default
    { geomVertId := i,
      pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
              zS := v.z * sh.hdr.scaleDen } }
  dsimp only
  floop_inv
    (inv := fun (i, ()) ml => i.toNat ≤ sh.verts.length ∧
      (∀ (j : Nat) (hj : j < sh.verts.length), j < i.toNat →
        let v := sh.verts[j]'hj; v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
      (VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range i.toNat).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * i.toNat)) (outC.vertsCap - i.toNat) ⋆
       P ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.verts.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.verts + BitVec.ofNat 64 0 = outP.verts by simp]; fperm hMem
  rename_i ml1 hIH1 hi1Le hVPrev hml1
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnv64, wp_jnz]
  refine ⟨fun hLt1 => ?_, fun hGe1 => ?_⟩
  · dsimp only [Arg.val] at hLt1; rw [decide_eq_true_iff] at hLt1
    have hiLt : i.toNat < sh.verts.length := hnvLen ▸ hLt1
    have hiCap : i.toNat < outC.vertsCap := by omega
    have hiM := vkax_bv64_mul_stride_var i 32 (by decide)
    let v := sh.verts[i.toNat]'hiLt
    rcases hVArr i.toNat hiLt with ⟨hvx64, hvy64, hvz64, hvw64, lvx, lvy, lvz, lvw⟩
    have hFailHere : ¬ (v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) →
        Q (3#64, ()) ml1 := fun hN => by
      have hRest := vkax_array_restore_words (k := i.toNat) (cap := outC.vertsCap)
        (fun _ _ _ => vkax_stepVertAt_to_slots)
        (xs := (List.range i.toNat).map fV) (by simp) (by omega) (by fperm hml1)
      exact hFailV i.toNat hiLt ml1 hN (by fperm hRest)
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lbV)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
        show (vP + BitVec.ofNat 64 (32 * i.toNat) + 24 : BitVec 64) =
          vP + BitVec.ofNat 64 (32 * i.toNat) + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lvw)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hWNe => by
        dsimp only [Arg.val] at hWNe; rw [decide_eq_true_iff] at hWNe
        exact hFailHere fun h => hWNe (by rw [h.1]; rfl),
      fun hW1 => ?_⟩
    dsimp only [Arg.val] at hW1; rw [decide_eq_false_iff_not, Classical.not_not] at hW1
    have hvw1 : v.w = 1 := by
      have := congrArg BitVec.toInt hW1; rw [vkax_bv64_ofInt_toInt hvw64] at this; exact this
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lbV)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lvx)
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lbV)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
        show (vP + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) =
          vP + BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lvy)
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lbV)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
        show (vP + BitVec.ofNat 64 (32 * i.toNat) + 16 : BitVec 64) =
          vP + BitVec.ofNat 64 (32 * i.toNat) + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lvz)
    apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hO => by
        dsimp only [Arg.val] at hO
        exact hFailHere fun h => by
          have h0 := (vkax_bv64_ugt_shift_iff hvx64 (B := 16384) (by decide)).mpr h.2.1
          change BitVec.ult (BitVec.ofNat 64 (2 * 16384))
            (BitVec.ofInt 64 v.x + BitVec.ofNat 64 16384) = true at hO
          rw [h0] at hO; exact Bool.noConfusion hO,
      fun hIx => ?_⟩
    dsimp only [Arg.val] at hIx
    have hvxB : vkabInCoord v.x := (vkax_bv64_ugt_shift_iff hvx64 (B := 16384) (by decide)).mp hIx
    apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hO => by
        dsimp only [Arg.val] at hO
        exact hFailHere fun h => by
          have h0 := (vkax_bv64_ugt_shift_iff hvy64 (B := 16384) (by decide)).mpr h.2.2.1
          change BitVec.ult (BitVec.ofNat 64 (2 * 16384))
            (BitVec.ofInt 64 v.y + BitVec.ofNat 64 16384) = true at hO
          rw [h0] at hO; exact Bool.noConfusion hO,
      fun hIy => ?_⟩
    dsimp only [Arg.val] at hIy
    have hvyB : vkabInCoord v.y := (vkax_bv64_ugt_shift_iff hvy64 (B := 16384) (by decide)).mp hIy
    apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hO => by
        dsimp only [Arg.val] at hO
        exact hFailHere fun h => by
          have h0 := (vkax_bv64_ugt_shift_iff hvz64 (B := 16384) (by decide)).mpr h.2.2.2
          change BitVec.ult (BitVec.ofNat 64 (2 * 16384))
            (BitVec.ofInt 64 v.z + BitVec.ofNat 64 16384) = true at hO
          rw [h0] at hO; exact Bool.noConfusion hO,
      fun hIz => ?_⟩
    dsimp only [Arg.val] at hIz
    have hvzB : vkabInCoord v.z := (vkax_bv64_ugt_shift_iff hvz64 (B := 16384) (by decide)).mp hIz
    have hSdB : -(1000000 : Int) ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ 1000000 := by
      unfold vkabMaxScaleMul at hSdHi; omega
    have hxM := vkax_int_mul_bound_s (bx := 16384) (by_ := 1000000) hvxB hSdB
    have hyM := vkax_int_mul_bound_s (bx := 16384) (by_ := 1000000) hvyB hSdB
    have hzM := vkax_int_mul_bound_s (bx := 16384) (by_ := 1000000) hvzB hSdB
    dsimp only [v] at hxM hyM hzM
    rw [vkax_arraySlots_cons_at 4 outP.verts hiCap] at hml1
    refine vkax_wp_store_poly_vert (by unfold vkabMaxCount at hnvMax; omega)
      (by unfold vkabInI64; omega) (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)
      (by fperm hml1) loV fun mv4 hmv4 => ?_
    have hfVi : fV i.toNat = {
        geomVertId := i.toNat,
        pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                zS := v.z * sh.hdr.scaleDen } } := by
      dsimp only [fV]; rw [vkax_getD_eq_s _ _ hiLt]
    rw [← hfVi] at hmv4
    apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnvMax; omega)]
    rw [wp_jump]; apply hIH1 (i + 1, ()) mv4 (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
    · rw [hi1] at hjl; by_cases hje : j < i.toNat
      · exact hVPrev j hj hje
      · have hjEq : j = i.toNat := by omega
        simp only [hjEq]; exact ⟨hvw1, hvxB, hvyB, hvzB⟩
    · rw [hi1, List.range_succ, List.map_append, List.map_singleton,
          vkax_arrayAt_append 32 VkaxStepVertAt outP.verts]
      simp only [List.length_map, List.length_range]; fperm hmv4
  · dsimp only [Arg.val] at hGe1; rw [decide_eq_false_iff_not] at hGe1
    have hiEq : i.toNat = sh.verts.length := by omega
    rw [hiEq] at hml1
    have hAllV : ∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z :=
      fun v hv => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hVPrev j hj (hiEq ▸ hj)
    exact hk ml1 hAllV hml1

public abbrev VkaxPolyEdgesOk (sh : VkPolyShellModel) : Prop :=
  ∀ (h : Nat) (hh : h < sh.hes.length),
    let he := sh.hes[h]'hh
    he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
    he.loopId < sh.hdr.nLoops ∧ he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧
    he.next < sh.hdr.nHes ∧ he.next ≠ h ∧ he.prev < sh.hdr.nHes ∧ he.prev ≠ h ∧
    let tw := sh.hes.getD he.twin default
    let nx := sh.hes.getD he.next default
    let pv := sh.hes.getD he.prev default
    tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
    nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId ∧
    let v0 := sh.verts.getD he.v0 default
    let v1 := sh.verts.getD he.v1 default
    v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z

public theorem vkax_promote_shell_edges_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEdges : Γ.Has "brep_vkax_promote_poly_edges" vkaxPromotePolyEdgesSpec)
    {inPtr outBPtr outHPtr scrPtr : BitVec 64} {scrCap : Nat}
    {sh : VkPolyShellModel} {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {mR0 ml2 : Mem 64} {kCont : Expr Val Cont [i64]}
    (hnvLen : sh.hdr.nVerts = sh.verts.length) (hnsuLen : sh.hdr.nSurfs = sh.surfs.length)
    (hnlLen : sh.hdr.nLoops = sh.loops.length) (hnheLen : sh.hdr.nHes = sh.hes.length)
    (hnvPos : 1 ≤ sh.hdr.nVerts) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hnlPos : 1 ≤ sh.hdr.nLoops) (hnlMax : sh.hdr.nLoops ≤ vkabMaxCount)
    (hnhePos : 1 ≤ sh.hdr.nHes) (hnheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hnheEven : sh.hdr.nHes % 2 = 0)
    (hSdLo : 1 ≤ sh.hdr.scaleDen) (hSdHi : sh.hdr.scaleDen ≤ vkPolyCoordBound)
    (hScrOk : sh.hdr.nHes ≤ scrCap) (hoVOk : sh.hdr.nVerts ≤ outC.vertsCap)
    (hoSuOk : sh.hdr.nSurfs ≤ outC.surfsCap) (hoEOk : sh.hdr.nHes / 2 ≤ outC.edgesCap)
    (hoHeOk : sh.hdr.nHes ≤ outC.hesCap)
    (hAllV : ∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)
    (hInRo0 : VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR0)
    (hOutBRo0 : VkaxShellBufsDescRoAt outBPtr outP outC mR0)
    (hml2 :
      (let fV : Nat → VkabStepVertModel := fun i =>
         let v := sh.verts.getD i default
         { geomVertId := i, pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                                    zS := v.z * sh.hdr.scaleDen } }
       let fSu : Nat → VkabSurfModel := fun i =>
         let pl := (sh.surfs.getD i default).toPlane3D
         let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
         vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz
       VkaxWord64Slots scrPtr scrCap ⋆
       VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range sh.verts.length).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
         (outC.vertsCap - sh.verts.length) ⋆
       VkaxArrayAt 128 VkaxSurfAt outP.surfs ((List.range sh.surfs.length).map fSu) ⋆
       VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
         (outC.surfsCap - sh.surfs.length) ⋆
       VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆ VkaxArraySlots 2 outP.knots outC.knotsCap ⋆
       VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
       VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
       VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
       VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml2)
    (hFailE : ∀ (erc : BitVec 64) (mE : Mem 64), erc ≠ 1#64 → ¬ VkaxPolyEdgesOk sh →
      ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) mE →
      Q (erc, ()) mE)
    (hk : ∀ mE, VkaxPolyEdgesOk sh →
      (vkaxPromotePolyShell sh).edges.length = sh.hdr.nHes / 2 →
      (vkaxPromotePolyShell sh).hes.length = sh.hdr.nHes →
      (∀ a b, a < sh.hdr.nHes → b < sh.hdr.nHes →
        (sh.hes.getD a default).next = (sh.hes.getD b default).next → a = b) →
      (let fV : Nat → VkabStepVertModel := fun i =>
         let v := sh.verts.getD i default
         { geomVertId := i, pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                                    zS := v.z * sh.hdr.scaleDen } }
       let fSu : Nat → VkabSurfModel := fun i =>
         let pl := (sh.surfs.getD i default).toPlane3D
         let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
         vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz
       let outSh := vkaxPromotePolyShell sh
       VkaxWord64Slots scrPtr scrCap ⋆
       VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range sh.verts.length).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
         (outC.vertsCap - sh.verts.length) ⋆
       VkaxArrayAt 128 VkaxSurfAt outP.surfs ((List.range sh.surfs.length).map fSu) ⋆
       VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
         (outC.surfsCap - sh.surfs.length) ⋆
       VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆ VkaxArraySlots 2 outP.knots outC.knotsCap ⋆
       VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
       VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
       VkaxArrayAt 144 VkaxStepEdgeAt outP.edges outSh.edges ⋆
       VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * outSh.edges.length))
         (outC.edgesCap - outSh.edges.length) ⋆
       VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
       VkaxSlotArray 32 VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * outSh.hes.length))
         (outC.hesCap - outSh.hes.length) ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
       VkaxArraySlots 8 outP.faces outC.facesCap ⋆
       VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
       VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) mE → wp Γ Q X kCont mE) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_promote_poly_edges"
        (Arg.var inPtr, Arg.var outBPtr, Arg.var (BitVec.ofNat 64 sh.hdr.nVerts),
         Arg.var (BitVec.ofNat 64 sh.hdr.nHes), Arg.var (BitVec.ofNat 64 sh.hdr.nLoops), ())
        fun erc =>
       Expr.let_ (vkaxHCmp CmpOp.ne (Arg.var erc.fst) (Arg.imm 1)) fun cE =>
       Expr.jnz (Arg.var cE.fst) (Expr.ret (Arg.var erc.fst, ())) kCont) ml2 := by
  have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by unfold vkabMaxCount at hnvMax; omega
  have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by unfold vkabMaxCount at hnlMax; omega
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  let fV : Nat → VkabStepVertModel := fun i =>
    let v := sh.verts.getD i default
    { geomVertId := i,
      pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
              zS := v.z * sh.hdr.scaleDen } }
  apply wp_call_of_spec; apply hEdges; dsimp only [vals, Arg.val, vkaxPromotePolyEdgesSpec]
  have hNvTN : (BitVec.ofNat 64 sh.hdr.nVerts).toNat = sh.hdr.nVerts :=
    vkax_bv64_ofNat_toNat hnv64
  have hNheTN : (BitVec.ofNat 64 sh.hdr.nHes).toNat = sh.hdr.nHes :=
    vkax_bv64_ofNat_toNat hnhe64
  have hNlTN : (BitVec.ofNat 64 sh.hdr.nLoops).toNat = sh.hdr.nLoops :=
    vkax_bv64_ofNat_toNat hnl64
  refine ⟨sh, scrPtr, scrCap, outP, outC, _, hNvTN, hNheTN, hNlTN,
    by omega, by omega, by omega, by omega, by rw [hNheTN]; exact hnheEven, by omega, by omega,
    by omega, by unfold vkabMaxScaleMul vkPolyCoordBound at *; omega, by omega, by omega,
    by omega, hAllV, by unfold VkaxShellTopoSlots at hml2; fperm hml2,
    by
      intro mF hmF; exact
        ⟨vkax_frame_eq_promoteIn (fperm% hmF) hInRo0,
         vkax_frame_eq_shellBufs (fperm% hmF) hOutBRo0,
         fun i hi => by
           have hArr := vkax_stepVertAt_array_ro
             (fperm% hmF : (VkaxArrayAt 32 VkaxStepVertAt outP.verts
               ((List.range sh.verts.length).map fV) ⋆ _) mF) i (by simp [hi])
           rw [List.getElem_map, List.getElem_range] at hArr
           have hEqV : (vkaxPromotePolyShell sh).verts.getD i default = fV i := by
             unfold vkaxPromotePolyShell; dsimp only
             rw [vkax_getD_eq_s _ _ (by simp [hnvLen, hi]), List.getElem_map, List.getElem_range]
           rwa [hEqV]⟩,
    fun erc mE hErcIff hErcOk hErcBad => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hENe => ?_, fun hEEq => ?_⟩
  · dsimp only [Arg.val] at hENe; rw [decide_eq_true_iff] at hENe
    have hmE := hErcBad hENe
    have hRestG := vkax_promote_shell_restore_geom (by fperm hmE)
      (by simp) (by omega) (by simp) (by omega)
    have hSlots : ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) mE := by
      unfold VkaxShellTopoSlots; fperm hRestG
    exact hFailE erc mE hENe (fun hAll => hENe (hErcIff.mpr (by
      rw [hNvTN, hNlTN, hNheTN]; exact hAll))) hSlots
  · dsimp only [Arg.val] at hEEq; rw [decide_eq_false_iff_not, Classical.not_not] at hEEq
    have hEdgeOk := hErcIff.mp hEEq
    have hmE := hErcOk hEEq
    rw [hNvTN, hNlTN, hNheTN] at hEdgeOk
    have hEdLen : (vkaxPromotePolyShell sh).edges.length = sh.hdr.nHes / 2 := by
      have hInvB : ∀ k < sh.hes.length, (sh.hes.getD k default).twin < sh.hes.length ∧
          (sh.hes.getD k default).twin ≠ k ∧
          (sh.hes.getD (sh.hes.getD k default).twin default).twin = k := fun k hk => by
        have hH := hEdgeOk k hk; rw [vkax_getD_eq_s _ _ hk]
        exact ⟨hnheLen ▸ hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.1⟩
      have h2 := vkax_promote_edges_len sh hInvB; omega
    have hHeLen : (vkaxPromotePolyShell sh).hes.length = sh.hdr.nHes := by
      dsimp only [vkaxPromotePolyShell]; simp
    have hNextInj : ∀ a b, a < sh.hdr.nHes → b < sh.hdr.nHes →
        (sh.hes.getD a default).next = (sh.hes.getD b default).next → a = b :=
      fun a b ha hb heq => by
        have hA := (hEdgeOk a (hnheLen ▸ ha)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hB := (hEdgeOk b (hnheLen ▸ hb)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [vkax_getD_eq_s _ _ (hnheLen ▸ ha), vkax_getD_eq_s _ _ (hnheLen ▸ hb)] at heq
        rw [← hA, heq, hB]
    exact hk mE hEdgeOk hEdLen hHeLen hNextInj (by fperm hmE)

/-! ## 3. Axiom Guards (`#assert_std3`) -/

#assert_std3 vkax_promote_shell_edges_call_wp

#assert_std3 vkax_nodup_filter_s
#assert_std3 vkax_nodup_map_on_s
#assert_std3 vkax_getD_eq_s
#assert_std3 vkax_bv64_eq_ofNat_toNat_s
#assert_std3 vkax_wp_sext32_64_s
#assert_std3 vkax_wp_trunc64_32_s
#assert_std3 vkax_nodup_subset_len
#assert_std3 vkax_nodup_subset_surj
#assert_std3 vkax_cycle_covers_slice
#assert_std3 vkax_foldl_add_take_succ
#assert_std3 vkax_scanVerts_of_all_valid
#assert_std3 vkax_frame_eq_promoteIn
#assert_std3 vkax_stepVertAt_array_ro
#assert_std3 vkax_stepVertAt_of_stores_s
#assert_std3 vkax_stepLoopAt_of_stores_s
#assert_std3 vkax_faceAt_of_stores_s
#assert_std3 vkax_stepShellAt_of_stores_s
#assert_std3 vkax_stepSolidAt_of_stores_s
#assert_std3 vkax_shellHdrAt_of_stores_s
#assert_std3 vkax_int_mul_bound_s
#assert_std3 vkax_bv64_eq_nat_s
#assert_std3 vkax_wp_shr64_s
#assert_std3 vkax_wp_and64_s
#assert_std3 vkax_even_and1_eq
#assert_std3 vkax_promote_shell_restore_geom
#assert_std3 vkax_promote_shell_restore_full
#assert_std3 vkax_ite_t_s
#assert_std3 vkax_ite_f_s
#assert_std3 vkax_buildPlaneFrame_with_orig_s
#assert_std3 vkax_promote_edges_len
#assert_std3 vkax_wp_store_promote_epilogue
#assert_std3 vkax_wp_store_poly_loop
#assert_std3 vkax_wp_store_poly_vert
#assert_std3 vkax_wp_store_poly_face
#assert_std3 vkax_promote_shell_ok_of_loops
#assert_std3 vkax_promote_shell_hdr_checks_wp
#assert_std3 vkax_promote_shell_ptr_cap_checks_wp
#assert_std3 vkax_promote_shell_verts_loop_wp

end LeanQbe.T.Examples.BRep.Proofs
