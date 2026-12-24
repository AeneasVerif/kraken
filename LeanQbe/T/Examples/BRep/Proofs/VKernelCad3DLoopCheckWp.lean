/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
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
# VKernelCad3DLoopCheckWp — Tier-1 Functional WP Proof for Function `22` (`check_2d_loop_simple`)

Proves 100% Tier-1 full functional `wp` for:
- `22`. `brep_vkcad3d_check_2d_loop_simple` (`vkCad3d_check_2d_loop_simple_wp`)

Read-only exact 2D line/arc/circle loop partition, shoelace area sign, pairwise
non-intersection (calling `brep_vkcad3d_seg2d_pair_ok`), and hole-in-outer containment
validator (`<= std3`, `0 sorry`).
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local macro "lc_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))

/-! ## 1. Pure Arithmetic & List Helpers for 2D Loop Validation -/

private theorem lc_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem lc_coord_check (v : Int) (hv : vkCad3dInI64 v) :
    (BitVec.toNat (32768 : BitVec 64) <
      (BitVec.toNat (BitVec.ofInt 64 v) + BitVec.toNat (16384 : BitVec 64)) % 2 ^ 64) ↔
      ¬ vkCad3dInCoord v := by
  have h1 := vkCad3d_bv64_shift_le_iff hv (B := 16384) (by decide)
  have h32 : BitVec.toNat (32768 : BitVec 64) = 2 * 16384 := rfl
  have h16 : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  rw [h32, h16]; unfold vkCad3dInCoord vkCad3dCoordBound; constructor
  · intro hGt hIn; exact absurd hGt (by have := h1.mpr hIn; omega)
  · intro hNot; exact Nat.lt_of_not_le fun hLe => hNot (h1.mp hLe)

private theorem lc_seg_sq_bounds {x0 y0 x1 y1 cx cy r : Int}
    (hx0 : vkCad3dInCoord x0) (hy0 : vkCad3dInCoord y0)
    (hx1 : vkCad3dInCoord x1) (hy1 : vkCad3dInCoord y1)
    (hcx : vkCad3dInCoord cx) (hcy : vkCad3dInCoord cy)
    (hr : 0 < r ∧ r ≤ vkCad3dCoordBound) :
    vkCad3dInI64 ((x0 - cx) * (x0 - cx) + (y0 - cy) * (y0 - cy)) ∧
    vkCad3dInI64 ((x1 - cx) * (x1 - cx) + (y1 - cy) * (y1 - cy)) ∧
    vkCad3dInI64 (r * r) := by
  unfold vkCad3dInCoord vkCad3dCoordBound vkCad3dInI64 at *
  have hx0c : -32768 ≤ x0 - cx ∧ x0 - cx ≤ 32768 := by omega
  have hy0c : -32768 ≤ y0 - cy ∧ y0 - cy ≤ 32768 := by omega
  have hx1c : -32768 ≤ x1 - cx ∧ x1 - cx ≤ 32768 := by omega
  have hy1c : -32768 ≤ y1 - cy ∧ y1 - cy ≤ 32768 := by omega
  have hrb : -16384 ≤ r ∧ r ≤ 16384 := by omega
  have h1 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hx0c hx0c
  have h2 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hy0c hy0c
  have h3 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hx1c hx1c
  have h4 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hy1c hy1c
  have h5 := vkCad3d_surf_prod_bound (A := 16384) (B := 16384) hrb hrb
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem lc_ray_bounds {x0 y0 x1 y1 px py cx cy r : Int}
    (hx0 : vkCad3dInCoord x0) (hy0 : vkCad3dInCoord y0)
    (hx1 : vkCad3dInCoord x1) (hy1 : vkCad3dInCoord y1)
    (hpx : vkCad3dInCoord px) (hpy : vkCad3dInCoord py)
    (hcx : vkCad3dInCoord cx) (hcy : vkCad3dInCoord cy)
    (hr : r ≤ vkCad3dCoordBound ∧ -vkCad3dCoordBound ≤ r) :
    vkCad3dInI64 ((x1 - x0) * (py - y0)) ∧ vkCad3dInI64 ((px - x0) * (y1 - y0)) ∧
    vkCad3dInI64 ((x0 - x1) * (py - y1)) ∧ vkCad3dInI64 ((px - x1) * (y0 - y1)) ∧
    vkCad3dInI64 ((x1 - x0) * (py - y0) - (y1 - y0) * (px - x0)) ∧
    vkCad3dInI64 ((px - cx) * (px - cx) + (py - cy) * (py - cy)) ∧
    vkCad3dInI64 (r * r) := by
  unfold vkCad3dInCoord vkCad3dCoordBound vkCad3dInI64 at *
  have hdx : -32768 ≤ x1 - x0 ∧ x1 - x0 ≤ 32768 := by omega
  have hdy : -32768 ≤ y1 - y0 ∧ y1 - y0 ≤ 32768 := by omega
  have hpx0 : -32768 ≤ px - x0 ∧ px - x0 ≤ 32768 := by omega
  have hpy0 : -32768 ≤ py - y0 ∧ py - y0 ≤ 32768 := by omega
  have hdx' : -32768 ≤ x0 - x1 ∧ x0 - x1 ≤ 32768 := by omega
  have hdy' : -32768 ≤ y0 - y1 ∧ y0 - y1 ≤ 32768 := by omega
  have hpx1 : -32768 ≤ px - x1 ∧ px - x1 ≤ 32768 := by omega
  have hpy1 : -32768 ≤ py - y1 ∧ py - y1 ≤ 32768 := by omega
  have hpcx : -32768 ≤ px - cx ∧ px - cx ≤ 32768 := by omega
  have hpcy : -32768 ≤ py - cy ∧ py - cy ≤ 32768 := by omega
  have hrb : -16384 ≤ r ∧ r ≤ 16384 := by omega
  have ha := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hdx hpy0
  have hb := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hpx0 hdy
  have hb' := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hdy hpx0
  have hc := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hdx' hpy1
  have hd := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hpx1 hdy'
  have he1 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hpcx hpcx
  have he2 := vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hpcy hpcy
  have hf := vkCad3d_surf_prod_bound (A := 16384) (B := 16384) hrb hrb
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem lc_shoelace_term_bound {x0 y0 x1 y1 : Int}
    (hx0 : vkCad3dInCoord x0) (hy0 : vkCad3dInCoord y0)
    (hx1 : vkCad3dInCoord x1) (hy1 : vkCad3dInCoord y1) :
    -536870912 ≤ x0 * y1 - x1 * y0 ∧ x0 * y1 - x1 * y0 ≤ 536870912 := by
  unfold vkCad3dInCoord vkCad3dCoordBound at *
  have h1 := vkCad3d_surf_prod_bound (A := 16384) (B := 16384) hx0 hy1
  have h2 := vkCad3d_surf_prod_bound (A := 16384) (B := 16384) hx1 hy0
  omega

private theorem lc_area_foldl_step (segs : List VkCad3dSeg2DModel) (st k : Nat) :
    ((List.range (k + 1)).map fun j =>
      let s := segs.getD (st + j) default; s.x0 * s.y1 - s.x1 * s.y0).foldl (· + ·) 0 =
    ((List.range k).map fun j =>
      let s := segs.getD (st + j) default; s.x0 * s.y1 - s.x1 * s.y0).foldl (· + ·) 0 +
      let s := segs.getD (st + k) default; s.x0 * s.y1 - s.x1 * s.y0 := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
  rfl

private theorem lc_foldl_segCount_step {loops : List VkCad3dLoop2DModel} {l : Nat}
    (hl : l < loops.length) :
    (loops.take (l + 1)).foldl (fun a x => a + x.segCount) 0 =
      (loops.take l).foldl (fun a x => a + x.segCount) 0 + (loops[l]'hl).segCount := by
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append]; rfl

private theorem lc_xor1_bool (b : Bool) :
    (if b then 1#64 else 0#64) ^^^ 1#64 = (if !b then 1#64 else 0#64) := by
  cases b <;> decide

private theorem lc_find_loop_of_idx {loops : List VkCad3dLoop2DModel}
    {segs : List VkCad3dSeg2DModel}
    (hTot : loops.foldl (fun a x => a + x.segCount) 0 = segs.length)
    (hLp : ∀ (l : Nat) (hl : l < loops.length),
      let lp := loops[l]'hl
      lp.segStart = (loops.take l).foldl (fun a x => a + x.segCount) 0 ∧
      1 ≤ lp.segCount ∧ lp.segStart + lp.segCount ≤ segs.length ∧
      (∀ k, k < lp.segCount → (segs.getD (lp.segStart + k) default).loopId = l)) :
    ∀ (i : Nat) (hi : i < segs.length),
      ∃ (l : Nat) (hl : l < loops.length),
        (segs[i]'hi).loopId = l ∧
        (loops[l]'hl).segStart ≤ i ∧ i < (loops[l]'hl).segStart + (loops[l]'hl).segCount := by
  have hEx : ∀ (n : Nat) (hn : n ≤ loops.length) (i : Nat),
      i < (loops.take n).foldl (fun a x => a + x.segCount) 0 →
      ∃ (l : Nat) (hl : l < n),
        let hlt : l < loops.length := Nat.lt_of_lt_of_le hl hn
        (loops[l]'hlt).segStart ≤ i ∧ i < (loops[l]'hlt).segStart + (loops[l]'hlt).segCount := by
    intro n; induction n with
    | zero => intro _ i hi; simp at hi
    | succ m ih =>
        intro hm i hi
        have hmLt : m < loops.length := by omega
        rw [lc_foldl_segCount_step hmLt] at hi
        by_cases hIn : i < (loops.take m).foldl (fun a x => a + x.segCount) 0
        · obtain ⟨l, hl, h1, h2⟩ := ih (by omega) i hIn
          exact ⟨l, by omega, h1, h2⟩
        · refine ⟨m, by omega, ?_, ?_⟩
          · have hs := (hLp m hmLt).1; omega
          · have hs := (hLp m hmLt).1; omega
  intro i hi
  have hi' : i < (loops.take loops.length).foldl (fun a x => a + x.segCount) 0 := by
    rw [List.take_length, hTot]; exact hi
  obtain ⟨l, hl, h1, h2⟩ := hEx loops.length (Nat.le_refl _) i hi'
  refine ⟨l, hl, ?_, h1, h2⟩
  have hk := (hLp l hl).2.2.2 (i - (loops[l]'hl).segStart) (by omega)
  have hAdd : (loops[l]'hl).segStart + (i - (loops[l]'hl).segStart) = i := by omega
  rw [hAdd, lc_getD_eq hi] at hk; exact hk

private theorem lc_ray_step_foldl (k : Nat) (step : Bool → Nat → Bool) :
    (List.range (k + 1)).foldl step false = step ((List.range k).foldl step false) k := by
  rw [List.range_succ, List.foldl_append]; rfl

private abbrev LcSegCircOk (lp : VkCad3dLoop2DModel) (s : VkCad3dSeg2DModel) : Prop :=
  lp.segCount = 1 ∧ 0 < s.r ∧ s.r ≤ vkCad3dCoordBound ∧ s.x0 = s.x1 ∧ s.y0 = s.y1 ∧
  (s.x0 - s.cx) * (s.x0 - s.cx) + (s.y0 - s.cy) * (s.y0 - s.cy) = s.r * s.r

private abbrev LcSegArcOk (s : VkCad3dSeg2DModel) : Prop :=
  0 < s.r ∧ s.r ≤ vkCad3dCoordBound ∧
  (s.x0 - s.cx) * (s.x0 - s.cx) + (s.y0 - s.cy) * (s.y0 - s.cy) = s.r * s.r ∧
  (s.x1 - s.cx) * (s.x1 - s.cx) + (s.y1 - s.cy) * (s.y1 - s.cy) = s.r * s.r

private abbrev LcSegNonCircOk (segs : List VkCad3dSeg2DModel) (lp : VkCad3dLoop2DModel)
    (k : Nat) (s : VkCad3dSeg2DModel) : Prop :=
  2 ≤ lp.segCount ∧ (s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1) ∧
  let nk := if k + 1 = lp.segCount then 0 else k + 1
  let sn := segs.getD (lp.segStart + nk) default
  s.x1 = sn.x0 ∧ s.y1 = sn.y0 ∧ (s.kind = vkCad3dSegArc → LcSegArcOk s)

private abbrev LcSegOk (segs : List VkCad3dSeg2DModel) (lp : VkCad3dLoop2DModel)
    (l k : Nat) : Prop :=
  let s := segs.getD (lp.segStart + k) default
  s.loopId = l ∧ s.kind ≤ vkCad3dSegCircle ∧ s.ccw ≤ 1 ∧
  vkCad3dInCoord s.x0 ∧ vkCad3dInCoord s.y0 ∧ vkCad3dInCoord s.x1 ∧ vkCad3dInCoord s.y1 ∧
  vkCad3dInCoord s.cx ∧ vkCad3dInCoord s.cy ∧
  (s.kind = vkCad3dSegCircle → LcSegCircOk lp s) ∧
  (s.kind ≠ vkCad3dSegCircle → LcSegNonCircOk segs lp k s)

private abbrev LcAreaInv (segs : List VkCad3dSeg2DModel) (lp : VkCad3dLoop2DModel)
    (k : Nat) (area2 : BitVec 64) : Prop :=
  if lp.segCount = 1 ∧ (segs.getD lp.segStart default).kind = vkCad3dSegCircle then
    area2 = BitVec.ofInt 64 (if (segs.getD lp.segStart default).ccw = 1 then 1 else -1)
  else
    let aV := ((List.range k).map fun j =>
      let s := segs.getD (lp.segStart + j) default; s.x0 * s.y1 - s.x1 * s.y0).foldl (· + ·) 0
    area2 = BitVec.ofInt 64 aV ∧
    -(536870912 * (k : Int)) ≤ aV ∧ aV ≤ 536870912 * (k : Int)

private abbrev LcLoopOk (loops : List VkCad3dLoop2DModel) (segs : List VkCad3dSeg2DModel)
    (reqPos j : Nat) (hjL : j < loops.length) : Prop :=
  let lp := loops[j]'hjL
  lp.segStart = (loops.take j).foldl (fun a x => a + x.segCount) 0 ∧
  1 ≤ lp.segCount ∧ lp.segStart + lp.segCount ≤ segs.length ∧
  (j = 0 → lp.isHole = 0) ∧ (0 < j → lp.isHole = 1) ∧
  (∀ k, k < lp.segCount → LcSegOk segs lp j k) ∧
  (j = 0 → reqPos = 1 → 0 < vkCad3dLoop2dArea2 segs lp.segStart lp.segCount) ∧
  (0 < j → reqPos = 1 → vkCad3dLoop2dArea2 segs lp.segStart lp.segCount < 0)

private abbrev LcPairProp (loops : List VkCad3dLoop2DModel) (segs : List VkCad3dSeg2DModel)
    (a b : Nat) (ha : a < segs.length) (hb : b < segs.length) : Prop :=
  let sa := segs[a]'ha; let sb := segs[b]'hb; let lp := loops.getD sa.loopId default
  let same := sa.loopId = sb.loopId; let two := same ∧ lp.segCount = 2
  let adj := same ∧ 2 ≤ lp.segCount ∧
    (a - lp.segStart + 1 = b - lp.segStart ∨ (a = lp.segStart ∧ b - lp.segStart + 1 = lp.segCount))
  vkCad3dSeg2dPairOk sa sb (decide adj) (decide two) = true

private def lcRayStepFn (segs : List VkCad3dSeg2DModel) (px py : Int)
    (inside : Bool) (k : Nat) : Bool :=
  let s := segs.getD k default
  let in1 :=
    if s.y0 ≤ py ∧ py < s.y1 then
      if (s.x1 - s.x0) * (py - s.y0) > (px - s.x0) * (s.y1 - s.y0) then !inside else inside
    else if s.y1 ≤ py ∧ py < s.y0 then
      if (s.x0 - s.x1) * (py - s.y1) > (px - s.x1) * (s.y0 - s.y1) then !inside else inside
    else inside
  if s.kind = vkCad3dSegArc then
    let rx := px - s.cx; let ry := py - s.cy
    if rx * rx + ry * ry < s.r * s.r then
      let ov := (s.x1 - s.x0) * (py - s.y0) - (s.y1 - s.y0) * (px - s.x0)
      let onSide :=
        if s.ccw = 1 then
          decide (ov < 0 ∨ (ov = 0 ∧ (s.y1 > s.y0 ∨ (s.y1 = s.y0 ∧ s.x1 < s.x0))))
        else
          decide (ov > 0 ∨ (ov = 0 ∧ (s.y1 < s.y0 ∨ (s.y1 = s.y0 ∧ s.x1 > s.x0))))
      if onSide then !in1 else in1
    else in1
  else in1

private theorem lc_seg_basic_ok {s : VkCad3dSeg2DModel} {l : BitVec 64}
    (hsk64 : s.kind < 2 ^ 64) (hsl64 : s.loopId < 2 ^ 64) (hccw64 : s.ccw < 2 ^ 64)
    (hx0R : vkCad3dInI64 s.x0) (hy0R : vkCad3dInI64 s.y0) (hx1R : vkCad3dInI64 s.x1)
    (hy1R : vkCad3dInI64 s.y1) (hcxR : vkCad3dInI64 s.cx) (hcyR : vkCad3dInI64 s.cy)
    (hLidEq : BitVec.ofNat 64 s.loopId = l) (hKndLe : ¬ (2 : BitVec 64).toNat < s.kind % 2 ^ 64)
    (hCcwLe : ¬ (1 : BitVec 64).toNat < s.ccw % 2 ^ 64)
    (hx0O : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.x0).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64)
    (hy0O : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.y0).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64)
    (hx1O : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.x1).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64)
    (hy1O : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.y1).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64)
    (hcxO : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.cx).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64)
    (hcyO : ¬ (32768 : BitVec 64).toNat <
      ((BitVec.ofInt 64 s.cy).toNat + (16384 : BitVec 64).toNat) % 2 ^ 64) :
    s.loopId = l.toNat ∧ s.kind ≤ vkCad3dSegCircle ∧ s.ccw ≤ 1 ∧
    vkCad3dInCoord s.x0 ∧ vkCad3dInCoord s.y0 ∧ vkCad3dInCoord s.x1 ∧
    vkCad3dInCoord s.y1 ∧ vkCad3dInCoord s.cx ∧ vkCad3dInCoord s.cy := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h2N : (2 : BitVec 64).toNat = 2 := rfl
  refine ⟨by have := congrArg BitVec.toNat hLidEq
             rw [vkCad3d_bv64_ofNat_toNat hsl64] at this; exact this,
    by unfold vkCad3dSegCircle; rw [Nat.mod_eq_of_lt hsk64, h2N] at hKndLe; omega,
    by rw [Nat.mod_eq_of_lt hccw64, h1N] at hCcwLe; omega,
    Classical.byContradiction fun h => hx0O ((lc_coord_check s.x0 hx0R).mpr h),
    Classical.byContradiction fun h => hy0O ((lc_coord_check s.y0 hy0R).mpr h),
    Classical.byContradiction fun h => hx1O ((lc_coord_check s.x1 hx1R).mpr h),
    Classical.byContradiction fun h => hy1O ((lc_coord_check s.y1 hy1R).mpr h),
    Classical.byContradiction fun h => hcxO ((lc_coord_check s.cx hcxR).mpr h),
    Classical.byContradiction fun h => hcyO ((lc_coord_check s.cy hcyR).mpr h)⟩

private theorem lc_rad_pos_le {r : Int} (hrR : vkCad3dInI64 r)
    (hP : BitVec.sle (BitVec.ofInt 64 r) 0 = false)
    (hL : BitVec.slt 16384 (BitVec.ofInt 64 r) = false) :
    0 < r ∧ r ≤ vkCad3dCoordBound := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have h16kR : vkCad3dInI64 16384 := ⟨by decide, by decide⟩
  exact ⟨Classical.byContradiction fun hLe =>
      Bool.noConfusion (((vkCad3d_bv64_sle_iff hrR h0R).mpr (by omega)).symm.trans hP),
    by unfold vkCad3dCoordBound; have := vkCad3d_bv64_slt_false h16kR hrR hL; omega⟩

private theorem lc_shoelace_step {segs : List VkCad3dSeg2DModel} {lp : VkCad3dLoop2DModel}
    {k : Nat} {area2 : BitVec 64} (hCntGe2 : 2 ≤ lp.segCount)
    (hIdxLt : lp.segStart + k < segs.length)
    (hx0C : vkCad3dInCoord (segs[lp.segStart + k]'hIdxLt).x0)
    (hy0C : vkCad3dInCoord (segs[lp.segStart + k]'hIdxLt).y0)
    (hx1C : vkCad3dInCoord (segs[lp.segStart + k]'hIdxLt).x1)
    (hy1C : vkCad3dInCoord (segs[lp.segStart + k]'hIdxLt).y1)
    (hA0 : k = 0 → area2 = 0#64) (hAPos : 0 < k → LcAreaInv segs lp k area2) :
    let s := segs[lp.segStart + k]'hIdxLt
    LcAreaInv segs lp (k + 1)
      (area2 + (BitVec.ofInt 64 s.x0 * BitVec.ofInt 64 s.y1 -
        BitVec.ofInt 64 s.x1 * BitVec.ofInt 64 s.y0)) := by
  have hNotC1 : ¬ (lp.segCount = 1 ∧ (segs.getD lp.segStart default).kind = vkCad3dSegCircle) := by
    omega
  have hTermB := lc_shoelace_term_bound hx0C hy0C hx1C hy1C
  have hPrev : let a0 := ((List.range k).map fun j =>
        let sj := segs.getD (lp.segStart + j) default
        sj.x0 * sj.y1 - sj.x1 * sj.y0).foldl (· + ·) 0
      area2 = BitVec.ofInt 64 a0 ∧
      -(536870912 * (k : Int)) ≤ a0 ∧ a0 ≤ 536870912 * (k : Int) := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [List.range_zero, List.map_nil, List.foldl_nil]
      exact ⟨hA0 hk0, by omega, by omega⟩
    · have hp := hAPos (by omega); unfold LcAreaInv at hp; simp only [hNotC1, ↓reduceIte] at hp
      exact hp
  unfold LcAreaInv; simp only [hNotC1, ↓reduceIte]
  rw [lc_area_foldl_step, lc_getD_eq hIdxLt]
  have h1 := hPrev.2.1; have h2 := hPrev.2.2; have h3 := hTermB.1; have h4 := hTermB.2
  dsimp only at h1 h2; refine ⟨?_, by push_cast; omega, by push_cast; omega⟩
  rw [hPrev.1, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
    vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_add]

private theorem lc_area_fin_ok {segs : List VkCad3dSeg2DModel} {lp : VkCad3dLoop2DModel}
    {area2 : BitVec 64} (hSgMax : segs.length ≤ vkCad3dMaxSegs2d)
    (hCntFit : lp.segStart + lp.segCount ≤ segs.length)
    (hInv : LcAreaInv segs lp lp.segCount area2) :
    area2 = BitVec.ofInt 64 (vkCad3dLoop2dArea2 segs lp.segStart lp.segCount) ∧
    vkCad3dInI64 (vkCad3dLoop2dArea2 segs lp.segStart lp.segCount) := by
  unfold LcAreaInv at hInv; unfold vkCad3dLoop2dArea2
  by_cases hC : lp.segCount = 1 ∧ (segs.getD lp.segStart default).kind = vkCad3dSegCircle
  · simp only [hC.1, hC.2, and_self, ↓reduceIte] at hInv ⊢
    exact ⟨hInv, by unfold vkCad3dInI64; split <;> omega⟩
  · simp only [hC, ↓reduceIte] at hInv ⊢
    exact ⟨hInv.1, by unfold vkCad3dInI64; unfold vkCad3dMaxSegs2d at hSgMax; omega⟩

private theorem lc_seg_prop_of_loops {loops : List VkCad3dLoop2DModel}
    {segs : List VkCad3dSeg2DModel} {reqPos : Nat}
    (hTot : loops.foldl (fun a x => a + x.segCount) 0 = segs.length)
    (hLpAll : ∀ (j : Nat) (hj : j < loops.length), LcLoopOk loops segs reqPos j hj) :
    ∀ (idx : Nat) (hi : idx < segs.length),
      let s := segs[idx]'hi
      ∃ (hl : s.loopId < loops.length),
        let lp := loops[s.loopId]'hl
        lp.segStart ≤ idx ∧ idx < lp.segStart + lp.segCount ∧ s.kind ≤ vkCad3dSegCircle ∧
        vkCad3dInCoord s.x0 ∧ vkCad3dInCoord s.y0 ∧ vkCad3dInCoord s.x1 ∧ vkCad3dInCoord s.y1 ∧
        vkCad3dInCoord s.cx ∧ vkCad3dInCoord s.cy ∧
        (s.kind ≠ vkCad3dSegLine → 0 < s.r ∧ s.r ≤ vkCad3dCoordBound) := by
  intro idx hi
  obtain ⟨l, hl, hLid, h1, h2⟩ := lc_find_loop_of_idx hTot
    (fun j hj => let h := hLpAll j hj; ⟨h.1, h.2.1, h.2.2.1, fun k hk => (h.2.2.2.2.2.1 k hk).1⟩)
    idx hi
  have hS := (hLpAll l hl).2.2.2.2.2.1 (idx - (loops[l]'hl).segStart) (by omega)
  have hAdd : (loops[l]'hl).segStart + (idx - (loops[l]'hl).segStart) = idx := by omega
  unfold LcSegOk at hS; rw [hAdd, lc_getD_eq hi] at hS
  have hlA : (segs[idx]'hi).loopId < loops.length := by rw [hLid]; exact hl
  have hLpEq : loops[(segs[idx]'hi).loopId]'hlA = loops[l]'hl := by congr 1
  refine ⟨hlA, by rw [hLpEq]; exact h1, by rw [hLpEq]; exact h2, hS.2.1, hS.2.2.2.1, hS.2.2.2.2.1,
    hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, fun hNL => ?_⟩
  by_cases hC : (segs[idx]'hi).kind = vkCad3dSegCircle
  · have hc1 := hS.2.2.2.2.2.2.2.2.2.1 hC; exact ⟨hc1.2.1, hc1.2.2.1⟩
  · have hA : (segs[idx]'hi).kind = vkCad3dSegArc := by
      have := hS.2.1; unfold vkCad3dSegLine vkCad3dSegArc vkCad3dSegCircle at *; omega
    have ha1 := (hS.2.2.2.2.2.2.2.2.2.2 hC).2.2.2.2 hA; exact ⟨ha1.1, ha1.2.1⟩

private theorem lc_adj_bvs {i j : BitVec 64} {st nSg : Nat} (hSgMax : nSg ≤ vkCad3dMaxSegs2d)
    (hst64 : st < 2 ^ 64) (hA1 : st ≤ i.toNat) (hIlt : i.toNat < nSg)
    (hJlt : j.toNat < nSg) (hIJ : i.toNat < j.toNat) :
    (i - BitVec.ofNat 64 st).toNat = i.toNat - st ∧
    (j - BitVec.ofNat 64 st).toNat = j.toNat - st ∧
    ((i - BitVec.ofNat 64 st) + 1#64).toNat = i.toNat - st + 1 ∧
    ((j - BitVec.ofNat 64 st) + 1#64).toNat = j.toNat - st + 1 := by
  have hstN := vkCad3d_bv64_ofNat_toNat hst64; have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
  have hIa : (i - BitVec.ofNat 64 st).toNat = i.toNat - st := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hstN]; exact hA1)), hstN]
  have hIb : (j - BitVec.ofNat 64 st).toNat = j.toNat - st := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hstN]; omega)), hstN]
  unfold vkCad3dMaxSegs2d at hSgMax
  exact ⟨hIa, hIb, by rw [BitVec.toNat_add, hIa, h1N, Nat.mod_eq_of_lt (by omega)],
    by rw [BitVec.toNat_add, hIb, h1N, Nat.mod_eq_of_lt (by omega)]⟩

private theorem lc_onside_ccw1 {ov x0 y0 x1 y1 : Int}
    (hovR : vkCad3dInI64 ov) (hx0R : vkCad3dInI64 x0) (hy0R : vkCad3dInI64 y0)
    (hx1R : vkCad3dInI64 x1) (hy1R : vkCad3dInI64 y1) :
    let P := ov < 0 ∨ (ov = 0 ∧ (y1 > y0 ∨ (y1 = y0 ∧ x1 < x0)))
    (BitVec.slt (BitVec.ofInt 64 ov) 0 = true → P) ∧
    (BitVec.ofInt 64 ov = 0 → BitVec.slt (BitVec.ofInt 64 y0) (BitVec.ofInt 64 y1) = true → P) ∧
    (BitVec.ofInt 64 ov = 0 → BitVec.ofInt 64 y1 = BitVec.ofInt 64 y0 →
      BitVec.slt (BitVec.ofInt 64 x1) (BitVec.ofInt 64 x0) = true → P) ∧
    (BitVec.slt (BitVec.ofInt 64 ov) 0 = false →
      BitVec.slt (BitVec.ofInt 64 y0) (BitVec.ofInt 64 y1) = false →
      BitVec.slt (BitVec.ofInt 64 x1) (BitVec.ofInt 64 x0) = false → ¬ P) ∧
    (BitVec.slt (BitVec.ofInt 64 ov) 0 = false →
      BitVec.slt (BitVec.ofInt 64 y0) (BitVec.ofInt 64 y1) = false →
      BitVec.ofInt 64 y1 ≠ BitVec.ofInt 64 y0 → ¬ P) ∧
    (BitVec.slt (BitVec.ofInt 64 ov) 0 = false → BitVec.ofInt 64 ov ≠ 0 → ¬ P) := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  exact ⟨fun hc => Or.inl ((vkCad3d_bv64_slt_iff hovR h0R).mp hc),
    fun hZ hG => Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hovR h0R).mp hZ,
      Or.inl ((vkCad3d_bv64_slt_iff hy0R hy1R).mp hG)⟩,
    fun hZ hY hX => Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hovR h0R).mp hZ,
      Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hy1R hy0R).mp hY,
        (vkCad3d_bv64_slt_iff hx1R hx0R).mp hX⟩⟩,
    fun h1 h2 h3 h => h.elim (vkCad3d_bv64_slt_false hovR h0R h1) fun ⟨_, a⟩ =>
      a.elim (vkCad3d_bv64_slt_false hy0R hy1R h2) fun ⟨_, b⟩ =>
        vkCad3d_bv64_slt_false hx1R hx0R h3 b,
    fun h1 h2 h3 h => h.elim (vkCad3d_bv64_slt_false hovR h0R h1) fun ⟨_, a⟩ =>
      a.elim (vkCad3d_bv64_slt_false hy0R hy1R h2) fun ⟨b, _⟩ => h3 (by rw [b]),
    fun h1 h2 h => h.elim (vkCad3d_bv64_slt_false hovR h0R h1) fun ⟨a, _⟩ =>
      h2 ((vkCad3d_bv64_ofInt_eq_iff hovR h0R).mpr a)⟩

private theorem lc_onside_ccw0 {ov x0 y0 x1 y1 : Int}
    (hovR : vkCad3dInI64 ov) (hx0R : vkCad3dInI64 x0) (hy0R : vkCad3dInI64 y0)
    (hx1R : vkCad3dInI64 x1) (hy1R : vkCad3dInI64 y1) :
    let P := ov > 0 ∨ (ov = 0 ∧ (y1 < y0 ∨ (y1 = y0 ∧ x1 > x0)))
    (BitVec.slt 0 (BitVec.ofInt 64 ov) = true → P) ∧
    (BitVec.ofInt 64 ov = 0 → BitVec.slt (BitVec.ofInt 64 y1) (BitVec.ofInt 64 y0) = true → P) ∧
    (BitVec.ofInt 64 ov = 0 → BitVec.ofInt 64 y1 = BitVec.ofInt 64 y0 →
      BitVec.slt (BitVec.ofInt 64 x0) (BitVec.ofInt 64 x1) = true → P) ∧
    (BitVec.slt 0 (BitVec.ofInt 64 ov) = false →
      BitVec.slt (BitVec.ofInt 64 y1) (BitVec.ofInt 64 y0) = false →
      BitVec.slt (BitVec.ofInt 64 x0) (BitVec.ofInt 64 x1) = false → ¬ P) ∧
    (BitVec.slt 0 (BitVec.ofInt 64 ov) = false →
      BitVec.slt (BitVec.ofInt 64 y1) (BitVec.ofInt 64 y0) = false →
      BitVec.ofInt 64 y1 ≠ BitVec.ofInt 64 y0 → ¬ P) ∧
    (BitVec.slt 0 (BitVec.ofInt 64 ov) = false → BitVec.ofInt 64 ov ≠ 0 → ¬ P) := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  exact ⟨fun hc => Or.inl ((vkCad3d_bv64_slt_iff h0R hovR).mp hc),
    fun hZ hG => Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hovR h0R).mp hZ,
      Or.inl ((vkCad3d_bv64_slt_iff hy1R hy0R).mp hG)⟩,
    fun hZ hY hX => Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hovR h0R).mp hZ,
      Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hy1R hy0R).mp hY,
        (vkCad3d_bv64_slt_iff hx0R hx1R).mp hX⟩⟩,
    fun h1 h2 h3 h => h.elim (vkCad3d_bv64_slt_false h0R hovR h1) fun ⟨_, a⟩ =>
      a.elim (vkCad3d_bv64_slt_false hy1R hy0R h2) fun ⟨_, b⟩ =>
        vkCad3d_bv64_slt_false hx0R hx1R h3 b,
    fun h1 h2 h3 h => h.elim (vkCad3d_bv64_slt_false h0R hovR h1) fun ⟨_, a⟩ =>
      a.elim (vkCad3d_bv64_slt_false hy1R hy0R h2) fun ⟨b, _⟩ => h3 (by rw [b]),
    fun h1 h2 h => h.elim (vkCad3d_bv64_slt_false h0R hovR h1) fun ⟨a, _⟩ =>
      h2 ((vkCad3d_bv64_ofInt_eq_iff hovR h0R).mpr a)⟩

private theorem lc_loop3b_pt_eq {segs : List VkCad3dSeg2DModel} {l0Cnt : Nat} {px py : Int}
    (hSgPos : 0 < segs.length) (hS0NCir : (segs[0]'hSgPos).kind ≠ vkCad3dSegCircle) :
    vkCad3dPtInOuterLoop2D segs l0Cnt px py =
      (List.range l0Cnt).foldl (lcRayStepFn segs px py) false := by
  unfold vkCad3dPtInOuterLoop2D; rw [lc_getD_eq hSgPos]
  simp only [hS0NCir, beq_iff_eq, ↓reduceIte]; rfl

/-! ## 2. Definitional Loop-Tail Extractors & Entry Bounds -/

private def lcDefVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => BitVec.zero n
  | .float f => BitVec.zero f.width
  | .pair a b => (lcDefVal a, lcDefVal b)

private def lcDefTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (lcDefVal t, lcDefTup ts)

private def lcDefConts : (ss : List (List Ty)) → Tup (fun ts => Cont ts) ss
  | [] => ()
  | _ :: ss => (fun _ _ => True, lcDefConts ss)

private def lcPeelLJ {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :
    Expr Val (fun ts => Cont ts) rs :=
  match e with
  | .let_ _ k => (match k (lcDefTup _) with | .jnz _ _ e2 => e2 | o => o)
  | o => o

private def lcPeelGrpB0 {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :
    Expr Val (fun ts => Cont ts) rs :=
  match e with
  | .group bs _ => (match bs (lcDefConts _) with | .cons b _ => b (lcDefTup _) | .nil => e)
  | o => o

private def lcLoop2Expr (lpPtr nLpBv sgPtr nSgBv reqPosBv : Val i64) :
    Expr Val (fun ts => Cont ts) [i64] :=
  let e0 := brep_vkcad3d_check_2d_loop_simple_body Val (fun ts => Cont ts)
    (lpPtr, nLpBv, sgPtr, nSgBv, reqPosBv, ())
  let e1 := lcPeelLJ (lcPeelLJ (lcPeelLJ (lcPeelLJ (lcPeelLJ (lcPeelLJ (lcPeelLJ e0))))))
  lcPeelLJ (lcPeelLJ (lcPeelGrpB0 e1))

private def lcLoop3Expr (lpPtr nLpBv sgPtr nSgBv reqPosBv : Val i64) :
    Expr Val (fun ts => Cont ts) [i64] :=
  lcPeelLJ (lcPeelGrpB0 (lcLoop2Expr lpPtr nLpBv sgPtr nSgBv reqPosBv))

private theorem lc_entry_bounds {nLpBv nSgBv reqPosBv : BitVec 64} {nLp nSg : Nat}
    (hnLp : nLpBv.toNat = nLp) (hnSg : nSgBv.toNat = nSg)
    (hReqLe : ¬ (1 : BitVec 64).toNat < reqPosBv.toNat) (hLpNe0 : nLpBv ≠ 0#64)
    (hLpLeM : ¬ (256 : BitVec 64).toNat < nLpBv.toNat) (hSgNe0 : nSgBv ≠ 0#64)
    (hSgLeM : ¬ (4096 : BitVec 64).toNat < nSgBv.toNat) :
    reqPosBv.toNat ≤ 1 ∧ 1 ≤ nLp ∧ nLp ≤ vkCad3dMaxLoops2d ∧
    1 ≤ nSg ∧ nSg ≤ vkCad3dMaxSegs2d := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h256 : (256 : BitVec 64).toNat = 256 := rfl
  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
  unfold vkCad3dMaxLoops2d vkCad3dMaxSegs2d
  exact ⟨by omega,
    Nat.pos_of_ne_zero fun h0 => hLpNe0 (BitVec.eq_of_toNat_eq (by rw [hnLp, h0]; rfl)), by omega,
    Nat.pos_of_ne_zero fun h0 => hSgNe0 (BitVec.eq_of_toNat_eq (by rw [hnSg, h0]; rfl)), by omega⟩

/-! ## 3. Loop 3 (`lc_loop3_wp`): Hole-in-Outer Containment Check -/

private theorem lc_loop3_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {lpPtr nLpBv sgPtr nSgBv reqPosBv : Val i64}
    {loops : List VkCad3dLoop2DModel} {segs : List VkCad3dSeg2DModel}
    (hnLp : nLpBv.toNat = loops.length)
    (hReqOk : reqPosBv.toNat ≤ 1)
    (hLpPos : 1 ≤ loops.length) (hLpMax : loops.length ≤ vkCad3dMaxLoops2d)
    (hSgPos : 1 ≤ segs.length) (hSgMax : segs.length ≤ vkCad3dMaxSegs2d)
    (hTot : loops.foldl (fun a x => a + x.segCount) 0 = segs.length)
    (hLpAll : ∀ (j : Nat) (hj : j < loops.length), LcLoopOk loops segs reqPosBv.toNat j hj)
    (hPairPrev : ∀ (a b : Nat) (ha : a < segs.length) (hb : b < segs.length),
      a < segs.length → a < b → LcPairProp loops segs a b ha hb)
    (hLpRo : ∀ (i : Nat) (hi : i < loops.length),
      VkCad3dLoop2DRoAt (lpPtr + BitVec.ofNat 64 (32 * i)) (loops[i]'hi) m)
    (hSgRo : ∀ (i : Nat) (hi : i < segs.length),
      sgPtr + BitVec.ofNat 64 (80 * i) ≠ 0#64 ∧
      VkCad3dSeg2DRoAt (sgPtr + BitVec.ofNat 64 (80 * i)) (segs[i]'hi) m)
    (hHold : VkCad3dHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkCad3dLoops2DSimple loops segs reqPosBv.toNat) → Q (rc, ()) m)) :
    wp Γ Q X (lcLoop3Expr lpPtr nLpBv sgPtr nSgBv reqPosBv) m := by
  dsimp only [lcLoop3Expr, lcLoop2Expr, lcPeelGrpB0, lcPeelLJ, lcDefConts, lcDefTup, lcDefVal,
    brep_vkcad3d_check_2d_loop_simple_body]
  have hF6 : VkCad3dHold (¬ VkCad3dLoops2DSimple loops segs reqPosBv.toNat → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (Or.inr rfl) (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hSegProp := lc_seg_prop_of_loops hTot hLpAll
  floop_inv
    (inv := fun (h, ()) ml => ml = m ∧ 1 ≤ h.toNat ∧ h.toNat ≤ loops.length ∧
      ∀ (j : Nat) (hj : j < h.toNat) (hjL : j < loops.length), 0 < j →
        let s := segs.getD (loops[j]'hjL).segStart default
        vkCad3dPtInOuterLoop2D segs (loops.getD 0 default).segCount s.x0 s.y0 = true)
    (μ := fun (h, ()) => loops.length - h.toNat)
  · fjump; exact ⟨rfl, by rw [h1N]; exact Nat.le_refl 1, by rw [h1N]; exact hLpPos,
      fun _ hj _ hPos => by omega⟩
  · rename_i ih3 hhGe hhLe hHprev; c0_hfast_nogrp
    · have hhLt : h.toNat < loops.length := by omega
      have hh1 := vkCad3d_bv64_add1_toNat (x := h)
        (by unfold vkCad3dMaxLoops2d at hLpMax; omega)
      let lh := loops[h.toNat]'hhLt; have hLhOk := hLpAll h.toNat hhLt
      have hL0Ok := hLpAll 0 hLpPos
      have hPIdx : lh.segStart < segs.length := by
        have := hLhOk.2.1; have := hLhOk.2.2.1; dsimp only [lh]; omega
      let sp := segs[lh.segStart]'hPIdx; let s0 := segs[0]'hSgPos; let l0 := loops[0]'hLpPos
      obtain ⟨hhs64, _, _, lhs, _, _⟩ := hLpRo h.toNat hhLt
      obtain ⟨_, hl0c64, _, _, ll0c, _⟩ := hLpRo 0 hLpPos
      rw [← vkCad3d_bv64_mul_off lpPtr h 32] at lhs
      rw [← show lpPtr + (0 : BitVec 64) * 32 = lpPtr + BitVec.ofNat 64 (32 * 0) from rfl] at ll0c
      obtain ⟨_, _, _, hpxR, hpyR, _, _, _, _, _, _, _, _, lpx, lpy, _, _, _, _, _, _⟩ :=
        hSgRo lh.segStart hPIdx
      rw [← show sgPtr + BitVec.ofNat 64 lh.segStart * 80#64 =
        sgPtr + BitVec.ofNat 64 (80 * lh.segStart) by
          rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hhs64]] at lpx lpy
      obtain ⟨_, hs0k64, _, _, _, _, _, _, _, _, _, ls0k, _, _, _, _, _, ls0cx, ls0cy, ls0r, _⟩ :=
        hSgRo 0 hSgPos
      rw [← show sgPtr + (0 : BitVec 64) * 80 = sgPtr + BitVec.ofNat 64 (80 * 0) from rfl]
        at ls0k ls0cx ls0cy ls0r
      obtain ⟨_, _, _, _, hpxC, hpyC, _, _, _, _, _⟩ := hSegProp lh.segStart hPIdx
      obtain ⟨_, _, _, _, _, _, _, _, hs0cxC, hs0cyC, hs0rOk⟩ := hSegProp 0 hSgPos
      have hFailH : vkCad3dPtInOuterLoop2D segs l0.segCount sp.x0 sp.y0 ≠ true →
          Q (6#64, ()) m := fun hF => hF6.val fun hOk => by
        have hH := hOk.2.2.2.2.2.2.2.2 h.toNat hhLt (by omega)
        rw [lc_getD_eq hPIdx, lc_getD_eq hLpPos] at hH; exact hF hH
      lc_l64 lhs; lc_l64 lpx; lc_l64 lhs; lc_l64 lpy; lc_l64 ll0c
      apply wp_join_group (ts := []) (P := fun () ml =>
        m = ml ∧ vkCad3dPtInOuterLoop2D segs l0.segCount sp.x0 sp.y0 = true)
      · rintro _Jh ⟨⟩ _ ⟨rfl, hT⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply ih3 _ _ (by dsimp only; omega); dsimp only; rw [hh1]
        refine ⟨rfl, by omega, by omega, fun j hj hjL hPos => ?_⟩
        by_cases hje : j = h.toNat
        · subst hje; rw [lc_getD_eq hPIdx, lc_getD_eq hLpPos]; exact hT
        · exact hHprev j (by omega) hjL hPos
      · intro _Jh hJh; c0_hfast_nogrp; lc_l64 ls0k
        · have hS0Cir : s0.kind = vkCad3dSegCircle := by
            have := congrArg BitVec.toNat hc
            rw [vkCad3d_bv64_ofNat_toNat hs0k64, h2N] at this; exact this
          have hSqB := lc_seg_sq_bounds hpxC hpyC hpxC hpyC hs0cxC hs0cyC
            (hs0rOk (by rw [hS0Cir]; decide))
          lc_l64 ls0cx; lc_l64 ls0cy; lc_l64 ls0r; lc_l64 ls0r
          · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
              vkCad3d_bv64_ofInt_add] at hc
            have hGe := (vkCad3d_bv64_sle_iff hSqB.2.2 hSqB.1).mp hc
            exact hFailH (by
              unfold vkCad3dPtInOuterLoop2D; rw [lc_getD_eq hSgPos]
              dsimp only [s0, sp] at hS0Cir hGe ⊢
              simp only [hS0Cir, beq_self_eq_true, ↓reduceIte]
              rw [decide_eq_false (by omega)]; decide)
          · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
              vkCad3d_bv64_ofInt_add] at hc
            have hLt : (sp.x0 - s0.cx) * (sp.x0 - s0.cx) +
                (sp.y0 - s0.cy) * (sp.y0 - s0.cy) < s0.r * s0.r :=
              Classical.byContradiction fun hGe => by
                dsimp only [s0, sp] at hGe
                exact Bool.noConfusion
                  (((vkCad3d_bv64_sle_iff hSqB.2.2 hSqB.1).mpr (by omega)).symm.trans hc)
            exact hJh _ _ ⟨rfl, by
              unfold vkCad3dPtInOuterLoop2D; rw [lc_getD_eq hSgPos]
              dsimp only [s0, sp] at hS0Cir hLt ⊢
              simp only [hS0Cir, beq_self_eq_true, ↓reduceIte]; exact decide_eq_true hLt⟩
        · have hS0NCir : s0.kind ≠ vkCad3dSegCircle := fun h2 =>
            hc (BitVec.eq_of_toNat_eq (by rw [vkCad3d_bv64_ofNat_toNat hs0k64, h2, h2N]))
          let stepFn := lcRayStepFn segs sp.x0 sp.y0
          floop_inv
            (inv := fun (ins, k, ()) ml => ml = m ∧ k.toNat ≤ l0.segCount ∧
              ins = if (List.range k.toNat).foldl stepFn false then 1#64 else 0#64)
            (μ := fun (_, k, ()) => l0.segCount - k.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
          · rename_i ih3k hkLe hInsEq; c0_hfast_nogrp
            · have hkLt : k.toNat < l0.segCount := by
                dsimp only [l0] at hl0c64 ⊢; rw [Nat.mod_eq_of_lt hl0c64] at hc; omega
              have hkSg : k.toNat < segs.length := by
                have h0 := hL0Ok.1; have h2 := hL0Ok.2.2.1; dsimp only [l0] at hkLt
                simp only [List.take_zero, List.foldl_nil] at h0; omega
              have hk1 := vkCad3d_bv64_add1_toNat (x := k)
                (by unfold vkCad3dMaxSegs2d at hSgMax; omega)
              let sk := segs[k.toNat]'hkSg
              obtain ⟨_, hskk64, _, hx0R, hy0R, hx1R, hy1R, _, _, _, hccw64,
                lskk, _, lx0, ly0, lx1, ly1, lcx, lcy, lr, lccw⟩ := hSgRo k.toNat hkSg
              rw [← vkCad3d_bv64_mul_off sgPtr k 80] at lskk lx0 ly0 lx1 ly1 lcx lcy lr lccw
              obtain ⟨_, _, _, _, hx0C, hy0C, hx1C, hy1C, hcxC, hcyC, hrOk⟩ :=
                hSegProp k.toNat hkSg
              let curB := (List.range k.toNat).foldl stepFn false
              let in1B :=
                if sk.y0 ≤ sp.y0 ∧ sp.y0 < sk.y1 then
                  if (sk.x1 - sk.x0) * (sp.y0 - sk.y0) > (sp.x0 - sk.x0) * (sk.y1 - sk.y0)
                  then !curB else curB
                else if sk.y1 ≤ sp.y0 ∧ sp.y0 < sk.y0 then
                  if (sk.x0 - sk.x1) * (sp.y0 - sk.y1) > (sp.x0 - sk.x1) * (sk.y0 - sk.y1)
                  then !curB else curB
                else curB
              lc_l64 lx0; lc_l64 ly0; lc_l64 lx1; lc_l64 ly1
              apply wp_join_group (ts := [i64]) (P := fun (in1Bv, ()) ml =>
                m = ml ∧ in1Bv = if in1B then 1#64 else 0#64)
              · rintro _Jrc ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn1⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                apply wp_join_group (ts := [i64]) (P := fun (in2Bv, ()) ml =>
                  m = ml ∧ in2Bv = if stepFn curB k.toNat then 1#64 else 0#64)
                · rintro _Jac ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn2⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ih3k _ _ (by dsimp only; omega); dsimp only
                  rw [hk1, lc_ray_step_foldl k.toNat stepFn]; exact ⟨rfl, by omega, hIn2⟩
                · intro _Jac hJac; c0_hfast_nogrp; lc_l64 lskk
                  · have hIsArc : sk.kind = vkCad3dSegArc := by
                      have := congrArg BitVec.toNat hc
                      rw [vkCad3d_bv64_ofNat_toNat hskk64, h1N] at this; exact this
                    have hAr := hrOk (by rw [hIsArc]; decide)
                    have hArcRB := lc_ray_bounds hx0C hy0C hx1C hy1C hpxC hpyC hcxC hcyC
                      ⟨hAr.2, by omega⟩
                    lc_l64 lcx; lc_l64 lcy
                    apply wp_join_group (ts := [i64]) (P := fun (in2Bv, ()) ml =>
                      m = ml ∧ in2Bv = if stepFn curB k.toNat then 1#64 else 0#64)
                    · rintro _Jdk ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn2⟩; dsimp only [Blocks.get_here]
                      exact hJac _ _ ⟨rfl, hIn2⟩
                    · intro _Jdk hJdk; c0_hfast_nogrp; lc_l64 lr; lc_l64 lr
                      · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                          vkCad3d_bv64_ofInt_add] at hc
                        have hInDisk := (vkCad3d_bv64_slt_iff
                          hArcRB.2.2.2.2.2.1 hArcRB.2.2.2.2.2.2).mp hc
                        let ov := (sk.x1 - sk.x0) * (sp.y0 - sk.y0) -
                          (sk.y1 - sk.y0) * (sp.x0 - sk.x0)
                        have hOvBv : (BitVec.ofInt 64 sk.x1 - BitVec.ofInt 64 sk.x0) *
                            (BitVec.ofInt 64 sp.y0 - BitVec.ofInt 64 sk.y0) -
                            (BitVec.ofInt 64 sk.y1 - BitVec.ofInt 64 sk.y0) *
                            (BitVec.ofInt 64 sp.x0 - BitVec.ofInt 64 sk.x0) =
                            BitVec.ofInt 64 ov := by
                          dsimp only [ov]
                          simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul]
                        let onSideB : Bool :=
                          if sk.ccw = 1 then
                            decide (ov < 0 ∨ (ov = 0 ∧ (sk.y1 > sk.y0 ∨
                              (sk.y1 = sk.y0 ∧ sk.x1 < sk.x0))))
                          else
                            decide (ov > 0 ∨ (ov = 0 ∧ (sk.y1 < sk.y0 ∨
                              (sk.y1 = sk.y0 ∧ sk.x1 > sk.x0))))
                        have hStepEq : stepFn curB k.toNat =
                            if onSideB then !in1B else in1B := by
                          dsimp only [stepFn, lcRayStepFn, in1B, onSideB, ov, sk, sp]
                            at hIsArc hInDisk ⊢
                          rw [lc_getD_eq hkSg]; simp only [hIsArc, hInDisk, ↓reduceIte]
                        apply wp_join_group (ts := [i64]) (P := fun (osBv, ()) ml =>
                          m = ml ∧ osBv = if onSideB then 1#64 else 0#64)
                        · rintro _Jos ⟨_, ⟨⟩⟩ _ ⟨rfl, hOs⟩; dsimp only [Blocks.get_here]
                          apply wp_join_group (ts := [i64]) (P := fun (in2Bv, ()) ml =>
                            m = ml ∧ in2Bv = if stepFn curB k.toNat then 1#64 else 0#64)
                          · rintro _Jflp ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn2⟩; dsimp only [Blocks.get_here]
                            exact hJdk _ _ ⟨rfl, hIn2⟩
                          · intro _Jflp hJflp; c0_hfast_nogrp
                            · have hOsT : onSideB = true := by
                                cases hB : onSideB
                                · rw [hB] at hOs; rw [hOs] at hc; exact absurd hc (by decide)
                                · rfl
                              apply hJflp; refine ⟨rfl, ?_⟩
                              rw [hIn1, hStepEq, hOsT, show (1 : BitVec 64) = 1#64 from rfl,
                                lc_xor1_bool]; rfl
                            · have hOsF : onSideB = false := by
                                cases hB : onSideB
                                · rfl
                                · rw [hB] at hOs; rw [hOs] at hc; exact absurd rfl hc
                              apply hJflp; refine ⟨rfl, ?_⟩; rw [hIn1, hStepEq, hOsF]; rfl
                        · intro _Jos hJos; c0_hfast_nogrp; lc_l64 lccw
                          · have hC1 : sk.ccw = 1 := by
                              have := congrArg BitVec.toNat hc
                              rw [vkCad3d_bv64_ofNat_toNat hccw64, h1N] at this; exact this
                            apply wp_join_group (ts := [i64]) (P := fun (osBv, ()) ml =>
                              m = ml ∧ osBv = if onSideB then 1#64 else 0#64)
                            · rintro _Jo1 ⟨_, ⟨⟩⟩ _ ⟨rfl, hOs⟩; dsimp only [Blocks.get_here]
                              exact hJos _ _ ⟨rfl, hOs⟩
                            · intro _Jo1 hJo1
                              have hOS := lc_onside_ccw1 hArcRB.2.2.2.2.1 hx0R hy0R hx1R hy1R
                              let p1 := ov < 0 ∨ (ov = 0 ∧ (sk.y1 > sk.y0 ∨
                                (sk.y1 = sk.y0 ∧ sk.x1 < sk.x0)))
                              have hO1 : p1 → _ := fun h => hJo1 (1#64, ()) m ⟨rfl, by
                                dsimp only [p1] at h
                                simp only [onSideB, hC1, ↓reduceIte, decide_eq_true h]⟩
                              have hO0 : ¬ p1 → _ := fun h => hJo1 (0#64, ()) m ⟨rfl, by
                                dsimp only [p1] at h
                                simp only [onSideB, hC1, ↓reduceIte, decide_eq_false h,
                                  Bool.false_eq_true]⟩
                              c0_hfast_nogrp
                              · rw [hOvBv] at hc; exact hO1 (hOS.1 hc)
                              · rename_i _ hZ; rw [hOvBv] at hZ; exact hO1 (hOS.2.1 hZ hc)
                              · rename_i _ hZ _ hY; rw [hOvBv] at hZ
                                exact hO1 (hOS.2.2.1 hZ hY hc)
                              · rename_i h1 _ h2 _; rw [hOvBv] at h1
                                exact hO0 (hOS.2.2.2.1 h1 h2 hc)
                              · rename_i h1 _ h2; rw [hOvBv] at h1
                                exact hO0 (hOS.2.2.2.2.1 h1 h2 hc)
                              · rename_i h1; rw [hOvBv] at h1 hc; exact hO0 (hOS.2.2.2.2.2 h1 hc)
                          · have hC0 : sk.ccw ≠ 1 := fun h1 =>
                              hc (BitVec.eq_of_toNat_eq (by
                                rw [vkCad3d_bv64_ofNat_toNat hccw64, h1, h1N]))
                            apply wp_join_group (ts := [i64]) (P := fun (osBv, ()) ml =>
                              m = ml ∧ osBv = if onSideB then 1#64 else 0#64)
                            · rintro _Jo2 ⟨_, ⟨⟩⟩ _ ⟨rfl, hOs⟩; dsimp only [Blocks.get_here]
                              exact hJos _ _ ⟨rfl, hOs⟩
                            · intro _Jo2 hJo2
                              have hOS := lc_onside_ccw0 hArcRB.2.2.2.2.1 hx0R hy0R hx1R hy1R
                              let p0 := ov > 0 ∨ (ov = 0 ∧ (sk.y1 < sk.y0 ∨
                                (sk.y1 = sk.y0 ∧ sk.x1 > sk.x0)))
                              have hO1 : p0 → _ := fun h => hJo2 (1#64, ()) m ⟨rfl, by
                                dsimp only [p0] at h
                                simp only [onSideB, hC0, ↓reduceIte, decide_eq_true h]⟩
                              have hO0 : ¬ p0 → _ := fun h => hJo2 (0#64, ()) m ⟨rfl, by
                                dsimp only [p0] at h
                                simp only [onSideB, hC0, ↓reduceIte, decide_eq_false h,
                                  Bool.false_eq_true]⟩
                              c0_hfast_nogrp
                              · rw [hOvBv] at hc; exact hO1 (hOS.1 hc)
                              · rename_i _ hZ; rw [hOvBv] at hZ; exact hO1 (hOS.2.1 hZ hc)
                              · rename_i _ hZ _ hY; rw [hOvBv] at hZ
                                exact hO1 (hOS.2.2.1 hZ hY hc)
                              · rename_i h1 _ h2 _; rw [hOvBv] at h1
                                exact hO0 (hOS.2.2.2.1 h1 h2 hc)
                              · rename_i h1 _ h2; rw [hOvBv] at h1
                                exact hO0 (hOS.2.2.2.2.1 h1 h2 hc)
                              · rename_i h1; rw [hOvBv] at h1 hc; exact hO0 (hOS.2.2.2.2.2 h1 hc)
                      · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                          vkCad3d_bv64_ofInt_add] at hc
                        have hOut := vkCad3d_bv64_slt_false
                          hArcRB.2.2.2.2.2.1 hArcRB.2.2.2.2.2.2 hc
                        apply hJdk; refine ⟨rfl, ?_⟩
                        rw [show stepFn curB k.toNat = in1B by
                          dsimp only [stepFn, lcRayStepFn, in1B]; rw [lc_getD_eq hkSg]
                          dsimp only [sk, sp] at hIsArc hOut ⊢
                          simp only [hIsArc, hOut, ↓reduceIte]]
                        exact hIn1
                  · have hNotArc : sk.kind ≠ vkCad3dSegArc := fun h1 =>
                      hc (BitVec.eq_of_toNat_eq (by rw [vkCad3d_bv64_ofNat_toNat hskk64, h1, h1N]))
                    apply hJac; refine ⟨rfl, ?_⟩
                    rw [show stepFn curB k.toNat = in1B by
                      dsimp only [stepFn, lcRayStepFn, in1B]; rw [lc_getD_eq hkSg]
                      dsimp only [sk, sp] at hNotArc ⊢; simp only [hNotArc, ↓reduceIte]]
                    exact hIn1
              · intro _Jrc hJrc
                have hRayNoR := lc_ray_bounds hx0C hy0C hx1C hy1C hpxC hpyC hcxC hcyC
                  (r := 0) ⟨by decide, by decide⟩
                apply wp_join_group (ts := []) (P := fun () ml =>
                  m = ml ∧ ¬ (sk.y0 ≤ sp.y0 ∧ sp.y0 < sk.y1))
                · rintro _Jelse ⟨⟩ _ ⟨rfl, hNotUp⟩; dsimp only [Blocks.get_here]
                  apply wp_join_group (ts := [i64]) (P := fun (in1Bv, ()) ml =>
                    m = ml ∧ in1Bv = if in1B then 1#64 else 0#64)
                  · rintro _Jdn0 ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn1⟩; dsimp only [Blocks.get_here]
                    exact hJrc _ _ ⟨rfl, hIn1⟩
                  · intro _Jdn0 hJdn0; c0_hfast_nogrp
                    · rename_i hLe1
                      have h1 := (vkCad3d_bv64_sle_iff hy1R hpyR).mp hLe1
                      have h2 := (vkCad3d_bv64_slt_iff hpyR hy0R).mp hc
                      apply wp_join_group (ts := [i64]) (P := fun (in1Bv, ()) ml =>
                        m = ml ∧ in1Bv = if in1B then 1#64 else 0#64)
                      · rintro _Jdn ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn1⟩; dsimp only [Blocks.get_here]
                        exact hJdn0 _ _ ⟨rfl, hIn1⟩
                      · intro _Jdn hJdn; c0_hfast_nogrp
                        · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
                          have hGt := (vkCad3d_bv64_slt_iff hRayNoR.2.2.2.1 hRayNoR.2.2.1).mp hc
                          apply hJdn; refine ⟨rfl, ?_⟩
                          rw [hInsEq, show (1 : BitVec 64) = 1#64 from rfl, lc_xor1_bool]
                          dsimp only [in1B, sk, sp] at hNotUp h1 h2 hGt ⊢
                          simp only [hNotUp, h1, h2, and_self, hGt, ↓reduceIte]; rfl
                        · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
                          have hNGt := vkCad3d_bv64_slt_false hRayNoR.2.2.2.1 hRayNoR.2.2.1 hc
                          apply hJdn; refine ⟨rfl, ?_⟩
                          dsimp only [in1B, sk, sp] at hNotUp h1 h2 hNGt ⊢
                          simp only [hNotUp, h1, h2, and_self, hNGt, ↓reduceIte]; exact hInsEq
                    · have hNotDn : ¬ (sk.y1 ≤ sp.y0 ∧ sp.y0 < sk.y0) :=
                        fun ⟨_, h⟩ => vkCad3d_bv64_slt_false hpyR hy0R hc h
                      apply hJdn0; refine ⟨rfl, ?_⟩
                      dsimp only [in1B, sk, sp] at hNotUp hNotDn ⊢
                      simp only [hNotUp, hNotDn, ↓reduceIte]; exact hInsEq
                    · have hNotDn : ¬ (sk.y1 ≤ sp.y0 ∧ sp.y0 < sk.y0) := fun ⟨h, _⟩ =>
                        Bool.noConfusion (((vkCad3d_bv64_sle_iff hy1R hpyR).mpr h).symm.trans hc)
                      apply hJdn0; refine ⟨rfl, ?_⟩
                      dsimp only [in1B, sk, sp] at hNotUp hNotDn ⊢
                      simp only [hNotUp, hNotDn, ↓reduceIte]; exact hInsEq
                · intro _Jelse hJelse; c0_hfast_nogrp
                  · rename_i hLe0
                    have h1 := (vkCad3d_bv64_sle_iff hy0R hpyR).mp hLe0
                    have h2 := (vkCad3d_bv64_slt_iff hpyR hy1R).mp hc
                    apply wp_join_group (ts := [i64]) (P := fun (in1Bv, ()) ml =>
                      m = ml ∧ in1Bv = if in1B then 1#64 else 0#64)
                    · rintro _Jup ⟨_, ⟨⟩⟩ _ ⟨rfl, hIn1⟩; dsimp only [Blocks.get_here]
                      exact hJrc _ _ ⟨rfl, hIn1⟩
                    · intro _Jup hJup; c0_hfast_nogrp
                      · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
                        have hGt := (vkCad3d_bv64_slt_iff hRayNoR.2.1 hRayNoR.1).mp hc
                        apply hJup; refine ⟨rfl, ?_⟩
                        rw [hInsEq, show (1 : BitVec 64) = 1#64 from rfl, lc_xor1_bool]
                        dsimp only [in1B, sk, sp] at h1 h2 hGt ⊢
                        simp only [h1, h2, and_self, hGt, ↓reduceIte]; rfl
                      · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
                        have hNGt := vkCad3d_bv64_slt_false hRayNoR.2.1 hRayNoR.1 hc
                        apply hJup; refine ⟨rfl, ?_⟩
                        dsimp only [in1B, sk, sp] at h1 h2 hNGt ⊢
                        simp only [h1, h2, and_self, hNGt, ↓reduceIte]; exact hInsEq
                  · exact hJelse _ _ ⟨rfl, fun ⟨_, h⟩ => vkCad3d_bv64_slt_false hpyR hy1R hc h⟩
                  · exact hJelse _ _ ⟨rfl, fun ⟨h, _⟩ =>
                      Bool.noConfusion (((vkCad3d_bv64_sle_iff hy0R hpyR).mpr h).symm.trans hc)⟩
            · rename_i hKdone
              have hkEq : k.toNat = l0.segCount := by
                dsimp only [l0] at hl0c64 hkLe ⊢; rw [Nat.mod_eq_of_lt hl0c64] at hKdone; omega
              rw [hkEq] at hInsEq
              have hF : vkCad3dPtInOuterLoop2D segs l0.segCount sp.x0 sp.y0 = false := by
                rw [lc_loop3b_pt_eq hSgPos hS0NCir]
                cases hB : (List.range l0.segCount).foldl stepFn false
                · rfl
                · rw [hB] at hInsEq; rw [hInsEq] at hc; exact absurd hc (by decide)
              exact hFailH (by rw [hF]; decide)
            · rename_i hKdone
              have hkEq : k.toNat = l0.segCount := by
                dsimp only [l0] at hl0c64 hkLe ⊢; rw [Nat.mod_eq_of_lt hl0c64] at hKdone; omega
              rw [hkEq] at hInsEq
              have hT : vkCad3dPtInOuterLoop2D segs l0.segCount sp.x0 sp.y0 = true := by
                rw [lc_loop3b_pt_eq hSgPos hS0NCir]
                cases hB : (List.range l0.segCount).foldl stepFn false
                · rw [hB] at hInsEq; rw [hInsEq] at hc; exact absurd rfl hc
                · rfl
              exact hJh _ _ ⟨rfl, hT⟩
    · have hhEq : h.toNat = loops.length := by omega
      exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ =>
        ⟨hReqOk, hLpPos, hLpMax, hSgPos, hSgMax, hTot, hLpAll,
         fun i j hi hj hlt => hPairPrev i j hi hj hi hlt,
         fun j hj hPos => hHprev j (by omega) hj hPos⟩, fun _ => rfl⟩

/-! ## 4. Loop 2 (`lc_loop2_wp`): Pairwise `seg2d_pair_ok` Check -/

private theorem lc_loop2_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {lpPtr nLpBv sgPtr nSgBv reqPosBv : Val i64}
    {loops : List VkCad3dLoop2DModel} {segs : List VkCad3dSeg2DModel}
    (hPair : Γ.Has "brep_vkcad3d_seg2d_pair_ok" vkCad3dSeg2dPairOkSpec)
    (hnLp : nLpBv.toNat = loops.length) (hnSg : nSgBv.toNat = segs.length)
    (hReqOk : reqPosBv.toNat ≤ 1)
    (hLpPos : 1 ≤ loops.length) (hLpMax : loops.length ≤ vkCad3dMaxLoops2d)
    (hSgPos : 1 ≤ segs.length) (hSgMax : segs.length ≤ vkCad3dMaxSegs2d)
    (hTot : loops.foldl (fun a x => a + x.segCount) 0 = segs.length)
    (hLpAll : ∀ (j : Nat) (hj : j < loops.length), LcLoopOk loops segs reqPosBv.toNat j hj)
    (hLpRo : ∀ (i : Nat) (hi : i < loops.length),
      VkCad3dLoop2DRoAt (lpPtr + BitVec.ofNat 64 (32 * i)) (loops[i]'hi) m)
    (hSgRo : ∀ (i : Nat) (hi : i < segs.length),
      sgPtr + BitVec.ofNat 64 (80 * i) ≠ 0#64 ∧
      VkCad3dSeg2DRoAt (sgPtr + BitVec.ofNat 64 (80 * i)) (segs[i]'hi) m)
    (hHold : VkCad3dHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkCad3dLoops2DSimple loops segs reqPosBv.toNat) → Q (rc, ()) m)) :
    wp Γ Q X (lcLoop2Expr lpPtr nLpBv sgPtr nSgBv reqPosBv) m := by
  dsimp only [lcLoop2Expr, lcPeelGrpB0, lcPeelLJ, lcDefConts, lcDefTup, lcDefVal,
    brep_vkcad3d_check_2d_loop_simple_body]
  have hF6 : VkCad3dHold (¬ VkCad3dLoops2DSimple loops segs reqPosBv.toNat → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (Or.inr rfl) (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hSegProp := lc_seg_prop_of_loops hTot hLpAll
  floop_inv
    (inv := fun (i, ()) ml => ml = m ∧ i.toNat ≤ segs.length ∧
      ∀ (a b : Nat) (ha : a < segs.length) (hb : b < segs.length),
        a < i.toNat → a < b → LcPairProp loops segs a b ha hb)
    (μ := fun (i, ()) => segs.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ _ _ ha => by simp at ha⟩
  · rename_i ih2 hiLe hPairPrev; c0_hfast_nogrp
    · have hiLt : i.toNat < segs.length := by omega
      have hi1 := vkCad3d_bv64_add1_toNat (x := i) (by unfold vkCad3dMaxSegs2d at hSgMax; omega)
      obtain ⟨hlA, hA1, hA2, hAk, hAx0, hAy0, hAx1, hAy1, hAcx, hAcy, hAr⟩ :=
        hSegProp i.toNat hiLt
      let sa := segs[i.toNat]'hiLt
      floop_inv
        (inv := fun (j, ()) ml => ml = m ∧ i.toNat + 1 ≤ j.toNat ∧ j.toNat ≤ segs.length ∧
          ∀ (b : Nat) (hb : b < segs.length), i.toNat < b → b < j.toNat →
            LcPairProp loops segs i.toNat b hiLt hb)
        (μ := fun (j, ()) => segs.length - j.toNat)
      · fjump; exact ⟨rfl, by rw [hi1]; exact Nat.le_refl _, by omega, fun _ _ h1 h2 => by omega⟩
      · rename_i ih2j hjGe hjLe hJprev; c0_hfast_nogrp
        · have hjLt : j.toNat < segs.length := by omega
          have hj1 := vkCad3d_bv64_add1_toNat (x := j) (by unfold vkCad3dMaxSegs2d at hSgMax; omega)
          obtain ⟨_, _, _, hBk, hBx0, hBy0, hBx1, hBy1, hBcx, hBcy, hBr⟩ := hSegProp j.toNat hjLt
          let sb := segs[j.toNat]'hjLt
          have hIaRo := hSgRo i.toNat hiLt; have hJbRo := hSgRo j.toNat hjLt
          have hIaddr := vkCad3d_bv64_mul_off sgPtr i 80
          have hJaddr := vkCad3d_bv64_mul_off sgPtr j 80
          have lLa := hIaRo.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← hIaddr] at lLa
          have lLb := hJbRo.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← hJaddr] at lLb
          have hla64 := hIaRo.2.2.1; have hlb64 := hJbRo.2.2.1
          let lp := loops[sa.loopId]'hlA; let same := sa.loopId = sb.loopId
          let two := same ∧ lp.segCount = 2
          let adj := same ∧ 2 ≤ lp.segCount ∧
            (i.toNat - lp.segStart + 1 = j.toNat - lp.segStart ∨
             (i.toNat = lp.segStart ∧ j.toNat - lp.segStart + 1 = lp.segCount))
          lc_l64 lLa; lc_l64 lLb
          apply wp_join_group (ts := [i64, i64]) (P := fun (adjBv, twoBv, ()) ml =>
            m = ml ∧ (adjBv != 0#64) = decide adj ∧ (twoBv != 0#64) = decide two)
          · rintro _Jat ⟨_, _, ⟨⟩⟩ _ ⟨rfl, hAdjB, hTwoB⟩; dsimp only [Blocks.get_here]
            c0_hfast_nogrp; apply wp_call_of_spec; apply hPair
            dsimp only [vals, Arg.val, vkCad3dSeg2dPairOkSpec]
            refine ⟨sa, sb,
              by rw [show sgPtr + i * 80 = sgPtr + i * 80#64 from rfl, hIaddr]; exact hIaRo.2,
              by rw [show sgPtr + j * 80 = sgPtr + j * 80#64 from rfl, hJaddr]; exact hJbRo.2,
              hAk, hBk, hAx0, hAy0, hAx1, hAy1, hAcx, hAcy,
              hBx0, hBy0, hBx1, hBy1, hBcx, hBcy, hAr, hBr, ?_⟩
            rw [hAdjB, hTwoB]; c0_hfast_nogrp
            · exact hF6.val fun h => by
                have hOk := h.2.2.2.2.2.2.2.1 i.toNat j.toNat hiLt hjLt (by omega)
                dsimp only at hOk; rw [lc_getD_eq hlA] at hOk
                change vkCad3dSeg2dPairOk sa sb (decide adj) (decide two) = true at hOk
                rw [hOk] at hc; exact hc rfl
            · have hOk : vkCad3dSeg2dPairOk sa sb (decide adj) (decide two) = true := by
                cases hP : vkCad3dSeg2dPairOk sa sb (decide adj) (decide two)
                · rw [hP] at hc; exact absurd hc (by decide)
                · rfl
              apply ih2j _ _ (by dsimp only; omega); dsimp only; rw [hj1]
              refine ⟨rfl, by omega, by omega, fun b hb hlt1 hlt2 => ?_⟩
              by_cases hbe : b = j.toNat
              · subst hbe; unfold LcPairProp; dsimp only; rw [lc_getD_eq hlA]; exact hOk
              · exact hJprev b hb hlt1 (by omega)
          · intro _Jat hJat; c0_hfast_nogrp
            · have hSame : sa.loopId = sb.loopId := by
                have := congrArg BitVec.toNat hc
                rw [vkCad3d_bv64_ofNat_toNat hla64, vkCad3d_bv64_ofNat_toNat hlb64] at this
                exact this
              obtain ⟨hlst64, hlcnt64, _, llst, llcnt, _⟩ := hLpRo sa.loopId hlA
              rw [← show lpPtr + BitVec.ofNat 64 sa.loopId * 32#64 =
                lpPtr + BitVec.ofNat 64 (32 * sa.loopId) by
                  rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hla64]] at llst llcnt
              have hcntN := vkCad3d_bv64_ofNat_toNat hlcnt64
              lc_l64 llst; lc_l64 llcnt
              apply wp_join_group (ts := [i64]) (P := fun (twoBv, ()) ml =>
                m = ml ∧ (twoBv != 0#64) = decide two)
              · rintro _Jtw ⟨_, ⟨⟩⟩ _ ⟨rfl, hTwoB⟩; dsimp only [Blocks.get_here]
                obtain ⟨hIaN, hIbN, hIa1, hIb1⟩ := lc_adj_bvs hSgMax hlst64 hA1 hiLt hjLt (by omega)
                apply wp_join_group (ts := [i64]) (P := fun (adjBv, ()) ml =>
                  m = ml ∧ (adjBv != 0#64) = decide adj)
                · rintro _Jcnt ⟨_, ⟨⟩⟩ _ ⟨rfl, hAdjB⟩; dsimp only [Blocks.get_here]
                  exact hJat _ _ ⟨rfl, hAdjB, hTwoB⟩
                · intro _Jcnt hJcnt; c0_hfast_nogrp
                  · have hGe2 : 2 ≤ lp.segCount := by
                      dsimp only [lp] at hlcnt64 ⊢; rw [Nat.mod_eq_of_lt hlcnt64, h2N] at hc; omega
                    apply wp_join_group (ts := [i64]) (P := fun (adjBv, ()) ml =>
                      m = ml ∧ (adjBv != 0#64) = decide adj)
                    · rintro _Jadj1 ⟨_, ⟨⟩⟩ _ ⟨rfl, hAdjB⟩; dsimp only [Blocks.get_here]
                      exact hJcnt _ _ ⟨rfl, hAdjB⟩
                    · intro _Jadj1 hJadj1; c0_hfast_nogrp
                      · have hAdj1 : i.toNat - lp.segStart + 1 = j.toNat - lp.segStart := by
                          have := congrArg BitVec.toNat hc
                          rw [show (1 : BitVec 64) = 1#64 from rfl, hIa1, hIbN] at this; exact this
                        exact hJadj1 _ _ ⟨rfl, by
                          rw [decide_eq_true ⟨hSame, hGe2, Or.inl hAdj1⟩]; rfl⟩
                      · rename_i _ hIa0
                        have h1 : i.toNat = lp.segStart := by
                          have := congrArg BitVec.toNat hIa0; rw [hIaN, h0N] at this
                          dsimp only [lp, sa] at hA1 this ⊢; omega
                        have h2 : j.toNat - lp.segStart + 1 = lp.segCount := by
                          have := congrArg BitVec.toNat hc
                          rw [show (1 : BitVec 64) = 1#64 from rfl, hIb1, hcntN] at this; exact this
                        exact hJadj1 _ _ ⟨rfl, by
                          rw [decide_eq_true ⟨hSame, hGe2, Or.inr ⟨h1, h2⟩⟩]; rfl⟩
                      · rename_i hNe1 _
                        have hNAdj : ¬ adj := fun ⟨_, _, hOr⟩ => hOr.elim
                          (fun h1 => hNe1 (BitVec.eq_of_toNat_eq (by
                            rw [show (1 : BitVec 64) = 1#64 from rfl, hIa1, hIbN]; exact h1)))
                          (fun ⟨_, h2⟩ => hc (BitVec.eq_of_toNat_eq (by
                            rw [show (1 : BitVec 64) = 1#64 from rfl, hIb1, hcntN]; exact h2)))
                        exact hJadj1 _ _ ⟨rfl, by rw [decide_eq_false hNAdj]; rfl⟩
                      · rename_i hNe1
                        have hNAdj : ¬ adj := fun ⟨_, _, hOr⟩ => hOr.elim
                          (fun h1 => hNe1 (BitVec.eq_of_toNat_eq (by
                            rw [show (1 : BitVec 64) = 1#64 from rfl, hIa1, hIbN]; exact h1)))
                          (fun ⟨h1, _⟩ => hc (BitVec.eq_of_toNat_eq (by
                            rw [hIaN, h1, h0N]; dsimp only [lp]; omega)))
                        exact hJadj1 _ _ ⟨rfl, by rw [decide_eq_false hNAdj]; rfl⟩
                  · have hLt2 : lp.segCount < 2 := by
                      dsimp only [lp] at hlcnt64 ⊢; rw [Nat.mod_eq_of_lt hlcnt64, h2N] at hc; omega
                    exact hJcnt _ _ ⟨rfl, by rw [decide_eq_false (fun h => by omega : ¬ adj)]; rfl⟩
              · intro _Jtw hJtw; c0_hfast_nogrp
                · exact hJtw _ _ ⟨rfl, by
                    rw [decide_eq_true ⟨hSame, by
                      have := congrArg BitVec.toNat hc; rw [hcntN, h2N] at this; exact this⟩]; rfl⟩
                · exact hJtw _ _ ⟨rfl, by
                    rw [decide_eq_false (fun h =>
                      hc (BitVec.eq_of_toNat_eq (by rw [hcntN, h.2, h2N])))]; rfl⟩
            · have hDiff : sa.loopId ≠ sb.loopId := fun hE => hc (by rw [hE])
              exact hJat _ _ ⟨rfl, by rw [decide_eq_false fun h => hDiff h.1]; rfl,
                by rw [decide_eq_false fun h => hDiff h.1]; rfl⟩
        · have hjEq : j.toNat = segs.length := by omega
          rw [hjEq] at hJprev; apply ih2 _ _ (by dsimp only; omega); dsimp only; rw [hi1]
          refine ⟨rfl, by omega, fun a b ha hb hlt1 hlt2 => ?_⟩
          by_cases hae : a = i.toNat
          · subst hae; exact hJprev b hb hlt2 hb
          · exact hPairPrev a b ha hb (by omega) hlt2
    · have hiEq : i.toNat = segs.length := by omega
      rw [hiEq] at hPairPrev
      exact lc_loop3_wp (nSgBv := nSgBv) hnLp hReqOk hLpPos hLpMax hSgPos hSgMax hTot hLpAll
        hPairPrev hLpRo hSgRo hHold

/-! ## 5. Function `22`: `vkCad3d_check_2d_loop_simple_wp` -/

/-- 22. `brep_vkcad3d_check_2d_loop_simple`: exact 2D loop simplicity & hole-nesting validator. -/
public theorem vkCad3d_check_2d_loop_simple_wp (Γ : Env)
    (hPair : Γ.Has "brep_vkcad3d_seg2d_pair_ok" vkCad3dSeg2dPairOkSpec) :
    ∀ xs m Q X, vkCad3dCheck2dLoopSimpleSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_2d_loop_simple.body xs m Q X := by
  dsimp [brep_vkcad3d_check_2d_loop_simple, vkCad3dCheck2dLoopSimpleSpec]
  rintro ⟨lpPtr, nLpBv, sgPtr, nSgBv, reqPosBv, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hLpNe, hSgNe, loops, segs, hnLp, hnSg, hLp58, hSg56, hLpRo, hSgRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_check_2d_loop_simple_body
    c0_hfast_nogrp <;> first | exact hQ0 | (rcases hNull with h | h <;> exact absurd h ‹_›)
  · dsimp only at hLpNe hSgNe hnLp hnSg hQ
    let ok := VkCad3dLoops2DSimple loops segs reqPosBv.toNat
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    have hF6 : VkCad3dHold (¬ ok → Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 (Or.inr rfl) (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
    have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
    have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h256 : (256 : BitVec 64).toNat = 256 := rfl
    have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
    have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
    have h16kR : vkCad3dInI64 16384 := ⟨by decide, by decide⟩
    unfold Func.wp brep_vkcad3d_check_2d_loop_simple_body
    c0_hfast_nogrp <;> (try exact absurd hc hLpNe) <;> (try exact absurd hc hSgNe)
    · exact hF6.val fun h => by have := h.1; omega
    · exact hF6.val fun h => by have := h.2.1; rw [← hnLp, hc, h0N] at this; omega
    · exact hF6.val fun h => by have := h.2.2.1; unfold vkCad3dMaxLoops2d at this; omega
    · exact hF6.val fun h => by have := h.2.2.2.1; rw [← hnSg, hc, h0N] at this; omega
    · exact hF6.val fun h => by have := h.2.2.2.2.1; unfold vkCad3dMaxSegs2d at this; omega
    rename_i _ _ hReqLe hLpNe0 hLpLeM hSgNe0
    obtain ⟨hReqOk, hLpPos, hLpMax, hSgPos, hSgMax⟩ :=
      lc_entry_bounds hnLp hnSg hReqLe hLpNe0 hLpLeM hSgNe0 hc
    floop_inv
      (inv := fun (cur, l, ()) ml => ml = m ∧ l.toNat ≤ loops.length ∧
        cur.toNat = (loops.take l.toNat).foldl (fun a x => a + x.segCount) 0 ∧
        cur.toNat ≤ segs.length ∧
        ∀ (j : Nat) (hj : j < l.toNat) (hjL : j < loops.length),
          LcLoopOk loops segs reqPosBv.toNat j hjL)
      (μ := fun (_, l, ()) => loops.length - l.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩
    · rename_i ih1 hlLe hCurEq hCurLe hLpPrev; c0_hfast_nogrp
      · have hlLt : l.toNat < loops.length := by omega
        have hl1 := vkCad3d_bv64_add1_toNat (x := l) (by unfold vkCad3dMaxLoops2d at hLpMax; omega)
        let lp := loops[l.toNat]'hlLt
        obtain ⟨hst64, hcnt64, hhl64, lst, lcnt, lhl⟩ := hLpRo l.toNat hlLt
        rw [← vkCad3d_bv64_mul_off lpPtr l 32] at lst lcnt lhl
        have hstN := vkCad3d_bv64_ofNat_toNat hst64; have hcntN := vkCad3d_bv64_ofNat_toNat hcnt64
        have hhlN := vkCad3d_bv64_ofNat_toNat hhl64
        have hSubC : (2 ^ 64 - cur.toNat + nSgBv.toNat) % 2 ^ 64 = segs.length - cur.toNat := by
          rw [show 2 ^ 64 - cur.toNat + nSgBv.toNat = 2 ^ 64 + (segs.length - cur.toNat) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        lc_l64 lst; lc_l64 lcnt; lc_l64 lhl
        · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
            rw [hstN, hCurEq]; exact (h.2.2.2.2.2.2.1 l.toNat hlLt).1))
        · exact hF6.val fun h => by
            have := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.1
            have h0 := congrArg BitVec.toNat hc; rw [hcntN, h0N] at h0; omega
        · exact hF6.val fun h => by
            have h1 := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.1
            have h0 := (h.2.2.2.2.2.2.1 l.toNat hlLt).1
            rw [hSubC, Nat.mod_eq_of_lt hcnt64] at hc; omega
        rename_i hStEq hCntNe0
        have hStOk : lp.segStart = cur.toNat := by
          have := congrArg BitVec.toNat hStEq; rw [hstN] at this; exact this
        have hCntPos : 1 ≤ lp.segCount := Nat.pos_of_ne_zero fun h0 =>
          hCntNe0 (BitVec.eq_of_toNat_eq (by rw [hcntN, h0, h0N]))
        have hCntFit : lp.segStart + lp.segCount ≤ segs.length := by
          dsimp only [lp] at hStOk ⊢; rw [hSubC, Nat.mod_eq_of_lt hcnt64] at hc; omega
        have hFailHole : ¬ ((l.toNat = 0 → lp.isHole = 0) ∧ (0 < l.toNat → lp.isHole = 1)) →
            Q (6#64, ()) m := fun hBad => hF6.val fun h => by
          have hlH := h.2.2.2.2.2.2.1 l.toNat hlLt; exact hBad ⟨hlH.2.2.2.1, hlH.2.2.2.2.1⟩
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (l.toNat = 0 → lp.isHole = 0))
        · rintro _Jhl0 ⟨⟩ _ ⟨rfl, hH0⟩; dsimp only [Blocks.get_here]
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (0 < l.toNat → lp.isHole = 1))
          · rintro _Jhl1 ⟨⟩ _ ⟨rfl, hH1⟩; dsimp only [Blocks.get_here]
            floop_inv
              (inv := fun (area2, k, ()) ml => ml = m ∧ k.toNat ≤ lp.segCount ∧
                (∀ j, j < k.toNat → LcSegOk segs lp l.toNat j) ∧
                (k.toNat = 0 → area2 = 0#64) ∧ (0 < k.toNat → LcAreaInv segs lp k.toNat area2))
              (μ := fun (_, k, ()) => lp.segCount - k.toNat)
            · fjump
              exact ⟨rfl, Nat.zero_le _, fun _ hj => by simp at hj,
                fun _ => rfl, fun h => by simp at h⟩
            · rename_i ihk hkLe hSprev hA0 hAPos; c0_hfast_nogrp
              · have hkLt : k.toNat < lp.segCount := by
                  rw [Nat.mod_eq_of_lt hcnt64] at hc; omega
                have hIdxLt : lp.segStart + k.toNat < segs.length := by omega
                have hIdxBv : (BitVec.ofNat 64 lp.segStart + k).toNat = lp.segStart + k.toNat := by
                  dsimp only [lp] at hIdxLt ⊢
                  rw [BitVec.toNat_add, hstN,
                    Nat.mod_eq_of_lt (by unfold vkCad3dMaxSegs2d at hSgMax; omega)]
                have hk1 := vkCad3d_bv64_add1_toNat (x := k)
                  (by unfold vkCad3dMaxSegs2d at hSgMax; omega)
                let s := segs[lp.segStart + k.toNat]'hIdxLt
                obtain ⟨_, hsk64, hsl64, hx0R, hy0R, hx1R, hy1R, hcxR, hcyR, hrR, hccw64,
                  lsk, lsl, lx0, ly0, lx1, ly1, lcx, lcy, lr, lccw⟩ :=
                  hSgRo (lp.segStart + k.toNat) hIdxLt
                rw [← show sgPtr + (BitVec.ofNat 64 lp.segStart + k) * 80#64 =
                  sgPtr + BitVec.ofNat 64 (80 * (lp.segStart + k.toNat)) by
                    rw [vkCad3d_bv64_mul_off, hIdxBv]] at lsk lsl lx0 ly0 lx1 ly1 lcx lcy lr lccw
                have hskN := vkCad3d_bv64_ofNat_toNat hsk64
                have hslN := vkCad3d_bv64_ofNat_toNat hsl64
                have hccwN := vkCad3d_bv64_ofNat_toNat hccw64
                have hSkFail : ¬ (s.loopId = l.toNat ∧ s.kind ≤ vkCad3dSegCircle ∧ s.ccw ≤ 1 ∧
                    vkCad3dInCoord s.x0 ∧ vkCad3dInCoord s.y0 ∧ vkCad3dInCoord s.x1 ∧
                    vkCad3dInCoord s.y1 ∧ vkCad3dInCoord s.cx ∧ vkCad3dInCoord s.cy) →
                    Q (6#64, ()) m := fun hBad => hF6.val fun h => by
                  have hS := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.2.2.2.1 k.toNat hkLt
                  rw [lc_getD_eq hIdxLt] at hS
                  exact hBad ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
                    hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1⟩
                lc_l64 lsl
                · exact hSkFail fun h => hc (BitVec.eq_of_toNat_eq (by rw [hslN, h.1]))
                lc_l64 lsk
                · exact hSkFail fun h => by
                    have := h.2.1; unfold vkCad3dSegCircle at this; dsimp only [s] at this
                    rw [Nat.mod_eq_of_lt hsk64, h2N] at hc; omega
                lc_l64 lccw
                · exact hSkFail fun h => by
                    have := h.2.2.1; dsimp only [s] at this
                    rw [Nat.mod_eq_of_lt hccw64, h1N] at hc; omega
                lc_l64 lx0; · exact hSkFail fun h => (lc_coord_check s.x0 hx0R).mp hc h.2.2.2.1
                lc_l64 ly0; · exact hSkFail fun h => (lc_coord_check s.y0 hy0R).mp hc h.2.2.2.2.1
                lc_l64 lx1; · exact hSkFail fun h => (lc_coord_check s.x1 hx1R).mp hc h.2.2.2.2.2.1
                lc_l64 ly1
                · exact hSkFail fun h => (lc_coord_check s.y1 hy1R).mp hc h.2.2.2.2.2.2.1
                lc_l64 lcx
                · exact hSkFail fun h => (lc_coord_check s.cx hcxR).mp hc h.2.2.2.2.2.2.2.1
                lc_l64 lcy
                · exact hSkFail fun h => (lc_coord_check s.cy hcyR).mp hc h.2.2.2.2.2.2.2.2
                rename_i hLidEq hKndLe hCcwLe hx0O hy0O hx1O hy1O hcxO
                obtain ⟨hLidOk, hKndOk, hCcwOk, hx0C, hy0C, hx1C, hy1C, hcxC, hcyC⟩ :=
                  lc_seg_basic_ok hsk64 hsl64 hccw64 hx0R hy0R hx1R hy1R hcxR hcyR
                    hLidEq hKndLe hCcwLe hx0O hy0O hx1O hy1O hcxO hc
                apply wp_join_group (ts := [i64]) (P := fun (areaN, ()) ml => m = ml ∧
                  (s.kind = vkCad3dSegCircle → LcSegCircOk lp s) ∧
                  (s.kind ≠ vkCad3dSegCircle → LcSegNonCircOk segs lp k.toNat s) ∧
                  LcAreaInv segs lp (k.toNat + 1) areaN)
                · rintro _Jks ⟨_, ⟨⟩⟩ _ ⟨rfl, hCir, hNCir, hAreaN⟩; dsimp only [Blocks.get_here]
                  c0_hfast_nogrp; apply ihk _ _ (by dsimp only; omega); dsimp only; rw [hk1]
                  refine ⟨rfl, by omega, fun j hj => ?_, fun h0 => by omega, fun _ => hAreaN⟩
                  by_cases hje : j = k.toNat
                  · subst hje; unfold LcSegOk; rw [lc_getD_eq hIdxLt]
                    exact ⟨hLidOk, hKndOk, hCcwOk, hx0C, hy0C, hx1C, hy1C, hcxC, hcyC, hCir, hNCir⟩
                  · exact hSprev j (by omega)
                · intro _Jks hJks; lc_l64 lsk
                  · rename_i hSkEq
                    have hIsCir : s.kind = vkCad3dSegCircle := by
                      have := congrArg BitVec.toNat hSkEq; rw [hskN, h2N] at this; exact this
                    exact hF6.val fun h => by
                      have hS := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.2.2.2.1 k.toNat hkLt
                      rw [lc_getD_eq hIdxLt] at hS
                      exact hc (BitVec.eq_of_toNat_eq (by
                        rw [hcntN, (hS.2.2.2.2.2.2.2.2.2.1 hIsCir).1, h1N]))
                  · rename_i hSkEq
                    have hIsCir : s.kind = vkCad3dSegCircle := by
                      have := congrArg BitVec.toNat hSkEq; rw [hskN, h2N] at this; exact this
                    have hCntEq1 : lp.segCount = 1 := by
                      have := congrArg BitVec.toNat hc; rw [hcntN, h1N] at this; exact this
                    have hCirFail : ¬ LcSegCircOk lp s → Q (6#64, ()) m := fun hBad =>
                      hF6.val fun h => by
                        have hS := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.2.2.2.1 k.toNat hkLt
                        rw [lc_getD_eq hIdxLt] at hS; exact hBad (hS.2.2.2.2.2.2.2.2.2.1 hIsCir)
                    lc_l64 lr
                    · have hLe := (vkCad3d_bv64_sle_iff hrR h0R).mp hc
                      exact hCirFail fun h => by have := h.2.1; dsimp only [s] at hLe this; omega
                    lc_l64 lr
                    · have hGt := (vkCad3d_bv64_slt_iff h16kR hrR).mp hc
                      exact hCirFail fun h => by
                        have := h.2.2.1; unfold vkCad3dCoordBound at this
                        dsimp only [s] at hGt this; omega
                    rename_i hRpos0; obtain ⟨hRpos, hRle⟩ := lc_rad_pos_le hrR hRpos0 hc
                    lc_l64 lx0; lc_l64 lx1
                    · exact hCirFail fun h => hc (by rw [h.2.2.2.1])
                    lc_l64 ly0; lc_l64 ly1
                    · exact hCirFail fun h => hc (by rw [h.2.2.2.2.1])
                    rename_i hxEq0
                    have hxEq := (vkCad3d_bv64_ofInt_eq_iff hx0R hx1R).mp hxEq0
                    have hyEq := (vkCad3d_bv64_ofInt_eq_iff hy0R hy1R).mp hc
                    have hSqB := lc_seg_sq_bounds hx0C hy0C hx1C hy1C hcxC hcyC ⟨hRpos, hRle⟩
                    lc_l64 lx0; lc_l64 lcx; lc_l64 ly0; lc_l64 lcy; lc_l64 lr; lc_l64 lr
                    · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                        vkCad3d_bv64_ofInt_add] at hc
                      exact hCirFail fun h => hc (by rw [h.2.2.2.2.2])
                    simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                      vkCad3d_bv64_ofInt_add] at hc
                    have hRadEq := (vkCad3d_bv64_ofInt_eq_iff hSqB.1 hSqB.2.2).mp hc
                    have hS0 : segs.getD lp.segStart default = s := by
                      dsimp only [s]
                      rw [← lc_getD_eq hIdxLt, show k.toNat = 0 by omega, Nat.add_zero]
                    apply wp_join_group (ts := [i64]) (P := fun (aB, ()) ml =>
                      m = ml ∧ aB = BitVec.ofInt 64 (if s.ccw = 1 then 1 else -1))
                    · rintro _Jccw ⟨_, ⟨⟩⟩ _ ⟨rfl, hAb⟩; dsimp only [Blocks.get_here]
                      c0_hfast_nogrp
                      exact hJks _ _ ⟨rfl, fun _ => ⟨hCntEq1, hRpos, hRle, hxEq, hyEq, hRadEq⟩,
                        fun h => absurd hIsCir h,
                        by unfold LcAreaInv; simp only [hCntEq1, hS0, hIsCir, and_self, ↓reduceIte]
                           exact hAb⟩
                    · intro _Jccw hJccw; lc_l64 lccw
                      · exact hJccw _ _ ⟨rfl, by
                          simp only [show s.ccw = 1 by
                            have := congrArg BitVec.toNat hc; rw [hccwN, h1N] at this; exact this,
                            ↓reduceIte]; rfl⟩
                      · exact hJccw _ _ ⟨rfl, by
                          simp only [show s.ccw ≠ 1 from fun h1 =>
                            hc (BitVec.eq_of_toNat_eq (by rw [hccwN, h1, h1N])), ↓reduceIte]; rfl⟩
                  · rename_i hSkNe
                    have hNotCir : s.kind ≠ vkCad3dSegCircle := fun h2 =>
                      hSkNe (BitVec.eq_of_toNat_eq (by rw [hskN, h2, h2N]))
                    exact hF6.val fun h => by
                      have hS := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.2.2.2.1 k.toNat hkLt
                      rw [lc_getD_eq hIdxLt] at hS
                      have := (hS.2.2.2.2.2.2.2.2.2.2 hNotCir).1
                      rw [Nat.mod_eq_of_lt hcnt64, h2N] at hc; omega
                  · rename_i hSkNe
                    have hNotCir : s.kind ≠ vkCad3dSegCircle := fun h2 =>
                      hSkNe (BitVec.eq_of_toNat_eq (by rw [hskN, h2, h2N]))
                    have hCntGe2 : 2 ≤ lp.segCount := by
                      dsimp only [lp] at hcnt64 ⊢; rw [Nat.mod_eq_of_lt hcnt64, h2N] at hc; omega
                    have hNCirFail : ¬ LcSegNonCircOk segs lp k.toNat s → Q (6#64, ()) m :=
                      fun hBad => hF6.val fun h => by
                        have hS := (h.2.2.2.2.2.2.1 l.toNat hlLt).2.2.2.2.2.1 k.toNat hkLt
                        rw [lc_getD_eq hIdxLt] at hS; exact hBad (hS.2.2.2.2.2.2.2.2.2.2 hNotCir)
                    apply wp_join_group (ts := []) (P := fun () ml =>
                      m = ml ∧ (s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1))
                    · rintro _Jdg ⟨⟩ _ ⟨rfl, hNonDeg⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      let nkM := if k.toNat + 1 = lp.segCount then 0 else k.toNat + 1
                      have hSnLt : lp.segStart + nkM < segs.length := by
                        dsimp only [nkM]; split <;> omega
                      apply wp_join_group (ts := [i64]) (P := fun (nkBv, ()) ml =>
                        m = ml ∧ nkBv.toNat = nkM)
                      · rintro _Jnk ⟨nkBv, ⟨⟩⟩ _ ⟨rfl, hNkBv⟩; dsimp only [Blocks.get_here]
                        c0_hfast_nogrp
                        obtain ⟨_, _, _, hnx0R, hny0R, _, _, _, _, _, _, _, _, lnx0, lny0, _, _, _,
                          _, _, _⟩ := hSgRo (lp.segStart + nkM) hSnLt
                        have hSnBv : (BitVec.ofNat 64 lp.segStart + nkBv).toNat =
                            lp.segStart + nkM := by
                          rw [BitVec.toNat_add, hstN, hNkBv, Nat.mod_eq_of_lt (by
                            unfold vkCad3dMaxSegs2d at hSgMax; dsimp only [lp] at hCntFit ⊢; omega)]
                        rw [← show sgPtr + (BitVec.ofNat 64 lp.segStart + nkBv) * 80#64 =
                          sgPtr + BitVec.ofNat 64 (80 * (lp.segStart + nkM)) by
                            rw [vkCad3d_bv64_mul_off, hSnBv]] at lnx0 lny0
                        lc_l64 lx1; lc_l64 lnx0
                        · exact hNCirFail fun h => by
                            have h1 := h.2.2.1; dsimp only [nkM] at hSnLt
                            rw [lc_getD_eq hSnLt] at h1; exact hc (by rw [h1])
                        lc_l64 ly1; lc_l64 lny0
                        · exact hNCirFail fun h => by
                            have h1 := h.2.2.2.1; dsimp only [nkM] at hSnLt
                            rw [lc_getD_eq hSnLt] at h1; exact hc (by rw [h1])
                        rename_i hCx0
                        have hContX := (vkCad3d_bv64_ofInt_eq_iff hx1R hnx0R).mp hCx0
                        have hContY := (vkCad3d_bv64_ofInt_eq_iff hy1R hny0R).mp hc
                        apply wp_join_group (ts := []) (P := fun () ml =>
                          m = ml ∧ (s.kind = vkCad3dSegArc → LcSegArcOk s))
                        · rintro _Jarc ⟨⟩ _ ⟨rfl, hArcOk⟩; dsimp only [Blocks.get_here]
                          c0_hfast_nogrp; lc_l64 lx0; lc_l64 ly1; lc_l64 lx1; lc_l64 ly0
                          exact hJks _ _ ⟨rfl, fun h => absurd h hNotCir,
                            fun _ => ⟨hCntGe2, hNonDeg, by rw [lc_getD_eq hSnLt]; exact hContX,
                              by rw [lc_getD_eq hSnLt]; exact hContY, hArcOk⟩,
                            lc_shoelace_step hCntGe2 hIdxLt hx0C hy0C hx1C hy1C hA0 hAPos⟩
                        · intro _Jarc hJarc; lc_l64 lsk
                          · have hIsArc : s.kind = vkCad3dSegArc := by
                              have := congrArg BitVec.toNat hc; rw [hskN, h1N] at this; exact this
                            lc_l64 lr
                            · have hLe := (vkCad3d_bv64_sle_iff hrR h0R).mp hc
                              exact hNCirFail fun h => by
                                have := (h.2.2.2.2 hIsArc).1; dsimp only [s] at hLe this; omega
                            lc_l64 lr
                            · have hGt := (vkCad3d_bv64_slt_iff h16kR hrR).mp hc
                              exact hNCirFail fun h => by
                                have := (h.2.2.2.2 hIsArc).2.1; unfold vkCad3dCoordBound at this
                                dsimp only [s] at hGt this; omega
                            rename_i hArP0; obtain ⟨hArPos, hArLe⟩ := lc_rad_pos_le hrR hArP0 hc
                            have hSqB :=
                              lc_seg_sq_bounds hx0C hy0C hx1C hy1C hcxC hcyC ⟨hArPos, hArLe⟩
                            lc_l64 lx0; lc_l64 lcx; lc_l64 ly0; lc_l64 lcy; lc_l64 lx1; lc_l64 lcx
                            lc_l64 ly1; lc_l64 lcy; lc_l64 lr; lc_l64 lr
                            · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                                vkCad3d_bv64_ofInt_add] at hc
                              exact hNCirFail fun h => hc (by rw [(h.2.2.2.2 hIsArc).2.2.1])
                            · lc_l64 lr; lc_l64 lr
                              · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                                  vkCad3d_bv64_ofInt_add] at hc
                                exact hNCirFail fun h => hc (by rw [(h.2.2.2.2 hIsArc).2.2.2])
                              rename_i hEq0'
                              simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul,
                                vkCad3d_bv64_ofInt_add] at hEq0' hc
                              exact hJarc _ _ ⟨rfl, fun _ => ⟨hArPos, hArLe,
                                (vkCad3d_bv64_ofInt_eq_iff hSqB.1 hSqB.2.2).mp hEq0',
                                (vkCad3d_bv64_ofInt_eq_iff hSqB.2.1 hSqB.2.2).mp hc⟩⟩
                          · exact hJarc _ _ ⟨rfl, fun h =>
                              absurd (BitVec.eq_of_toNat_eq (by rw [hskN, h, h1N])) hc⟩
                      · intro _Jnk hJnk; c0_hfast_nogrp
                        · exact hJnk _ _ ⟨rfl, by dsimp only [nkM]; simp only [show k.toNat + 1 =
                            lp.segCount by have := congrArg BitVec.toNat hc
                                           rw [hk1, hcntN] at this; exact this, ↓reduceIte]; rfl⟩
                        · exact hJnk _ _ ⟨rfl, by dsimp only [nkM]; simp only [show k.toNat + 1 ≠
                            lp.segCount from fun hE => hc (BitVec.eq_of_toNat_eq (by
                              rw [hk1, hcntN]; exact hE)), ↓reduceIte]; exact hk1⟩
                    · intro _Jdg hJdg; c0_hfast_nogrp; lc_l64 lx0; lc_l64 lx1
                      · lc_l64 ly0; lc_l64 ly1
                        · rename_i hxE
                          exact hNCirFail fun h => h.2.1.elim
                            (fun hx => hx ((vkCad3d_bv64_ofInt_eq_iff hx0R hx1R).mp hxE))
                            (fun hy => hy ((vkCad3d_bv64_ofInt_eq_iff hy0R hy1R).mp hc))
                        · exact hJdg _ _ ⟨rfl, Or.inr fun hy => hc (by rw [hy])⟩
                      · exact hJdg _ _ ⟨rfl, Or.inl fun hx => hc (by rw [hx])⟩
              · have hkEq : k.toNat = lp.segCount := by
                  dsimp only [lp] at hcnt64 hkLe ⊢; rw [Nat.mod_eq_of_lt hcnt64] at hc; omega
                rw [hkEq] at hSprev hAPos
                have hAFin := lc_area_fin_ok hSgMax hCntFit (hAPos (by omega))
                have hNextCur : (cur + BitVec.ofNat 64 lp.segCount).toNat =
                    cur.toNat + lp.segCount := by
                  dsimp only [lp] at hcnt64 hStOk hCntFit ⊢
                  rw [BitVec.toNat_add, hcntN,
                    Nat.mod_eq_of_lt (by unfold vkCad3dMaxSegs2d at hSgMax; omega)]
                have hAreaFail : ¬ ((l.toNat = 0 → reqPosBv.toNat = 1 →
                      0 < vkCad3dLoop2dArea2 segs lp.segStart lp.segCount) ∧
                    (0 < l.toNat → reqPosBv.toNat = 1 →
                      vkCad3dLoop2dArea2 segs lp.segStart lp.segCount < 0)) →
                    Q (6#64, ()) m := fun hBad => hF6.val fun h => by
                  have hlH := h.2.2.2.2.2.2.1 l.toNat hlLt
                  exact hBad ⟨hlH.2.2.2.2.2.2.1, hlH.2.2.2.2.2.2.2⟩
                apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                  (l.toNat = 0 → reqPosBv.toNat = 1 →
                    0 < vkCad3dLoop2dArea2 segs lp.segStart lp.segCount))
                · rintro _Ja0 ⟨⟩ _ ⟨rfl, hA0Ok⟩; dsimp only [Blocks.get_here]
                  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                    (0 < l.toNat → reqPosBv.toNat = 1 →
                      vkCad3dLoop2dArea2 segs lp.segStart lp.segCount < 0))
                  · rintro _Ja1 ⟨⟩ _ ⟨rfl, hA1Ok⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    apply ih1 _ _ (by dsimp only; rw [hl1]; omega); dsimp only
                    rw [hl1, hNextCur, lc_foldl_segCount_step hlLt]
                    refine ⟨rfl, by omega, by dsimp only [lp] at hCurEq ⊢; omega,
                      by dsimp only [lp] at hStOk hCntFit ⊢; omega, fun j hj hjL => ?_⟩
                    by_cases hje : j = l.toNat
                    · subst hje
                      exact ⟨by rw [hStOk, hCurEq], hCntPos, hCntFit, hH0, hH1, hSprev, hA0Ok,
                        hA1Ok⟩
                    · exact hLpPrev j (by omega) hjL
                  · intro _Ja1 hJa1; c0_hfast_nogrp
                    · rename_i hlPos hReq1; rw [hAFin.1] at hc
                      have hGe := (vkCad3d_bv64_sle_iff h0R hAFin.2).mp hc
                      exact hAreaFail fun h => by have := h.2 (by omega) (by rw [hReq1]; rfl); omega
                    · rename_i _ _; rw [hAFin.1] at hc
                      exact hJa1 _ _ ⟨rfl, fun _ _ => Classical.byContradiction fun hGe =>
                        Bool.noConfusion
                          (((vkCad3d_bv64_sle_iff h0R hAFin.2).mpr (by omega)).symm.trans hc)⟩
                    · exact hJa1 _ _ ⟨rfl, fun _ h1 => absurd (BitVec.eq_of_toNat_eq (by omega)) hc⟩
                    · exact hJa1 _ _ ⟨rfl, fun hPos _ => by omega⟩
                · intro _Ja0 hJa0; c0_hfast_nogrp
                  · rename_i hl0 hReq1; rw [hAFin.1] at hc
                    have hLe := (vkCad3d_bv64_sle_iff hAFin.2 h0R).mp hc
                    exact hAreaFail fun h => by
                      have := h.1 (by rw [hl0]; rfl) (by rw [hReq1]; rfl); omega
                  · rename_i _ _; rw [hAFin.1] at hc
                    exact hJa0 _ _ ⟨rfl, fun _ _ => Classical.byContradiction fun hLe =>
                      Bool.noConfusion
                        (((vkCad3d_bv64_sle_iff hAFin.2 h0R).mpr (by omega)).symm.trans hc)⟩
                  · exact hJa0 _ _ ⟨rfl, fun _ h1 => absurd (BitVec.eq_of_toNat_eq (by omega)) hc⟩
                  · exact hJa0 _ _ ⟨rfl, fun h0 _ => absurd (BitVec.eq_of_toNat_eq (by omega)) hc⟩
          · intro _Jhl1 hJhl1; c0_hfast_nogrp
            · exact hFailHole fun h => hc (BitVec.eq_of_toNat_eq (by
                rw [hhlN, h.2 (by omega), h1N]))
            · exact hJhl1 _ _ ⟨rfl, fun _ => by
                have := congrArg BitVec.toNat hc; rw [hhlN, h1N] at this; exact this⟩
            · exact hJhl1 _ _ ⟨rfl, fun hPos => by omega⟩
        · intro _Jhl0 hJhl0; c0_hfast_nogrp
          · rename_i hl0
            exact hFailHole fun h => hc (BitVec.eq_of_toNat_eq (by
              rw [hhlN, h.1 (by rw [hl0]; rfl), h0N]))
          · exact hJhl0 _ _ ⟨rfl, fun _ => by
              have := congrArg BitVec.toNat hc; rw [hhlN, h0N] at this; exact this⟩
          · exact hJhl0 _ _ ⟨rfl, fun h0 => absurd (BitVec.eq_of_toNat_eq (by omega)) hc⟩
      · rename_i hLdone; have hlEq : l.toNat = loops.length := by omega
        rw [hlEq, List.take_length] at hCurEq
        exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
          rw [hCurEq, hnSg]; exact h.2.2.2.2.2.1))
      · rename_i hLdone; have hlEq : l.toNat = loops.length := by omega
        rw [hlEq, List.take_length] at hCurEq
        have hTot : loops.foldl (fun a x => a + x.segCount) 0 = segs.length := by
          have := congrArg BitVec.toNat hc; rw [hCurEq, hnSg] at this; exact this
        have hLpAll : ∀ (j : Nat) (hj : j < loops.length),
            LcLoopOk loops segs reqPosBv.toNat j hj := fun j hj => hLpPrev j (by omega) hj
        exact lc_loop2_wp hPair hnLp hnSg hReqOk hLpPos hLpMax hSgPos hSgMax hTot hLpAll
          hLpRo hSgRo hHold

#assert_std3 vkCad3d_check_2d_loop_simple_wp

end LeanQbe.T.Examples.BRep.Proofs
