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
# FrameCalc V2.10 Gap-4a 2D Loop Simplicity WP Proofs (`21`–`22`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DLoopWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
21. `vkCad3d_seg2d_pair_ok_wp`
22. `vkCad3d_check_2d_loop_simple_wp`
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

local macro "lp_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "lp_mm " h1:term:max h0:term:max l1:term:max l0:term:max hj:term:max : tactic =>
  `(tactic| (
    c0_hfast_nogrp
    focus (
      rename_i hc; have hLt := (vkCad3d_bv64_slt_iff $h1 $h0).mp hc; lp_l64 $l1; lp_l64 $l0
      exact $hj _ _ ⟨rfl, by rw [Int.min_eq_right (by omega)], by rw [Int.max_eq_left (by omega)]⟩)
    focus (
      rename_i hc; have hGe := vkCad3d_bv64_slt_false $h1 $h0 hc
      exact $hj _ _ ⟨rfl, by rw [Int.min_eq_left (by omega)],
        by rw [Int.max_eq_right (by omega)]⟩)))

/-! ## 1. `i64` Range & Boolean Helpers for `21`–`22` -/

private theorem lp_bool_false_of_not {b : Bool} (h : b = true → False) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem lp_prod32k {x y : Int} (hx : -32768 ≤ x ∧ x ≤ 32768)
    (hy : -32768 ≤ y ∧ y ≤ 32768) :
    -1073741824 ≤ x * y ∧ x * y ≤ 1073741824 :=
  vkCad3d_surf_prod_bound (A := 32768) (B := 32768) hx hy

private theorem lp_line_bounds {a b : VkCad3dSeg2DModel}
    (hax0 : vkCad3dInCoord a.x0) (hay0 : vkCad3dInCoord a.y0)
    (hax1 : vkCad3dInCoord a.x1) (hay1 : vkCad3dInCoord a.y1)
    (hbx0 : vkCad3dInCoord b.x0) (hby0 : vkCad3dInCoord b.y0)
    (hbx1 : vkCad3dInCoord b.x1) (hby1 : vkCad3dInCoord b.y1) :
    let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
    let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
    let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
    let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
    let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
    let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
    vkCad3dInI64 o1 ∧ vkCad3dInI64 o2 ∧ vkCad3dInI64 o3 ∧ vkCad3dInI64 o4 ∧
    vkCad3dInI64 (adx * bdx + ady * bdy) := by
  unfold vkCad3dInCoord vkCad3dCoordBound at *
  have := lp_prod32k (x := a.x1 - a.x0) (y := b.y0 - a.y0) (by omega) (by omega)
  have := lp_prod32k (x := a.y1 - a.y0) (y := b.x0 - a.x0) (by omega) (by omega)
  have := lp_prod32k (x := a.x1 - a.x0) (y := b.y1 - a.y0) (by omega) (by omega)
  have := lp_prod32k (x := a.y1 - a.y0) (y := b.x1 - a.x0) (by omega) (by omega)
  have := lp_prod32k (x := b.x1 - b.x0) (y := a.y0 - b.y0) (by omega) (by omega)
  have := lp_prod32k (x := b.y1 - b.y0) (y := a.x0 - b.x0) (by omega) (by omega)
  have := lp_prod32k (x := b.x1 - b.x0) (y := a.y1 - b.y0) (by omega) (by omega)
  have := lp_prod32k (x := b.y1 - b.y0) (y := a.x1 - b.x0) (by omega) (by omega)
  have := lp_prod32k (x := a.x1 - a.x0) (y := b.x1 - b.x0) (by omega) (by omega)
  have := lp_prod32k (x := a.y1 - a.y0) (y := b.y1 - b.y0) (by omega) (by omega)
  unfold vkCad3dInI64; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem lp_la_bounds {ln ac : VkCad3dSeg2DModel}
    (hx0 : vkCad3dInCoord ln.x0) (hy0 : vkCad3dInCoord ln.y0)
    (hx1 : vkCad3dInCoord ln.x1) (hy1 : vkCad3dInCoord ln.y1)
    (hcx : vkCad3dInCoord ac.cx) (hcy : vkCad3dInCoord ac.cy)
    (hr : 0 < ac.r ∧ ac.r ≤ vkCad3dCoordBound) :
    let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
    let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
    let aq := dx * dx + dy * dy
    let bq := fx * dx + fy * dy
    let cq := fx * fx + fy * fy - ac.r * ac.r
    vkCad3dInI64 aq ∧ vkCad3dInI64 bq ∧ vkCad3dInI64 cq ∧
    vkCad3dInI64 (aq + 2 * bq + cq) ∧ vkCad3dInI64 (-bq) ∧
    vkCad3dInI64 (-(2 * bq)) ∧ vkCad3dInI64 (aq + bq) ∧ vkCad3dInI64 (aq + 2 * bq) := by
  unfold vkCad3dInCoord vkCad3dCoordBound at *
  have := lp_prod32k (x := ln.x1 - ln.x0) (y := ln.x1 - ln.x0) (by omega) (by omega)
  have := lp_prod32k (x := ln.y1 - ln.y0) (y := ln.y1 - ln.y0) (by omega) (by omega)
  have := lp_prod32k (x := ln.x0 - ac.cx) (y := ln.x1 - ln.x0) (by omega) (by omega)
  have := lp_prod32k (x := ln.y0 - ac.cy) (y := ln.y1 - ln.y0) (by omega) (by omega)
  have := lp_prod32k (x := ln.x0 - ac.cx) (y := ln.x0 - ac.cx) (by omega) (by omega)
  have := lp_prod32k (x := ln.y0 - ac.cy) (y := ln.y0 - ac.cy) (by omega) (by omega)
  have := lp_prod32k (x := ac.r) (y := ac.r) (by omega) (by omega)
  unfold vkCad3dInI64
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem lp_aa_bounds {a b : VkCad3dSeg2DModel}
    (hacx : vkCad3dInCoord a.cx) (hacy : vkCad3dInCoord a.cy)
    (hbcx : vkCad3dInCoord b.cx) (hbcy : vkCad3dInCoord b.cy)
    (har : 0 < a.r ∧ a.r ≤ vkCad3dCoordBound) (hbr : 0 < b.r ∧ b.r ≤ vkCad3dCoordBound) :
    let dx := b.cx - a.cx; let dy := b.cy - a.cy
    let d2 := dx * dx + dy * dy
    let rs := a.r + b.r; let rd := a.r - b.r
    vkCad3dInI64 d2 ∧ vkCad3dInI64 (rs * rs) ∧ vkCad3dInI64 (rd * rd) := by
  unfold vkCad3dInCoord vkCad3dCoordBound at *
  have := lp_prod32k (x := b.cx - a.cx) (y := b.cx - a.cx) (by omega) (by omega)
  have := lp_prod32k (x := b.cy - a.cy) (y := b.cy - a.cy) (by omega) (by omega)
  have := lp_prod32k (x := a.r + b.r) (y := a.r + b.r) (by omega) (by omega)
  have := lp_prod32k (x := a.r - b.r) (y := a.r - b.r) (by omega) (by omega)
  unfold vkCad3dInI64; exact ⟨by omega, by omega, by omega⟩

private theorem lp_bv_neg_mul2 (x : Int) :
    (0 : BitVec 64) - 2 * BitVec.ofInt 64 x = BitVec.ofInt 64 (-(2 * x)) := by
  rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
    vkCad3d_bv64_neg_ofInt]

private theorem lp_sle_false {x y : Int} (hx : vkCad3dInI64 x) (hy : vkCad3dInI64 y)
    (hc : BitVec.sle (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) = false) : ¬ x ≤ y :=
  mt (vkCad3d_bv64_sle_iff hx hy).mpr (by rw [hc]; decide)

private theorem lp_mnI {u v : Int} (hu : vkCad3dInI64 u) (hv : vkCad3dInI64 v) :
    vkCad3dInI64 (min u v) ∧ vkCad3dInI64 (max u v) := by
  unfold vkCad3dInI64 at *; exact ⟨by omega, by omega⟩

private theorem lp_la_bv_eqs (ln ac : VkCad3dSeg2DModel) :
    let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
    let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
    let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
    let cq := fx * fx + fy * fy - ac.r * ac.r
    (BitVec.ofInt 64 ln.x1 - BitVec.ofInt 64 ln.x0) *
      (BitVec.ofInt 64 ln.x1 - BitVec.ofInt 64 ln.x0) +
      (BitVec.ofInt 64 ln.y1 - BitVec.ofInt 64 ln.y0) *
      (BitVec.ofInt 64 ln.y1 - BitVec.ofInt 64 ln.y0) = BitVec.ofInt 64 aq ∧
    (BitVec.ofInt 64 ln.x0 - BitVec.ofInt 64 ac.cx) *
      (BitVec.ofInt 64 ln.x1 - BitVec.ofInt 64 ln.x0) +
      (BitVec.ofInt 64 ln.y0 - BitVec.ofInt 64 ac.cy) *
      (BitVec.ofInt 64 ln.y1 - BitVec.ofInt 64 ln.y0) = BitVec.ofInt 64 bq ∧
    (BitVec.ofInt 64 ln.x0 - BitVec.ofInt 64 ac.cx) *
      (BitVec.ofInt 64 ln.x0 - BitVec.ofInt 64 ac.cx) +
      (BitVec.ofInt 64 ln.y0 - BitVec.ofInt 64 ac.cy) *
      (BitVec.ofInt 64 ln.y0 - BitVec.ofInt 64 ac.cy) -
      BitVec.ofInt 64 ac.r * BitVec.ofInt 64 ac.r = BitVec.ofInt 64 cq ∧
    BitVec.ofInt 64 aq + 2 * BitVec.ofInt 64 bq + BitVec.ofInt 64 cq =
      BitVec.ofInt 64 (aq + 2 * bq + cq) := by
  refine ⟨by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add],
    by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add],
    by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add],
    by rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
         vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_add]⟩

private theorem lp_la_unfold {a b : VkCad3dSeg2DModel} {adjB twoB : Bool}
    (hLLf : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = false)
    (hOneLt : ((a.kind == vkCad3dSegLine) || (b.kind == vkCad3dSegLine)) = true) :
    let ln := if b.kind == vkCad3dSegLine then b else a
    let ac := if b.kind == vkCad3dSegLine then a else b
    let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
    let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
    let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
    let cq := fx * fx + fy * fy - ac.r * ac.r; let f1 := aq + 2 * bq + cq
    vkCad3dSeg2dPairOk a b adjB twoB =
      (if bq * bq < aq * cq then true
       else if decide (cq < 0) && decide (f1 < 0) then true
       else if !adjB then
         if (decide (cq ≤ 0) && decide (0 ≤ f1) || decide (0 ≤ cq) && decide (f1 ≤ 0) ||
             decide (0 < cq) && decide (0 < f1) && decide (bq < 0) && decide (-bq < aq))
         then false else true
       else if twoB then true
       else if (cq == 0) && (f1 == 0) then false
       else if cq == 0 then !(decide (bq < 0 ∧ -2 * bq ≤ aq))
       else if f1 == 0 then !(decide (aq + bq > 0 ∧ aq + 2 * bq ≤ 0))
       else false) := by
  unfold vkCad3dSeg2dPairOk; simp only [hLLf, hOneLt, Bool.false_eq_true, ↓reduceIte]

private theorem lp_la_nonadj_eval {a b : VkCad3dSeg2DModel} {twoB : Bool}
    (hLLf : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = false)
    (hOneLt : ((a.kind == vkCad3dSegLine) || (b.kind == vkCad3dSegLine)) = true)
    (hGe : let ln := if b.kind == vkCad3dSegLine then b else a
           let ac := if b.kind == vkCad3dSegLine then a else b
           let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
           let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
           ¬ ((fx * dx + fy * dy) * (fx * dx + fy * dy) <
              (dx * dx + dy * dy) * (fx * fx + fy * fy - ac.r * ac.r)))
    (hNotNeg : let ln := if b.kind == vkCad3dSegLine then b else a
               let ac := if b.kind == vkCad3dSegLine then a else b
               let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
               let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
               let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
               let cq := fx * fx + fy * fy - ac.r * ac.r
               ¬ (cq < 0 ∧ aq + 2 * bq + cq < 0)) :
    let ln := if b.kind == vkCad3dSegLine then b else a
    let ac := if b.kind == vkCad3dSegLine then a else b
    let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
    let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
    let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
    let cq := fx * fx + fy * fy - ac.r * ac.r; let f1 := aq + 2 * bq + cq
    (((cq ≤ 0 ∧ 0 ≤ f1) ∨ (0 ≤ cq ∧ f1 ≤ 0) ∨ (0 < cq ∧ 0 < f1 ∧ bq < 0 ∧ -bq < aq)) →
      vkCad3dSeg2dPairOk a b false twoB = false) ∧
    (¬ ((cq ≤ 0 ∧ 0 ≤ f1) ∨ (0 ≤ cq ∧ f1 ≤ 0) ∨ (0 < cq ∧ 0 < f1 ∧ bq < 0 ∧ -bq < aq)) →
      vkCad3dSeg2dPairOk a b false twoB = true) := by
  let ln := if b.kind == vkCad3dSegLine then b else a
  let ac := if b.kind == vkCad3dSegLine then a else b
  let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
  let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
  let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
  let cq := fx * fx + fy * fy - ac.r * ac.r; let f1 := aq + 2 * bq + cq
  have hU := lp_la_unfold (adjB := false) (twoB := twoB) hLLf hOneLt
  have hNegF : (decide (cq < 0) && decide (f1 < 0)) = false :=
    lp_bool_false_of_not fun hT => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact hNotNeg hT
  dsimp only [ln, ac, dx, dy, fx, fy, aq, bq, cq, f1] at hU hNegF hGe ⊢
  rw [hU]; simp only [hGe, hNegF, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => by
      have hT : (decide (cq ≤ 0) && decide (0 ≤ f1) || decide (0 ≤ cq) && decide (f1 ≤ 0) ||
          decide (0 < cq) && decide (0 < f1) && decide (bq < 0) && decide (-bq < aq)) = true := by
        dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;> simp_all
      dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hT
      simp only [hT, ↓reduceIte],
    fun h => by
      have hF : (decide (cq ≤ 0) && decide (0 ≤ f1) || decide (0 ≤ cq) && decide (f1 ≤ 0) ||
          decide (0 < cq) && decide (0 < f1) && decide (bq < 0) && decide (-bq < aq)) = false :=
        lp_bool_false_of_not fun hT => by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT
          dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hT h
          exact h (by rcases hT with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                      · exact Or.inl ⟨h1, h2⟩
                      · exact Or.inr (Or.inl ⟨h1, h2⟩)
                      · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
      dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hF
      simp only [hF, Bool.false_eq_true, ↓reduceIte]⟩

private theorem lp_aa_bv_eqs (a b : VkCad3dSeg2DModel) :
    let dx := b.cx - a.cx; let dy := b.cy - a.cy
    let d2 := dx * dx + dy * dy; let rs := a.r + b.r; let rd := a.r - b.r
    (BitVec.ofInt 64 b.cx - BitVec.ofInt 64 a.cx) *
      (BitVec.ofInt 64 b.cx - BitVec.ofInt 64 a.cx) +
      (BitVec.ofInt 64 b.cy - BitVec.ofInt 64 a.cy) *
      (BitVec.ofInt 64 b.cy - BitVec.ofInt 64 a.cy) = BitVec.ofInt 64 d2 ∧
    (BitVec.ofInt 64 a.r + BitVec.ofInt 64 b.r) *
      (BitVec.ofInt 64 a.r + BitVec.ofInt 64 b.r) = BitVec.ofInt 64 (rs * rs) ∧
    (BitVec.ofInt 64 a.r - BitVec.ofInt 64 b.r) *
      (BitVec.ofInt 64 a.r - BitVec.ofInt 64 b.r) = BitVec.ofInt 64 (rd * rd) :=
  ⟨by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add],
   by simp only [vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul],
   by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul]⟩

private theorem lp_aa_adj_eval {a b : VkCad3dSeg2DModel} {twoB : Bool}
    (hLLf : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = false)
    (hOneLf : ((a.kind == vkCad3dSegLine) || (b.kind == vkCad3dSegLine)) = false)
    (hD2Le : ¬ ((a.r + b.r) * (a.r + b.r) <
      (b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy)))
    (hD2Ge : ¬ ((b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy) <
      (a.r - b.r) * (a.r - b.r))) :
    let d2 := (b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy)
    let rs := a.r + b.r; let rd := a.r - b.r
    vkCad3dSeg2dPairOk a b false twoB = false ∧
    (((0 < d2 ∧ (d2 = rs * rs ∨ d2 = rd * rd ∨ twoB = true)) ∨
      (d2 = 0 ∧ twoB = true ∧ a.ccw = b.ccw)) → vkCad3dSeg2dPairOk a b true twoB = true) ∧
    (¬ ((0 < d2 ∧ (d2 = rs * rs ∨ d2 = rd * rd ∨ twoB = true)) ∨
        (d2 = 0 ∧ twoB = true ∧ a.ccw = b.ccw)) → vkCad3dSeg2dPairOk a b true twoB = false) := by
  let d2 := (b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy)
  let rs := a.r + b.r; let rd := a.r - b.r
  have hSepF : (decide (d2 > rs * rs) || decide (d2 < rd * rd)) = false := by
    dsimp only [d2, rs, rd]; simp; omega
  have hU : ∀ adjB, vkCad3dSeg2dPairOk a b adjB twoB =
      if adjB then
        if (decide (d2 > 0) && ((d2 == rs * rs) || (d2 == rd * rd) || twoB)) ||
           ((d2 == 0) && twoB && (a.ccw == b.ccw)) then true else false
      else false := fun adjB => by
    unfold vkCad3dSeg2dPairOk; simp only [hLLf, hOneLf, Bool.false_eq_true, ↓reduceIte]
    change (if decide (d2 > rs * rs) || decide (d2 < rd * rd) then true else _) = _
    simp only [hSepF, Bool.false_eq_true, ↓reduceIte]; rfl
  refine ⟨by rw [hU false]; rfl, fun h => by
      rw [hU true]; simp only [↓reduceIte]
      have hT : (decide (d2 > 0) && ((d2 == rs * rs) || (d2 == rd * rd) || twoB) ||
          (d2 == 0) && twoB && (a.ccw == b.ccw)) = true := by
        dsimp only [d2, rs, rd] at h ⊢
        rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2, h3⟩
        · rw [decide_eq_true h1, h2, beq_self_eq_true]; rfl
        · rw [decide_eq_true h1, h2, beq_self_eq_true]; simp
        · rw [decide_eq_true h1, h2]; simp
        · simp [h1, h2, h3]
      simp only [hT, ↓reduceIte],
    fun h => by
      rw [hU true]; simp only [↓reduceIte]
      have hF : (decide (d2 > 0) && ((d2 == rs * rs) || (d2 == rd * rd) || twoB) ||
          (d2 == 0) && twoB && (a.ccw == b.ccw)) = false := lp_bool_false_of_not fun hT => by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
        exact h (by rcases hT with ⟨h1, (h2 | h2) | h2⟩ | ⟨⟨h1, h2⟩, h3⟩
                    · exact Or.inl ⟨h1, Or.inl h2⟩
                    · exact Or.inl ⟨h1, Or.inr (Or.inl h2)⟩
                    · exact Or.inl ⟨h1, Or.inr (Or.inr h2)⟩
                    · exact Or.inr ⟨h1, h2, h3⟩)
      simp only [hF, Bool.false_eq_true, ↓reduceIte]⟩

private theorem lp_ll_bv_eqs (a b : VkCad3dSeg2DModel) :
    let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
    let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
    let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
    let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
    let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
    let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
    let i := BitVec.ofInt 64
    (i a.x1 - i a.x0) * (i b.y0 - i a.y0) - (i a.y1 - i a.y0) * (i b.x0 - i a.x0) = i o1 ∧
    (i a.x1 - i a.x0) * (i b.y1 - i a.y0) - (i a.y1 - i a.y0) * (i b.x1 - i a.x0) = i o2 ∧
    (i b.x1 - i b.x0) * (i a.y0 - i b.y0) - (i b.y1 - i b.y0) * (i a.x0 - i b.x0) = i o3 ∧
    (i b.x1 - i b.x0) * (i a.y1 - i b.y0) - (i b.y1 - i b.y0) * (i a.x1 - i b.x0) = i o4 ∧
    (i a.x1 - i a.x0) * (i b.x1 - i b.x0) + (i a.y1 - i a.y0) * (i b.y1 - i b.y0) =
      i (adx * bdx + ady * bdy) :=
  ⟨by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul],
   by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul],
   by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul],
   by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul],
   by simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]⟩

private theorem lp_cmp_mul128_res (bq aq cq : Int) :
    (BitVec.slt (BitVec.ofInt 64 (vkCad3dCmpMul128 bq bq aq cq)) 0 = true → bq * bq < aq * cq) ∧
    (BitVec.slt (BitVec.ofInt 64 (vkCad3dCmpMul128 bq bq aq cq)) 0 = false →
      ¬ (bq * bq < aq * cq)) := by
  have hCmpR : vkCad3dInI64 (vkCad3dCmpMul128 bq bq aq cq) := by
    unfold vkCad3dCmpMul128 vkCad3dIntSign vkCad3dInI64; split <;> (try split) <;> omega
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  refine ⟨fun hc => by
      have h1 := (vkCad3d_bv64_slt_iff hCmpR h0R).mp hc
      unfold vkCad3dCmpMul128 vkCad3dIntSign at h1; split at h1 <;> (try split at h1) <;> omega,
    fun hc => by
      have h1 := vkCad3d_bv64_slt_false hCmpR h0R hc
      unfold vkCad3dCmpMul128 vkCad3dIntSign at h1; split at h1 <;> (try split at h1) <;> omega⟩

private theorem lp_la_adj_cases {aq bq cq f1 : Int} {res : Bool}
    (hLA : res =
      (if cq == 0 then !(decide (bq < 0 ∧ -2 * bq ≤ aq))
       else if f1 == 0 then !(decide (aq + bq > 0 ∧ aq + 2 * bq ≤ 0)) else false))
    (haq : vkCad3dInI64 aq) (hbq : vkCad3dInI64 bq) (hcq : vkCad3dInI64 cq)
    (hf1 : vkCad3dInI64 f1) (h2b : vkCad3dInI64 (-(2 * bq)))
    (hab : vkCad3dInI64 (aq + bq)) (ha2b : vkCad3dInI64 (aq + 2 * bq)) :
    (BitVec.ofInt 64 cq = 0 → BitVec.slt (BitVec.ofInt 64 bq) 0 = true →
      BitVec.sle ((0 : BitVec 64) - 2 * BitVec.ofInt 64 bq) (BitVec.ofInt 64 aq) = true →
      res = false) ∧
    (BitVec.ofInt 64 cq = 0 →
      BitVec.sle ((0 : BitVec 64) - 2 * BitVec.ofInt 64 bq) (BitVec.ofInt 64 aq) = false →
      res = true) ∧
    (BitVec.ofInt 64 cq = 0 → BitVec.slt (BitVec.ofInt 64 bq) 0 = false → res = true) ∧
    (BitVec.ofInt 64 cq ≠ 0 → BitVec.ofInt 64 f1 = 0 →
      BitVec.slt 0 (BitVec.ofInt 64 aq + BitVec.ofInt 64 bq) = true →
      BitVec.sle (BitVec.ofInt 64 aq + 2 * BitVec.ofInt 64 bq) 0 = true → res = false) ∧
    (BitVec.ofInt 64 cq ≠ 0 → BitVec.ofInt 64 f1 = 0 →
      BitVec.sle (BitVec.ofInt 64 aq + 2 * BitVec.ofInt 64 bq) 0 = false → res = true) ∧
    (BitVec.ofInt 64 cq ≠ 0 → BitVec.ofInt 64 f1 = 0 →
      BitVec.slt 0 (BitVec.ofInt 64 aq + BitVec.ofInt 64 bq) = false → res = true) ∧
    (BitVec.ofInt 64 cq ≠ 0 → BitVec.ofInt 64 f1 ≠ 0 → res = false) := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have h2eq : BitVec.ofInt 64 aq + 2 * BitVec.ofInt 64 bq = BitVec.ofInt 64 (aq + 2 * bq) := by
    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
      vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
  refine ⟨fun h1 h2 h3 => by
      have hCq0 := (vkCad3d_bv64_ofInt_eq_iff hcq h0R).mp h1
      rw [lp_bv_neg_mul2] at h3
      have a1 := (vkCad3d_bv64_slt_iff hbq h0R).mp h2
      have a2 := (vkCad3d_bv64_sle_iff h2b haq).mp h3
      rw [hLA]; simp only [hCq0, beq_self_eq_true, ↓reduceIte]
      rw [decide_eq_true (show bq < 0 ∧ -2 * bq ≤ aq by omega)]; rfl,
    fun h1 h3 => by
      have hCq0 := (vkCad3d_bv64_ofInt_eq_iff hcq h0R).mp h1
      rw [lp_bv_neg_mul2] at h3
      have hOk : ¬ (bq < 0 ∧ -2 * bq ≤ aq) := fun ⟨_, a2⟩ => lp_sle_false h2b haq h3 (by omega)
      rw [hLA]; simp only [hCq0, beq_self_eq_true, ↓reduceIte]; rw [decide_eq_false hOk]; rfl,
    fun h1 h2 => by
      have hCq0 := (vkCad3d_bv64_ofInt_eq_iff hcq h0R).mp h1
      have hOk : ¬ (bq < 0 ∧ -2 * bq ≤ aq) := fun ⟨a1, _⟩ => vkCad3d_bv64_slt_false hbq h0R h2 a1
      rw [hLA]; simp only [hCq0, beq_self_eq_true, ↓reduceIte]; rw [decide_eq_false hOk]; rfl,
    fun h1 h2 h3 h4 => by
      have hCqNe : cq ≠ 0 := fun h0 => h1 ((vkCad3d_bv64_ofInt_eq_iff hcq h0R).mpr h0)
      have hF10 := (vkCad3d_bv64_ofInt_eq_iff hf1 h0R).mp h2
      rw [vkCad3d_bv64_ofInt_add] at h3; rw [h2eq] at h4
      rw [hLA]; simp only [hCqNe, hF10, beq_iff_eq, ↓reduceIte]
      rw [decide_eq_true ⟨(vkCad3d_bv64_slt_iff h0R hab).mp h3,
        (vkCad3d_bv64_sle_iff ha2b h0R).mp h4⟩]; rfl,
    fun h1 h2 h4 => by
      have hCqNe : cq ≠ 0 := fun h0 => h1 ((vkCad3d_bv64_ofInt_eq_iff hcq h0R).mpr h0)
      have hF10 := (vkCad3d_bv64_ofInt_eq_iff hf1 h0R).mp h2
      rw [h2eq] at h4
      have hOk : ¬ (0 < aq + bq ∧ aq + 2 * bq ≤ 0) := fun ⟨_, a2⟩ => lp_sle_false ha2b h0R h4 a2
      rw [hLA]; simp only [hCqNe, hF10, beq_iff_eq, ↓reduceIte]; rw [decide_eq_false hOk]; rfl,
    fun h1 h2 h3 => by
      have hCqNe : cq ≠ 0 := fun h0 => h1 ((vkCad3d_bv64_ofInt_eq_iff hcq h0R).mpr h0)
      have hF10 := (vkCad3d_bv64_ofInt_eq_iff hf1 h0R).mp h2
      rw [vkCad3d_bv64_ofInt_add] at h3
      have hOk : ¬ (0 < aq + bq ∧ aq + 2 * bq ≤ 0) :=
        fun ⟨a1, _⟩ => vkCad3d_bv64_slt_false h0R hab h3 a1
      rw [hLA]; simp only [hCqNe, hF10, beq_iff_eq, ↓reduceIte]; rw [decide_eq_false hOk]; rfl,
    fun h1 h2 => by
      have hCqNe : cq ≠ 0 := fun h0 => h1 ((vkCad3d_bv64_ofInt_eq_iff hcq h0R).mpr h0)
      have hF1Ne : f1 ≠ 0 := fun h0 => h2 ((vkCad3d_bv64_ofInt_eq_iff hf1 h0R).mpr h0)
      rw [hLA]; simp only [hCqNe, hF1Ne, beq_iff_eq, ↓reduceIte]⟩

private theorem lp_ll_ep_eval {a b : VkCad3dSeg2DModel} {twoB : Bool}
    (hLLt : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = true)
    (hNoCr : let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
             let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
             let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
             let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
             let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
             let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
             ¬ ((o1 < 0 ∧ 0 < o2 ∨ 0 < o1 ∧ o2 < 0) ∧ (o3 < 0 ∧ 0 < o4 ∨ 0 < o3 ∧ o4 < 0)))
    (hNotCol : let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
               ¬ (adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0) = 0 ∧
                  adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0) = 0)) :
    let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
    let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
    let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
    let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
    let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
    let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
    let ep1 := o1 = 0 ∧ min a.x0 a.x1 ≤ b.x0 ∧ b.x0 ≤ max a.x0 a.x1 ∧
      min a.y0 a.y1 ≤ b.y0 ∧ b.y0 ≤ max a.y0 a.y1
    let ep2 := o2 = 0 ∧ min a.x0 a.x1 ≤ b.x1 ∧ b.x1 ≤ max a.x0 a.x1 ∧
      min a.y0 a.y1 ≤ b.y1 ∧ b.y1 ≤ max a.y0 a.y1
    let ep3 := o3 = 0 ∧ min b.x0 b.x1 ≤ a.x0 ∧ a.x0 ≤ max b.x0 b.x1 ∧
      min b.y0 b.y1 ≤ a.y0 ∧ a.y0 ≤ max b.y0 b.y1
    let ep4 := o4 = 0 ∧ min b.x0 b.x1 ≤ a.x1 ∧ a.x1 ≤ max b.x0 b.x1 ∧
      min b.y0 b.y1 ≤ a.y1 ∧ a.y1 ≤ max b.y0 b.y1
    vkCad3dSeg2dPairOk a b true twoB = true ∧
    ((ep1 ∨ ep2 ∨ ep3 ∨ ep4) → vkCad3dSeg2dPairOk a b false twoB = false) ∧
    (¬ ep1 → ¬ ep2 → ¬ ep3 → ¬ ep4 → vkCad3dSeg2dPairOk a b false twoB = true) := by
  let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
  let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
  let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
  let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
  let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
  let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
  have hCrF : ((decide (o1 < 0) && decide (o2 > 0) || decide (o1 > 0) && decide (o2 < 0)) &&
      (decide (o3 < 0) && decide (o4 > 0) || decide (o3 > 0) && decide (o4 < 0))) = false :=
    lp_bool_false_of_not fun hT => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hT; exact hNoCr hT
  have hColF : ((o1 == 0) && (o2 == 0)) = false := by
    dsimp only [o1, o2, adx, ady] at hNotCol ⊢
    by_cases h1 : (a.x1 - a.x0) * (b.y0 - a.y0) - (a.y1 - a.y0) * (b.x0 - a.x0) = 0 <;>
    by_cases h2 : (a.x1 - a.x0) * (b.y1 - a.y0) - (a.y1 - a.y0) * (b.x1 - a.x0) = 0 <;> simp_all
  have hU : ∀ adjB, vkCad3dSeg2dPairOk a b adjB twoB = if adjB then true else
      if ((o1 == 0) && decide (min a.x0 a.x1 ≤ b.x0) && decide (b.x0 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y0) && decide (b.y0 ≤ max a.y0 a.y1)) ||
         ((o2 == 0) && decide (min a.x0 a.x1 ≤ b.x1) && decide (b.x1 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y1) && decide (b.y1 ≤ max a.y0 a.y1)) ||
         ((o3 == 0) && decide (min b.x0 b.x1 ≤ a.x0) && decide (a.x0 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y0) && decide (a.y0 ≤ max b.y0 b.y1)) ||
         ((o4 == 0) && decide (min b.x0 b.x1 ≤ a.x1) && decide (a.x1 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y1) && decide (a.y1 ≤ max b.y0 b.y1))
      then false else true := fun adjB => by
    unfold vkCad3dSeg2dPairOk; simp only [hLLt, ↓reduceIte]
    change (if ((decide (o1 < 0) && decide (o2 > 0)) || (decide (o1 > 0) && decide (o2 < 0))) &&
               ((decide (o3 < 0) && decide (o4 > 0)) || (decide (o3 > 0) && decide (o4 < 0)))
            then false else if (o1 == 0) && (o2 == 0) then _ else _) = _
    simp only [hCrF, hColF, Bool.false_eq_true, ↓reduceIte]; rfl
  refine ⟨by rw [hU true]; rfl, fun h => by
      rw [hU false]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hT : (((o1 == 0) && decide (min a.x0 a.x1 ≤ b.x0) && decide (b.x0 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y0) && decide (b.y0 ≤ max a.y0 a.y1)) ||
          ((o2 == 0) && decide (min a.x0 a.x1 ≤ b.x1) && decide (b.x1 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y1) && decide (b.y1 ≤ max a.y0 a.y1)) ||
          ((o3 == 0) && decide (min b.x0 b.x1 ≤ a.x0) && decide (a.x0 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y0) && decide (a.y0 ≤ max b.y0 b.y1)) ||
          ((o4 == 0) && decide (min b.x0 b.x1 ≤ a.x1) && decide (a.x1 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y1) && decide (a.y1 ≤ max b.y0 b.y1))) = true := by
        dsimp only [o1, o2, o3, o4, adx, ady, bdx, bdy] at h ⊢
        rcases h with h | h | h | h <;> simp_all
      simp only [hT, ↓reduceIte],
    fun h1 h2 h3 h4 => by
      rw [hU false]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hF : (((o1 == 0) && decide (min a.x0 a.x1 ≤ b.x0) && decide (b.x0 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y0) && decide (b.y0 ≤ max a.y0 a.y1)) ||
          ((o2 == 0) && decide (min a.x0 a.x1 ≤ b.x1) && decide (b.x1 ≤ max a.x0 a.x1) &&
            decide (min a.y0 a.y1 ≤ b.y1) && decide (b.y1 ≤ max a.y0 a.y1)) ||
          ((o3 == 0) && decide (min b.x0 b.x1 ≤ a.x0) && decide (a.x0 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y0) && decide (a.y0 ≤ max b.y0 b.y1)) ||
          ((o4 == 0) && decide (min b.x0 b.x1 ≤ a.x1) && decide (a.x1 ≤ max b.x0 b.x1) &&
            decide (min b.y0 b.y1 ≤ a.y1) && decide (a.y1 ≤ max b.y0 b.y1))) = false :=
        lp_bool_false_of_not fun hT => by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hT
          rcases hT with ((⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩) |
              ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩) | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
          · exact h1 ⟨a1, a2, a3, a4, a5⟩
          · exact h2 ⟨a1, a2, a3, a4, a5⟩
          · exact h3 ⟨a1, a2, a3, a4, a5⟩
          · exact h4 ⟨a1, a2, a3, a4, a5⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]⟩

private theorem lp_ll_col_unfold {a b : VkCad3dSeg2DModel} {adjB twoB : Bool}
    (hLLt : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = true)
    (hO10 : (a.x1 - a.x0) * (b.y0 - a.y0) - (a.y1 - a.y0) * (b.x0 - a.x0) = 0)
    (hO20 : (a.x1 - a.x0) * (b.y1 - a.y0) - (a.y1 - a.y0) * (b.x1 - a.x0) = 0) :
    vkCad3dSeg2dPairOk a b adjB twoB =
      if adjB then (if twoB then false else decide (0 ≤ (a.x1 - a.x0) * (b.x1 - b.x0) +
        (a.y1 - a.y0) * (b.y1 - b.y0)))
      else !(decide (max a.x0 a.x1 ≥ min b.x0 b.x1 ∧ max b.x0 b.x1 ≥ min a.x0 a.x1 ∧
                     max a.y0 a.y1 ≥ min b.y0 b.y1 ∧ max b.y0 b.y1 ≥ min a.y0 a.y1)) := by
  unfold vkCad3dSeg2dPairOk; simp only [hLLt, ↓reduceIte]
  simp only [hO10, hO20, Int.lt_irrefl, decide_false, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]

private def lpEpStepExpr (sPtr oVal xMn xMx yMn yMx offX offY : Val i64)
    (kMiss : Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc, args := (.var oVal, .imm 0, ()) }
    fun p0 =>
  .jnz (.var p0.1)
    (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm offX, ()) } fun p1 =>
     .load i64 (.var p1.1) fun lx0 =>
     .let_ { sig := [i64, i64], code := .cmp .sle i64 .bool hc, args := (.var xMn, .var lx0, ()) }
       fun p2 =>
     .jnz (.var p2.1)
       (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm offX, ()) } fun p3 =>
        .load i64 (.var p3.1) fun lx1 =>
        .let_ { sig := [i64, i64], code := .cmp .sle i64 .bool hc,
                args := (.var lx1, .var xMx, ()) } fun p4 =>
        .jnz (.var p4.1)
          (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm offY, ()) }
            fun p5 =>
           .load i64 (.var p5.1) fun ly0 =>
           .let_ { sig := [i64, i64], code := .cmp .sle i64 .bool hc,
                   args := (.var yMn, .var ly0, ()) } fun p6 =>
           .jnz (.var p6.1)
             (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm offY, ()) }
               fun p7 =>
              .load i64 (.var p7.1) fun ly1 =>
              .let_ { sig := [i64, i64], code := .cmp .sle i64 .bool hc,
                      args := (.var ly1, .var yMx, ()) } fun p8 =>
              .jnz (.var p8.1) (.ret (.imm 0, ())) kMiss)
             kMiss)
          kMiss)
       kMiss)
    kMiss

private theorem lp_ep_step_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {sPtr oVal offX offY : Val i64} {o x y xMn xMx yMn yMx : Int}
    {kMiss : Expr Val (fun ts => Cont ts) [i64]}
    (hO : oVal = BitVec.ofInt 64 o) (hOB : vkCad3dInI64 o)
    (lx : loadVal m i64 (sPtr + offX) = some (BitVec.ofInt 64 x))
    (ly : loadVal m i64 (sPtr + offY) = some (BitVec.ofInt 64 y))
    (hxMn : vkCad3dInI64 xMn) (hxMx : vkCad3dInI64 xMx)
    (hyMn : vkCad3dInI64 yMn) (hyMx : vkCad3dInI64 yMx)
    (hxR : vkCad3dInI64 x) (hyR : vkCad3dInI64 y)
    (hHit : o = 0 ∧ xMn ≤ x ∧ x ≤ xMx ∧ yMn ≤ y ∧ y ≤ yMx → Q (0#64, ()) m)
    (hMiss : ¬ (o = 0 ∧ xMn ≤ x ∧ x ≤ xMx ∧ yMn ≤ y ∧ y ≤ yMx) → wp Γ Q X kMiss m) :
    wp Γ Q X (lpEpStepExpr sPtr oVal (BitVec.ofInt 64 xMn) (BitVec.ofInt 64 xMx)
      (BitVec.ofInt 64 yMn) (BitVec.ofInt 64 yMx) offX offY kMiss) m := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  dsimp only [lpEpStepExpr]; c0_hfast_nogrp
  · rw [hO] at hc; have h0 := (vkCad3d_bv64_ofInt_eq_iff hOB h0R).mp hc
    lp_l64 lx
    · have h1 := (vkCad3d_bv64_sle_iff hxMn hxR).mp hc; lp_l64 lx
      · have h2 := (vkCad3d_bv64_sle_iff hxR hxMx).mp hc; lp_l64 ly
        · have h3 := (vkCad3d_bv64_sle_iff hyMn hyR).mp hc; lp_l64 ly
          · exact hHit ⟨h0, h1, h2, h3, (vkCad3d_bv64_sle_iff hyR hyMx).mp hc⟩
          · exact hMiss fun h => lp_sle_false hyR hyMx hc h.2.2.2.2
        · exact hMiss fun h => lp_sle_false hyMn hyR hc h.2.2.2.1
      · exact hMiss fun h => lp_sle_false hxR hxMx hc h.2.2.1
    · exact hMiss fun h => lp_sle_false hxMn hxR hc h.2.1
  · rw [hO] at hc; exact hMiss fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hOB h0R).mpr h.1)

/-! ## 2. Function `21`: `vkCad3d_seg2d_pair_ok_wp` -/

/-- 21. `brep_vkcad3d_seg2d_pair_ok`: exact 2D line/arc/circle pairwise non-intersection check. -/
public theorem vkCad3d_seg2d_pair_ok_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkcad3d_cmp_mul128" vkCad3dCmpMul128Spec) :
    ∀ xs m Q X, vkCad3dSeg2dPairOkSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_seg2d_pair_ok.body xs m Q X := by
  dsimp [brep_vkcad3d_seg2d_pair_ok, vkCad3dSeg2dPairOkSpec]
  rintro ⟨aPtr, bPtr, adjBv, twoBv, ⟨⟩⟩ m Q X
    ⟨a, b, hA, hB, hkaLe, hkbLe, hax0, hay0, hax1, hay1, hacx, hacy,
     hbx0, hby0, hbx1, hby1, hbcx, hbcy, harOk, hbrOk, hQ⟩
  dsimp only at hA hB hQ
  let adjB := (adjBv != 0#64); let twoB := (twoBv != 0#64)
  have hR1 : vkCad3dSeg2dPairOk a b adjB twoB = true → Q (1#64, ()) m :=
    fun h => by dsimp only [adjB, twoB] at h; simp only [h, ↓reduceIte] at hQ; exact hQ
  have hR0 : vkCad3dSeg2dPairOk a b adjB twoB = false → Q (0#64, ()) m := fun h => by
    dsimp only [adjB, twoB] at h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
  have hAro : VkCad3dSeg2DRoAt aPtr a m := hA; have hBro : VkCad3dSeg2DRoAt bPtr b m := hB
  rcases hA with ⟨hka64, _, hax0R, hay0R, hax1R, hay1R, hacxR, hacyR, harR, haccw64,
    lka, _, lax0, lay0, lax1, lay1, lacx, lacy, lar, laccw⟩
  rcases hB with ⟨hkb64, _, hbx0R, hby0R, hbx1R, hby1R, hbcxR, hbcyR, hbrR, hbccw64,
    lkb, _, lbx0, lby0, lbx1, lby1, lbcx, lbcy, lbr, lbccw⟩
  clear hQ; have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have hKe : ∀ (k : Nat), k < 2 ^ 64 → (BitVec.ofNat 64 k = 0#64 ↔ k = 0) := fun k hk =>
    ⟨fun h => by have := congrArg BitVec.toNat h; rwa [vkCad3d_bv64_ofNat_toNat hk] at this,
     fun h => by rw [h]⟩
  unfold Func.wp brep_vkcad3d_seg2d_pair_ok_body
  apply vkCad3d_wp_load64 lka; lp_l64 lkb
  apply wp_join_group (ts := []) (P := fun () ml =>
    m = ml ∧ ¬ (a.kind = vkCad3dSegLine ∧ b.kind = vkCad3dSegLine))
  · rintro _Jnll ⟨⟩ _ ⟨rfl, hNotLL⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
    have hLLf : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = false := by
      cases h1 : (a.kind == vkCad3dSegLine) <;> cases h2 : (b.kind == vkCad3dSegLine) <;> simp_all
    apply wp_join_group (ts := []) (P := fun () ml =>
      m = ml ∧ (a.kind = vkCad3dSegLine ∨ b.kind = vkCad3dSegLine))
    · rintro _Jla ⟨⟩ _ ⟨rfl, hOneL⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      have hOneLt : ((a.kind == vkCad3dSegLine) || (b.kind == vkCad3dSegLine)) = true := by
        rcases hOneL with h | h <;> simp [h]
      let ln := if b.kind == vkCad3dSegLine then b else a
      let ac := if b.kind == vkCad3dSegLine then a else b
      let lnP := if b.kind == vkCad3dSegLine then bPtr else aPtr
      let acP := if b.kind == vkCad3dSegLine then aPtr else bPtr
      have hAcNL : ac.kind ≠ vkCad3dSegLine := by
        dsimp only [ac]; by_cases hb : b.kind = vkCad3dSegLine <;> simp_all
      have hLnRo : VkCad3dSeg2DRoAt lnP ln m := by
        by_cases hb : (b.kind == vkCad3dSegLine) = true <;>
          simp only [ln, lnP, hb, Bool.false_eq_true, ↓reduceIte] <;> assumption
      have hAcRo : VkCad3dSeg2DRoAt acP ac m := by
        by_cases hb : (b.kind == vkCad3dSegLine) = true <;>
          simp only [ac, acP, hb, Bool.false_eq_true, ↓reduceIte] <;> assumption
      have hLaB := lp_la_bounds (ln := ln) (ac := ac)
        (by dsimp only [ln]; split <;> assumption) (by dsimp only [ln]; split <;> assumption)
        (by dsimp only [ln]; split <;> assumption) (by dsimp only [ln]; split <;> assumption)
        (by dsimp only [ac]; split <;> assumption) (by dsimp only [ac]; split <;> assumption)
        (by by_cases hb : (b.kind == vkCad3dSegLine) = true <;>
              simp only [ac, hb, Bool.false_eq_true, ↓reduceIte] at hAcNL ⊢
            · exact harOk hAcNL
            · exact hbrOk hAcNL)
      apply wp_join_group (ts := [i64, i64]) (P := fun (pL, pA, ()) ml =>
        m = ml ∧ pL = lnP ∧ pA = acP)
      · rintro _Jsw ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        rcases hLnRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, lx0, ly0, lx1, ly1, _, _, _, _⟩
        rcases hAcRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lcx, lcy, lr, _⟩
        lp_l64 lx1; lp_l64 lx0; lp_l64 ly1; lp_l64 ly0; lp_l64 lx0
        lp_l64 lcx; lp_l64 ly0; lp_l64 lcy; lp_l64 lr; lp_l64 lr
        let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
        let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
        let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
        let cq := fx * fx + fy * fy - ac.r * ac.r; let f1 := aq + 2 * bq + cq
        obtain ⟨hAqBv, hBqBv, hCqBv, hF1Bv⟩ := lp_la_bv_eqs ln ac
        apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, vkCad3dCmpMul128Spec]
        rw [hAqBv, hBqBv, hCqBv, vkCad3d_bv64_ofInt_toInt hLaB.1,
          vkCad3d_bv64_ofInt_toInt hLaB.2.1, vkCad3d_bv64_ofInt_toInt hLaB.2.2.1]
        c0_hfast_nogrp
        · have hLt := (lp_cmp_mul128_res bq aq cq).1 hc
          exact hR1 (by rw [lp_la_unfold hLLf hOneLt]
                        dsimp only [bq, aq, cq, dx, dy, fx, fy, ln, ac] at hLt
                        simp only [hLt, ↓reduceIte])
        have hGe := (lp_cmp_mul128_res bq aq cq).2 hc
        rw [hF1Bv]
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (cq < 0 ∧ f1 < 0))
        · rintro _Jf01 ⟨⟩ _ ⟨rfl, hNotNeg⟩; dsimp only [Blocks.get_here]
          have hNegF : (decide (cq < 0) && decide (f1 < 0)) = false := by
            by_cases h1 : cq < 0 <;> by_cases h2 : f1 < 0 <;> simp_all
          c0_hfast_nogrp
          · have hAdjF : adjB = false := by dsimp only [adjB]; simp [show adjBv = 0#64 from hc]
            obtain ⟨hRet0, hRet1⟩ := lp_la_nonadj_eval (twoB := twoB) hLLf hOneLt hGe hNotNeg
            have hR0' := fun h => hR0 (by rw [hAdjF]; exact hRet0 h)
            have hR1' := fun h => hR1 (by rw [hAdjF]; exact hRet1 h)
            apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (cq ≤ 0 ∧ 0 ≤ f1))
            · rintro _Jd2 ⟨⟩ _ ⟨rfl, hNd1⟩; dsimp only [Blocks.get_here]
              apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (0 ≤ cq ∧ f1 ≤ 0))
              · rintro _Jd3 ⟨⟩ _ ⟨rfl, hNd2⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                · rename_i h1 h2 h3; rw [vkCad3d_bv64_neg_ofInt] at hc
                  exact hR0' (Or.inr (Or.inr ⟨(vkCad3d_bv64_slt_iff h0R hLaB.2.2.1).mp h1,
                    (vkCad3d_bv64_slt_iff h0R hLaB.2.2.2.1).mp h2,
                    (vkCad3d_bv64_slt_iff hLaB.2.1 h0R).mp h3,
                    (vkCad3d_bv64_slt_iff hLaB.2.2.2.2.1 hLaB.1).mp hc⟩))
                · rw [vkCad3d_bv64_neg_ofInt] at hc
                  have hF := vkCad3d_bv64_slt_false hLaB.2.2.2.2.1 hLaB.1 hc
                  exact hR1' fun h => h.elim hNd1 fun h' => h'.elim hNd2 fun ⟨_, _, _, h4⟩ => hF h4
                · have hF := vkCad3d_bv64_slt_false hLaB.2.1 h0R hc
                  exact hR1' fun h => h.elim hNd1 fun h' => h'.elim hNd2 fun ⟨_, _, h3, _⟩ => hF h3
                · have hF := vkCad3d_bv64_slt_false h0R hLaB.2.2.2.1 hc
                  exact hR1' fun h => h.elim hNd1 fun h' => h'.elim hNd2 fun ⟨_, h2, _, _⟩ => hF h2
                · have hF := vkCad3d_bv64_slt_false h0R hLaB.2.2.1 hc
                  exact hR1' fun h => h.elim hNd1 fun h' => h'.elim hNd2 fun ⟨h1, _, _, _⟩ => hF h1
              · intro _Jd3 hJd3; c0_hfast_nogrp
                · rename_i h1; exact hR0' (Or.inr (Or.inl ⟨(vkCad3d_bv64_sle_iff h0R hLaB.2.2.1).mp
                    h1, (vkCad3d_bv64_sle_iff hLaB.2.2.2.1 h0R).mp hc⟩))
                · exact hJd3 _ _ ⟨rfl, fun ⟨_, h2⟩ => lp_sle_false hLaB.2.2.2.1 h0R hc h2⟩
                · exact hJd3 _ _ ⟨rfl, fun ⟨h1, _⟩ => lp_sle_false h0R hLaB.2.2.1 hc h1⟩
            · intro _Jd2 hJd2; c0_hfast_nogrp
              · rename_i h1; exact hR0' (Or.inl ⟨(vkCad3d_bv64_sle_iff hLaB.2.2.1 h0R).mp h1,
                  (vkCad3d_bv64_sle_iff h0R hLaB.2.2.2.1).mp hc⟩)
              · exact hJd2 _ _ ⟨rfl, fun ⟨_, h2⟩ => lp_sle_false h0R hLaB.2.2.2.1 hc h2⟩
              · exact hJd2 _ _ ⟨rfl, fun ⟨h1, _⟩ => lp_sle_false hLaB.2.2.1 h0R hc h1⟩
          · rename_i hAdjNe
            have hAdjT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hAdjNe]
            have hTwoT : twoB = true := by dsimp only [twoB]; simp [show twoBv ≠ 0#64 from hc]
            exact hR1 (by rw [lp_la_unfold hLLf hOneLt]
                          dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hGe hNegF
                          simp only [hGe, hNegF, hAdjT, hTwoT, Bool.not_true,
                            Bool.false_eq_true, ↓reduceIte])
          · rename_i hAdjNe
            have hAdjT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hAdjNe]
            have hTwoF : twoB = false := by dsimp only [twoB]; simp [show twoBv = 0#64 from hc]
            have hLA := lp_la_unfold (adjB := true) (twoB := false) hLLf hOneLt
            dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hGe hNegF
            simp only [hGe, hNegF, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLA
            apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (cq = 0 ∧ f1 = 0))
            · rintro _Jf0z ⟨⟩ _ ⟨rfl, hNotBoth0⟩; dsimp only [Blocks.get_here]
              have hBoth0F : ((cq == 0) && (f1 == 0)) = false := by
                by_cases h1 : cq = 0 <;> by_cases h2 : f1 = 0 <;> simp_all
              dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hBoth0F
              simp only [hBoth0F, Bool.false_eq_true, ↓reduceIte] at hLA
              have hAC := lp_la_adj_cases hLA hLaB.1 hLaB.2.1 hLaB.2.2.1 hLaB.2.2.2.1
                hLaB.2.2.2.2.2.1 hLaB.2.2.2.2.2.2.1 hLaB.2.2.2.2.2.2.2
              c0_hfast_nogrp
              · rename_i h1 h2; exact hR0 (by rw [hAdjT, hTwoF]; exact hAC.1 h1 h2 hc)
              · rename_i h1 _; exact hR1 (by rw [hAdjT, hTwoF]; exact hAC.2.1 h1 hc)
              · rename_i h1; exact hR1 (by rw [hAdjT, hTwoF]; exact hAC.2.2.1 h1 hc)
              · rename_i h1 h2 h3; exact hR0 (by rw [hAdjT, hTwoF]; exact hAC.2.2.2.1 h1 h2 h3 hc)
              · rename_i h1 h2 _; exact hR1 (by rw [hAdjT, hTwoF]; exact hAC.2.2.2.2.1 h1 h2 hc)
              · rename_i h1 h2; exact hR1 (by rw [hAdjT, hTwoF]; exact hAC.2.2.2.2.2.1 h1 h2 hc)
              · rename_i h1; exact hR0 (by rw [hAdjT, hTwoF]; exact hAC.2.2.2.2.2.2 h1 hc)
            · intro _Jf0z hJf0z; c0_hfast_nogrp
              · rename_i hCq0'
                have hCq0 := (vkCad3d_bv64_ofInt_eq_iff hLaB.2.2.1 h0R).mp hCq0'
                have hF10 := (vkCad3d_bv64_ofInt_eq_iff hLaB.2.2.2.1 h0R).mp hc
                exact hR0 (by
                  rw [hAdjT, hTwoF, hLA]
                  dsimp only [aq, bq, cq, f1, dx, dy, fx, fy, ln, ac] at hCq0 hF10 ⊢
                  rw [hF10, hCq0]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte])
              · exact hJf0z _ _ ⟨rfl, fun h =>
                  hc ((vkCad3d_bv64_ofInt_eq_iff hLaB.2.2.2.1 h0R).mpr h.2)⟩
              · exact hJf0z _ _ ⟨rfl, fun h =>
                  hc ((vkCad3d_bv64_ofInt_eq_iff hLaB.2.2.1 h0R).mpr h.1)⟩
        · intro _Jf01 hJf01; c0_hfast_nogrp
          · rename_i hCqN
            exact hR1 (by rw [lp_la_unfold hLLf hOneLt, ite_eq_right_iff.mpr fun h => absurd h hGe,
                            decide_eq_true ((vkCad3d_bv64_slt_iff hLaB.2.2.1 h0R).mp hCqN),
                            decide_eq_true ((vkCad3d_bv64_slt_iff hLaB.2.2.2.1 h0R).mp hc)]; rfl)
          · exact hJf01 _ _ ⟨rfl, fun h => vkCad3d_bv64_slt_false hLaB.2.2.2.1 h0R hc h.2⟩
          · exact hJf01 _ _ ⟨rfl, fun h => vkCad3d_bv64_slt_false hLaB.2.2.1 h0R hc h.1⟩
      · intro _Jsw hJsw; c0_hfast_nogrp
        · have hb0 := (hKe b.kind hkb64).mp hc
          exact hJsw _ _ ⟨rfl, by dsimp only [lnP]; simp [hb0], by dsimp only [acP]; simp [hb0]⟩
        · have hbNe : b.kind ≠ vkCad3dSegLine := fun h => hc ((hKe b.kind hkb64).mpr h)
          exact hJsw _ _ ⟨rfl, by dsimp only [lnP]; simp [hbNe], by dsimp only [acP]; simp [hbNe]⟩
    · intro _Jla hJla; c0_hfast_nogrp
      · exact hJla _ _ ⟨rfl, Or.inl ((hKe a.kind hka64).mp hc)⟩
      · exact hJla _ _ ⟨rfl, Or.inr ((hKe b.kind hkb64).mp hc)⟩
      · rename_i hAN0
        have haNe : a.kind ≠ vkCad3dSegLine := fun h => hAN0 ((hKe a.kind hka64).mpr h)
        have hbNe : b.kind ≠ vkCad3dSegLine := fun h => hc ((hKe b.kind hkb64).mpr h)
        have hOneLf : ((a.kind == vkCad3dSegLine) || (b.kind == vkCad3dSegLine)) = false := by
          simp [haNe, hbNe]
        have hAaB := lp_aa_bounds hacx hacy hbcx hbcy (harOk haNe) (hbrOk hbNe)
        let dx := b.cx - a.cx; let dy := b.cy - a.cy
        let d2 := dx * dx + dy * dy; let rs := a.r + b.r; let rd := a.r - b.r
        obtain ⟨hD2Bv, hRsBv, hRdBv⟩ := lp_aa_bv_eqs a b
        lp_l64 lbcx; lp_l64 lacx; lp_l64 lbcy; lp_l64 lacy
        lp_l64 lar; lp_l64 lbr; lp_l64 lar; lp_l64 lbr
        · rw [hD2Bv, hRsBv] at hc
          have hGt := (vkCad3d_bv64_slt_iff hAaB.2.1 hAaB.1).mp hc
          exact hR1 (by unfold vkCad3dSeg2dPairOk; simp only [hLLf, hOneLf, Bool.false_eq_true,
                        ↓reduceIte]; change (if decide (d2 > rs * rs) || _ then true else _) = _
                        rw [decide_eq_true hGt]; rfl)
        · rw [hD2Bv, hRdBv] at hc
          have hLt := (vkCad3d_bv64_slt_iff hAaB.1 hAaB.2.2).mp hc
          exact hR1 (by unfold vkCad3dSeg2dPairOk; simp only [hLLf, hOneLf, Bool.false_eq_true,
                        ↓reduceIte]; change (if _ || decide (d2 < rd * rd) then true else _) = _
                        rw [decide_eq_true hLt, Bool.or_true]; rfl)
        · rename_i hNotGt; rw [hD2Bv, hRsBv] at hNotGt; rw [hD2Bv, hRdBv] at hc
          obtain ⟨hAaF, hAa1, hAa0⟩ := lp_aa_adj_eval (twoB := twoB) hLLf hOneLf
            (vkCad3d_bv64_slt_false hAaB.2.1 hAaB.1 hNotGt)
            (vkCad3d_bv64_slt_false hAaB.1 hAaB.2.2 hc)
          apply wp_join_group (ts := []) (P := fun () ml =>
            m = ml ∧ vkCad3dSeg2dPairOk a b adjB twoB = false)
          · rintro _Jaa0 ⟨⟩ _ ⟨rfl, hF⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp; exact hR0 hF
          · intro _Jaa0 hJaa0; c0_hfast_nogrp
            · have hAdjT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hc]
              have hOkAdj1 := fun h => hR1 (by rw [hAdjT]; exact hAa1 h)
              have hOkAdj0 := fun h => hJaa0 () m ⟨rfl, by rw [hAdjT]; exact hAa0 h⟩
              apply wp_join_group (ts := []) (P := fun () ml =>
                m = ml ∧ ¬ (0 < d2 ∧ (d2 = rs * rs ∨ d2 = rd * rd ∨ twoB = true)))
              · rintro _Jaa1 ⟨⟩ _ ⟨rfl, hN1⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                · rename_i hD20'; rw [hD2Bv] at hD20'
                  have hD20 := (vkCad3d_bv64_ofInt_eq_iff hAaB.1 h0R).mp hD20'
                  have hTwoT : twoB = true := by dsimp only [twoB]; simp [show twoBv ≠ 0#64 from hc]
                  lp_l64 laccw; lp_l64 lbccw
                  · have hCcwEq : a.ccw = b.ccw := by
                      have := congrArg BitVec.toNat hc
                      rw [vkCad3d_bv64_ofNat_toNat haccw64, vkCad3d_bv64_ofNat_toNat hbccw64]
                        at this; exact this
                    exact hOkAdj1 (Or.inr ⟨hD20, hTwoT, hCcwEq⟩)
                  · exact hOkAdj0 fun h => h.elim hN1 fun ⟨_, _, h3⟩ => hc (by rw [h3])
                · have hTwoF : twoB = false := by
                    dsimp only [twoB]; simp [show twoBv = 0#64 from hc]
                  exact hOkAdj0 fun h => h.elim hN1 fun ⟨_, h2, _⟩ => by simp [hTwoF] at h2
                · rw [hD2Bv] at hc
                  exact hOkAdj0 fun h => h.elim hN1 fun ⟨h1, _, _⟩ =>
                    hc ((vkCad3d_bv64_ofInt_eq_iff hAaB.1 h0R).mpr h1)
              · intro _Jaa1 hJaa1; c0_hfast_nogrp
                · rename_i hPos'; rw [hD2Bv] at hPos' hc; rw [hRsBv] at hc
                  exact hOkAdj1 (Or.inl ⟨(vkCad3d_bv64_slt_iff h0R hAaB.1).mp hPos',
                    Or.inl ((vkCad3d_bv64_ofInt_eq_iff hAaB.1 hAaB.2.1).mp hc)⟩)
                · rename_i hPos' _; rw [hD2Bv] at hPos' hc; rw [hRdBv] at hc
                  exact hOkAdj1 (Or.inl ⟨(vkCad3d_bv64_slt_iff h0R hAaB.1).mp hPos',
                    Or.inr (Or.inl ((vkCad3d_bv64_ofInt_eq_iff hAaB.1 hAaB.2.2).mp hc))⟩)
                · rename_i hPos' _ _; rw [hD2Bv] at hPos'
                  exact hOkAdj1 (Or.inl ⟨(vkCad3d_bv64_slt_iff h0R hAaB.1).mp hPos',
                    Or.inr (Or.inr (by dsimp only [twoB]; simp [show twoBv ≠ 0#64 from hc]))⟩)
                · rename_i hPos' hNe1 hNe2
                  rw [hD2Bv] at hNe1 hNe2; rw [hRsBv] at hNe1; rw [hRdBv] at hNe2
                  exact hJaa1 _ _ ⟨rfl, fun ⟨_, hOr⟩ => by
                    rcases hOr with h | h | h
                    · exact hNe1 ((vkCad3d_bv64_ofInt_eq_iff hAaB.1 hAaB.2.1).mpr h)
                    · exact hNe2 ((vkCad3d_bv64_ofInt_eq_iff hAaB.1 hAaB.2.2).mpr h)
                    · dsimp only [twoB] at h; simp [hc] at h⟩
                · rw [hD2Bv] at hc
                  exact hJaa1 _ _ ⟨rfl, fun ⟨h1, _⟩ => vkCad3d_bv64_slt_false h0R hAaB.1 hc h1⟩
            · have hAdjF : adjB = false := by dsimp only [adjB]; simp [show adjBv = 0#64 from hc]
              exact hJaa0 () m ⟨rfl, by rw [hAdjF]; exact hAaF⟩
  · intro _Jnll hJnll; c0_hfast_nogrp
    · rename_i hKa0'
      have hLLt : ((a.kind == vkCad3dSegLine) && (b.kind == vkCad3dSegLine)) = true := by
        simp [(hKe a.kind hka64).mp hKa0', (hKe b.kind hkb64).mp hc]
      have hLB := lp_line_bounds hax0 hay0 hax1 hay1 hbx0 hby0 hbx1 hby1
      let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
      let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
      let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
      let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
      let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
      let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
      lp_l64 lax1; lp_l64 lax0; lp_l64 lay1; lp_l64 lay0; lp_l64 lbx1; lp_l64 lbx0
      lp_l64 lby1; lp_l64 lby0; lp_l64 lby0; lp_l64 lay0; lp_l64 lbx0; lp_l64 lax0
      lp_l64 lby1; lp_l64 lay0; lp_l64 lbx1; lp_l64 lax0; lp_l64 lay0; lp_l64 lby0
      lp_l64 lax0; lp_l64 lbx0; lp_l64 lay1; lp_l64 lby0; lp_l64 lax1; lp_l64 lbx0
      obtain ⟨hO1, hO2, hO3, hO4, hDotEq⟩ := lp_ll_bv_eqs a b
      have hCross0 : ((o1 < 0 ∧ 0 < o2 ∨ 0 < o1 ∧ o2 < 0) ∧
          (o3 < 0 ∧ 0 < o4 ∨ 0 < o3 ∧ o4 < 0)) → Q (0#64, ()) m := fun h => hR0 (by
        unfold vkCad3dSeg2dPairOk; simp only [hLLt, ↓reduceIte]
        change (if (decide (o1 < 0) && decide (0 < o2) || decide (0 < o1) && decide (o2 < 0)) &&
            (decide (o3 < 0) && decide (0 < o4) || decide (0 < o3) && decide (o4 < 0))
            then false else _) = false
        have hT : ((decide (o1 < 0) && decide (0 < o2) || decide (0 < o1) && decide (o2 < 0)) &&
            (decide (o3 < 0) && decide (0 < o4) || decide (0 < o3) && decide (o4 < 0))) = true := by
          rcases h with ⟨h1 | h1, h2 | h2⟩ <;> simp_all
        simp only [hT, ↓reduceIte])
      apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
        ¬ ((o1 < 0 ∧ 0 < o2 ∨ 0 < o1 ∧ o2 < 0) ∧ (o3 < 0 ∧ 0 < o4 ∨ 0 < o3 ∧ o4 < 0)))
      · rintro _Jnc ⟨⟩ _ ⟨rfl, hNoCr⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (o1 = 0 ∧ o2 = 0))
        · rintro _Jncol ⟨⟩ _ ⟨rfl, hNotCol⟩; dsimp only [Blocks.get_here]
          obtain ⟨hEpAdj1, hEp0', hEp1'⟩ := lp_ll_ep_eval (twoB := twoB) hLLt hNoCr hNotCol
          c0_hfast_nogrp
          · have hAdjT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hc]
            exact hR1 (by rw [hAdjT]; exact hEpAdj1)
          have hAdjF : adjB = false := by dsimp only [adjB]; simp [show adjBv = 0#64 from hc]
          have hEp0 := fun h => hR0 (by rw [hAdjF]; exact hEp0' h)
          lp_l64 lax0; lp_l64 lax1
          apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
            m = ml ∧ mn = BitVec.ofInt 64 (min a.x0 a.x1) ∧ mx = BitVec.ofInt 64 (max a.x0 a.x1))
          · rintro _Jax ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            lp_l64 lay0; lp_l64 lay1
            apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
              m = ml ∧ mn = BitVec.ofInt 64 (min a.y0 a.y1) ∧ mx = BitVec.ofInt 64 (max a.y0 a.y1))
            · rintro _Jay ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
              lp_l64 lbx0; lp_l64 lbx1
              apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                m = ml ∧ mn = BitVec.ofInt 64 (min b.x0 b.x1) ∧
                mx = BitVec.ofInt 64 (max b.x0 b.x1))
              · rintro _Jbx ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
                c0_hfast_nogrp; lp_l64 lby0; lp_l64 lby1
                apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                  m = ml ∧ mn = BitVec.ofInt 64 (min b.y0 b.y1) ∧
                  mx = BitVec.ofInt 64 (max b.y0 b.y1))
                · rintro _Jby ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
                  c0_hfast_nogrp
                  let ep1 := o1 = 0 ∧ min a.x0 a.x1 ≤ b.x0 ∧ b.x0 ≤ max a.x0 a.x1 ∧
                    min a.y0 a.y1 ≤ b.y0 ∧ b.y0 ≤ max a.y0 a.y1
                  let ep2 := o2 = 0 ∧ min a.x0 a.x1 ≤ b.x1 ∧ b.x1 ≤ max a.x0 a.x1 ∧
                    min a.y0 a.y1 ≤ b.y1 ∧ b.y1 ≤ max a.y0 a.y1
                  let ep3 := o3 = 0 ∧ min b.x0 b.x1 ≤ a.x0 ∧ a.x0 ≤ max b.x0 b.x1 ∧
                    min b.y0 b.y1 ≤ a.y0 ∧ a.y0 ≤ max b.y0 b.y1
                  let ep4 := o4 = 0 ∧ min b.x0 b.x1 ≤ a.x1 ∧ a.x1 ≤ max b.x0 b.x1 ∧
                    min b.y0 b.y1 ≤ a.y1 ∧ a.y1 ≤ max b.y0 b.y1
                  have haxI := lp_mnI hax0R hax1R; have hayI := lp_mnI hay0R hay1R
                  have hbxI := lp_mnI hbx0R hbx1R; have hbyI := lp_mnI hby0R hby1R
                  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ ep1)
                  · rintro _Je1 ⟨⟩ _ ⟨rfl, hNe1⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ ep2)
                    · rintro _Je2 ⟨⟩ _ ⟨rfl, hNe2⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ ep3)
                      · rintro _Je3 ⟨⟩ _ ⟨rfl, hNe3⟩; dsimp only [Blocks.get_here]
                        exact lp_ep_step_wp hO4 hLB.2.2.2.1 lax1 lay1 hbxI.1 hbxI.2 hbyI.1 hbyI.2
                          hax1R hay1R (fun h => hEp0 (Or.inr (Or.inr (Or.inr h))))
                          (fun hNe4 => by c0_hfast_nogrp; exact hR1 (by
                            rw [hAdjF]; exact hEp1' hNe1 hNe2 hNe3 hNe4))
                      · intro _Je3 hJe3
                        exact lp_ep_step_wp hO3 hLB.2.2.1 lax0 lay0 hbxI.1 hbxI.2 hbyI.1 hbyI.2
                          hax0R hay0R (fun h => hEp0 (Or.inr (Or.inr (Or.inl h))))
                          (fun h => hJe3 _ _ ⟨rfl, h⟩)
                    · intro _Je2 hJe2
                      exact lp_ep_step_wp hO2 hLB.2.1 lbx1 lby1 haxI.1 haxI.2 hayI.1 hayI.2
                        hbx1R hby1R (fun h => hEp0 (Or.inr (Or.inl h)))
                        (fun h => hJe2 _ _ ⟨rfl, h⟩)
                  · intro _Je1 hJe1
                    exact lp_ep_step_wp hO1 hLB.1 lbx0 lby0 haxI.1 haxI.2 hayI.1 hayI.2
                      hbx0R hby0R (fun h => hEp0 (Or.inl h)) (fun h => hJe1 _ _ ⟨rfl, h⟩)
                · intro _Jby hJby; lp_mm hby1R hby0R lby1 lby0 hJby
              · intro _Jbx hJbx; lp_mm hbx1R hbx0R lbx1 lbx0 hJbx
            · intro _Jay hJay; lp_mm hay1R hay0R lay1 lay0 hJay
          · intro _Jax hJax; lp_mm hax1R hax0R lax1 lax0 hJax
        · intro _Jncol hJncol; c0_hfast_nogrp
          · rename_i hO10' hO20' hAdjNe; rw [hO1] at hO10'; rw [hO2] at hO20'
            have hCU := lp_ll_col_unfold (adjB := adjB) (twoB := twoB) hLLt
              ((vkCad3d_bv64_ofInt_eq_iff hLB.1 h0R).mp hO10')
              ((vkCad3d_bv64_ofInt_eq_iff hLB.2.1 h0R).mp hO20')
            have hAT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hAdjNe]
            have hTT : twoB = true := by dsimp only [twoB]; simp [show twoBv ≠ 0#64 from hc]
            exact hR0 (by rw [hCU, hAT, hTT]; rfl)
          · rename_i hO10' hO20' hAdjNe hTwo0
            rw [hO1] at hO10'; rw [hO2] at hO20'; rw [hDotEq] at hc
            have hCU := lp_ll_col_unfold (adjB := adjB) (twoB := twoB) hLLt
              ((vkCad3d_bv64_ofInt_eq_iff hLB.1 h0R).mp hO10')
              ((vkCad3d_bv64_ofInt_eq_iff hLB.2.1 h0R).mp hO20')
            have hAT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hAdjNe]
            have hTF : twoB = false := by dsimp only [twoB]; simp [show twoBv = 0#64 from hTwo0]
            have hNeg := (vkCad3d_bv64_slt_iff hLB.2.2.2.2 h0R).mp hc
            exact hR0 (by rw [hCU, hAT, hTF]; exact decide_eq_false (by omega))
          · rename_i hO10' hO20' hAdjNe hTwo0
            rw [hO1] at hO10'; rw [hO2] at hO20'; rw [hDotEq] at hc
            have hCU := lp_ll_col_unfold (adjB := adjB) (twoB := twoB) hLLt
              ((vkCad3d_bv64_ofInt_eq_iff hLB.1 h0R).mp hO10')
              ((vkCad3d_bv64_ofInt_eq_iff hLB.2.1 h0R).mp hO20')
            have hAT : adjB = true := by dsimp only [adjB]; simp [show adjBv ≠ 0#64 from hAdjNe]
            have hTF : twoB = false := by dsimp only [twoB]; simp [show twoBv = 0#64 from hTwo0]
            have hGe := vkCad3d_bv64_slt_false hLB.2.2.2.2 h0R hc
            exact hR1 (by rw [hCU, hAT, hTF]; exact decide_eq_true (by omega))
          · rename_i hO10' hO20'; rw [hO1] at hO10'; rw [hO2] at hO20'
            have hCU := lp_ll_col_unfold (adjB := adjB) (twoB := twoB) hLLt
              ((vkCad3d_bv64_ofInt_eq_iff hLB.1 h0R).mp hO10')
              ((vkCad3d_bv64_ofInt_eq_iff hLB.2.1 h0R).mp hO20')
            have hAdjF : adjB = false := by dsimp only [adjB]; simp [show adjBv = 0#64 from hc]
            lp_l64 lax0; lp_l64 lax1
            apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
              m = ml ∧ mn = BitVec.ofInt 64 (min a.x0 a.x1) ∧ mx = BitVec.ofInt 64 (max a.x0 a.x1))
            · rintro _Jcx ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
              lp_l64 lbx0; lp_l64 lbx1
              apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                m = ml ∧ mn = BitVec.ofInt 64 (min b.x0 b.x1) ∧
                mx = BitVec.ofInt 64 (max b.x0 b.x1))
              · rintro _Jcbx ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
                c0_hfast_nogrp; lp_l64 lay0; lp_l64 lay1
                apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                  m = ml ∧ mn = BitVec.ofInt 64 (min a.y0 a.y1) ∧
                  mx = BitVec.ofInt 64 (max a.y0 a.y1))
                · rintro _Jcy ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
                  c0_hfast_nogrp; lp_l64 lby0; lp_l64 lby1
                  apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                    m = ml ∧ mn = BitVec.ofInt 64 (min b.y0 b.y1) ∧
                    mx = BitVec.ofInt 64 (max b.y0 b.y1))
                  · rintro _Jcby ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
                    have haxI := lp_mnI hax0R hax1R; have hayI := lp_mnI hay0R hay1R
                    have hbxI := lp_mnI hbx0R hbx1R; have hbyI := lp_mnI hby0R hby1R
                    have hCol := fun h => hR1 (by
                      rw [hCU, hAdjF]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [decide_eq_false h]; rfl)
                    c0_hfast_nogrp
                    · rename_i h1 h2 h3; exact hR0 (by
                        rw [hCU]; simp only [hAdjF, Bool.false_eq_true, ↓reduceIte]
                        rw [decide_eq_true ⟨(vkCad3d_bv64_sle_iff hbxI.1 haxI.2).mp h1,
                          (vkCad3d_bv64_sle_iff haxI.1 hbxI.2).mp h2,
                          (vkCad3d_bv64_sle_iff hbyI.1 hayI.2).mp h3,
                          (vkCad3d_bv64_sle_iff hayI.1 hbyI.2).mp hc⟩]; rfl)
                    · exact hCol fun h => lp_sle_false hayI.1 hbyI.2 hc h.2.2.2
                    · exact hCol fun h => lp_sle_false hbyI.1 hayI.2 hc h.2.2.1
                    · exact hCol fun h => lp_sle_false haxI.1 hbxI.2 hc h.2.1
                    · exact hCol fun h => lp_sle_false hbxI.1 haxI.2 hc h.1
                  · intro _Jcby hJcby; lp_mm hby1R hby0R lby1 lby0 hJcby
                · intro _Jcy hJcy; lp_mm hay1R hay0R lay1 lay0 hJcy
              · intro _Jcbx hJcbx; lp_mm hbx1R hbx0R lbx1 lbx0 hJcbx
            · intro _Jcx hJcx; lp_mm hax1R hax0R lax1 lax0 hJcx
          · rw [hO2] at hc
            exact hJncol _ _ ⟨rfl, fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hLB.2.1 h0R).mpr h.2)⟩
          · rw [hO1] at hc
            exact hJncol _ _ ⟨rfl, fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hLB.1 h0R).mpr h.1)⟩
      · intro _Jnc hJnc
        apply wp_join_group (ts := [])
          (P := fun () ml => m = ml ∧ (o1 < 0 ∧ 0 < o2 ∨ 0 < o1 ∧ o2 < 0))
        · rintro _J12 ⟨⟩ _ ⟨rfl, h12⟩; dsimp only [Blocks.get_here]
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (o3 < 0 ∧ 0 < o4))
          · rintro _J34 ⟨⟩ _ ⟨rfl, hN34a⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            · rename_i h3p; rw [hO3] at h3p; rw [hO4] at hc
              exact hCross0 ⟨h12, Or.inr ⟨(vkCad3d_bv64_slt_iff h0R hLB.2.2.1).mp h3p,
                (vkCad3d_bv64_slt_iff hLB.2.2.2.1 h0R).mp hc⟩⟩
            · rw [hO4] at hc; have hF := vkCad3d_bv64_slt_false hLB.2.2.2.1 h0R hc
              exact hJnc _ _ ⟨rfl, fun ⟨_, h34⟩ => h34.elim hN34a fun ⟨_, h4⟩ => hF h4⟩
            · rw [hO3] at hc; have hF := vkCad3d_bv64_slt_false h0R hLB.2.2.1 hc
              exact hJnc _ _ ⟨rfl, fun ⟨_, h34⟩ => h34.elim hN34a fun ⟨h3, _⟩ => hF h3⟩
          · intro _J34 hJ34; c0_hfast_nogrp
            · rename_i h3n; rw [hO3] at h3n; rw [hO4] at hc
              exact hCross0 ⟨h12, Or.inl ⟨(vkCad3d_bv64_slt_iff hLB.2.2.1 h0R).mp h3n,
                (vkCad3d_bv64_slt_iff h0R hLB.2.2.2.1).mp hc⟩⟩
            · rw [hO4] at hc; exact hJ34 _ _ ⟨rfl, fun ⟨_, h4⟩ =>
                vkCad3d_bv64_slt_false h0R hLB.2.2.2.1 hc h4⟩
            · rw [hO3] at hc; exact hJ34 _ _ ⟨rfl, fun ⟨h3, _⟩ =>
                vkCad3d_bv64_slt_false hLB.2.2.1 h0R hc h3⟩
        · intro _J12 hJ12
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (o1 < 0 ∧ 0 < o2))
          · rintro _J12b ⟨⟩ _ ⟨rfl, hN12a⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            · rename_i h1p; rw [hO1] at h1p; rw [hO2] at hc
              exact hJ12 _ _ ⟨rfl, Or.inr ⟨(vkCad3d_bv64_slt_iff h0R hLB.1).mp h1p,
                (vkCad3d_bv64_slt_iff hLB.2.1 h0R).mp hc⟩⟩
            · rw [hO2] at hc; have hF := vkCad3d_bv64_slt_false hLB.2.1 h0R hc
              exact hJnc _ _ ⟨rfl, fun ⟨h12, _⟩ => h12.elim hN12a fun ⟨_, h2⟩ => hF h2⟩
            · rw [hO1] at hc; have hF := vkCad3d_bv64_slt_false h0R hLB.1 hc
              exact hJnc _ _ ⟨rfl, fun ⟨h12, _⟩ => h12.elim hN12a fun ⟨h1, _⟩ => hF h1⟩
          · intro _J12b hJ12b; c0_hfast_nogrp
            · rename_i h1n; rw [hO1] at h1n; rw [hO2] at hc
              exact hJ12 _ _ ⟨rfl, Or.inl ⟨(vkCad3d_bv64_slt_iff hLB.1 h0R).mp h1n,
                (vkCad3d_bv64_slt_iff h0R hLB.2.1).mp hc⟩⟩
            · rw [hO2] at hc; exact hJ12b _ _ ⟨rfl, fun ⟨_, h2⟩ =>
                vkCad3d_bv64_slt_false h0R hLB.2.1 hc h2⟩
            · rw [hO1] at hc; exact hJ12b _ _ ⟨rfl, fun ⟨h1, _⟩ =>
                vkCad3d_bv64_slt_false hLB.1 h0R hc h1⟩
    · exact hJnll _ _ ⟨rfl, fun h => hc ((hKe b.kind hkb64).mpr h.2)⟩
    · exact hJnll _ _ ⟨rfl, fun h => hc ((hKe a.kind hka64).mpr h.1)⟩

#assert_std3 vkCad3d_seg2d_pair_ok_wp

end LeanQbe.T.Examples.BRep.Proofs
