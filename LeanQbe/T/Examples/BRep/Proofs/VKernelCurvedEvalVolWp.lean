/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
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
# FrameCalc V2.10 Layer 3 Gauss-Divergence Quadrature WP Proof (`16`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalVolWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `16`:
16. `vkce_accumulate_poly_vol_area_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vkce_ofNat_mul64 (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul (n := 64) (x := a) (y := b)).symm

private theorem vkce_ofNat_add64 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) (x := a) (y := b)).symm

private theorem vkce_ofInt_natAbs_neg {v : Int} (h : v < 0) :
    BitVec.ofInt 64 (-v) = BitVec.ofNat 64 v.natAbs := by
  have hEq : -v = (v.natAbs : Int) := by omega
  rw [hEq]; rfl

private theorem vkce_ofInt_natAbs_nonneg {v : Int} (h : ¬ v < 0) :
    BitVec.ofInt 64 v = BitVec.ofNat 64 v.natAbs := by
  have hEq : v = (v.natAbs : Int) := by omega
  rw [hEq]; rfl

private theorem vkce_foldl_take_succ {α β : Type} (f : β → α → β) (init : β) (l : List α)
    (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).foldl f init = f ((l.take k).foldl f init) (l[k]'hk) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

private theorem vkce_foldl_tri_bound (l : List VkceTri3Model) (f : VkceTri3Model → Int)
    (B acc0 : Int) (_hB : 0 ≤ B) (hf : ∀ t ∈ l, -B ≤ f t ∧ f t ≤ B) :
    acc0 - (l.length : Int) * B ≤ l.foldl (fun a t => a + f t) acc0 ∧
    l.foldl (fun a t => a + f t) acc0 ≤ acc0 + (l.length : Int) * B := by
  induction l generalizing acc0 with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl, List.length_cons]
    have ht := hf t (List.mem_cons_self ..)
    have hr := ih (acc0 + f t) (fun x hx => hf x (List.mem_cons_of_mem t hx))
    have hMul : ((rest.length + 1 : Nat) : Int) * B = (rest.length : Int) * B + B := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem vkce_i128_hi_val_bound (x : VkabI128Model) (hLo : x.lo < 2 ^ 64)
    (hHi1 : -vkceShellHiMax ≤ x.hi) (hHi2 : x.hi ≤ vkceShellHiMax) :
    -(2 ^ 115 : Int) ≤ vkabI128Val x ∧ vkabI128Val x ≤ (2 ^ 115 : Int) := by
  unfold vkabI128Val vkceShellHiMax at *; omega

private theorem vkce_det_sign_ext_neg (det : Int) (hDet : -(2 ^ 45 : Int) ≤ det ∧ det < 0) :
    ((0 : BitVec 64) - 1#64).toInt * (2 ^ 64 : Int) + ((BitVec.ofInt 64 det).toNat : Int) = det :=
      by
  have hIn : vkceInI64 det := ⟨by omega, by omega⟩
  have hToInt := vkce_bv64_ofInt_toInt hIn
  rw [BitVec.toInt_eq_toNat_cond] at hToInt
  have hm1 : ((0 : BitVec 64) - 1#64).toInt = -1 := rfl
  rw [hm1]; split at hToInt <;> omega

private theorem vkce_det_sign_ext_nonneg (det : Int) (hDet : 0 ≤ det ∧ det ≤ 2 ^ 45) :
    (0 : BitVec 64).toInt * (2 ^ 64 : Int) + ((BitVec.ofInt 64 det).toNat : Int) = det := by
  have hIn : vkceInI64 det := ⟨by omega, by omega⟩
  have hToInt := vkce_bv64_ofInt_toInt hIn
  rw [BitVec.toInt_eq_toNat_cond] at hToInt
  have h0 : (0 : BitVec 64).toInt = 0 := rfl
  rw [h0]; split at hToInt <;> omega

private theorem vkce_tri3RoArrayAt_frame {P : Mem 64 → Prop} {m mR : Mem 64}
    {base : BitVec 64} {tris : List VkceTri3Model}
    (hm : (P ⋆ Eq mR) m) (hA : VkceTri3RoArrayAt base tris mR) :
    VkceTri3RoArrayAt base tris m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  intro k hk
  rcases hA k hk with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7, loadVal_frame hEq l8,
    loadVal_frame hEq l9⟩

private theorem vkce_i128_ofInt_val_id (x : VkabI128Model) (hl : x.lo < 2 ^ 64)
    (hh : vkceInI64 x.hi) : vkabI128OfInt (vkabI128Val x) = x := by
  have hIn : vkceInI128 (vkabI128Val x) := by unfold vkabI128Val; omega
  have hEq := vkce_i128_val_ofInt hIn
  have hRg := vkce_i128_ofInt_range hIn
  unfold vkabI128Val at hIn hEq hRg
  cases x with | mk xlo xhi =>
    dsimp only at hIn hEq hRg hl hh ⊢
    have hLoEq : (vkabI128OfInt (xhi * 2 ^ 64 + ↑xlo)).lo = xlo := by omega
    have hHiEq : (vkabI128OfInt (xhi * 2 ^ 64 + ↑xlo)).hi = xhi := by omega
    cases hM : vkabI128OfInt (xhi * 2 ^ 64 + ↑xlo) with | mk mlo mhi =>
      rw [hM] at hLoEq hHiEq; dsimp only at hLoEq hHiEq; subst hLoEq; subst hHiEq
      exact hM

private theorem vkce_i128_unpack {q : BitVec 64} {v : VkabI128Model} {P : Mem 64 → Prop}
    {mx : Mem 64} (hq : (VkceI128At q v ⋆ P) mx) :
    v.lo < 2 ^ 64 ∧ vkceInI64 v.hi ∧
    (cell64 q (BitVec.ofNat 64 v.lo) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 v.hi) ⋆ P) mx := by
  obtain ⟨ma, mb, hua, hdja, ⟨hl, hh, hc⟩, hP⟩ := sep_iff.mp hq
  have h0 : ((cell64 q (BitVec.ofNat 64 v.lo) ⋆
      cell64 (q + 8#64) (BitVec.ofInt 64 v.hi)) ⋆ P) mx :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, hc, hP⟩
  exact ⟨hl, hh, by fperm h0⟩

private theorem vkce_i128_pack {q : BitVec 64} {v : VkabI128Model} {P : Mem 64 → Prop}
    {mx : Mem 64} (hl : v.lo < 2 ^ 64) (hh : vkceInI64 v.hi)
    (hq : (cell64 q (BitVec.ofNat 64 v.lo) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 v.hi) ⋆ P) mx) :
    (VkceI128At q v ⋆ P) mx := by
  have h0 : ((cell64 q (BitVec.ofNat 64 v.lo) ⋆
      cell64 (q + 8#64) (BitVec.ofInt 64 v.hi)) ⋆ P) mx := by fperm hq
  obtain ⟨ma, mb, hua, hdja, hc, hP⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hl, hh, hc⟩, hP⟩

private theorem vkce_volAcc_extract {p : BitVec 64} {a : VkceVolAreaAccModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkceVolAreaAccAt p a ⋆ R) m) :
    a.nTris < 2 ^ 64 ∧ a.pad < 2 ^ 64 ∧
    a.vol6.lo < 2 ^ 64 ∧ vkceInI64 a.vol6.hi ∧
    a.vol6Lo.lo < 2 ^ 64 ∧ vkceInI64 a.vol6Lo.hi ∧
    a.vol6Hi.lo < 2 ^ 64 ∧ vkceInI64 a.vol6Hi.hi ∧
    a.area2Sq.lo < 2 ^ 64 ∧ vkceInI64 a.area2Sq.hi ∧
    a.area2Lo.lo < 2 ^ 64 ∧ vkceInI64 a.area2Lo.hi ∧
    a.area2Hi.lo < 2 ^ 64 ∧ vkceInI64 a.area2Hi.hi ∧
    a.vol6Err.lo < 2 ^ 64 ∧ vkceInI64 a.vol6Err.hi ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 a.vol6.hi) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 a.area2Sq.hi) ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 a.area2Lo.hi) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 a.area2Hi.hi) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 a.vol6Err.hi) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 a.nTris) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hn, hpad, hS⟩, hR⟩ := sep_iff.mp hm
  have hAll : ((VkceI128At p a.vol6 ⋆ VkceI128At (p + 16#64) a.vol6Lo ⋆
      VkceI128At (p + 32#64) a.vol6Hi ⋆ VkceI128At (p + 48#64) a.area2Sq ⋆
      VkceI128At (p + 64#64) a.area2Lo ⋆ VkceI128At (p + 80#64) a.area2Hi ⋆
      VkceI128At (p + 96#64) a.vol6Err ⋆ cell64 (p + 112#64) (BitVec.ofNat 64 a.nTris) ⋆
      cell64 (p + 120#64) (BitVec.ofNat 64 a.pad)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hR⟩
  have hLoadHi : ∀ {q : BitVec 64} {v : VkabI128Model} {Q : Mem 64 → Prop},
      (VkceI128At q v ⋆ Q) m →
      v.lo < 2 ^ 64 ∧ vkceInI64 v.hi ∧ loadVal m i64 (q + 8#64) = some (BitVec.ofInt 64 v.hi) := by
    intro q v Q hq
    obtain ⟨hl, hh, hc⟩ := vkce_i128_unpack hq
    exact ⟨hl, hh, loadVal_cell64 (fperm% hc : (cell64 (q + 8#64) _ ⋆ _) m)⟩
  have hV6 := hLoadHi (fperm% hAll : (VkceI128At p a.vol6 ⋆ _) m)
  have hVLo := hLoadHi (fperm% hAll : (VkceI128At (p + 16#64) a.vol6Lo ⋆ _) m)
  have hVHi := hLoadHi (fperm% hAll : (VkceI128At (p + 32#64) a.vol6Hi ⋆ _) m)
  have hSq := hLoadHi (fperm% hAll : (VkceI128At (p + 48#64) a.area2Sq ⋆ _) m)
  have hLo := hLoadHi (fperm% hAll : (VkceI128At (p + 64#64) a.area2Lo ⋆ _) m)
  have hHi := hLoadHi (fperm% hAll : (VkceI128At (p + 80#64) a.area2Hi ⋆ _) m)
  have hErr := hLoadHi (fperm% hAll : (VkceI128At (p + 96#64) a.vol6Err ⋆ _) m)
  have hNt : loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 a.nTris) :=
    loadVal_cell64 (fperm% hAll : (cell64 (p + 112#64) (BitVec.ofNat 64 a.nTris) ⋆ _) m)
  have hp56 : p + 48#64 + 8#64 = p + 56#64 := by rw [BitVec.add_assoc]; congr 1
  have hp72 : p + 64#64 + 8#64 = p + 72#64 := by rw [BitVec.add_assoc]; congr 1
  have hp88 : p + 80#64 + 8#64 = p + 88#64 := by rw [BitVec.add_assoc]; congr 1
  have hp104 : p + 96#64 + 8#64 = p + 104#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hp56] at hSq; rw [hp72] at hLo; rw [hp88] at hHi; rw [hp104] at hErr
  exact ⟨hn, hpad, hV6.1, hV6.2.1, hVLo.1, hVLo.2.1, hVHi.1, hVHi.2.1, hSq.1, hSq.2.1,
    hLo.1, hLo.2.1, hHi.1, hHi.2.1, hErr.1, hErr.2.1,
    hV6.2.2, hSq.2.2, hLo.2.2, hHi.2.2, hErr.2.2, hNt⟩

private theorem vkce_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

private theorem vkce_tri_det_bv (t : VkceTri3Model) :
    BitVec.ofInt 64 t.x0 * (BitVec.ofInt 64 t.y1 * BitVec.ofInt 64 t.z2 -
      BitVec.ofInt 64 t.z1 * BitVec.ofInt 64 t.y2) +
    BitVec.ofInt 64 t.y0 * (BitVec.ofInt 64 t.z1 * BitVec.ofInt 64 t.x2 -
      BitVec.ofInt 64 t.x1 * BitVec.ofInt 64 t.z2) +
    BitVec.ofInt 64 t.z0 * (BitVec.ofInt 64 t.x1 * BitVec.ofInt 64 t.y2 -
      BitVec.ofInt 64 t.y1 * BitVec.ofInt 64 t.x2) = BitVec.ofInt 64 (vkceTriDet t) := by
  simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_sub, vkce_bv64_ofInt_add, vkceTriDet]

private theorem vkce_tri_normSq_bv (t : VkceTri3Model) :
    let ax := BitVec.ofInt 64 t.x1 - BitVec.ofInt 64 t.x0
    let ay := BitVec.ofInt 64 t.y1 - BitVec.ofInt 64 t.y0
    let az := BitVec.ofInt 64 t.z1 - BitVec.ofInt 64 t.z0
    let bx := BitVec.ofInt 64 t.x2 - BitVec.ofInt 64 t.x0
    let by_ := BitVec.ofInt 64 t.y2 - BitVec.ofInt 64 t.y0
    let bz := BitVec.ofInt 64 t.z2 - BitVec.ofInt 64 t.z0
    let nx := ay * bz - az * by_
    let ny := az * bx - ax * bz
    let nz := ax * by_ - ay * bx
    nx * nx + ny * ny + nz * nz = BitVec.ofNat 64 (vkceTriNormSq t) := by
  dsimp only
  simp only [vkce_bv64_ofInt_sub, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add]
  unfold vkceTriNormSq; dsimp only
  have h1 := vkce_int_sq_nonneg ((t.y1 - t.y0) * (t.z2 - t.z0) - (t.z1 - t.z0) * (t.y2 - t.y0))
  have h2 := vkce_int_sq_nonneg ((t.z1 - t.z0) * (t.x2 - t.x0) - (t.x1 - t.x0) * (t.z2 - t.z0))
  have h3 := vkce_int_sq_nonneg ((t.x1 - t.x0) * (t.y2 - t.y0) - (t.y1 - t.y0) * (t.x2 - t.x0))
  have hEq : ∀ z : Int, 0 ≤ z → BitVec.ofInt 64 z = BitVec.ofNat 64 z.toNat := fun z hz => by
    have : z = (z.toNat : Int) := by omega
    rw [this]; rfl
  exact hEq _ (by omega)

private theorem vkce_volAcc_pfx_bounds (tris : List VkceTri3Model) (hNLe : tris.length ≤ 16384)
    (hAllValid : ∀ t ∈ tris, VkceTri3Valid t)
    {bV6 bSq bErr bLo bHi : Int}
    (hB : (-2 ^ 115 ≤ bV6 ∧ bV6 ≤ 2 ^ 115) ∧ (-2 ^ 115 ≤ bErr ∧ bErr ≤ 2 ^ 115) ∧
          (-2 ^ 115 ≤ bSq ∧ bSq ≤ 2 ^ 115) ∧ (-2 ^ 115 ≤ bLo ∧ bLo ≤ 2 ^ 115) ∧
          (-2 ^ 115 ≤ bHi ∧ bHi ≤ 2 ^ 115))
    (k : Nat) (hk : k ≤ tris.length) :
    (-(2 ^ 120 : Int) ≤ (tris.take k).foldl (fun a t => a + vkceTriDet t) bV6 ∧
      (tris.take k).foldl (fun a t => a + vkceTriDet t) bV6 ≤ 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ (tris.take k).foldl (fun a t => a + (vkceTriNormSq t : Int)) bSq ∧
      (tris.take k).foldl (fun a t => a + (vkceTriNormSq t : Int)) bSq ≤ 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ (tris.take k).foldl (fun a t => a + (vkceTriVol6Err t : Int)) bErr ∧
      (tris.take k).foldl (fun a t => a + (vkceTriVol6Err t : Int)) bErr ≤ 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ (tris.take k).foldl (fun a t => a + (vkceTriArea2Lo t : Int)) bLo ∧
      (tris.take k).foldl (fun a t => a + (vkceTriArea2Lo t : Int)) bLo ≤ 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ (tris.take k).foldl (fun a t => a + (vkceTriArea2Hi t : Int)) bHi ∧
      (tris.take k).foldl (fun a t => a + (vkceTriArea2Hi t : Int)) bHi ≤ 2 ^ 120) := by
  have hMem : ∀ t ∈ tris.take k, VkceTri3Valid t := fun t ht =>
    hAllValid t (List.mem_of_mem_take ht)
  have hLenT : (tris.take k).length ≤ 16384 := by rw [List.length_take]; omega
  have h1 := vkce_foldl_tri_bound (tris.take k) vkceTriDet (2 ^ 45) bV6 (by decide)
    (fun t ht => vkce_tri_det_bound (hMem t ht))
  have h2 := vkce_foldl_tri_bound (tris.take k) (fun t => (vkceTriNormSq t : Int))
    (2 ^ 64) bSq (by decide)
    (fun t ht => ⟨by omega, by have := vkce_tri_normSq_bound (hMem t ht); omega⟩)
  have h3 := vkce_foldl_tri_bound (tris.take k) (fun t => (vkceTriVol6Err t : Int))
    (2 ^ 50) bErr (by decide)
    (fun t ht => ⟨by omega, by have := (vkce_tri_normSq_bound (hMem t ht)).2.2.2.1; omega⟩)
  have h4 := vkce_foldl_tri_bound (tris.take k) (fun t => (vkceTriArea2Lo t : Int))
    (2 ^ 32) bLo (by decide)
    (fun t ht => ⟨by omega, by have := (vkce_tri_normSq_bound (hMem t ht)).2.1; omega⟩)
  have h5 := vkce_foldl_tri_bound (tris.take k) (fun t => (vkceTriArea2Hi t : Int))
    (2 ^ 36) bHi (by decide)
    (fun t ht => ⟨by omega, by have := (vkce_tri_normSq_bound (hMem t ht)).2.2.2.2; omega⟩)
  have hL : ((tris.take k).length : Int) ≤ 16384 := Int.ofNat_le.mpr hLenT
  rcases hB with ⟨hb1, hb2, hb3, hb4, hb5⟩
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Helper 16a: reusable `if (v < 0) av = 0 - v;` absolute-value join (used 6x). -/
private theorem vkce_volAcc_abs1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : Int} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hv : -32768 ≤ v ∧ v ≤ 32768)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 v.natAbs, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons k Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 v), Arg.imm 0, ()) } fun c =>
          Expr.jnz (Arg.var c.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 v), ()) } fun nv =>
             Expr.jump Js.1 (Arg.var nv.1, ()))
            (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 v), ())))) m := by
  have hIn : vkceInI64 v := ⟨by omega, by omega⟩
  apply wp_join_group (ts := [i64])
    (P := fun (av, ()) ml => m = ml ∧ av = BitVec.ofNat 64 v.natAbs)
  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk
  · intro _ _; sym =>
      fsteps_nogrp
      · ftactic =>
          have hLt : v < 0 := (vkce_bv64_slt_iff hIn ⟨by decide, by decide⟩).mp hc
          exact ⟨rfl, by rw [vkce_bv64_neg_ofInt]; exact vkce_ofInt_natAbs_neg hLt⟩
      · ftactic =>
          have hGe : ¬ v < 0 := fun hLt => by
            have hT := (vkce_bv64_slt_iff hIn ⟨by decide, by decide⟩).mpr hLt
            change (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true at hT
            rw [hT] at hc; cases hc
          exact ⟨rfl, vkce_ofInt_natAbs_nonneg hGe⟩

/-- Helper 16b: pure-Lean separation helper for `reset_acc == 1` zeroing of `VkceVolAreaAccAt`. -/
private theorem vkce_volAcc_zero16_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {pAcc : BitVec 64} {acc0 : VkceVolAreaAccModel} {Jz : Cont []}
    (hAcc : (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m)
    (hJz : ∀ mZ, (VkceVolAreaAccAt pAcc
      ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
       vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
       vkabI128OfInt 0, 0, 0⟩ ⋆ Eq mR) mZ → Jz () mZ) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 0) (Arg.var pAcc)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 8,
         ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 16,
          ()) } fun p =>
         Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 24,
           ()) } fun p =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 32,
            ()) } fun p =>
           Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
             Arg.imm 40, ()) } fun p =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
              Arg.imm 48, ()) } fun p =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
               Arg.imm 56, ()) } fun p =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                Arg.imm 64, ()) } fun p =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                 Arg.imm 72, ()) } fun p =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                  Arg.imm 80, ()) } fun p =>
                 Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                   Arg.imm 88, ()) } fun p =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                    Arg.imm 96, ()) } fun p =>
                   Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                     Arg.imm 104, ()) } fun p =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                      Arg.imm 112, ()) } fun p =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                       Arg.imm 120, ()) } fun p =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p.1)
                      (Expr.jump Jz ()))))))))))))))))) m := by
  obtain ⟨mA, mR', huA, hdjA, ⟨_, _, hS⟩, rfl⟩ := sep_iff.mp hAcc
  have h0 : ((VkceI128At pAcc acc0.vol6 ⋆ VkceI128At (pAcc + 16#64) acc0.vol6Lo ⋆
      VkceI128At (pAcc + 32#64) acc0.vol6Hi ⋆ VkceI128At (pAcc + 48#64) acc0.area2Sq ⋆
      VkceI128At (pAcc + 64#64) acc0.area2Lo ⋆ VkceI128At (pAcc + 80#64) acc0.area2Hi ⋆
      VkceI128At (pAcc + 96#64) acc0.vol6Err ⋆ cell64 (pAcc + 112#64) (BitVec.ofNat 64 acc0.nTris) ⋆
      cell64 (pAcc + 120#64) (BitVec.ofNat 64 acc0.pad)) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mA, mR, huA, hdjA, hS, rfl⟩
  obtain ⟨_, _, u1⟩ := vkce_i128_unpack (fperm% h0 : (VkceI128At pAcc _ ⋆ _) m)
  obtain ⟨_, _, u2⟩ := vkce_i128_unpack (fperm% u1 : (VkceI128At (pAcc + 16#64) _ ⋆ _) m)
  obtain ⟨_, _, u3⟩ := vkce_i128_unpack (fperm% u2 : (VkceI128At (pAcc + 32#64) _ ⋆ _) m)
  obtain ⟨_, _, u4⟩ := vkce_i128_unpack (fperm% u3 : (VkceI128At (pAcc + 48#64) _ ⋆ _) m)
  obtain ⟨_, _, u5⟩ := vkce_i128_unpack (fperm% u4 : (VkceI128At (pAcc + 64#64) _ ⋆ _) m)
  obtain ⟨_, _, u6⟩ := vkce_i128_unpack (fperm% u5 : (VkceI128At (pAcc + 80#64) _ ⋆ _) m)
  obtain ⟨_, _, u7⟩ := vkce_i128_unpack (fperm% u6 : (VkceI128At (pAcc + 96#64) _ ⋆ _) m)
  have ha24 : pAcc + 16#64 + 8#64 = pAcc + 24#64 := by rw [BitVec.add_assoc]; congr 1
  have ha40 : pAcc + 32#64 + 8#64 = pAcc + 40#64 := by rw [BitVec.add_assoc]; congr 1
  have ha56 : pAcc + 48#64 + 8#64 = pAcc + 56#64 := by rw [BitVec.add_assoc]; congr 1
  have ha72 : pAcc + 64#64 + 8#64 = pAcc + 72#64 := by rw [BitVec.add_assoc]; congr 1
  have ha88 : pAcc + 80#64 + 8#64 = pAcc + 88#64 := by rw [BitVec.add_assoc]; congr 1
  have ha104 : pAcc + 96#64 + 8#64 = pAcc + 104#64 := by rw [BitVec.add_assoc]; congr 1
  rw [ha24, ha40, ha56, ha72, ha88, ha104] at u7
  obtain ⟨o0, s0⟩ := store_cell64 (0 : BitVec 64) (fperm% u7 : (cell64 pAcc _ ⋆ _) m)
  obtain ⟨o1, s1⟩ := store_cell64 (0 : BitVec 64) (fperm% s0 : (cell64 (pAcc + 8#64) _ ⋆ _) _)
  obtain ⟨o2, s2⟩ := store_cell64 (0 : BitVec 64) (fperm% s1 : (cell64 (pAcc + 16#64) _ ⋆ _) _)
  obtain ⟨o3, s3⟩ := store_cell64 (0 : BitVec 64) (fperm% s2 : (cell64 (pAcc + 24#64) _ ⋆ _) _)
  obtain ⟨o4, s4⟩ := store_cell64 (0 : BitVec 64) (fperm% s3 : (cell64 (pAcc + 32#64) _ ⋆ _) _)
  obtain ⟨o5, s5⟩ := store_cell64 (0 : BitVec 64) (fperm% s4 : (cell64 (pAcc + 40#64) _ ⋆ _) _)
  obtain ⟨o6, s6⟩ := store_cell64 (0 : BitVec 64) (fperm% s5 : (cell64 (pAcc + 48#64) _ ⋆ _) _)
  obtain ⟨o7, s7⟩ := store_cell64 (0 : BitVec 64) (fperm% s6 : (cell64 (pAcc + 56#64) _ ⋆ _) _)
  obtain ⟨o8, s8⟩ := store_cell64 (0 : BitVec 64) (fperm% s7 : (cell64 (pAcc + 64#64) _ ⋆ _) _)
  obtain ⟨o9, s9⟩ := store_cell64 (0 : BitVec 64) (fperm% s8 : (cell64 (pAcc + 72#64) _ ⋆ _) _)
  obtain ⟨o10, s10⟩ := store_cell64 (0 : BitVec 64) (fperm% s9 : (cell64 (pAcc + 80#64) _ ⋆ _) _)
  obtain ⟨o11, s11⟩ := store_cell64 (0 : BitVec 64) (fperm% s10 : (cell64 (pAcc + 88#64) _ ⋆ _) _)
  obtain ⟨o12, s12⟩ := store_cell64 (0 : BitVec 64) (fperm% s11 : (cell64 (pAcc + 96#64) _ ⋆ _) _)
  obtain ⟨o13, s13⟩ := store_cell64 (0 : BitVec 64) (fperm% s12 : (cell64 (pAcc + 104#64) _ ⋆ _) _)
  obtain ⟨o14, s14⟩ := store_cell64 (0 : BitVec 64) (fperm% s13 : (cell64 (pAcc + 112#64) _ ⋆ _) _)
  obtain ⟨o15, s15⟩ := store_cell64 (0 : BitVec 64) (fperm% s14 : (cell64 (pAcc + 120#64) _ ⋆ _) _)
  have hPackZ : ∀ {q : BitVec 64} {P : Mem 64 → Prop} {mx : Mem 64},
      (cell64 q 0#64 ⋆ cell64 (q + 8#64) 0#64 ⋆ P) mx →
      (VkceI128At q (vkabI128OfInt 0) ⋆ P) mx :=
    fun hq => vkce_i128_pack (by decide) ⟨by decide, by decide⟩ hq
  have p1 := hPackZ (q := pAcc) (fperm% s15)
  have p2 := hPackZ (q := pAcc + 16#64) (by rw [ha24]; fperm p1)
  have p3 := hPackZ (q := pAcc + 32#64) (by rw [ha40]; fperm p2)
  have p4 := hPackZ (q := pAcc + 48#64) (by rw [ha56]; fperm p3)
  have p5 := hPackZ (q := pAcc + 64#64) (by rw [ha72]; fperm p4)
  have p6 := hPackZ (q := pAcc + 80#64) (by rw [ha88]; fperm p5)
  have p7 := hPackZ (q := pAcc + 96#64) (by rw [ha104]; fperm p6)
  have pAll := (fperm% p7 : ((VkceI128At pAcc (vkabI128OfInt 0) ⋆
    VkceI128At (pAcc + 16#64) (vkabI128OfInt 0) ⋆
      VkceI128At (pAcc + 32#64) (vkabI128OfInt 0) ⋆ VkceI128At (pAcc + 48#64) (vkabI128OfInt 0) ⋆
      VkceI128At (pAcc + 64#64) (vkabI128OfInt 0) ⋆ VkceI128At (pAcc + 80#64) (vkabI128OfInt 0) ⋆
      VkceI128At (pAcc + 96#64) (vkabI128OfInt 0) ⋆ cell64 (pAcc + 112#64) 0#64 ⋆
      cell64 (pAcc + 120#64) 0#64) ⋆ Eq mR) _)
  obtain ⟨mz1, mz2, huz, hdjz, hSz, hRz⟩ := sep_iff.mp pAll
  have hRes : (VkceVolAreaAccAt pAcc ⟨vkabI128OfInt 0, vkabI128OfInt 0,
      vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
      vkabI128OfInt 0, 0, 0⟩ ⋆ Eq mR) (mz1.union mz2) :=
    sep_iff.mpr ⟨mz1, mz2, rfl, hdjz, ⟨by decide, by decide, hSz⟩, hRz⟩
  rw [huz] at hRes
  clear hAcc h0 hS u1 u2 u3 u4 u5 u6 u7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    p1 p2 p3 p4 p5 p6 p7 pAll hSz hRz
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o0
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o1
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o2
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o3
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o4
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o5
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o6
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o7
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o8
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o9
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o10
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o11
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o12
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o13
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o14
    fsteps_nogrp; ftactic => apply vkce_wp_store64_arg o15
    fsteps_nogrp
    ftactic => exact hRes

/-- Helper 16c: post-loop `vol6_lo = vol6 - err`, `vol6_hi = vol6 + err`, `n_tris += n`, `return 1`.
-/
private theorem vkce_volAcc_finalize_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mlk mR : Mem 64}
    {pAcc nTris resetAcc : BitVec 64} {tris : List VkceTri3Model}
    {acc0 stF : VkceVolAreaAccModel}
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSub : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec)
    (hLen : tris.length = nTris.toNat) (hNLe : nTris.toNat ≤ 16384)
    (hRstLe : resetAcc.toNat ≤ 1)
    (hNoCap : ¬ (resetAcc.toNat = 0 ∧
      (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)))
    (hStK : (VkceVolAreaAccAt pAcc stF ⋆ Eq mR) mlk)
    (hV6B : -(2 ^ 120 : Int) ≤ vkabI128Val stF.vol6 ∧ vkabI128Val stF.vol6 ≤ 2 ^ 120)
    (hErrB : -(2 ^ 120 : Int) ≤ vkabI128Val stF.vol6Err ∧ vkabI128Val stF.vol6Err ≤ 2 ^ 120)
    (hFinEq : vkceAccPolyVolArea acc0 tris resetAcc.toNat =
      { vol6 := stF.vol6
        vol6Lo := vkabI128OfInt (vkabI128Val stF.vol6 - vkabI128Val stF.vol6Err)
        vol6Hi := vkabI128OfInt (vkabI128Val stF.vol6 + vkabI128Val stF.vol6Err)
        area2Sq := stF.area2Sq, area2Lo := stF.area2Lo, area2Hi := stF.area2Hi
        vol6Err := stF.vol6Err
        nTris := (if resetAcc.toNat = 1 then 0 else acc0.nTris) + tris.length
        pad := stF.pad })
    (hNt0 : stF.nTris = if resetAcc.toNat = 1 then 0 else acc0.nTris)
    (hOk : ∀ m', (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris resetAcc.toNat) ⋆ Eq mR) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var pAcc) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 16,
         ()) } fun p =>
       Expr.store (Arg.var ld) (Arg.var p.1)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 8,
         ()) } fun p =>
        Expr.load i64 (Arg.var p.1) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 24,
          ()) } fun p =>
        Expr.store (Arg.var ld) (Arg.var p.1)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 16,
          ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 96,
           ()) } fun p1 =>
         Expr.load i64 (Arg.var p1.1) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 104,
           ()) } fun p2 =>
         Expr.load i64 (Arg.var p2.1) fun ld1 =>
         Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_sub_i128"
           (Arg.var p.1, Arg.var ld, Arg.var ld1, ()) fun _ =>
         Expr.load i64 (Arg.var pAcc) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 32,
           ()) } fun p =>
         Expr.store (Arg.var ld) (Arg.var p.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 8,
           ()) } fun p =>
          Expr.load i64 (Arg.var p.1) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 40,
            ()) } fun p =>
          Expr.store (Arg.var ld) (Arg.var p.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 32,
            ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 96,
             ()) } fun p1 =>
           Expr.load i64 (Arg.var p1.1) fun ld =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
             Arg.imm 104, ()) } fun p2 =>
           Expr.load i64 (Arg.var p2.1) fun ld1 =>
           Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_add_i128"
             (Arg.var p.1, Arg.var ld, Arg.var ld1, ()) fun _ =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
             Arg.imm 112, ()) } fun p =>
           Expr.load i64 (Arg.var p.1) fun ld =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld,
             Arg.var nTris, ()) } fun p1 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
             Arg.imm 112, ()) } fun p2 =>
           Expr.store (Arg.var p1.1) (Arg.var p2.1)
           (Expr.ret (Arg.imm 1, ()))))))) mlk := by
  obtain ⟨mF, mR', huF, hdjF, ⟨hnF, hpadF, hSF⟩, rfl⟩ := sep_iff.mp hStK
  have hAllF : ((VkceI128At pAcc stF.vol6 ⋆ VkceI128At (pAcc + 16#64) stF.vol6Lo ⋆
      VkceI128At (pAcc + 32#64) stF.vol6Hi ⋆ VkceI128At (pAcc + 48#64) stF.area2Sq ⋆
      VkceI128At (pAcc + 64#64) stF.area2Lo ⋆ VkceI128At (pAcc + 80#64) stF.area2Hi ⋆
      VkceI128At (pAcc + 96#64) stF.vol6Err ⋆ cell64 (pAcc + 112#64) (BitVec.ofNat 64 stF.nTris) ⋆
      cell64 (pAcc + 120#64) (BitVec.ofNat 64 stF.pad)) ⋆ Eq mR) mlk :=
    sep_iff.mpr ⟨mF, mR, huF, hdjF, hSF, rfl⟩
  have hp24 : pAcc + 16#64 + 8#64 = pAcc + 24#64 := by rw [BitVec.add_assoc]; congr 1
  have hp40 : pAcc + 32#64 + 8#64 = pAcc + 40#64 := by rw [BitVec.add_assoc]; congr 1
  have hp104 : pAcc + 96#64 + 8#64 = pAcc + 104#64 := by rw [BitVec.add_assoc]; congr 1
  obtain ⟨hvLo64, hvHiI, hU1⟩ := vkce_i128_unpack (fperm% hAllF : (VkceI128At pAcc stF.vol6 ⋆
    _) mlk)
  obtain ⟨_, _, hU2⟩ := vkce_i128_unpack (fperm% hU1 : (VkceI128At (pAcc + 16#64) stF.vol6Lo ⋆
    _) mlk)
  obtain ⟨heLo64, heHiI, hU3⟩ :=
    vkce_i128_unpack (fperm% hU2 : (VkceI128At (pAcc + 96#64) stF.vol6Err ⋆ _) mlk)
  rw [hp24, hp104] at hU3
  have hErrRe : (BitVec.ofInt 64 stF.vol6Err.hi).toInt * 2 ^ 64 +
      ((BitVec.ofNat 64 stF.vol6Err.lo).toNat : Int) = vkabI128Val stF.vol6Err := by
    rw [vkce_bv64_ofInt_toInt heHiI, vkce_bv64_ofNat_toNat heLo64]; rfl
  have lv6lo := loadVal_cell64 (fperm% hU3 : (cell64 pAcc _ ⋆ _) mlk)
  obtain ⟨o1, hS1⟩ :=
    store_cell64 (BitVec.ofNat 64 stF.vol6.lo) (fperm% hU3 : (cell64 (pAcc + 16#64) _ ⋆ _) mlk)
  have lv6hi := loadVal_cell64 (fperm% hS1 : (cell64 (pAcc + 8#64) _ ⋆ _) _)
  obtain ⟨o2, hS2⟩ :=
    store_cell64 (BitVec.ofInt 64 stF.vol6.hi) (fperm% hS1 : (cell64 (pAcc + 24#64) _ ⋆ _) _)
  have lelo := loadVal_cell64 (fperm% hS2 : (cell64 (pAcc + 96#64) _ ⋆ _) _)
  have lehi := loadVal_cell64 (fperm% hS2 : (cell64 (pAcc + 104#64) _ ⋆ _) _)
  have hP2H : VkceHold ((VkceI128At (pAcc + 16#64) stF.vol6 ⋆ _) _) :=
    ⟨vkce_i128_pack hvLo64 hvHiI (by rw [hp24]; fperm hS2)⟩
  have hOkH : VkceHold _ := ⟨hOk⟩
  clear hOk hStK hSF hAllF hU1 hU2 hU3 hS1 hS2
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lv6lo
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lv6hi
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lelo
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lehi
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, vkceSubI128Spec]
      refine ⟨stF.vol6, _, by rw [hErrRe]; constructor <;> omega, hP2H.val, fun m3 hM3 => ?_⟩
      rw [hErrRe] at hM3
      obtain ⟨_, _, hU4⟩ := vkce_i128_unpack (fperm% hM3 : (VkceI128At (pAcc + 32#64) stF.vol6Hi ⋆
        _) m3)
      rw [hp40] at hU4
      have lv6lo2 := loadVal_cell64 (fperm% hU4 : (cell64 pAcc _ ⋆ _) m3)
      obtain ⟨o3, hS3⟩ :=
        store_cell64 (BitVec.ofNat 64 stF.vol6.lo) (fperm% hU4 : (cell64 (pAcc + 32#64) _ ⋆ _) m3)
      have lv6hi2 := loadVal_cell64 (fperm% hS3 : (cell64 (pAcc + 8#64) _ ⋆ _) _)
      obtain ⟨o4, hS4⟩ :=
        store_cell64 (BitVec.ofInt 64 stF.vol6.hi) (fperm% hS3 : (cell64 (pAcc + 40#64) _ ⋆ _) _)
      have lelo2 := loadVal_cell64 (fperm% hS4 : (cell64 (pAcc + 96#64) _ ⋆ _) _)
      have lehi2 := loadVal_cell64 (fperm% hS4 : (cell64 (pAcc + 104#64) _ ⋆ _) _)
      have hP5H : VkceHold ((VkceI128At (pAcc + 32#64) stF.vol6 ⋆ _) _) :=
        ⟨vkce_i128_pack hvLo64 hvHiI (by rw [hp40]; fperm hS4)⟩
      clear hP2H hM3 hU4 hS3 hS4
      sym =>
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lv6lo2
        fsteps_nogrp; ftactic => apply vkce_wp_store64 o3
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lv6hi2
        fsteps_nogrp; ftactic => apply vkce_wp_store64 o4
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lelo2
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lehi2
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, vkceAddI128Spec]
          refine ⟨stF.vol6, _, by rw [hErrRe]; constructor <;> omega, hP5H.val, fun m6 hM6 => ?_⟩
          rw [hErrRe] at hM6
          have hP6a : (VkceI128At pAcc stF.vol6 ⋆ _) m6 := vkce_i128_pack hvLo64 hvHiI (fperm% hM6)
          have hP6b : (VkceI128At (pAcc + 96#64) stF.vol6Err ⋆ _) m6 :=
            vkce_i128_pack heLo64 heHiI (by rw [hp104]; fperm hP6a)
          have lnt6 := loadVal_cell64 (fperm% hP6b : (cell64 (pAcc + 112#64) _ ⋆ _) m6)
          obtain ⟨o5, hM7⟩ := store_cell64 (BitVec.ofNat 64 stF.nTris + nTris)
            (fperm% hP6b : (cell64 (pAcc + 112#64) _ ⋆ _) m6)
          have hM7H : VkceHold _ := ⟨hM7⟩
          clear hP5H hM6 hP6a hP6b hM7
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lnt6
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o5
            fsteps_nogrp
            ftactic =>
              apply hOkH.val _
              have hNtEq : BitVec.ofNat 64 stF.nTris + nTris =
                  BitVec.ofNat 64 ((if resetAcc.toNat = 1 then 0 else acc0.nTris) + tris.length) :=
                    by
                rw [hNt0, hLen, ← vkce_ofNat_add64]; congr 1
                exact BitVec.eq_of_toNat_eq (by simp)
              have hNtLt : (if resetAcc.toNat = 1 then 0 else acc0.nTris) + tris.length < 2 ^ 64 :=
                by
                by_cases hr1 : resetAcc.toNat = 1
                · rw [ite_eq_left hr1]; omega
                · rw [ite_eq_right hr1]
                  have hr0 : resetAcc.toNat = 0 := by omega
                  have hLe : acc0.nTris + tris.length ≤ 16384 := by
                    by_cases hGt : 16384 < acc0.nTris + tris.length
                    · exact absurd ⟨hr0, Or.inr hGt⟩ hNoCap
                    · omega
                  omega
              rw [hFinEq]
              have hM7' := hM7H.val
              rw [hNtEq] at hM7'
              have hPermF := (fperm% hM7' : ((VkceI128At pAcc stF.vol6 ⋆
                  VkceI128At (pAcc + 16#64) (vkabI128OfInt (vkabI128Val stF.vol6 -
                    vkabI128Val stF.vol6Err)) ⋆
                  VkceI128At (pAcc + 32#64) (vkabI128OfInt (vkabI128Val stF.vol6 +
                    vkabI128Val stF.vol6Err)) ⋆
                  VkceI128At (pAcc + 48#64) stF.area2Sq ⋆
                  VkceI128At (pAcc + 64#64) stF.area2Lo ⋆
                  VkceI128At (pAcc + 80#64) stF.area2Hi ⋆
                  VkceI128At (pAcc + 96#64) stF.vol6Err ⋆
                  cell64 (pAcc + 112#64)
                    (BitVec.ofNat 64 ((if resetAcc.toNat = 1 then 0 else acc0.nTris) +
                      tris.length)) ⋆
                  cell64 (pAcc + 120#64) (BitVec.ofNat 64 stF.pad)) ⋆ Eq mR) _)
              obtain ⟨m7a, m7b, hu7, hdj7, hS7, hR7⟩ := sep_iff.mp hPermF
              rw [← hNtEq] at hu7
              exact sep_iff.mpr ⟨m7a, m7b, hu7, hdj7, ⟨hNtLt, hpadF, hS7⟩, hR7⟩

/-- Helper 16d: 6 abs joins + `da2 = s_ceil + 2 * eps * l1` + `add_i128(&acc->area2_hi)` + loop
step. -/
private theorem vkce_volAcc_abs6_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m6 : Mem 64}
    {pAcc kBv : BitVec 64} {t : VkceTri3Model} {curHi : VkabI128Model}
    {R : Mem 64 → Prop} {Jk : Cont [i64]}
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hTV : VkceTri3Valid t)
    (hHiB : -(2 ^ 120 : Int) ≤ vkabI128Val curHi ∧ vkabI128Val curHi ≤ 2 ^ 120)
    (hMem : (VkceI128At (pAcc + 80#64) curHi ⋆ R) m6)
    (hNext : ∀ m7,
      (VkceI128At (pAcc + 80#64) (vkabI128OfInt (vkabI128Val curHi + (vkceTriArea2Hi t : Int))) ⋆
        R) m7 →
      Jk (kBv + (1 : BitVec 64), ()) m7) :
    let ax := BitVec.ofInt 64 t.x1 - BitVec.ofInt 64 t.x0
    let ay := BitVec.ofInt 64 t.y1 - BitVec.ofInt 64 t.y0
    let az := BitVec.ofInt 64 t.z1 - BitVec.ofInt 64 t.z0
    let bx := BitVec.ofInt 64 t.x2 - BitVec.ofInt 64 t.x0
    let by_ := BitVec.ofInt 64 t.y2 - BitVec.ofInt 64 t.y0
    let bz := BitVec.ofInt 64 t.z2 - BitVec.ofInt 64 t.z0
    let sc := BitVec.ofNat 64 (vkceTriArea2Ceil t)
    let eps := BitVec.ofNat 64 t.epsChord
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun aax =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun aay =>
              Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun aaz =>
                  Expr.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun abx =>
                      Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun aby =>
                          Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun abz =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var aax.1, Arg.var aay.1, ()) } fun l1 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var l1.1, Arg.var aaz.1, ()) } fun l2 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var l2.1, Arg.var abx.1, ()) } fun l3 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var l3.1, Arg.var aby.1, ()) } fun l4 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var l4.1, Arg.var abz.1, ()) } fun l5 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.imm 2, Arg.var eps, ()) } fun e2 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.var e2.1, Arg.var l5.1, ()) } fun e2l =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var sc, Arg.var e2l.1, ()) } fun da2 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var pAcc, Arg.imm 80, ()) } fun p80 =>
                              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_add_i128"
                                (Arg.var p80.1, Arg.var da2.1, Arg.imm 0, ()) fun _ =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var kBv, Arg.imm 1, ()) } fun kn =>
                              Expr.jump Jk (Arg.var kn.1, ())) Blocks.nil)
                            (fun Js =>
                              Expr.let_ { sig := [i64, i64],
                                          code := OpCode.cmp .slt i64 .bool rfl,
                                          args := (Arg.var bz, Arg.imm 0, ()) } fun c =>
                              Expr.jnz (Arg.var c.1)
                                (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                             args := (Arg.imm 0, Arg.var bz, ()) } fun nv =>
                                  Expr.jump Js.1 (Arg.var nv.1, ())) (Expr.jump Js.1 (Arg.var bz,
                                    ())))) Blocks.nil)
                        (fun Js => Expr.let_ (Op.mk
                          (OpCode.cmp .slt i64 .bool rfl)
                          (Arg.var by_, Arg.imm 0, ())) fun c =>
                          Expr.jnz (Arg.var c.1) (Expr.let_ (Op.mk
                            (OpCode.sub i64)
                            (Arg.imm 0, Arg.var by_, ())) fun nv =>
                              Expr.jump Js.1 (Arg.var nv.1, ())) (Expr.jump Js.1 (Arg.var by_,
                                ())))) Blocks.nil)
                    (fun Js => Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                           args := (Arg.var bx, Arg.imm 0, ()) } fun c =>
                      Expr.jnz (Arg.var c.1) (Expr.let_ (Op.mk
                        (OpCode.sub i64)
                        (Arg.imm 0, Arg.var bx, ())) fun nv =>
                          Expr.jump Js.1 (Arg.var nv.1, ())) (Expr.jump Js.1 (Arg.var bx,
                            ())))) Blocks.nil)
                (fun Js => Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                       args := (Arg.var az, Arg.imm 0, ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.let_ (Op.mk
                    (OpCode.sub i64)
                    (Arg.imm 0, Arg.var az, ())) fun nv => Expr.jump Js.1 (Arg.var nv.1,
                      ())) (Expr.jump Js.1 (Arg.var az, ())))) Blocks.nil)
            (fun Js => Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
              (Arg.var ay, Arg.imm 0, ()) } fun c =>
              Expr.jnz (Arg.var c.1) (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                (Arg.imm 0, Arg.var ay, ()) } fun nv => Expr.jump Js.1 (Arg.var nv.1,
                  ())) (Expr.jump Js.1 (Arg.var ay, ())))) Blocks.nil)
        (fun Js => Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
          (Arg.var ax, Arg.imm 0, ()) } fun c =>
          Expr.jnz (Arg.var c.1) (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
            (Arg.imm 0, Arg.var ax, ()) } fun nv => Expr.jump Js.1 (Arg.var nv.1,
              ())) (Expr.jump Js.1 (Arg.var ax, ())))) m6 := by
  dsimp only
  have hNsB := vkce_tri_normSq_bound hTV
  rcases hTV with ⟨bx0, by0, bz0, bx1, by1, bz1, bx2, by2, bz2, _⟩
  unfold vkceInCoord vkceCoordBound at bx0 by0 bz0 bx1 by1 bz1 bx2 by2 bz2
  simp only [vkce_bv64_ofInt_sub]
  refine vkce_volAcc_abs1_wp (by omega) <|
    vkce_volAcc_abs1_wp (by omega) <|
    vkce_volAcc_abs1_wp (by omega) <|
    vkce_volAcc_abs1_wp (by omega) <|
    vkce_volAcc_abs1_wp (by omega) <|
    vkce_volAcc_abs1_wp (by omega) ?_
  have hDa2 : BitVec.ofNat 64 (vkceTriArea2Ceil t) +
      (2 : BitVec 64) * BitVec.ofNat 64 t.epsChord *
      (BitVec.ofNat 64 (t.x1 - t.x0).natAbs + BitVec.ofNat 64 (t.y1 - t.y0).natAbs +
       BitVec.ofNat 64 (t.z1 - t.z0).natAbs + BitVec.ofNat 64 (t.x2 - t.x0).natAbs +
       BitVec.ofNat 64 (t.y2 - t.y0).natAbs + BitVec.ofNat 64 (t.z2 - t.z0).natAbs) =
      BitVec.ofNat 64 (vkceTriArea2Hi t) := by
    dsimp only [vkceTriArea2Hi]
    change _ + BitVec.ofNat 64 2 * _ * _ = _
    simp only [vkce_ofNat_add64, vkce_ofNat_mul64]
  have hMemH : VkceHold _ := ⟨hMem⟩; clear hMem
  have hNextH : VkceHold _ := ⟨hNext⟩; clear hNext
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, vkceAddI128Spec]
      rw [hDa2]
      refine ⟨curHi, R,
        by
          rw [h0I, vkce_bv64_ofNat_toNat (by have := hNsB.2.2.2.2; omega)]
          constructor <;> omega,
        hMemH.val, fun m7 hM7 => ?_⟩
      rw [h0I, Int.zero_mul, Int.zero_add, vkce_bv64_ofNat_toNat (by
        have := hNsB.2.2.2.2;
        omega)] at hM7
      have hM7H : VkceHold _ := ⟨hM7⟩; clear hM7
      sym =>
        fsteps_nogrp
        ftactic => exact hNextH.val m7 hM7H.val

/-- Helper 16e: `if (reset_acc == 0)` existing-accumulator capacity & range check. -/
private theorem vkce_volAcc_reset0_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nTris resetAcc pAcc : BitVec 64} {tris : List VkceTri3Model} {acc0 : VkceVolAreaAccModel}
    {Jr : Cont []}
    (hLen : tris.length = nTris.toNat) (hNLe : nTris.toNat ≤ 16384)
    (hNt64 : acc0.nTris < 2 ^ 64)
    (hV6Hi : vkceInI64 acc0.vol6.hi) (hErrHi : vkceInI64 acc0.vol6Err.hi)
    (hSqHi : vkceInI64 acc0.area2Sq.hi) (hLoHi : vkceInI64 acc0.area2Lo.hi)
    (hHiHi : vkceInI64 acc0.area2Hi.hi)
    (lV6Hi : loadVal m i64 (pAcc + 8#64) = some (BitVec.ofInt 64 acc0.vol6.hi))
    (lSqHi : loadVal m i64 (pAcc + 56#64) = some (BitVec.ofInt 64 acc0.area2Sq.hi))
    (lLoHi : loadVal m i64 (pAcc + 72#64) = some (BitVec.ofInt 64 acc0.area2Lo.hi))
    (lHiHi : loadVal m i64 (pAcc + 88#64) = some (BitVec.ofInt 64 acc0.area2Hi.hi))
    (lErrHi : loadVal m i64 (pAcc + 104#64) = some (BitVec.ofInt 64 acc0.vol6Err.hi))
    (lNt : loadVal m i64 (pAcc + 112#64) = some (BitVec.ofNat 64 acc0.nTris))
    (hCapRet : resetAcc.toNat = 0 →
      vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length → Q (5#64, ()) m)
    (hDegRet : ¬ (resetAcc.toNat = 0 ∧
      (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) →
      resetAcc.toNat = 0 → ¬ VkceAccInRange acc0 → Q (3#64, ()) m)
    (hJr : ∀ m', m = m' ∧
      ¬ (resetAcc.toNat = 0 ∧ (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) ∧
      (resetAcc.toNat = 0 → VkceAccInRange acc0) → Jr () m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
        (Arg.var resetAcc, Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc, Arg.imm 112,
           ()) } fun p =>
          Expr.load i64 (Arg.var p.1) fun nt =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var nt,
            Arg.imm 16384, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 5, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
              Arg.imm 112, ()) } fun p =>
             Expr.load i64 (Arg.var p.1) fun nt2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var nt2,
               Arg.var nTris, ()) } fun sm =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
               (Arg.var sm.1, Arg.imm 16384, ()) } fun c2 =>
             Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 5, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                 Arg.imm 8, ()) } fun p =>
                Expr.load i64 (Arg.var p.1) fun v =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
                  Arg.imm 1125899906842624, ()) } fun s =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                  (Arg.var s.1, Arg.imm 2251799813685248, ()) } fun c =>
                Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                    Arg.imm 104, ()) } fun p =>
                   Expr.load i64 (Arg.var p.1) fun v =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                     (Arg.var v, Arg.imm 0, ()) } fun c =>
                   Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAcc,
                       Arg.imm 104, ()) } fun p =>
                      Expr.load i64 (Arg.var p.1) fun v =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                        (Arg.var v, Arg.imm 1125899906842624, ()) } fun c =>
                      Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pAcc, Arg.imm 56, ()) } fun p =>
                         Expr.load i64 (Arg.var p.1) fun v =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp .slt i64 .bool rfl,
                                     args := (Arg.var v, Arg.imm 0, ()) } fun c =>
                         Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                             (Arg.var pAcc, Arg.imm 56, ()) } fun p =>
                            Expr.load i64 (Arg.var p.1) fun v =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                        args := (Arg.var v, Arg.imm 1125899906842624, ()) } fun c =>
                            Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var pAcc, Arg.imm 72, ()) } fun p =>
                               Expr.load i64 (Arg.var p.1) fun v =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                           args := (Arg.var v, Arg.imm 0, ()) } fun c =>
                               Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                   (Arg.var pAcc, Arg.imm 72, ()) } fun p =>
                                  Expr.load i64 (Arg.var p.1) fun v =>
                                  Expr.let_ { sig := [i64, i64], code :=
                                              OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var v,
                                      Arg.imm 1125899906842624, ()) } fun c =>
                                  Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                      (Arg.var pAcc, Arg.imm 88, ()) } fun p =>
                                     Expr.load i64 (Arg.var p.1) fun v =>
                                     Expr.let_ (Op.mk
                                    (OpCode.cmp .slt i64 .bool rfl)
                                    (Arg.var v, Arg.imm 0, ())) fun c =>
                                     Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                       (Expr.let_ (Op.mk
                                    (OpCode.add i64)
                                    (Arg.var pAcc, Arg.imm 88, ())) fun p =>
                                        Expr.load i64 (Arg.var p.1) fun v =>
                                        Expr.let_ (Op.mk
                                    (OpCode.cmp .ugt i64 .bool rfl)
                                    (Arg.var v, Arg.imm 1125899906842624, ())) fun c =>
                                        Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                          (Expr.jump Jr ()))))))))))))
         (Expr.jump Jr ())) m := by
  have hCapH : VkceHold _ := ⟨hCapRet⟩; have hDegH : VkceHold _ := ⟨hDegRet⟩
  have hJrH : VkceHold _ := ⟨hJr⟩; clear hCapRet hDegRet hJr
  have hSlt0 : ∀ {v : Int}, vkceInI64 v →
    ((BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0) :=
    fun {v} hv => vkce_bv64_slt_iff hv (⟨by decide, by decide⟩ : vkceInI64 0)
  have hGtMax : ∀ {v : Int}, vkceInI64 v → 0 ≤ v →
      (BitVec.toNat (1125899906842624 : BitVec 64) < (BitVec.ofInt 64 v).toNat ↔
        vkceShellHiMax < v) :=
    fun {v} hv h0 => by
      have hToN : (BitVec.ofInt 64 v).toNat = v.toNat := by
        have : v = (v.toNat : Int) := by omega
        rw [this]; exact vkce_bv64_ofNat_toNat (by omega)
      have hM : BitVec.toNat (1125899906842624 : BitVec 64) = 1125899906842624 := rfl
      rw [hToN, hM]; unfold vkceShellHiMax; omega
  have hGe0 : ∀ {v : Int}, vkceInI64 v → (BitVec.ofInt 64 v).slt (0 : BitVec 64) = false → 0 ≤ v :=
    fun {v} hv hf => by
      by_cases h : 0 ≤ v; · exact h
      · have hT := (hSlt0 hv).mpr (by omega); rw [hT] at hf; cases hf
  have hLeMax : ∀ {v : Int}, vkceInI64 v → 0 ≤ v →
      ¬ BitVec.toNat (1125899906842624 : BitVec 64) < (BitVec.ofInt 64 v).toNat →
      v ≤ vkceShellHiMax :=
    fun {v} hv h0 hf => by
      by_cases h : v ≤ vkceShellHiMax; · exact h
      · exact absurd ((hGtMax hv h0).mpr (by omega)) hf
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hr0 : resetAcc.toNat = 0 := by rw [hc]; rfl
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lNt
          fsteps_nogrp
          · ftactic =>
              have h16 : (16384 : BitVec 64).toNat = 16384 := rfl
              rw [h16, Nat.mod_eq_of_lt hNt64] at hc
              exact hCapH.val hr0 (Or.inl (by omega))
          · ftactic =>
              have hNtLe := hc
              have h16 : (16384 : BitVec 64).toNat = 16384 := rfl
              rw [h16, Nat.mod_eq_of_lt hNt64] at hNtLe
              sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lNt
                fsteps_nogrp
                · ftactic =>
                    rw [h16, Nat.mod_eq_of_lt (by omega)] at hc
                    exact hCapH.val hr0 (Or.inr (by omega))
                · ftactic =>
                    rw [h16, Nat.mod_eq_of_lt (by omega)] at hc
                    have hNc : ¬ (resetAcc.toNat = 0 ∧
                        (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) := by
                      unfold vkceMaxTris; omega
                    sym =>
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lV6Hi
                      fsteps_nogrp
                      · ftactic => exact hDegH.val hNc hr0 fun h => vkce_bv64_shift_fail hV6Hi (B :=
                          1125899906842624) (by decide) hc ⟨h.1, h.2.1⟩
                      · ftactic =>
                          have hV6Ok := hc; sym =>
                            fsteps_nogrp; ftactic => apply vkce_wp_load64 lErrHi
                            fsteps_nogrp
                            · ftactic =>
                                exact hDegH.val hNc hr0 fun h => by
                                  have := (hSlt0 hErrHi).mp hc; unfold VkceAccInRange at h; omega
                            · ftactic =>
                                have hE0 := hc; sym =>
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lErrHi
                                  fsteps_nogrp
                                  · ftactic =>
                                      have := (hGtMax hErrHi (hGe0 hErrHi hE0)).mp hc
                                      exact hDegH.val hNc hr0 fun h =>
                                        by unfold VkceAccInRange vkceShellHiMax at *; omega
                                  · ftactic =>
                                      have hE1 := hc; sym =>
                                        fsteps_nogrp; ftactic => apply vkce_wp_load64 lSqHi
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hDegH.val hNc hr0 fun h => by
                                              have := (hSlt0 hSqHi).mp hc
                                              unfold VkceAccInRange at h; omega
                                        · ftactic =>
                                            have hS0 := hc; sym =>
                                              fsteps_nogrp; ftactic => apply vkce_wp_load64 lSqHi
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have := (hGtMax hSqHi (hGe0 hSqHi hS0)).mp hc
                                                  exact hDegH.val hNc hr0 fun h => by
                                                    unfold VkceAccInRange vkceShellHiMax at *
                                                    omega
                                              · ftactic =>
                                                  have hS1 := hc; sym =>
                                                    fsteps_nogrp; ftactic =>
                                                      apply vkce_wp_load64 lLoHi
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact hDegH.val hNc hr0 fun h => by
                                                          have := (hSlt0 hLoHi).mp hc
                                                          unfold VkceAccInRange at h; omega
                                                    · ftactic =>
                                                        have hL0 := hc; sym =>
                                                          fsteps_nogrp; ftactic =>
                                                            apply vkce_wp_load64 lLoHi
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have :=
                                                                (hGtMax hLoHi (hGe0 hLoHi hL0)).mp
                                                                  hc
                                                              exact hDegH.val hNc hr0 fun h => by
                                                                unfold VkceAccInRange
                                                                  vkceShellHiMax at *; omega
                                                          · ftactic =>
                                                              have hL1 := hc; sym =>
                                                                fsteps_nogrp; ftactic =>
                                                                  apply vkce_wp_load64 lHiHi
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    exact hDegH.val hNc hr0
                                                                      fun h => by
                                                                        have := (hSlt0 hHiHi).mp hc
                                                                        unfold VkceAccInRange at h
                                                                        omega
                                                                · ftactic =>
                                                                    have hH0 := hc; sym =>
                                                                      fsteps_nogrp; ftactic =>
                                                                        apply vkce_wp_load64 lHiHi
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          have := (hGtMax hHiHi
                                                                            (hGe0 hHiHi hH0)).mp hc
                                                                          exact hDegH.val hNc hr0
                                                                            fun h => by
                                                                              unfold VkceAccInRange
                                                                                vkceShellHiMax at *
                                                                              omega
                                                                      · ftactic =>
                                                                          have hV6B :=
                                                                            vkce_bv64_shift_ok
                                                                              hV6Hi
                                                                              (B :=
                                                                                1125899906842624)
                                                                              (by decide) hV6Ok
                                                                          have hErr0 :=
                                                                            hGe0 hErrHi hE0
                                                                          have hSq0 :=
                                                                            hGe0 hSqHi hS0
                                                                          have hLo0 :=
                                                                            hGe0 hLoHi hL0
                                                                          have hHi0 :=
                                                                            hGe0 hHiHi hH0
                                                                          exact hJrH.val m ⟨rfl,
                                                                            hNc, fun _ =>
                                                                            ⟨hV6B.1, hV6B.2, hErr0,
                                                                              hLeMax hErrHi hErr0
                                                                                hE1,
                                                                             hSq0,
                                                                               hLeMax hSqHi hSq0
                                                                                 hS1,
                                                                             hLo0,
                                                                               hLeMax hLoHi hLo0
                                                                                 hL1,
                                                                             hHi0,
                                                                               hLeMax hHiHi hHi0
                                                                                 hc⟩⟩
    · ftactic =>
        have hrNe0 : resetAcc.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
        exact hJrH.val m ⟨rfl, fun h => hrNe0 h.1, fun h0 => absurd h0 hrNe0⟩

/-- Helper 16f: single-triangle range-check body in the validation loop (`k < n_tris`). -/
private theorem vkce_volAcc_val_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pTris kBv : BitVec 64} {t : VkceTri3Model} {Jv : Cont [i64]}
    (hTk : VkceTri3RoAt (pTris + kBv * 80#64) t m)
    (hFail : ¬ VkceTri3Valid t → Q (3#64, ()) m)
    (hPass : VkceTri3Valid t → Jv (kBv + (1 : BitVec 64), ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 80,
        ()) } fun o =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris, Arg.var o.1,
         ()) } fun p =>
       Expr.load i64 (Arg.var p.1) fun v =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v, Arg.imm 16384,
         ()) } fun s =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var s.1,
         Arg.imm 32768, ()) } fun c =>
       Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 80,
           ()) } fun o =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris,
            Arg.var o.1, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1, Arg.imm 8,
            ()) } fun p =>
          Expr.load i64 (Arg.var p.1) fun v =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v, Arg.imm 16384,
            ()) } fun s =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
            (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
          Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv,
              Arg.imm 80, ()) } fun o =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris,
               Arg.var o.1, ()) } fun p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
               Arg.imm 16, ()) } fun p =>
             Expr.load i64 (Arg.var p.1) fun v =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
               Arg.imm 16384, ()) } fun s =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
               (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
             Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv,
                 Arg.imm 80, ()) } fun o =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris,
                  Arg.var o.1, ()) } fun p =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
                  Arg.imm 24, ()) } fun p =>
                Expr.load i64 (Arg.var p.1) fun v =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
                  Arg.imm 16384, ()) } fun s =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                  (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv,
                    Arg.imm 80, ()) } fun o =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris,
                     Arg.var o.1, ()) } fun p =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
                     Arg.imm 32, ()) } fun p =>
                   Expr.load i64 (Arg.var p.1) fun v =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
                     Arg.imm 16384, ()) } fun s =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                     (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                   Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv,
                       Arg.imm 80, ()) } fun o =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pTris,
                        Arg.var o.1, ()) } fun p =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
                        Arg.imm 40, ()) } fun p =>
                      Expr.load i64 (Arg.var p.1) fun v =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
                        Arg.imm 16384, ()) } fun s =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                        (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                      Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var kBv, Arg.imm 80, ()) } fun o =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pTris, Arg.var o.1, ()) } fun p =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var p.1, Arg.imm 48, ()) } fun p =>
                         Expr.load i64 (Arg.var p.1) fun v =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v,
                           Arg.imm 16384, ()) } fun s =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp .ugt i64 .bool rfl,
                                     args := (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                         Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                             (Arg.var kBv, Arg.imm 80, ()) } fun o =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var pTris, Arg.var o.1, ()) } fun p =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var p.1, Arg.imm 56, ()) } fun p =>
                            Expr.load i64 (Arg.var p.1) fun v =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var v, Arg.imm 16384, ()) } fun s =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                        args := (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                            Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.var kBv, Arg.imm 80, ()) } fun o =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                 (Arg.var pTris, Arg.var o.1, ()) } fun p =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                 (Arg.var p.1, Arg.imm 64, ()) } fun p =>
                               Expr.load i64 (Arg.var p.1) fun v =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                 (Arg.var v, Arg.imm 16384, ()) } fun s =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                           args := (Arg.var s.1, Arg.imm 32768, ()) } fun c =>
                               Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                   (Arg.var kBv, Arg.imm 80, ()) } fun o =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                    (Arg.var pTris, Arg.var o.1, ()) } fun p =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                    (Arg.var p.1, Arg.imm 72, ()) } fun p =>
                                  Expr.load i64 (Arg.var p.1) fun v =>
                                  Expr.let_ { sig := [i64, i64], code :=
                                              OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var v,
                                      Arg.imm 16384, ()) } fun c =>
                                  Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm 3, ()))
                                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                      (Arg.var kBv, Arg.imm 1, ()) } fun kn =>
                                     Expr.jump Jv (Arg.var kn.1, ())))))))))))) m := by
  rcases hTk with ⟨hx0R, hy0R, hz0R, hx1R, hy1R, hz1R, hx2R, hy2R, hz2R, heps64,
    lx0, ly0, lz0, lx1, ly1, lz1, lx2, ly2, lz2, leps⟩
  have hFailH : VkceHold _ := ⟨hFail⟩; have hPassH : VkceHold _ := ⟨hPass⟩
  clear hFail hPass
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lx0
    fsteps_nogrp
    · ftactic => exact hFailH.val fun h => vkce_bv64_shift_fail hx0R (B := 16384) (by decide) hc h.1
    · ftactic =>
        have o0 := hc; sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load64 ly0
          fsteps_nogrp
          · ftactic =>
              exact hFailH.val fun h => vkce_bv64_shift_fail hy0R (B := 16384) (by decide) hc h.2.1
          · ftactic =>
              have o1 := hc; sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lz0
                fsteps_nogrp
                · ftactic =>
                    exact hFailH.val fun h =>
                      vkce_bv64_shift_fail hz0R (B := 16384) (by decide) hc h.2.2.1
                · ftactic =>
                    have o2 := hc; sym =>
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lx1
                      fsteps_nogrp
                      · ftactic =>
                          exact hFailH.val fun h =>
                            vkce_bv64_shift_fail hx1R (B := 16384) (by decide) hc h.2.2.2.1
                      · ftactic =>
                          have o3 := hc; sym =>
                            fsteps_nogrp; ftactic => apply vkce_wp_load64 ly1
                            fsteps_nogrp
                            · ftactic =>
                                exact hFailH.val fun h =>
                                  vkce_bv64_shift_fail hy1R (B := 16384) (by decide) hc h.2.2.2.2.1
                            · ftactic =>
                                have o4 := hc; sym =>
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lz1
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hFailH.val fun h =>
                                        vkce_bv64_shift_fail hz1R (B := 16384) (by decide) hc
                                          h.2.2.2.2.2.1
                                  · ftactic =>
                                      have o5 := hc; sym =>
                                        fsteps_nogrp; ftactic => apply vkce_wp_load64 lx2
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hFailH.val fun h =>
                                              vkce_bv64_shift_fail hx2R (B := 16384) (by decide) hc
                                                h.2.2.2.2.2.2.1
                                        · ftactic =>
                                            have o6 := hc; sym =>
                                              fsteps_nogrp; ftactic => apply vkce_wp_load64 ly2
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact hFailH.val fun h =>
                                                    vkce_bv64_shift_fail hy2R (B := 16384)
                                                      (by decide) hc h.2.2.2.2.2.2.2.1
                                              · ftactic =>
                                                  have o7 := hc; sym =>
                                                    fsteps_nogrp; ftactic =>
                                                      apply vkce_wp_load64 lz2
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact hFailH.val fun h =>
                                                          vkce_bv64_shift_fail hz2R (B := 16384)
                                                            (by decide) hc h.2.2.2.2.2.2.2.2.1
                                                    · ftactic =>
                                                        have o8 := hc; sym =>
                                                          fsteps_nogrp; ftactic =>
                                                            apply vkce_wp_load64 leps
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              exact hFailH.val fun h => by
                                                                have h16 :
                                                                  (16384 : BitVec 64).toNat =
                                                                    16384 := rfl
                                                                rw [h16,
                                                                  Nat.mod_eq_of_lt heps64] at hc
                                                                have := h.2.2.2.2.2.2.2.2.2
                                                                unfold vkceCoordBound at this
                                                                omega
                                                          · ftactic =>
                                                              have h16 :
                                                                (16384 : BitVec 64).toNat =
                                                                  16384 := rfl
                                                              rw [h16,
                                                                Nat.mod_eq_of_lt heps64] at hc
                                                              have c16 : 16384 < 2 ^ 60 := by decide
                                                              exact hPassH.val
                                                                ⟨vkce_bv64_shift_ok hx0R c16 o0,
                                                                 vkce_bv64_shift_ok hy0R c16 o1,
                                                                 vkce_bv64_shift_ok hz0R c16 o2,
                                                                 vkce_bv64_shift_ok hx1R c16 o3,
                                                                 vkce_bv64_shift_ok hy1R c16 o4,
                                                                 vkce_bv64_shift_ok hz1R c16 o5,
                                                                 vkce_bv64_shift_ok hx2R c16 o6,
                                                                 vkce_bv64_shift_ok hy2R c16 o7,
                                                                 vkce_bv64_shift_ok hz2R c16 o8,
                                                                 by unfold vkceCoordBound; omega⟩

/-- 16. `brep_vkce_accumulate_poly_vol_area`: exact 128-bit Gauss-divergence quadrature WP. -/
private theorem vkce_volAcc_init_bounds {acc0 : VkceVolAreaAccModel} {reset : Nat}
    (hRstLe : reset ≤ 1)
    (hV6Lo : acc0.vol6.lo < 2 ^ 64) (hV6Hi : vkceInI64 acc0.vol6.hi)
    (hSqLo : acc0.area2Sq.lo < 2 ^ 64) (hSqHi : vkceInI64 acc0.area2Sq.hi)
    (hLoLo : acc0.area2Lo.lo < 2 ^ 64) (hLoHi : vkceInI64 acc0.area2Lo.hi)
    (hHiLo : acc0.area2Hi.lo < 2 ^ 64) (hHiHi : vkceInI64 acc0.area2Hi.hi)
    (hErrLo : acc0.vol6Err.lo < 2 ^ 64) (hErrHi : vkceInI64 acc0.vol6Err.hi)
    (hAccRng : reset = 0 → VkceAccInRange acc0) :
    let initAcc : VkceVolAreaAccModel :=
      if reset = 1 then
        ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
         vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩
      else acc0
    ((-2 ^ 115 ≤ vkabI128Val initAcc.vol6 ∧ vkabI128Val initAcc.vol6 ≤ 2 ^ 115) ∧
     (-2 ^ 115 ≤ vkabI128Val initAcc.vol6Err ∧ vkabI128Val initAcc.vol6Err ≤ 2 ^ 115) ∧
     (-2 ^ 115 ≤ vkabI128Val initAcc.area2Sq ∧ vkabI128Val initAcc.area2Sq ≤ 2 ^ 115) ∧
     (-2 ^ 115 ≤ vkabI128Val initAcc.area2Lo ∧ vkabI128Val initAcc.area2Lo ≤ 2 ^ 115) ∧
     (-2 ^ 115 ≤ vkabI128Val initAcc.area2Hi ∧ vkabI128Val initAcc.area2Hi ≤ 2 ^ 115)) ∧
    (initAcc.vol6.lo < 2 ^ 64 ∧ vkceInI64 initAcc.vol6.hi ∧
     initAcc.area2Sq.lo < 2 ^ 64 ∧ vkceInI64 initAcc.area2Sq.hi ∧
     initAcc.area2Lo.lo < 2 ^ 64 ∧ vkceInI64 initAcc.area2Lo.hi ∧
     initAcc.area2Hi.lo < 2 ^ 64 ∧ vkceInI64 initAcc.area2Hi.hi ∧
     initAcc.vol6Err.lo < 2 ^ 64 ∧ vkceInI64 initAcc.vol6Err.hi) := by
  intro initAcc
  by_cases hr1 : reset = 1
  · dsimp only [initAcc]; simp only [hr1, ↓reduceIte]
    exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨by decide, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩,
       by decide, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩,
       by decide, ⟨by decide, by decide⟩⟩⟩
  · have hR := hAccRng (by omega)
    dsimp only [initAcc]; simp only [hr1, ↓reduceIte]
    exact ⟨⟨vkce_i128_hi_val_bound acc0.vol6 hV6Lo hR.1 hR.2.1,
      vkce_i128_hi_val_bound acc0.vol6Err hErrLo
        (by have := hR.2.2.1; unfold vkceShellHiMax; omega) hR.2.2.2.1,
      vkce_i128_hi_val_bound acc0.area2Sq hSqLo
        (by have := hR.2.2.2.2.1; unfold vkceShellHiMax; omega) hR.2.2.2.2.2.1,
      vkce_i128_hi_val_bound acc0.area2Lo hLoLo
        (by have := hR.2.2.2.2.2.2.1; unfold vkceShellHiMax; omega) hR.2.2.2.2.2.2.2.1,
      vkce_i128_hi_val_bound acc0.area2Hi hHiLo
        (by have := hR.2.2.2.2.2.2.2.2.1; unfold vkceShellHiMax; omega) hR.2.2.2.2.2.2.2.2.2⟩,
      ⟨hV6Lo, hV6Hi, hSqLo, hSqHi, hLoLo, hLoHi, hHiLo, hHiHi, hErrLo, hErrHi⟩⟩

private theorem vkce_volAcc_pack_step {pAcc : BitVec 64} {mR m7 : Mem 64}
    {initAcc : VkceVolAreaAccModel} {tris : List VkceTri3Model} {k : Nat} (hkLt : k < tris.length)
    (hnA : initAcc.nTris < 2 ^ 64) (hpadA : initAcc.pad < 2 ^ 64)
    (hM7 : (VkceI128At (pAcc + 80#64)
        (vkabI128OfInt ((tris.take k).foldl (fun a tr => a + (vkceTriArea2Hi tr : Int))
          (vkabI128Val initAcc.area2Hi) + (vkceTriArea2Hi (tris[k]'hkLt) : Int))) ⋆
      VkceI128At (pAcc + 64#64)
        (vkabI128OfInt ((tris.take k).foldl (fun a tr => a + (vkceTriArea2Lo tr : Int))
          (vkabI128Val initAcc.area2Lo) + (vkceTriArea2Lo (tris[k]'hkLt) : Int))) ⋆
      VkceI128At (pAcc + 96#64)
        (vkabI128OfInt ((tris.take k).foldl (fun a tr => a + (vkceTriVol6Err tr : Int))
          (vkabI128Val initAcc.vol6Err) + (vkceTriVol6Err (tris[k]'hkLt) : Int))) ⋆
      VkceI128At (pAcc + 48#64)
        (vkabI128OfInt ((tris.take k).foldl (fun a tr => a + (vkceTriNormSq tr : Int))
          (vkabI128Val initAcc.area2Sq) + (vkceTriNormSq (tris[k]'hkLt) : Int))) ⋆
      VkceI128At pAcc
        (vkabI128OfInt ((tris.take k).foldl (fun a tr => a + vkceTriDet tr)
          (vkabI128Val initAcc.vol6) + vkceTriDet (tris[k]'hkLt))) ⋆
      (VkceI128At (pAcc + 16#64) initAcc.vol6Lo ⋆ VkceI128At (pAcc + 32#64) initAcc.vol6Hi ⋆
       cell64 (pAcc + 112#64) (BitVec.ofNat 64 initAcc.nTris) ⋆
       cell64 (pAcc + 120#64) (BitVec.ofNat 64 initAcc.pad) ⋆ Eq mR)) m7) :
    (VkceVolAreaAccAt pAcc {
      vol6 := vkabI128OfInt ((tris.take (k + 1)).foldl (fun a tr => a + vkceTriDet tr)
        (vkabI128Val initAcc.vol6))
      vol6Lo := initAcc.vol6Lo, vol6Hi := initAcc.vol6Hi
      area2Sq := vkabI128OfInt ((tris.take (k + 1)).foldl
        (fun a tr => a + (vkceTriNormSq tr : Int)) (vkabI128Val initAcc.area2Sq))
      area2Lo := vkabI128OfInt ((tris.take (k + 1)).foldl
        (fun a tr => a + (vkceTriArea2Lo tr : Int)) (vkabI128Val initAcc.area2Lo))
      area2Hi := vkabI128OfInt ((tris.take (k + 1)).foldl
        (fun a tr => a + (vkceTriArea2Hi tr : Int)) (vkabI128Val initAcc.area2Hi))
      vol6Err := vkabI128OfInt ((tris.take (k + 1)).foldl
        (fun a tr => a + (vkceTriVol6Err tr : Int)) (vkabI128Val initAcc.vol6Err))
      nTris := initAcc.nTris, pad := initAcc.pad } ⋆ Eq mR) m7 := by
  have hPerm7 : ((VkceI128At pAcc (vkabI128OfInt ((tris.take (k + 1)).foldl
      (fun a tr => a + vkceTriDet tr) (vkabI128Val initAcc.vol6))) ⋆
    VkceI128At (pAcc + 16#64) initAcc.vol6Lo ⋆ VkceI128At (pAcc + 32#64) initAcc.vol6Hi ⋆
    VkceI128At (pAcc + 48#64) (vkabI128OfInt ((tris.take (k + 1)).foldl
      (fun a tr => a + (vkceTriNormSq tr : Int)) (vkabI128Val initAcc.area2Sq))) ⋆
    VkceI128At (pAcc + 64#64) (vkabI128OfInt ((tris.take (k + 1)).foldl
      (fun a tr => a + (vkceTriArea2Lo tr : Int)) (vkabI128Val initAcc.area2Lo))) ⋆
    VkceI128At (pAcc + 80#64) (vkabI128OfInt ((tris.take (k + 1)).foldl
      (fun a tr => a + (vkceTriArea2Hi tr : Int)) (vkabI128Val initAcc.area2Hi))) ⋆
    VkceI128At (pAcc + 96#64) (vkabI128OfInt ((tris.take (k + 1)).foldl
      (fun a tr => a + (vkceTriVol6Err tr : Int)) (vkabI128Val initAcc.vol6Err))) ⋆
    cell64 (pAcc + 112#64) (BitVec.ofNat 64 initAcc.nTris) ⋆
    cell64 (pAcc + 120#64) (BitVec.ofNat 64 initAcc.pad)) ⋆ Eq mR) m7 := by
    rw [vkce_foldl_take_succ (fun a tr => a + vkceTriDet tr) _ tris k hkLt,
        vkce_foldl_take_succ (fun a tr => a + (vkceTriNormSq tr : Int)) _ tris k hkLt,
        vkce_foldl_take_succ (fun a tr => a + (vkceTriArea2Lo tr : Int)) _ tris k hkLt,
        vkce_foldl_take_succ (fun a tr => a + (vkceTriArea2Hi tr : Int)) _ tris k hkLt,
        vkce_foldl_take_succ (fun a tr => a + (vkceTriVol6Err tr : Int)) _ tris k hkLt]
    fperm hM7
  obtain ⟨m7a, m7b, hu7, hdj7, hS7, hR7⟩ := sep_iff.mp hPerm7
  exact sep_iff.mpr ⟨m7a, m7b, hu7, hdj7, ⟨hnA, hpadA, hS7⟩, hR7⟩

private theorem vkce_volAcc_fin_vals {acc0 : VkceVolAreaAccModel} {tris : List VkceTri3Model}
    {reset : Nat}
    (hPBF : (-2 ^ 120 ≤ tris.foldl (fun a tr => a + vkceTriDet tr)
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).vol6) ∧
      tris.foldl (fun a tr => a + vkceTriDet tr)
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).vol6) ≤ 2 ^ 120) ∧
     (-2 ^ 120 ≤ tris.foldl (fun a tr => a + (vkceTriNormSq tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).area2Sq) ∧
      tris.foldl (fun a tr => a + (vkceTriNormSq tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).area2Sq) ≤ 2 ^ 120) ∧
     (-2 ^ 120 ≤ tris.foldl (fun a tr => a + (vkceTriVol6Err tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).vol6Err) ∧
      tris.foldl (fun a tr => a + (vkceTriVol6Err tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).vol6Err) ≤ 2 ^ 120) ∧
     (-2 ^ 120 ≤ tris.foldl (fun a tr => a + (vkceTriArea2Lo tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).area2Lo) ∧
      tris.foldl (fun a tr => a + (vkceTriArea2Lo tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).area2Lo) ≤ 2 ^ 120) ∧
     (-2 ^ 120 ≤ tris.foldl (fun a tr => a + (vkceTriArea2Hi tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩ else acc0).area2Hi) ∧
      tris.foldl (fun a tr => a + (vkceTriArea2Hi tr : Int))
        (vkabI128Val (if reset = 1 then
          ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
           vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩
          else acc0).area2Hi) ≤ 2 ^ 120)) :
    let initAcc : VkceVolAreaAccModel :=
      if reset = 1 then
        ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
         vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0, 0, 0⟩
      else acc0
    let stF : VkceVolAreaAccModel :=
      { vol6 := vkabI128OfInt (tris.foldl (fun a tr => a + vkceTriDet tr)
          (vkabI128Val initAcc.vol6))
        vol6Lo := initAcc.vol6Lo, vol6Hi := initAcc.vol6Hi
        area2Sq := vkabI128OfInt (tris.foldl (fun a tr => a + (vkceTriNormSq tr : Int))
          (vkabI128Val initAcc.area2Sq))
        area2Lo := vkabI128OfInt (tris.foldl (fun a tr => a + (vkceTriArea2Lo tr : Int))
          (vkabI128Val initAcc.area2Lo))
        area2Hi := vkabI128OfInt (tris.foldl (fun a tr => a + (vkceTriArea2Hi tr : Int))
          (vkabI128Val initAcc.area2Hi))
        vol6Err := vkabI128OfInt (tris.foldl (fun a tr => a + (vkceTriVol6Err tr : Int))
          (vkabI128Val initAcc.vol6Err))
        nTris := initAcc.nTris, pad := initAcc.pad }
    (-2 ^ 120 ≤ vkabI128Val stF.vol6 ∧ vkabI128Val stF.vol6 ≤ 2 ^ 120) ∧
    (-2 ^ 120 ≤ vkabI128Val stF.vol6Err ∧ vkabI128Val stF.vol6Err ≤ 2 ^ 120) ∧
    vkceAccPolyVolArea acc0 tris reset =
      { vol6 := stF.vol6
        vol6Lo := vkabI128OfInt (vkabI128Val stF.vol6 - vkabI128Val stF.vol6Err)
        vol6Hi := vkabI128OfInt (vkabI128Val stF.vol6 + vkabI128Val stF.vol6Err)
        area2Sq := stF.area2Sq, area2Lo := stF.area2Lo, area2Hi := stF.area2Hi
        vol6Err := stF.vol6Err
        nTris := (if reset = 1 then 0 else acc0.nTris) + tris.length
        pad := stF.pad } ∧
    stF.nTris = if reset = 1 then 0 else acc0.nTris := by
  intro initAcc stF
  have hV6Val : vkabI128Val stF.vol6 =
      tris.foldl (fun a tr => a + vkceTriDet tr) (vkabI128Val initAcc.vol6) := by
    have hB1 := hPBF.1; dsimp only [stF, initAcc] at hB1 ⊢
    exact vkce_i128_val_ofInt ⟨by omega, by omega⟩
  have hErrVal : vkabI128Val stF.vol6Err =
      tris.foldl (fun a tr => a + (vkceTriVol6Err tr : Int)) (vkabI128Val initAcc.vol6Err) := by
    have hB2 := hPBF.2.2.1; dsimp only [stF, initAcc] at hB2 ⊢
    exact vkce_i128_val_ofInt ⟨by omega, by omega⟩
  refine ⟨by rw [hV6Val]; exact hPBF.1, by rw [hErrVal]; exact hPBF.2.2.1, ?_, ?_⟩
  · unfold vkceAccPolyVolArea; rw [hV6Val, hErrVal]
    by_cases hr1 : reset = 1
    · simp [hr1, stF, initAcc, vkabI128Val, vkabI128OfInt]
    · simp [hr1, stF, initAcc]
  · dsimp only [stF, initAcc]; split <;> rfl

private theorem vkce_volAcc_split_post {pAcc : BitVec 64} {acc0 : VkceVolAreaAccModel}
    {tris : List VkceTri3Model} {reset : Nat} {R : Mem 64 → Prop} {mR m : Mem 64} {Q : Post [i64]}
    (hRmR : R mR)
    (hPost : if reset = 0 ∧ (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length) then
        Q (BitVec.ofNat 64 vkceErrCapacity, ()) m
      else
        (((reset = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t) ∧
          ∀ m', (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris reset) ⋆ R) m' →
            Q (BitVec.ofNat 64 vkceOk, ()) m') ∨
         (¬ ((reset = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t)) ∧
          Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m))) :
    (VkceHold (reset = 0 → vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length →
      Q (5#64, ()) m)) ∧
    (VkceHold (¬ (reset = 0 ∧ (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) →
      ¬ ((reset = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t)) → Q (3#64, ()) m)) ∧
    (VkceHold (¬ (reset = 0 ∧ (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) →
      (reset = 0 → VkceAccInRange acc0) → (∀ t ∈ tris, VkceTri3Valid t) →
      ∀ m', (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris reset) ⋆ Eq mR) m' →
        Q (1#64, ()) m')) := by
  refine ⟨⟨fun hr hcap => by rw [ite_eq_left ⟨hr, hcap⟩] at hPost; exact hPost⟩,
    ⟨fun hnc hbad => by
      rw [ite_eq_right hnc] at hPost
      rcases hPost with ⟨h1, h2, _⟩ | ⟨_, hQ3⟩
      · exact absurd ⟨h1, h2⟩ hbad
      · exact hQ3⟩,
    ⟨fun hnc h1 h2 m' hm' => by
      rw [ite_eq_right hnc] at hPost
      rcases hPost with ⟨_, _, hQ1⟩ | ⟨hbad, _⟩
      · obtain ⟨ma, mb, hu, hdj, hA, rfl⟩ := sep_iff.mp hm'
        exact hQ1 m' (sep_iff.mpr ⟨ma, mR, hu, hdj, hA, hRmR⟩)
      · exact absurd ⟨h1, h2⟩ hbad⟩⟩

public theorem vkce_accumulate_poly_vol_area_wp (Γ : Env)
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSub : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec)
    (hSqrt : Γ.Has "brep_vkce_isqrt64" vkceIsqrt64Spec) :
    ∀ xs m Q X, vkceAccumulatePolyVolAreaSpec xs m Q X →
      Func.wp Γ brep_vkce_accumulate_poly_vol_area.body xs m Q X := by
  dsimp [brep_vkce_accumulate_poly_vol_area, vkceAccumulatePolyVolAreaSpec]
  rintro ⟨pTris, nTris, resetAcc, pAcc, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pTris = 0#64 ∨ pAcc = 0#64
  · simp only [hNull, ↓reduceIte] at hPre
    unfold Func.wp brep_vkce_accumulate_poly_vol_area_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · simp only [hNull, ↓reduceIte] at hPre
    have hTrisNe : pTris ≠ 0#64 := fun h => hNull (Or.inl h)
    have hAccNe : pAcc ≠ 0#64 := fun h => hNull (Or.inr h)
    by_cases hBadArg : nTris.toNat = 0 ∨ vkceMaxTris < nTris.toNat ∨ 1 < resetAcc.toNat
    · simp only [hBadArg, ↓reduceIte] at hPre
      unfold Func.wp brep_vkce_accumulate_poly_vol_area_body
      sym => fsteps_nogrp
    · simp only [hBadArg, ↓reduceIte] at hPre
      obtain ⟨tris, acc0, R, mR, hRmR, hLen, hTrisRo, hAccEq, hPost⟩ := hPre
      have hN1 : 1 ≤ nTris.toNat := by omega
      have hNLe : nTris.toNat ≤ 16384 := by unfold vkceMaxTris at hBadArg; omega
      have hRstLe : resetAcc.toNat ≤ 1 := by omega
      have hTrisRoM := vkce_tri3RoArrayAt_frame hAccEq hTrisRo
      have hExt := vkce_volAcc_extract hAccEq
      obtain ⟨hNt64, hPad64, hV6Lo, hV6Hi, hVLoLo, hVLoHi, hVHiLo, hVHiHi,
        hSqLo, hSqHi, hLoLo, hLoHi, hHiLo, hHiHi, hErrLo, hErrHi,
        lV6Hi, lSqHi, lLoHi, lHiHi, lErrHi, lNt⟩ := hExt
      have hAccEqH : VkceHold ((VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m) := ⟨hAccEq⟩
      clear hAccEq
      obtain ⟨hCapRet, hDegRet, hOkRet⟩ := vkce_volAcc_split_post hRmR hPost
      clear hPost
      unfold Func.wp brep_vkce_accumulate_poly_vol_area_body
      dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            apply wp_join_group (ts := [])
              (P := fun () ml => m = ml ∧
                ¬ (resetAcc.toNat = 0 ∧
                  (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)) ∧
                (resetAcc.toNat = 0 → VkceAccInRange acc0))
            · rintro _Jr ⟨⟩ _ ⟨rfl, hNoCap, hAccRng⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply vkce_wp_while_nat (ts := [i64])
                    (I := fun (kBv, ()) ml => m = ml ∧ kBv.toNat ≤ tris.length ∧
                      ∀ j, (hj : j < kBv.toNat) → (hjL : j < tris.length) →
                        VkceTri3Valid (tris[j]'hjL))
                    (V := fun (kBv, ()) _ => tris.length - kBv.toNat)
                  · exact ⟨rfl, by simp [Arg.val], fun _ hj _ => by simp [Arg.val] at hj⟩
                  · rintro _Jv ⟨kBv, ⟨⟩⟩ _ ⟨rfl, hkLe, hPreT⟩ ihv
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : kBv.toNat < tris.length := by omega
                          have hAddr := vkce_bv64_mul_off pTris kBv 80
                          have hTk := hTrisRoM kBv.toNat hkLt
                          rw [← hAddr] at hTk
                          dsimp only
                          exact vkce_volAcc_val_step_wp hTk
                            (fun hBad => hDegRet.val hNoCap fun ⟨_, hAll⟩ =>
                              hBad (hAll _ (List.getElem_mem hkLt)))
                            (fun hValK => ihv _ _ ⟨⟨rfl,
                              by
                                rw [vkce_bv64_add1_toNat (x := kBv) (by omega)]
                                exact Nat.succ_le_of_lt hkLt,
                              fun j hj hjL => by
                                rw [vkce_bv64_add1_toNat (x := kBv) (by omega)] at hj
                                by_cases hjeq : j = kBv.toNat
                                · subst hjeq; exact hValK
                                · exact hPreT j (by omega) hjL⟩,
                              by dsimp only; rw [vkce_bv64_add1_toNat (x := kBv) (by omega)]
                                 exact Nat.sub_succ_lt_self tris.length kBv.toNat hkLt⟩)
                      · ftactic =>
                          have hkEq : kBv.toNat = tris.length := by omega
                          have hAllValid : ∀ t ∈ tris, VkceTri3Valid t := fun t ht => by
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
                            exact hPreT j (by omega) hj
                          let initAcc : VkceVolAreaAccModel :=
                            if resetAcc.toNat = 1 then
                              ⟨vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
                               vkabI128OfInt 0, vkabI128OfInt 0, vkabI128OfInt 0,
                               vkabI128OfInt 0, 0, 0⟩
                            else acc0
                          apply wp_join_group (ts := [])
                            (P := fun () ml1 => (VkceVolAreaAccAt pAcc initAcc ⋆ Eq mR) ml1)
                          · rintro _Jz ⟨⟩ ml1 hAccInit
                            let bV6 := vkabI128Val initAcc.vol6
                            let bErr := vkabI128Val initAcc.vol6Err
                            let bSq := vkabI128Val initAcc.area2Sq
                            let bLo := vkabI128Val initAcc.area2Lo
                            let bHi := vkabI128Val initAcc.area2Hi
                            obtain ⟨hInitBnds0, hIR⟩ := vkce_volAcc_init_bounds hRstLe
                              hV6Lo hV6Hi hSqLo hSqHi hLoLo hLoHi hHiLo hHiHi hErrLo hErrHi hAccRng
                            have hInitBnds : (-2 ^ 115 ≤ bV6 ∧ bV6 ≤ 2 ^ 115) ∧
                                (-2 ^ 115 ≤ bErr ∧ bErr ≤ 2 ^ 115) ∧
                                (-2 ^ 115 ≤ bSq ∧ bSq ≤ 2 ^ 115) ∧
                                (-2 ^ 115 ≤ bLo ∧ bLo ≤ 2 ^ 115) ∧
                                (-2 ^ 115 ≤ bHi ∧ bHi ≤ 2 ^ 115) := hInitBnds0
                            let stOf : Nat → VkceVolAreaAccModel := fun k =>
                              let pfx := tris.take k
                              { vol6 := vkabI128OfInt (pfx.foldl (fun a t => a + vkceTriDet t) bV6)
                                vol6Lo := initAcc.vol6Lo, vol6Hi := initAcc.vol6Hi
                                area2Sq := vkabI128OfInt (pfx.foldl (fun a t =>
                                  a + (vkceTriNormSq t : Int)) bSq)
                                area2Lo := vkabI128OfInt (pfx.foldl (fun a t =>
                                  a + (vkceTriArea2Lo t : Int)) bLo)
                                area2Hi := vkabI128OfInt (pfx.foldl (fun a t =>
                                  a + (vkceTriArea2Hi t : Int)) bHi)
                                vol6Err := vkabI128OfInt (pfx.foldl (fun a t =>
                                  a + (vkceTriVol6Err t : Int)) bErr)
                                nTris := initAcc.nTris, pad := initAcc.pad }
                            have hPB := vkce_volAcc_pfx_bounds tris (by omega) hAllValid hInitBnds
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply vkce_wp_while_nat (ts := [i64])
                                  (I := fun (kBv, ()) mlk =>
                                    kBv.toNat ≤ tris.length ∧
                                      (VkceVolAreaAccAt pAcc (stOf kBv.toNat) ⋆ Eq mR) mlk)
                                  (V := fun (kBv, ()) _ => tris.length - kBv.toNat)
                                · refine ⟨by simp [Arg.val], ?_⟩
                                  change (VkceVolAreaAccAt pAcc (stOf 0) ⋆ Eq mR) ml1
                                  dsimp only [stOf, List.take_zero, List.foldl_nil]
                                  rw [vkce_i128_ofInt_val_id initAcc.vol6 hIR.1 hIR.2.1,
                                      vkce_i128_ofInt_val_id initAcc.area2Sq hIR.2.2.1 hIR.2.2.2.1,
                                      vkce_i128_ofInt_val_id initAcc.area2Lo hIR.2.2.2.2.1
                                        hIR.2.2.2.2.2.1,
                                      vkce_i128_ofInt_val_id initAcc.area2Hi hIR.2.2.2.2.2.2.1
                                        hIR.2.2.2.2.2.2.2.1,
                                      vkce_i128_ofInt_val_id initAcc.vol6Err hIR.2.2.2.2.2.2.2.2.1
                                        hIR.2.2.2.2.2.2.2.2.2]
                                  exact hAccInit
                                · rintro _Ja ⟨kBv, ⟨⟩⟩ mlk ⟨hkLe, hStK⟩ _iha
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hkLt : kBv.toNat < tris.length := by omega
                                        let t := tris[kBv.toNat]'hkLt
                                        have hTV : VkceTri3Valid t :=
                                          hAllValid t (List.getElem_mem hkLt)
                                        have hAddr := vkce_bv64_mul_off pTris kBv 80
                                        have hTk :=
                                          vkce_tri3RoArrayAt_frame hStK hTrisRo kBv.toNat hkLt
                                        rw [← hAddr] at hTk
                                        rcases hTk with ⟨_, _, _, _, _, _, _, _, _, _, lx0, ly0,
                                          lz0, lx1, ly1, lz1, lx2, ly2, lz2, leps⟩
                                        have hDetB := vkce_tri_det_bound hTV
                                        have hNsB := vkce_tri_normSq_bound hTV
                                        have hPBk := hPB kBv.toNat hkLe
                                        have hV6v : vkabI128Val (stOf kBv.toNat).vol6 =
                                            (tris.take kBv.toNat).foldl (fun a tr =>
                                              a + vkceTriDet tr) bV6 :=
                                          vkce_i128_val_ofInt ⟨by omega, by omega⟩
                                        have hSqv : vkabI128Val (stOf kBv.toNat).area2Sq =
                                            (tris.take kBv.toNat).foldl (fun a tr =>
                                              a + (vkceTriNormSq tr : Int)) bSq :=
                                          vkce_i128_val_ofInt ⟨by omega, by omega⟩
                                        have hErrv : vkabI128Val (stOf kBv.toNat).vol6Err =
                                            (tris.take kBv.toNat).foldl (fun a tr =>
                                              a + (vkceTriVol6Err tr : Int)) bErr :=
                                          vkce_i128_val_ofInt ⟨by omega, by omega⟩
                                        have hLov : vkabI128Val (stOf kBv.toNat).area2Lo =
                                            (tris.take kBv.toNat).foldl (fun a tr =>
                                              a + (vkceTriArea2Lo tr : Int)) bLo :=
                                          vkce_i128_val_ofInt ⟨by omega, by omega⟩
                                        have hHiv : vkabI128Val (stOf kBv.toNat).area2Hi =
                                            (tris.take kBv.toNat).foldl (fun a tr =>
                                              a + (vkceTriArea2Hi tr : Int)) bHi :=
                                          vkce_i128_val_ofInt ⟨by omega, by omega⟩
                                        obtain ⟨mA, mR', huA, hdjA, ⟨hnA, hpadA, hSA⟩, rfl⟩ :=
                                          sep_iff.mp hStK
                                        have hAll0H : VkceHold (((VkceI128At pAcc (stOf
                                          kBv.toNat).vol6 ⋆
                                            VkceI128At (pAcc + 16#64) (stOf kBv.toNat).vol6Lo ⋆
                                            VkceI128At (pAcc + 32#64) (stOf kBv.toNat).vol6Hi ⋆
                                            VkceI128At (pAcc + 48#64) (stOf kBv.toNat).area2Sq ⋆
                                            VkceI128At (pAcc + 64#64) (stOf kBv.toNat).area2Lo ⋆
                                            VkceI128At (pAcc + 80#64) (stOf kBv.toNat).area2Hi ⋆
                                            VkceI128At (pAcc + 96#64) (stOf kBv.toNat).vol6Err ⋆
                                            cell64 (pAcc +
                                              112#64) (BitVec.ofNat 64 (stOf kBv.toNat).nTris) ⋆
                                            cell64 (pAcc +
                                              120#64) (BitVec.ofNat 64 (stOf kBv.toNat).pad)) ⋆
                                            Eq mR) mlk) := ⟨sep_iff.mpr ⟨mA, mR, huA, hdjA, hSA,
                                              rfl⟩⟩
                                        clear hStK hSA
                                        have h0I : (0 : BitVec 64).toInt = 0 := rfl
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lx0
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 ly0
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lz0
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lx1
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 ly1
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lz1
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lx2
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 ly2
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lz2
                                          fsteps_nogrp; ftactic => apply vkce_wp_load64 leps
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_join_group (ts := [i64])
                                              (P := fun (detHi, ()) m1 => m1 = mlk ∧
                                                detHi.toInt * (2 ^ 64 : Int) +
                                                  ((BitVec.ofInt 64 (vkceTriDet t)).toNat : Int) =
                                                    vkceTriDet t)
                                            · rintro _Jd ⟨detHi, ⟨⟩⟩ m1 ⟨rfl, hDetHi⟩
                                              rw [vkce_tri_det_bv t]
                                              have hAll0 := hAll0H.val
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hAdd;
                                                    dsimp only [vals, Arg.val, vkceAddI128Spec]
                                                  refine ⟨(stOf kBv.toNat).vol6, _,
                                                    by rw [hDetHi, hV6v]; constructor <;> omega,
                                                    fperm% hAll0, fun m2 hM2 => ?_⟩
                                                  rw [hDetHi] at hM2; clear hAll0
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hAdd;
                                                        dsimp only [vals, Arg.val, vkceAddI128Spec]
                                                      rw [vkce_tri_normSq_bv t]
                                                      refine ⟨(stOf kBv.toNat).area2Sq, _,
                                                        by rw [h0I, vkce_bv64_ofNat_toNat hNsB.1,
                                                          hSqv]; constructor <;> omega,
                                                        fperm% hM2, fun m3 hM3 => ?_⟩
                                                      rw [h0I, Int.zero_mul, Int.zero_add,
                                                        vkce_bv64_ofNat_toNat hNsB.1] at hM3
                                                      clear hM2
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          apply wp_call_of_spec; apply hSqrt;
                                                            dsimp only [vals, Arg.val,
                                                              vkceIsqrt64Spec]
                                                          rw [vkce_bv64_ofNat_toNat hNsB.1]
                                                          apply wp_join_group (ts := [i64])
                                                            (P := fun (sc, ()) m4 => m4 = m3 ∧
                                                              sc = BitVec.ofNat 64 (vkceTriArea2Ceil
                                                                t))
                                                          · rintro _Js ⟨sc, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
                                                            have hDv6 : (3 : BitVec 64) *
                                                              BitVec.ofNat 64
                                                                tris[kBv.toNat].epsChord *
                                                                BitVec.ofNat 64 (vkceTriArea2Ceil t)
                                                                  =
                                                                BitVec.ofNat 64 (vkceTriVol6Err t)
                                                                  := by
                                                              dsimp only [t, vkceTriVol6Err]
                                                              change BitVec.ofNat 64 3 * _ * _ = _
                                                              rw [vkce_ofNat_mul64,
                                                                vkce_ofNat_mul64]
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                apply wp_call_of_spec; apply hAdd;
                                                                  dsimp only [vals, Arg.val,
                                                                    vkceAddI128Spec]
                                                                rw [hDv6]
                                                                refine ⟨(stOf kBv.toNat).vol6Err, _,
                                                                  by
                                                                    rw [h0I, vkce_bv64_ofNat_toNat
                                                                      (by
                                                                        have := hNsB.2.2.2.1
                                                                        omega), hErrv]
                                                                    constructor <;> omega,
                                                                  fperm% hM3, fun m5 hM5 => ?_⟩
                                                                rw [h0I, Int.zero_mul, Int.zero_add,
                                                                  vkce_bv64_ofNat_toNat (by
                                                                    have := hNsB.2.2.2.1; omega)]
                                                                  at hM5
                                                                clear hM3
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  ftactic =>
                                                                    apply wp_call_of_spec;
                                                                      apply hAdd;
                                                                        dsimp only [vals, Arg.val,
                                                                          vkceAddI128Spec]
                                                                    have hSqLt64 : vkceIsqrt64
                                                                      (vkceTriNormSq t) < 2 ^ 64 :=
                                                                        by
                                                                      have h1 : vkceIsqrt64
                                                                        (vkceTriNormSq t) ≤
                                                                          2 ^ 32 := hNsB.2.1
                                                                      omega
                                                                    refine ⟨(stOf
                                                                      kBv.toNat).area2Lo, _,
                                                                      by rw [h0I,
                                                                        vkce_bv64_ofNat_toNat
                                                                          hSqLt64, hLov]
                                                                         have h1 : vkceIsqrt64
                                                                           (vkceTriNormSq t) ≤
                                                                             2 ^ 32 := hNsB.2.1
                                                                         constructor <;> omega,
                                                                      fperm% hM5, fun m6 hM6 => ?_⟩
                                                                    rw [h0I, Int.zero_mul,
                                                                      Int.zero_add,
                                                                      vkce_bv64_ofNat_toNat hSqLt64]
                                                                        at hM6
                                                                    clear hM5
                                                                    have hM6H : VkceHold _ := ⟨hM6⟩;
                                                                      clear hM6
                                                                    refine vkce_volAcc_abs6_tail_wp
                                                                      (t := t) hAdd hTV
                                                                      (by
                                                                        rw [hHiv];
                                                                        exact hPBk.2.2.2.2) (fperm%
                                                                          hM6H.val)
                                                                      fun m7 hM7 => ?_
                                                                    have hk1 : (kBv +
                                                                      (1 : BitVec 64)).toNat =
                                                                        kBv.toNat + 1 :=
                                                                      vkce_bv64_add1_toNat (x :=
                                                                        kBv) (Nat.lt_trans
                                                                          (Nat.add_lt_add_right hkLt
                                                                            1) (by omega))
                                                                    apply _iha
                                                                    refine ⟨⟨by
                                                                        rw [hk1]
                                                                        exact Nat.succ_le_of_lt
                                                                          hkLt,
                                                                        ?_⟩,
                                                                      by
                                                                        dsimp only; rw [hk1]
                                                                        exact Nat.sub_succ_lt_self
                                                                          tris.length kBv.toNat
                                                                          hkLt⟩
                                                                    rw [hk1]
                                                                    rw [hV6v, hSqv, hErrv, hLov,
                                                                      hHiv] at hM7
                                                                    exact vkce_volAcc_pack_step hkLt
                                                                      hnA hpadA (by fperm hM7)
                                                          · intro _Js _hJs
                                                            have hs64 : vkceIsqrt64 (vkceTriNormSq
                                                              t) < 2 ^ 64 := by
                                                              have h1 : vkceIsqrt64 (vkceTriNormSq
                                                                t) ≤ 2 ^ 32 := hNsB.2.1; omega
                                                            have hsLe : vkceIsqrt64 (vkceTriNormSq
                                                              t) * vkceIsqrt64 (vkceTriNormSq t) <
                                                                2 ^ 64 := by
                                                              have :=
                                                                vkce_isqrt64_exact (vkceTriNormSq t)
                                                                  hNsB.1; omega
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  refine ⟨rfl, ?_⟩
                                                                  rw [Nat.mod_eq_of_lt hs64,
                                                                    Nat.mod_eq_of_lt hsLe,
                                                                    Nat.mod_eq_of_lt hNsB.1] at hc
                                                                  unfold vkceTriArea2Ceil
                                                                  dsimp only
                                                                  rw [ite_eq_left hc]
                                                                  change _ + BitVec.ofNat 64 1 = _
                                                                  rw [vkce_ofNat_add64]
                                                              · ftactic =>
                                                                  refine ⟨rfl, ?_⟩
                                                                  rw [Nat.mod_eq_of_lt hs64,
                                                                    Nat.mod_eq_of_lt hsLe,
                                                                    Nat.mod_eq_of_lt hNsB.1] at hc
                                                                  unfold vkceTriArea2Ceil
                                                                  dsimp only
                                                                  rw [ite_eq_right hc]
                                            · intro _Jd _hJd
                                              rw [vkce_tri_det_bv t]
                                              have hDetIn : vkceInI64 (vkceTriDet t) := ⟨by omega,
                                                by omega⟩
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hLt : vkceTriDet t < 0 :=
                                                      (vkce_bv64_slt_iff hDetIn ⟨by decide,
                                                        by decide⟩).mp hc
                                                    exact ⟨rfl,
                                                      vkce_det_sign_ext_neg (vkceTriDet t) ⟨by
                                                        omega, hLt⟩⟩
                                                · ftactic =>
                                                    have hGe : 0 ≤ vkceTriDet t := by
                                                      by_cases hG : 0 ≤ vkceTriDet t
                                                      · exact hG
                                                      · have h0In : vkceInI64 0 := ⟨by decide,
                                                          by decide⟩
                                                        have hT :=
                                                          (vkce_bv64_slt_iff hDetIn h0In).mpr (by
                                                            omega)
                                                        change (BitVec.ofInt 64 (vkceTriDet t)).slt
                                                          (0 : BitVec 64) = true at hT
                                                        rw [hT] at hc; cases hc
                                                    exact ⟨rfl,
                                                      vkce_det_sign_ext_nonneg (vkceTriDet t) ⟨hGe,
                                                        by omega⟩⟩
                                    · ftactic =>
                                        have hkEq : kBv.toNat = tris.length := by omega
                                        rw [hkEq] at hStK
                                        have hPBF := hPB tris.length (Nat.le_refl _)
                                        rw [List.take_length] at hPBF
                                        have hStFEq : stOf tris.length = {
                                            vol6 := vkabI128OfInt (tris.foldl (fun a tr =>
                                              a + vkceTriDet tr) bV6),
                                            vol6Lo := initAcc.vol6Lo, vol6Hi := initAcc.vol6Hi,
                                            area2Sq := vkabI128OfInt (tris.foldl (fun a tr =>
                                              a + (vkceTriNormSq tr : Int)) bSq),
                                            area2Lo := vkabI128OfInt (tris.foldl (fun a tr =>
                                              a + (vkceTriArea2Lo tr : Int)) bLo),
                                            area2Hi := vkabI128OfInt (tris.foldl (fun a tr =>
                                              a + (vkceTriArea2Hi tr : Int)) bHi),
                                            vol6Err := vkabI128OfInt (tris.foldl (fun a tr =>
                                              a + (vkceTriVol6Err tr : Int)) bErr),
                                            nTris := initAcc.nTris, pad := initAcc.pad } := by
                                          dsimp only [stOf]; rw [List.take_length]
                                        have hFin := vkce_volAcc_fin_vals hPBF
                                        dsimp only [bV6, bErr, bSq, bLo, bHi, initAcc] at hStFEq
                                        rw [hStFEq] at hStK
                                        exact vkce_volAcc_finalize_wp hAdd hSub hLen hNLe hRstLe
                                          hNoCap hStK hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
                                          (hOkRet.val hNoCap hAccRng hAllValid)
                          · intro _Jz hJz
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hr1 : resetAcc.toNat = 1 := by
                                    have := congrArg BitVec.toNat hc; simpa using this
                                  exact vkce_volAcc_zero16_wp hAccEqH.val fun mZ hMZ =>
                                    hJz () mZ (by
                                      dsimp only [initAcc]; rw [ite_eq_left hr1];
                                      exact hMZ)
                              · ftactic =>
                                  have hrNe1 : resetAcc.toNat ≠ 1 := fun h1 =>
                                    hc (BitVec.eq_of_toNat_eq (by simpa using h1))
                                  dsimp only [initAcc]; rw [ite_eq_right hrNe1]; exact hAccEqH.val
            · intro _Jr hJr
              exact vkce_volAcc_reset0_wp hLen hNLe hNt64 hV6Hi hErrHi hSqHi hLoHi hHiHi
                lV6Hi lSqHi lLoHi lHiHi lErrHi lNt hCapRet.val
                (fun hnc hr0 hbad => hDegRet.val hnc fun ⟨h1, _⟩ => hbad (h1 hr0))
                (fun m' h => hJr () m' h)

#assert_std3 vkce_accumulate_poly_vol_area_wp

end LeanQbe.T.Examples.BRep.Proofs
