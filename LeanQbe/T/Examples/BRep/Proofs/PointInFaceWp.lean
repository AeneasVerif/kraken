/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PointInFace
public import LeanQbe.T.Examples.BRep.Spec.PointInFace
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — 2D UV Winding & Exact Moment-Curve Ray Predicates
  (`BRep/Proofs/PointInFaceWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `floop_inv`, `fperm`, `<= std3`, `0 sorry`)
WP proofs for all `3` functions in `BRep/Src/PointInFace.lean` against `BRep/Spec/PointInFace.lean`:
1. `brep_point_in_poly_uv_i128_wp`
2. `brep_ray_poly_is_simple_wp`
3. `brep_ray_plane_exact_wp`
4. `brepPointInFaceSegCert`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Helpers for 2D UV Winding (`brep_point_in_poly_uv_i128`) -/

private def windingPrefix2D (px py : Int) (xs ys : List Int) (k : Nat) : Int :=
  (List.range k).foldl (fun wn i =>
    let j := if i + 1 < xs.length then i + 1 else 0
    wn + windingStep2D px py (xs.getD i 0) (ys.getD i 0) (xs.getD j 0) (ys.getD j 0)) 0

private theorem windingPrefix2D_zero (px py : Int) (xs ys : List Int) :
    windingPrefix2D px py xs ys 0 = 0 := rfl

private theorem windingPrefix2D_succ (px py : Int) (xs ys : List Int) (k : Nat) :
    windingPrefix2D px py xs ys (k + 1) =
      windingPrefix2D px py xs ys k +
        windingStep2D px py (xs.getD k 0) (ys.getD k 0)
          (xs.getD (if k + 1 < xs.length then k + 1 else 0) 0)
          (ys.getD (if k + 1 < xs.length then k + 1 else 0) 0) := by
  unfold windingPrefix2D
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem windingStep2D_natAbs_le (px py x1 y1 x2 y2 : Int) :
    (windingStep2D px py x1 y1 x2 y2).natAbs ≤ 1 := by
  unfold windingStep2D; dsimp only; split <;> split <;> decide

private theorem windingPrefix2D_natAbs_le (px py : Int) (xs ys : List Int) :
    ∀ k : Nat, (windingPrefix2D px py xs ys k).natAbs ≤ k
  | 0 => by simp [windingPrefix2D_zero]
  | k + 1 => by
      rw [windingPrefix2D_succ]
      have ih := windingPrefix2D_natAbs_le px py xs ys k
      have hs := windingStep2D_natAbs_le px py (xs.getD k 0) (ys.getD k 0)
        (xs.getD (if k + 1 < xs.length then k + 1 else 0) 0)
        (ys.getD (if k + 1 < xs.length then k + 1 else 0) 0)
      omega

private theorem polyWinding2D_eq_prefix (px py : Int) (xs ys : List Int) (hge : 3 ≤ xs.length) :
    polyWinding2D px py xs ys = windingPrefix2D px py xs ys xs.length := by
  unfold polyWinding2D windingPrefix2D
  simp only [show ¬ xs.length < 3 by omega, ↓reduceIte]

private theorem polyOnBoundary2D_true_of_idx {px py : Int} {xs ys : List Int} {i : Nat}
    (hge : 3 ≤ xs.length) (hi : i < xs.length)
    (hseg : segContains2D px py (xs.getD i 0) (ys.getD i 0)
      (xs.getD (if i + 1 < xs.length then i + 1 else 0) 0)
      (ys.getD (if i + 1 < xs.length then i + 1 else 0) 0) = true) :
    polyOnBoundary2D px py xs ys = true := by
  unfold polyOnBoundary2D
  simp only [show ¬ xs.length < 3 by omega, ↓reduceIte, List.any_eq_true, List.mem_range]
  exact ⟨i, hi, hseg⟩

private theorem polyOnBoundary2D_false_of_forall {px py : Int} {xs ys : List Int}
    (hge : 3 ≤ xs.length)
    (hall : ∀ i < xs.length, segContains2D px py (xs.getD i 0) (ys.getD i 0)
      (xs.getD (if i + 1 < xs.length then i + 1 else 0) 0)
      (ys.getD (if i + 1 < xs.length then i + 1 else 0) 0) = false) :
    polyOnBoundary2D px py xs ys = false := by
  unfold polyOnBoundary2D
  simp only [show ¬ xs.length < 3 by omega, ↓reduceIte, List.any_eq_false, List.mem_range]
  intro i hi; rw [hall i hi]; decide

private theorem getD_map_toInt {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    (ws.map BitVec.toInt).getD i 0 = (ws[i]'hi).toInt := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

private theorem intSign_eq_zero_iff (z : Int) : intSign z = 0 ↔ z = 0 := by
  unfold intSign
  split
  · omega
  · split <;> omega

private theorem bv64_ofInt_intSign_toInt (z : Int) :
    (BitVec.ofInt 64 (intSign z)).toInt = intSign z := by
  unfold intSign
  split
  · decide
  · split <;> decide

private theorem bv64_ofInt_intSign_eq_zero_iff (z : Int) :
    BitVec.ofInt 64 (intSign z) = 0#64 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toInt h
    rw [bv64_ofInt_intSign_toInt, show (0#64 : BitVec 64).toInt = 0 from rfl] at h1
    exact (intSign_eq_zero_iff z).mp h1
  · intro h; subst h; decide

private theorem bv64_toInt_add_one {w : BitVec 64} (hb : w.toInt.natAbs < 2 ^ 62) :
    (w + 1#64).toInt = w.toInt + 1 := by
  have hw : w = BitVec.ofInt 64 w.toInt := BitVec.ofInt_toInt.symm
  have h1 : (1#64 : BitVec 64) = BitVec.ofInt 64 1 := rfl
  conv => lhs; rw [hw, h1]
  exact bv64_ofInt_add_inline (a := w.toInt) (b := 1) (by unfold isInlineInt; omega) isInlineInt_one

private theorem bv64_toInt_sub_one {w : BitVec 64} (hb : w.toInt.natAbs < 2 ^ 62) :
    (w - 1#64).toInt = w.toInt - 1 := by
  have hw : w = BitVec.ofInt 64 w.toInt := BitVec.ofInt_toInt.symm
  have h1 : (1#64 : BitVec 64) = BitVec.ofInt 64 1 := rfl
  conv => lhs; rw [hw, h1]
  exact bv64_ofInt_sub_inline (a := w.toInt) (b := 1) (by unfold isInlineInt; omega) isInlineInt_one

private theorem bv64_eq_zero_iff_toInt {w : BitVec 64} :
    w = 0#64 ↔ w.toInt = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h; rw [← BitVec.ofInt_toInt (x := w), h]; rfl

private theorem bv64_coord_inRange_iff (x : BitVec 64) :
    (x + (1152921504606846975 : BitVec 64)).toNat ≤ 2305843009213693950 ↔
      x.toInt.natAbs < 2 ^ 60 := by
  rw [BitVec.toNat_add, BitVec.toInt_eq_toNat_cond]
  have hL : (1152921504606846975 : BitVec 64).toNat = 2 ^ 60 - 1 := by decide
  rw [hL]
  have hx := x.isLt
  split <;> omega

private theorem bv64_coord_oob_iff (x : BitVec 64) :
    (2305843009213693950 : BitVec 64).toNat <
      (x + (1152921504606846975 : BitVec 64)).toNat ↔ ¬ x.toInt.natAbs < 2 ^ 60 := by
  have h2L : (2305843009213693950 : BitVec 64).toNat = 2305843009213693950 := by decide
  rw [h2L, ← bv64_coord_inRange_iff]; omega

private theorem bv64_coord_oob_of_ult {x : BitVec 64}
    (h : BitVec.ult (2305843009213693950 : BitVec 64)
      (x + (1152921504606846975 : BitVec 64)) = true) :
    ¬ x.toInt.natAbs < 2 ^ 60 := by
  have hlt : (2305843009213693950 : BitVec 64).toNat <
      (x + (1152921504606846975 : BitVec 64)).toNat := by
    unfold BitVec.ult at h; exact of_decide_eq_true h
  exact (bv64_coord_oob_iff x).mp hlt

private theorem bv64_coord_ok_of_ult {x : BitVec 64}
    (h : BitVec.ult (2305843009213693950 : BitVec 64)
      (x + (1152921504606846975 : BitVec 64)) = false) :
    x.toInt.natAbs < 2 ^ 60 := by
  have hle : ¬ (2305843009213693950 : BitVec 64).toNat <
      (x + (1152921504606846975 : BitVec 64)).toNat := by
    unfold BitVec.ult at h; exact of_decide_eq_false h
  exact Classical.byContradiction fun hno => hle ((bv64_coord_oob_iff x).mpr hno)

private theorem bv64_ult_true_toNat {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact of_decide_eq_true h

private theorem bv64_ult_false_toNat {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.le_of_not_lt (of_decide_eq_false h)

private theorem bv64_ule_true_toNat {a b : BitVec 64} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; exact of_decide_eq_true h

private theorem bv64_ule_false_toNat {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.lt_of_not_le (of_decide_eq_false h)

private theorem list_all_false_of_elem {ws : List (BitVec 64)} {k : Nat} (hk : k < ws.length)
    (h : ¬ (ws[k]'hk).toInt.natAbs < 2 ^ 60) :
    ws.all (fun w => decide (w.toInt.natAbs < 2 ^ 60)) = false := by
  rw [List.all_eq_false]
  exact ⟨ws[k]'hk, List.getElem_mem hk, by simp [h]⟩

private theorem list_all_true_of_forall {ws : List (BitVec 64)}
    (h : ∀ k (hk : k < ws.length), (ws[k]'hk).toInt.natAbs < 2 ^ 60) :
    ws.all (fun w => decide (w.toInt.natAbs < 2 ^ 60)) = true := by
  rw [List.all_eq_true]
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
  simp [h k hk]

private theorem bv64_sle_false_not_le {a b : BitVec 64} (h : BitVec.sle a b = false) :
    ¬ a.toInt ≤ b.toInt := fun hle => by
  have ht := BitVec.sle_iff_toInt_le.mpr hle; rw [ht] at h; exact absurd h (by decide)

private theorem bv64_slt_false_not_lt {a b : BitVec 64} (h : BitVec.slt a b = false) :
    ¬ a.toInt < b.toInt := fun hlt => by
  have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [ht] at h; exact absurd h (by decide)

private theorem segContains2D_of_bounds {px py x1 y1 x2 y2 : Int}
    (hdet : orient2dDetInt x1 y1 x2 y2 px py = 0)
    (h1 : min x1 x2 ≤ px) (h2 : px ≤ max x1 x2)
    (h3 : min y1 y2 ≤ py) (h4 : py ≤ max y1 y2) :
    segContains2D px py x1 y1 x2 y2 = true := by
  unfold segContains2D; simp [hdet, h1, h2, h3, h4]

private theorem segContains2D_false_of_det_ne {px py x1 y1 x2 y2 : Int}
    (hne : orient2dDetInt x1 y1 x2 y2 px py ≠ 0) :
    segContains2D px py x1 y1 x2 y2 = false := by
  unfold segContains2D; simp [hne]

private theorem segContains2D_false_of_not_bounds {px py x1 y1 x2 y2 : Int}
    (hnot : ¬ (min x1 x2 ≤ px ∧ px ≤ max x1 x2 ∧ min y1 y2 ≤ py ∧ py ≤ max y1 y2)) :
    segContains2D px py x1 y1 x2 y2 = false := by
  unfold segContains2D
  by_cases hdet : orient2dDetInt x1 y1 x2 y2 px py = 0
  · simp only [hdet, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : min x1 x2 ≤ px
    · by_cases h2 : px ≤ max x1 x2
      · by_cases h3 : min y1 y2 ≤ py
        · exact Or.inr fun h4 => hnot ⟨h1, h2, h3, h4⟩
        · exact Or.inl (Or.inr h3)
      · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inl (Or.inl h1))
  · simp [hdet]

private theorem windingStep2D_zero_up {px py x1 y1 x2 y2 : Int}
    (h1 : y1 ≤ py) (hnot : ¬ (y2 > py ∧ intSign (orient2dDetInt x1 y1 x2 y2 px py) > 0)) :
    windingStep2D px py x1 y1 x2 y2 = 0 := by
  unfold windingStep2D; dsimp only; simp only [h1, hnot, ↓reduceIte]

private theorem windingStep2D_zero_dn {px py x1 y1 x2 y2 : Int}
    (h1 : ¬ y1 ≤ py) (hnot : ¬ (y2 ≤ py ∧ intSign (orient2dDetInt x1 y1 x2 y2 px py) < 0)) :
    windingStep2D px py x1 y1 x2 y2 = 0 := by
  unfold windingStep2D; dsimp only; simp only [h1, hnot, ↓reduceIte]

private theorem pif_load_elem {arrPtr i : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < ws.length) (_h56 : ws.length < 2 ^ 56)
    (hm : (array64 arrPtr ws ⋆ R) m) :
    loadVal m i64 (arrPtr + i * 8#64) = some (ws[i.toNat]'hi) := by
  have hptr : arrPtr + i * 8#64 = arrPtr + BitVec.ofNat 64 (8 * i.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]; exact loadVal_array64 hi hm

/-! ## 2. `brep_point_in_poly_uv_i128_wp` -/

public theorem brep_point_in_poly_uv_i128_wp (Γ : Env)
    (hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec) :
    ∀ xs m Q X, brepPointInPolyUvI128Spec xs m Q X →
      Func.wp Γ brep_point_in_poly_uv_i128.body xs m Q X := by
  dsimp [brep_point_in_poly_uv_i128]
  rintro ⟨px, py, vxPtr, vyPtr, nVerts, ⟨⟩⟩ m Q X ⟨vx, vy, R, hvxLen, hvyLen, hnLt, hm, hQ⟩
  let xs : List Int := vx.map BitVec.toInt
  let ys : List Int := vy.map BitVec.toInt
  have hxsLen : xs.length = nVerts.toNat := by simp [xs, hvxLen]
  have hysLen : ys.length = nVerts.toNat := by simp [ys, hvyLen]
  unfold Func.wp brep_point_in_poly_uv_i128_body
  wp_unfold; constructor
  · intro hPxBv
    have hpxOob := bv64_coord_oob_of_ult hPxBv
    simpa [hpxOob] using hQ
  · intro hPxOkBv
    have hpxBd := bv64_coord_ok_of_ult hPxOkBv
    constructor
    · intro hPyBv
      have hpyOob := bv64_coord_oob_of_ult hPyBv
      simpa [hpyOob] using hQ
    · intro hPyOkBv
      have hpyBd := bv64_coord_ok_of_ult hPyOkBv
      have hmVx : (array64 vxPtr vx ⋆ (array64 vyPtr vy ⋆ R)) m := by fperm hm
      have hmVy : (array64 vyPtr vy ⋆ (array64 vxPtr vx ⋆ R)) m := by fperm hm
      apply wp_loop_vars1 (t1 := i64) (μ := fun (chk : BitVec 64) => nVerts.toNat - chk.toNat)
        (Inv := fun (chk : BitVec 64) ml =>
          m = ml ∧ chk.toNat ≤ nVerts.toNat ∧
          (∀ k (hx : k < vx.length) (hy : k < vy.length), k < chk.toNat →
            (vx[k]'hx).toInt.natAbs < 2 ^ 60 ∧ (vy[k]'hy).toInt.natAbs < 2 ^ 60))
      · intro _ chk ml ihChk ⟨rfl, hchkLe, hchkBd⟩
        wp_unfold; constructor
        · intro hChkLtBv
          have hkLt : chk.toNat < nVerts.toNat := bv64_ult_true_toNat hChkLtBv
          have hxLt : chk.toNat < vx.length := by omega
          have hyLt : chk.toNat < vy.length := by omega
          refine ⟨vx[chk.toNat]'hxLt, pif_load_elem hxLt (by omega) hmVx, ?_⟩
          constructor
          · intro hVxBv
            have hallF := list_all_false_of_elem hxLt (bv64_coord_oob_of_ult hVxBv)
            simpa [hallF] using hQ
          · intro hVxOkBv
            have hvxOk := bv64_coord_ok_of_ult hVxOkBv
            refine ⟨vy[chk.toNat]'hyLt, pif_load_elem hyLt (by omega) hmVy, ?_⟩
            constructor
            · intro hVyBv
              have hallF := list_all_false_of_elem hyLt (bv64_coord_oob_of_ult hVyBv)
              simpa [hallF] using hQ
            · intro hVyOkBv
              have hvyOk := bv64_coord_ok_of_ult hVyOkBv
              have hchk1 : (chk + 1#64).toNat = chk.toNat + 1 := by c0_grind
              apply ihChk (chk + 1#64) m (by rw [hchk1]; omega)
              refine ⟨rfl, by rw [hchk1]; omega, fun k hx hy hk => ?_⟩
              rw [hchk1] at hk
              by_cases hEq : k = chk.toNat
              · subst hEq; exact ⟨hvxOk, hvyOk⟩
              · exact hchkBd k hx hy (by omega)
        · intro hChkGeBv
          have hchkEq : chk.toNat = nVerts.toNat := by
            have hge := bv64_ult_false_toNat hChkGeBv; omega
          have hvxAll : vx.all (fun w => decide (w.toInt.natAbs < 2 ^ 60)) = true :=
            list_all_true_of_forall fun k hk => (hchkBd k hk (by omega) (by omega)).1
          have hvyAll : vy.all (fun w => decide (w.toInt.natAbs < 2 ^ 60)) = true :=
            list_all_true_of_forall fun k hk => (hchkBd k (by omega) hk (by omega)).2
          have hQIn : Q (BitVec.ofNat 64 (polyClassify2D px.toInt py.toInt xs ys), ()) m := by
            simpa [xs, ys, hpxBd, hpyBd, hvxAll, hvyAll] using hQ
          constructor
          · intro hLt3Bv
            have hlt3 : xs.length < 3 := by
              have h1 := bv64_ult_true_toNat hLt3Bv; simp at h1; omega
            have hcls : polyClassify2D px.toInt py.toInt xs ys = 0 := by
              unfold polyClassify2D; simp [hlt3]
            simpa [hcls] using hQIn
          · intro hGe3Bv
            have hge3 : 3 ≤ nVerts.toNat := by
              have h1 := bv64_ult_false_toNat hGe3Bv; simp at h1; omega
            have hxsGe3 : 3 ≤ xs.length := by omega
            floop_inv
              (inv := fun (wn, i, ()) ml =>
                ml = m ∧ i.toNat ≤ nVerts.toNat ∧
                wn.toInt = windingPrefix2D px.toInt py.toInt xs ys i.toNat ∧
                (∀ k < i.toNat,
                  segContains2D px.toInt py.toInt (xs.getD k 0) (ys.getD k 0)
                    (xs.getD (if k + 1 < xs.length then k + 1 else 0) 0)
                    (ys.getD (if k + 1 < xs.length then k + 1 else 0) 0) = false))
              (μ := fun (_, i, ()) => nVerts.toNat - i.toNat)
            · fjump
              exact ⟨rfl, Nat.zero_le _, rfl, fun k hk => by change k < 0 at hk; omega⟩
            · rename_i J ih hiLe hwnEq hNoBnd
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < nVerts.toNat := by assumption
                    have hiVx : i.toNat < vx.length := by omega
                    have hiVy : i.toNat < vy.length := by omega
                    let jNat : Nat := if i.toNat + 1 < nVerts.toNat then i.toNat + 1 else 0
                    have hjLt : jNat < nVerts.toNat := by dsimp [jNat]; split <;> omega
                    have hjVx : jNat < vx.length := by omega
                    have hjVy : jNat < vy.length := by omega
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
                    have hLdX1 := pif_load_elem hiVx (by omega) hmVx
                    have hLdY1 := pif_load_elem hiVy (by omega) hmVy
                    have hMulJ : BitVec.ofNat 64 jNat * 8#64 = BitVec.ofNat 64 (8 * jNat) := by
                      apply BitVec.eq_of_toNat_eq; c0_grind
                    have hLdX2 : loadVal m i64 (vxPtr + BitVec.ofNat 64 jNat * 8#64) =
                        some (vx[jNat]'hjVx) := by rw [hMulJ]; exact loadVal_array64 hjVx hmVx
                    have hLdY2 : loadVal m i64 (vyPtr + BitVec.ofNat 64 jNat * 8#64) =
                        some (vy[jNat]'hjVy) := by rw [hMulJ]; exact loadVal_array64 hjVy hmVy
                    let x1 := vx[i.toNat]'hiVx; let y1 := vy[i.toNat]'hiVy
                    let x2 := vx[jNat]'hjVx; let y2 := vy[jNat]'hjVy
                    have hx1Bd : x1.toInt.natAbs < 2 ^ 60 :=
                      (hchkBd i.toNat hiVx hiVy (by omega)).1
                    have hy1Bd : y1.toInt.natAbs < 2 ^ 60 :=
                      (hchkBd i.toNat hiVx hiVy (by omega)).2
                    have hx2Bd : x2.toInt.natAbs < 2 ^ 60 :=
                      (hchkBd jNat hjVx hjVy (by omega)).1
                    have hy2Bd : y2.toInt.natAbs < 2 ^ 60 :=
                      (hchkBd jNat hjVx hjVy (by omega)).2
                    have hxsI : xs.getD i.toNat 0 = x1.toInt := getD_map_toInt hiVx
                    have hysI : ys.getD i.toNat 0 = y1.toInt := getD_map_toInt hiVy
                    have hxsJ : xs.getD jNat 0 = x2.toInt := getD_map_toInt hjVx
                    have hysJ : ys.getD jNat 0 = y2.toInt := getD_map_toInt hjVy
                    have hjNatEq : (if i.toNat + 1 < xs.length then i.toNat + 1 else 0) =
                        jNat := by simp only [hxsLen, jNat]
                    have hwnBd : wn.toInt.natAbs < 2 ^ 62 := by
                      have h1 := windingPrefix2D_natAbs_le px.toInt py.toInt xs ys i.toNat; omega
                    refine wp_join_group (fun (jv, ()) ml =>
                        jv = BitVec.ofNat 64 jNat ∧ m = ml) ?_ ?_
                    · rintro J1 ⟨jv, ⟨⟩⟩ ml ⟨hjvEq, rfl⟩
                      subst hjvEq; dsimp only [Blocks.get_here]; wp_unfold
                      refine ⟨x1, hLdX1, y1, hLdY1, x2, hLdX2, y2, hLdY2, ?_⟩
                      apply wp_call_of_spec; apply hOrient; dsimp only [vals, Arg.val]
                      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
                      let detI : Int := orient2dDetInt x1.toInt y1.toInt x2.toInt y2.toInt
                        px.toInt py.toInt
                      let oBv : BitVec 64 := BitVec.ofInt 64 (intSign detI)
                      have hoToInt : oBv.toInt = intSign detI := bv64_ofInt_intSign_toInt _
                      refine wp_join_group (fun () ml => m = ml ∧
                          segContains2D px.toInt py.toInt x1.toInt y1.toInt
                            x2.toInt y2.toInt = false) ?_ ?_
                      · rintro J2 ⟨⟩ ml ⟨rfl, hSegFalse⟩
                        dsimp only [Blocks.get_here]
                        refine wp_join_group (fun (wn', ()) ml => m = ml ∧ wn'.toInt =
                            wn.toInt + windingStep2D px.toInt py.toInt
                              x1.toInt y1.toInt x2.toInt y2.toInt) ?_ ?_
                        · rintro J3 ⟨wn', ⟨⟩⟩ ml ⟨rfl, hwn'Eq⟩
                          dsimp only [Blocks.get_here]; wp_unfold
                          refine ih (wn', i + 1#64, ()) m (by rw [hi1]; omega)
                            ⟨rfl, by rw [hi1]; omega, ?_, ?_⟩
                          · rw [hi1, windingPrefix2D_succ, hjNatEq, hxsI, hysI,
                              hxsJ, hysJ, hwn'Eq, hwnEq]
                          · intro k hk; rw [hi1] at hk
                            by_cases hkEq : k = i.toNat
                            · subst hkEq; rw [hjNatEq, hxsI, hysI, hxsJ, hysJ]; exact hSegFalse
                            · exact hNoBnd k (by omega)
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            · ftactic =>
                                have hy1le := BitVec.sle_iff_toInt_le.mp
                                  (by assumption : BitVec.sle y1 py = true)
                                have hy2gt := BitVec.slt_iff_toInt_lt.mp
                                  (by assumption : BitVec.slt py y2 = true)
                                have hogt : 0 < intSign detI := by
                                  have h1 := BitVec.slt_iff_toInt_lt.mp
                                    (by assumption : BitVec.slt 0#64 oBv = true)
                                  rw [hoToInt, show (0#64 : BitVec 64).toInt = 0 from rfl] at h1
                                  exact h1
                                refine ⟨rfl, ?_⟩
                                rw [bv64_toInt_add_one hwnBd]; unfold windingStep2D; dsimp only
                                dsimp only [detI] at hogt
                                simp only [hy1le, show y2.toInt > py.toInt by omega,
                                  show intSign (orient2dDetInt x1.toInt y1.toInt x2.toInt y2.toInt
                                    px.toInt py.toInt) > 0 by omega,
                                  and_self, ↓reduceIte]
                            · ftactic =>
                                have hy1le := BitVec.sle_iff_toInt_le.mp
                                  (by assumption : BitVec.sle y1 py = true)
                                have hnot : ¬ (y2.toInt > py.toInt ∧ intSign detI > 0) :=
                                  fun ⟨_, hp⟩ => bv64_slt_false_not_lt
                                    (by assumption : BitVec.slt 0#64 oBv = false)
                                    (by rw [hoToInt,
                                      show (0#64 : BitVec 64).toInt = 0 from rfl]; omega)
                                exact ⟨rfl, by rw [windingStep2D_zero_up hy1le hnot, Int.add_zero]⟩
                            · ftactic =>
                                have hy1le := BitVec.sle_iff_toInt_le.mp
                                  (by assumption : BitVec.sle y1 py = true)
                                have hnot : ¬ (y2.toInt > py.toInt ∧ intSign detI > 0) :=
                                  fun ⟨hy2, _⟩ => bv64_slt_false_not_lt
                                    (by assumption : BitVec.slt py y2 = false) (by omega)
                                exact ⟨rfl, by rw [windingStep2D_zero_up hy1le hnot, Int.add_zero]⟩
                            · ftactic =>
                                have hy1gt := bv64_sle_false_not_le
                                  (by assumption : BitVec.sle y1 py = false)
                                have hy2le := BitVec.sle_iff_toInt_le.mp
                                  (by assumption : BitVec.sle y2 py = true)
                                have holt : intSign detI < 0 := by
                                  have h1 := BitVec.slt_iff_toInt_lt.mp
                                    (by assumption : BitVec.slt oBv 0#64 = true)
                                  rw [hoToInt, show (0#64 : BitVec 64).toInt = 0 from rfl] at h1
                                  exact h1
                                refine ⟨rfl, ?_⟩
                                rw [bv64_toInt_sub_one hwnBd]; unfold windingStep2D; dsimp only
                                dsimp only [detI] at holt
                                simp only [hy1gt, hy2le,
                                  show intSign (orient2dDetInt x1.toInt y1.toInt x2.toInt y2.toInt
                                    px.toInt py.toInt) < 0 by omega,
                                  and_self, ↓reduceIte]
                                omega
                            · ftactic =>
                                have hy1gt := bv64_sle_false_not_le
                                  (by assumption : BitVec.sle y1 py = false)
                                have hnot : ¬ (y2.toInt ≤ py.toInt ∧ intSign detI < 0) :=
                                  fun ⟨_, hn⟩ => bv64_slt_false_not_lt
                                    (by assumption : BitVec.slt oBv 0#64 = false)
                                    (by rw [hoToInt,
                                      show (0#64 : BitVec 64).toInt = 0 from rfl]; omega)
                                exact ⟨rfl, by rw [windingStep2D_zero_dn hy1gt hnot, Int.add_zero]⟩
                            · ftactic =>
                                have hy1gt := bv64_sle_false_not_le
                                  (by assumption : BitVec.sle y1 py = false)
                                have hnot : ¬ (y2.toInt ≤ py.toInt ∧ intSign detI < 0) :=
                                  fun ⟨hl, _⟩ => bv64_sle_false_not_le
                                    (by assumption : BitVec.sle y2 py = false) hl
                                exact ⟨rfl, by rw [windingStep2D_zero_dn hy1gt hnot, Int.add_zero]⟩
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hdet0 : detI = 0 :=
                                (bv64_ofInt_intSign_eq_zero_iff _).mp (by assumption)
                              refine wp_join_group (fun (minx, ()) ml =>
                                  m = ml ∧ minx.toInt = min x1.toInt x2.toInt) ?_ ?_
                              · rintro Jminx ⟨minx, ⟨⟩⟩ ml ⟨rfl, hminx⟩
                                dsimp only [Blocks.get_here]
                                refine wp_join_group (fun (maxx, ()) ml =>
                                    m = ml ∧ maxx.toInt = max x1.toInt x2.toInt) ?_ ?_
                                · rintro Jmaxx ⟨maxx, ⟨⟩⟩ ml ⟨rfl, hmaxx⟩
                                  dsimp only [Blocks.get_here]
                                  refine wp_join_group (fun (miny, ()) ml =>
                                      m = ml ∧ miny.toInt = min y1.toInt y2.toInt) ?_ ?_
                                  · rintro Jminy ⟨miny, ⟨⟩⟩ ml ⟨rfl, hminy⟩
                                    dsimp only [Blocks.get_here]
                                    refine wp_join_group (fun (maxy, ()) ml =>
                                        m = ml ∧ maxy.toInt = max y1.toInt y2.toInt) ?_ ?_
                                    · rintro Jmaxy ⟨maxy, ⟨⟩⟩ ml ⟨rfl, hmaxy⟩
                                      dsimp only [Blocks.get_here]
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            have h1 : min x1.toInt x2.toInt ≤ px.toInt := by
                                              rw [← hminx]
                                              exact BitVec.sle_iff_toInt_le.mp (by assumption)
                                            have h2 : px.toInt ≤ max x1.toInt x2.toInt := by
                                              rw [← hmaxx]
                                              exact BitVec.sle_iff_toInt_le.mp (by assumption)
                                            have h3 : min y1.toInt y2.toInt ≤ py.toInt := by
                                              rw [← hminy]
                                              exact BitVec.sle_iff_toInt_le.mp (by assumption)
                                            have h4 : py.toInt ≤ max y1.toInt y2.toInt := by
                                              rw [← hmaxy]
                                              exact BitVec.sle_iff_toInt_le.mp (by assumption)
                                            have hseg : segContains2D px.toInt py.toInt
                                                (xs.getD i.toNat 0) (ys.getD i.toNat 0)
                                                (xs.getD (if i.toNat + 1 < xs.length then
                                                  i.toNat + 1 else 0) 0)
                                                (ys.getD (if i.toNat + 1 < xs.length then
                                                  i.toNat + 1 else 0) 0) = true := by
                                              rw [hjNatEq, hxsI, hysI, hxsJ, hysJ]
                                              exact segContains2D_of_bounds hdet0 h1 h2 h3 h4
                                            have hbnd := polyOnBoundary2D_true_of_idx
                                              hxsGe3 (by omega) hseg
                                            have hcls : polyClassify2D px.toInt py.toInt
                                                xs ys = 2 := by
                                              unfold polyClassify2D
                                              simp only [show ¬ xs.length < 3 by omega,
                                                hbnd, ↓reduceIte]
                                            simpa [hcls] using hQIn
                                        · ftactic =>
                                            exact ⟨rfl, segContains2D_false_of_not_bounds
                                              fun ⟨_, _, _, h4⟩ => bv64_sle_false_not_le
                                                (by assumption) (by omega)⟩
                                        · ftactic =>
                                            exact ⟨rfl, segContains2D_false_of_not_bounds
                                              fun ⟨_, _, h3, _⟩ => bv64_sle_false_not_le
                                                (by assumption) (by omega)⟩
                                        · ftactic =>
                                            exact ⟨rfl, segContains2D_false_of_not_bounds
                                              fun ⟨_, h2, _, _⟩ => bv64_sle_false_not_le
                                                (by assumption) (by omega)⟩
                                        · ftactic =>
                                            exact ⟨rfl, segContains2D_false_of_not_bounds
                                              fun ⟨h1, _, _, _⟩ => bv64_sle_false_not_le
                                                (by assumption) (by omega)⟩
                                    · intro Jmaxy hJmaxy
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have := BitVec.slt_iff_toInt_lt.mp (by assumption)
                                            exact ⟨rfl, by omega⟩
                                        · ftactic =>
                                            have := bv64_slt_false_not_lt (by assumption)
                                            exact ⟨rfl, by omega⟩
                                  · intro Jminy hJminy
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have := BitVec.slt_iff_toInt_lt.mp (by assumption)
                                          exact ⟨rfl, by omega⟩
                                      · ftactic =>
                                          have := bv64_slt_false_not_lt (by assumption)
                                          exact ⟨rfl, by omega⟩
                                · intro Jmaxx hJmaxx
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have := BitVec.slt_iff_toInt_lt.mp (by assumption)
                                        exact ⟨rfl, by omega⟩
                                    · ftactic =>
                                        have := bv64_slt_false_not_lt (by assumption)
                                        exact ⟨rfl, by omega⟩
                              · intro Jminx hJminx
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have := BitVec.slt_iff_toInt_lt.mp (by assumption)
                                      exact ⟨rfl, by omega⟩
                                  · ftactic =>
                                      have := bv64_slt_false_not_lt (by assumption)
                                      exact ⟨rfl, by omega⟩
                          · ftactic =>
                              have hne : detI ≠ 0 := fun h0 =>
                                (by assumption : oBv ≠ 0#64)
                                  ((bv64_ofInt_intSign_eq_zero_iff _).mpr h0)
                              exact ⟨rfl, segContains2D_false_of_det_ne hne⟩
                    · intro J1 hJ1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hlt : i.toNat + 1 < nVerts.toNat := by
                              have h : (i + 1#64).toNat < nVerts.toNat := by assumption
                              rw [hi1] at h; exact h
                            refine ⟨?_, rfl⟩
                            dsimp [jNat]; simp only [hlt, ↓reduceIte]
                            apply BitVec.eq_of_toNat_eq
                            rw [hi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        · ftactic =>
                            have hge : ¬ i.toNat + 1 < nVerts.toNat := by
                              have h : ¬ (i + 1#64).toNat < nVerts.toNat := by assumption
                              rw [hi1] at h; exact h
                            exact ⟨by dsimp [jNat]; simp only [hge, ↓reduceIte], rfl⟩
                · ftactic =>
                    have hiEq : i.toNat = nVerts.toNat := by
                      have hc' : ¬ i.toNat < nVerts.toNat := by assumption
                      omega
                    have hBndFalse : polyOnBoundary2D px.toInt py.toInt xs ys = false :=
                      polyOnBoundary2D_false_of_forall hxsGe3 fun k hk => hNoBnd k (by omega)
                    have hWnFull : wn.toInt = polyWinding2D px.toInt py.toInt xs ys := by
                      rw [polyWinding2D_eq_prefix _ _ _ _ hxsGe3, hxsLen, ← hiEq, hwnEq]
                    sym =>
                      fsteps
                      · ftactic =>
                          have hne : polyWinding2D px.toInt py.toInt xs ys ≠ 0 := fun h0 =>
                            (by assumption : wn ≠ 0#64)
                              (bv64_eq_zero_iff_toInt.mpr (hWnFull.trans h0))
                          have hcls : polyClassify2D px.toInt py.toInt xs ys = 1 := by
                            unfold polyClassify2D
                            simp only [show ¬ xs.length < 3 by omega, hBndFalse, ↓reduceIte,
                              bne_iff_ne, ne_eq, hne, not_false_eq_true, Bool.false_eq_true]
                          simpa [hcls] using hQIn
                      · ftactic =>
                          have hze : polyWinding2D px.toInt py.toInt xs ys = 0 := by
                            rw [← hWnFull]; exact bv64_eq_zero_iff_toInt.mp (by assumption)
                          have hcls : polyClassify2D px.toInt py.toInt xs ys = 0 := by
                            unfold polyClassify2D
                            simp only [show ¬ xs.length < 3 by omega, hBndFalse, hze,
                              ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
                          simpa [hcls] using hQIn
      · intro _ hJchk; wp_unfold
        exact hJchk 0#64 m ⟨rfl, Nat.zero_le _, fun k _ _ hk => by change k < 0 at hk; omega⟩

#assert_std3 brep_point_in_poly_uv_i128_wp

/-! ## 3. Private Helpers & `brep_ray_poly_is_simple_wp` -/

private theorem flintPolyCtx_retire_any {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P R : Mem 64 → Prop} (m : Mem 64)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ P ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (FlintPolyCtxAt ctxPtr st (ar.retire D) ⋆ R) m := by
  obtain ⟨poolPtr, arenaPtr, h1⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (P ⋆ R)) m)
  have h2 : (P ⋆ (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R)) m := by fperm h1
  obtain ⟨D, h3⟩ := withDom_intro h2
  have h4 := withDom_toMemDom h3
  have h5 : (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st ⋆ R)) m := by fperm h4
  have h6 := arena_absorb_memDom h5
  exact ⟨D, flintPolyCtx_repack (ctxPtr := ctxPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr)
    (st := st) (ar := ar.retire D) (R := R) (m := m) (by fperm h6)⟩

private theorem region24_to_cells {p : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hreg, hr⟩
  obtain ⟨ws, hlen, ha⟩ := region_to_array64 3 (by decide) hreg
  match ws, hlen with
  | [w0, w1, w2], _ =>
    refine ⟨w0, w1, w2, ?_⟩
    simp only [array64] at ha
    have h8 : p + (8 : BitVec 64) = p + 8#64 := rfl
    have h16 : p + (8 : BitVec 64) + (8 : BitVec 64) = p + 16#64 := by bv_omega
    rw [h16, h8] at ha
    have hm' := sep_iff.mpr ⟨m1, m2, hu, hd, ha, hr⟩
    fperm hm'

private theorem fmpzPolySlotCap0_of_cells {p : BitVec 64} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) m) :
    FmpzPolySlotCap p 0 m :=
  fmpzPolyEmptySlot_to_slotCap ⟨0#64, hm⟩

public theorem brep_ray_poly_is_simple_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdSpec) :
    ∀ xs m Q X, brepRayPolyIsSimpleSpec xs m Q X →
      Func.wp Γ brep_ray_poly_is_simple.body xs m Q X := by
  dsimp [brep_ray_poly_is_simple]
  rintro ⟨ctxPtr, simplePtr, hPtr, ⟨⟩⟩ m Q X ⟨st, ar, oldS, H, R, hStWf, hArWf, hm, hQ⟩
  unfold Func.wp brep_ray_poly_is_simple_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
      refine ⟨st, H, FlintPolyCtxAt ctxPtr st ar ⋆ cell64 simplePtr 0#64 ⋆ R,
        hStWf, by fperm hm1, ?_⟩
      by_cases hH : H = []
      · simp only [hH, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hQ 1#64 0#64 st ar m1 (Or.inr rfl) (Or.inl rfl) hStWf (PoolState.Extends.refl st)
              hArWf (ArenaState.Extends.refl ar) (fun _ h0 => absurd h0 (by decide)) (by fperm hm1)
      · simp only [hH, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            obtain ⟨cPtrH, hsH, allocH, _, _, hHLenLe, hHAllocLt, _, _, hLdHLen, _, _⟩ :=
              fmpzPolyAt_reads (st := st) (p := hPtr) (P := H) (m := m1)
                (R := FlintPolyCtxAt ctxPtr st ar ⋆ cell64 simplePtr 0#64 ⋆ R) (by fperm hm1)
            refine ⟨BitVec.ofNat 64 H.length, hLdHLen, ?_⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hLenLe2 : H.length ≤ 2 := by
                    have hc' : (BitVec.ofNat 64 H.length).toNat ≤ (2#64 : BitVec 64).toNat := by
                      assumption
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc'; exact hc'
                  exact hQ 1#64 1#64 st ar _ (Or.inr rfl) (Or.inr rfl) hStWf
                    (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                    (fun _ _ => ⟨hH, Or.inl hLenLe2⟩) (by fperm)
              · ftactic =>
                  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
                    (ctxPtr := ctxPtr) (st := st) (ar := ar) (m := m1)
                    (R := cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R) (by fperm hm1)
                  have hLdArena1 : loadVal m1 i64 (ctxPtr + 8#64) = some arenaPtr :=
                    loadVal_cell64 (R := cell64 ctxPtr poolPtr ⋆ BiPool.At poolPtr st ⋆
                      FlintArenaAt arenaPtr ar ⋆ cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)
                      (by fperm hmCtx)
                  refine ⟨arenaPtr, hLdArena1, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                      refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                        BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R,
                        hArWf, by fperm hmCtx, ?_⟩
                      dsimp only; intro dh m2 hresDh
                      have hal24 : (((if BitVec.toNat (24 : BitVec 64) = 0 then 8
                          else BitVec.toNat (24 : BitVec 64)) + 7) / 8) * 8 = 24 := by decide
                      rw [hal24] at hresDh
                      rcases hresDh with ⟨rfl, hm2⟩ | ⟨_, hdhNe, _, har1Wf, har1Ext, hm2⟩
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                            refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                              BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆
                              FmpzPolyAt st hPtr H ⋆ R, hArWf, by fperm hm2, ?_⟩
                            dsimp only; intro g m3 hresG; rw [hal24] at hresG
                            rcases hresG with ⟨rfl, hm3⟩ | ⟨_, _, _, har1Wf, har1Ext, hm3⟩
                            · sym =>
                                fsteps
                                tactic =>
                                  have hCtx := flintPolyCtx_repack (ctxPtr := ctxPtr)
                                    (poolPtr := poolPtr) (arenaPtr := arenaPtr) (st := st)
                                    (ar := ar) (m := m3)
                                    (R := cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)
                                    (by fperm hm3)
                                  exact hQ 0#64 0#64 st ar m3 (Or.inl rfl) (Or.inl rfl) hStWf
                                    (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                                    (fun h => absurd h (by decide)) (by fperm hCtx)
                            · sym =>
                                fsteps
                                tactic =>
                                  have hmRet := arena_absorb_region (arenaPtr := arenaPtr)
                                    (a := g) (n := 24) (ar := ar.bump 24) (m := m3)
                                    (R := cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                                      BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆
                                      FmpzPolyAt st hPtr H ⋆ R) (by decide) (by fperm hm3)
                                  have hCtx := flintPolyCtx_repack (ctxPtr := ctxPtr)
                                    (poolPtr := poolPtr) (arenaPtr := arenaPtr) (st := st)
                                    (ar := (ar.bump 24).retire (inRange g 24)) (m := m3)
                                    (R := cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)
                                    (by fperm hmRet)
                                  exact hQ 0#64 0#64 st ((ar.bump 24).retire (inRange g 24)) m3
                                    (Or.inl rfl) (Or.inl rfl) hStWf (PoolState.Extends.refl st)
                                    (ArenaState.Wf.retire har1Wf)
                                    (ArenaState.Extends.trans har1Ext
                                      (ArenaState.Extends.retire _ _))
                                    (fun h => absurd h (by decide)) (by fperm hCtx)
                      · let ar1 := ar.bump 24
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                            refine ⟨ar1, region dh 24 ⋆ cell64 ctxPtr poolPtr ⋆
                              cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                              cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R,
                              har1Wf, by fperm hm2, ?_⟩
                            dsimp only; intro g m3 hresG; rw [hal24] at hresG
                            rcases hresG with ⟨rfl, hm3⟩ | ⟨_, hgNe, _, har2Wf, har2Ext, hm3⟩
                            · sym =>
                                fsteps
                                tactic =>
                                  have hmRet := arena_absorb_region (arenaPtr := arenaPtr)
                                    (a := dh) (n := 24) (ar := ar1) (m := m3)
                                    (R := cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                                      BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆
                                      FmpzPolyAt st hPtr H ⋆ R) (by decide) (by fperm hm3)
                                  have hCtx := flintPolyCtx_repack (ctxPtr := ctxPtr)
                                    (poolPtr := poolPtr) (arenaPtr := arenaPtr) (st := st)
                                    (ar := ar1.retire (inRange dh 24)) (m := m3)
                                    (R := cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)
                                    (by fperm hmRet)
                                  exact hQ 0#64 0#64 st (ar1.retire (inRange dh 24)) m3
                                    (Or.inl rfl) (Or.inl rfl) hStWf (PoolState.Extends.refl st)
                                    (ArenaState.Wf.retire har1Wf)
                                    (ArenaState.Extends.trans har1Ext
                                      (ArenaState.Extends.retire _ _))
                                    (fun h => absurd h (by decide)) (by fperm hCtx)
                            · let ar2 := ar1.bump 24
                              have har02Ext : ar.Extends ar2 :=
                                ArenaState.Extends.trans har1Ext har2Ext
                              obtain ⟨d0, d1, d2, hm3a⟩ := region24_to_cells (p := dh)
                                (R := FlintArenaAt arenaPtr ar2 ⋆ region g 24 ⋆
                                  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                                  BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆
                                  FmpzPolyAt st hPtr H ⋆ R) m3 (by fperm hm3)
                              obtain ⟨g0, g1, g2, hm3b⟩ := region24_to_cells (p := g)
                                (R := cell64 dh d0 ⋆ cell64 (dh + 8#64) d1 ⋆
                                  cell64 (dh + 16#64) d2 ⋆ FlintArenaAt arenaPtr ar2 ⋆
                                  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                                  BiPool.At poolPtr st ⋆ cell64 simplePtr 0#64 ⋆
                                  FmpzPolyAt st hPtr H ⋆ R) m3 (by fperm hm3a)
                              clear hm3 hm3a
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i m4 hm4
                                  have hm4Dh : (FmpzPolySlotCap dh 0 ⋆
                                      (cell64 g 0#64 ⋆ cell64 (g + 8#64) 0#64 ⋆
                                       cell64 (g + 16#64) 0#64 ⋆ cell64 ctxPtr poolPtr ⋆
                                       cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                                       FlintArenaAt arenaPtr ar2 ⋆ cell64 simplePtr 0#64 ⋆
                                       FmpzPolyAt st hPtr H ⋆ R)) m4 :=
                                    sep_mono (P := cell64 dh 0#64 ⋆ cell64 (dh + 8#64) 0#64 ⋆
                                        cell64 (dh + 16#64) 0#64)
                                      (fun _ h0 => fmpzPolySlotCap0_of_cells h0) (by fperm hm4)
                                  obtain ⟨dDh0, hm4DhD⟩ := withDom_intro hm4Dh
                                  have hm4G : (FmpzPolySlotCap g 0 ⋆
                                      (WithDom (FmpzPolySlotCap dh 0) dDh0 ⋆
                                       cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                                       BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar2 ⋆
                                       cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)) m4 :=
                                    sep_mono (P := cell64 g 0#64 ⋆ cell64 (g + 8#64) 0#64 ⋆
                                        cell64 (g + 16#64) 0#64)
                                      (fun _ h0 => fmpzPolySlotCap0_of_cells h0) (by fperm hm4DhD)
                                  obtain ⟨dG0, hm4GD⟩ := withDom_intro hm4G
                                  have hm4Ctx := flintPolyCtx_repack (ctxPtr := ctxPtr)
                                    (poolPtr := poolPtr) (arenaPtr := arenaPtr) (st := st)
                                    (ar := ar2) (m := m4)
                                    (R := WithDom (FmpzPolySlotCap g 0) dG0 ⋆
                                      WithDom (FmpzPolySlotCap dh 0) dDh0 ⋆
                                      cell64 simplePtr 0#64 ⋆ FmpzPolyAt st hPtr H ⋆ R)
                                    (by fperm hm4GD)
                                  obtain ⟨hdhNeH, hm4Pre⟩ := fmpzPolyUnaryPre_disjoint
                                    (st := st) (resPtr := dh) (aPtr := hPtr) (A := H)
                                    (alloc := 0) (dRes := dDh0) (m := m4)
                                    (R := FlintPolyCtxAt ctxPtr st ar2 ⋆
                                      WithDom (FmpzPolySlotCap g 0) dG0 ⋆
                                      cell64 simplePtr 0#64 ⋆ R) (by fperm hm4Ctx)
                                  apply wp_call_of_spec; apply hDeriv; dsimp only [vals, Arg.val]
                                  refine ⟨st, ar2, H, 0, dDh0,
                                    WithDom (FmpzPolySlotCap g 0) dG0 ⋆ cell64 simplePtr 0#64 ⋆ R,
                                    hStWf, har2Wf, by fperm hm4Pre, ?_⟩
                                  intro rc1 st1 ar3 allocDh dDh1 m5 _ hSt1Wf hSt01Ext
                                    hAr3Wf hAr23Ext _ _
                                  have hAr03Ext : ar.Extends ar3 :=
                                    ArenaState.Extends.trans har02Ext hAr23Ext
                                  constructor
                                  · intro _ hm5
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have hm5Post := fmpzPolyUnaryPost_disjoint
                                          (st := st1) (A := H) (Res := zPolyDeriv H)
                                          (alloc := allocDh) (dRes := dDh1) hdhNeH (m := m5)
                                          (R := FlintPolyCtxAt ctxPtr st1 ar3 ⋆
                                            WithDom (FmpzPolySlotCap g 0) dG0 ⋆
                                            cell64 simplePtr 0#64 ⋆ R) (by fperm hm5)
                                        have hm5DhAt : (FmpzPolyAt st1 dh (zPolyDeriv H) ⋆
                                            (FmpzPolyAt st1 hPtr H ⋆
                                             FlintPolyCtxAt ctxPtr st1 ar3 ⋆
                                             WithDom (FmpzPolySlotCap g 0) dG0 ⋆
                                             cell64 simplePtr 0#64 ⋆ R)) m5 :=
                                          sep_mono (P := FmpzPolyAtCap st1 dh (zPolyDeriv H)
                                              allocDh)
                                            (fun _ h0 => fmpzPolyAtCap_to_at h0)
                                            (withDom_elim (P := FmpzPolyAtCap st1 dh (zPolyDeriv H)
                                              allocDh) (D := dDh1) (m := m5) (by fperm hm5Post))
                                        obtain ⟨hgNeH, hgNeDh, hhNeDh, hm5BinPre⟩ :=
                                          fmpzPolyBinPre_disjoint (st := st1) (resPtr := g)
                                            (aPtr := hPtr) (bPtr := dh) (A := H)
                                            (B := zPolyDeriv H) (alloc := 0) (dRes := dG0)
                                            (m := m5)
                                            (R := FlintPolyCtxAt ctxPtr st1 ar3 ⋆
                                              cell64 simplePtr 0#64 ⋆ R) (by fperm hm5DhAt)
                                        apply wp_call_of_spec; apply hGcd
                                        dsimp only [vals, Arg.val]
                                        refine ⟨st1, ar3, H, zPolyDeriv H, 0, dG0,
                                          cell64 simplePtr 0#64 ⋆ R, hSt1Wf, hAr3Wf,
                                          by fperm hm5BinPre, ?_⟩
                                        dsimp only
                                        intro rc2 st2 ar4 allocG dG1 m6 _ hSt2Wf hSt12Ext
                                          hAr4Wf hAr34Ext _ _
                                        have hSt02Ext := PoolState.Extends.trans hSt01Ext hSt12Ext
                                        have hAr04Ext := ArenaState.Extends.trans hAr03Ext hAr34Ext
                                        constructor
                                        · intro _ G hGcdG hm6
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              have hm6Post := fmpzPolyBinPost_disjoint (st := st2)
                                                (A := H) (B := zPolyDeriv H) (Res := G)
                                                (alloc := allocG) (dRes := dG1)
                                                hgNeH hgNeDh hhNeDh (m := m6)
                                                (R := FlintPolyCtxAt ctxPtr st2 ar4 ⋆
                                                  cell64 simplePtr 0#64 ⋆ R) (by fperm hm6)
                                              obtain ⟨_, _, _, _, _, hGLenLe, hGAllocLt, _, _,
                                                  hLdGLen, _, _⟩ :=
                                                fmpzPolyAtCap_reads (st := st2) (p := g) (P := G)
                                                  (alloc := allocG) (m := m6)
                                                  (R := FmpzPolyAt st2 hPtr H ⋆
                                                    FmpzPolyAt st2 dh (zPolyDeriv H) ⋆
                                                    FlintPolyCtxAt ctxPtr st2 ar4 ⋆
                                                    cell64 simplePtr 0#64 ⋆ R)
                                                  (withDom_elim (P := FmpzPolyAtCap st2 g G allocG)
                                                    (D := dG1) (m := m6) (by fperm hm6Post))
                                              refine wp_join_group (fun () ml =>
                                                ∃ simpleVal : BitVec 64,
                                                  (simpleVal = 0#64 ∨ simpleVal = 1#64) ∧
                                                  (simpleVal = 1#64 → G.length = 1) ∧
                                                  (FlintPolyCtxAt ctxPtr st2 ar4 ⋆
                                                   cell64 simplePtr simpleVal ⋆
                                                   FmpzPolyAt st2 hPtr H ⋆
                                                   WithDom (FmpzPolyAtCap st2 g G allocG) dG1 ⋆
                                                   FmpzPolyAt st2 dh (zPolyDeriv H) ⋆ R) ml) ?_ ?_
                                              · rintro Jend ⟨⟩ ml ⟨simpleVal, hSv, hSvImp, hmEnd⟩
                                                dsimp only [Blocks.get_here]; wp_unfold
                                                obtain ⟨Dret, hmRet⟩ := flintPolyCtx_retire_any
                                                  (ctxPtr := ctxPtr) (st := st2) (ar := ar4)
                                                  (P := WithDom (FmpzPolyAtCap st2 g G allocG)
                                                    dG1 ⋆ FmpzPolyAt st2 dh (zPolyDeriv H))
                                                  (R := cell64 simplePtr simpleVal ⋆
                                                    FmpzPolyAt st2 hPtr H ⋆ R) ml (by fperm hmEnd)
                                                exact hQ 1#64 simpleVal st2 (ar4.retire Dret) ml
                                                  (Or.inr rfl) hSv hSt2Wf hSt02Ext
                                                  (ArenaState.Wf.retire hAr4Wf)
                                                  (ArenaState.Extends.trans hAr04Ext
                                                    (ArenaState.Extends.retire _ _))
                                                  (fun _ hs1 => ⟨hH,
                                                    Or.inr ⟨G, hGcdG, hSvImp hs1⟩⟩) (by fperm hmRet)
                                              · intro Jend hJend
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine ⟨BitVec.ofNat 64 G.length, hLdGLen, ?_⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hGLen1 : G.length = 1 := by
                                                            have h := congrArg BitVec.toNat
                                                              (by assumption :
                                                                BitVec.ofNat 64 G.length = 1#64)
                                                            rw [BitVec.toNat_ofNat,
                                                              Nat.mod_eq_of_lt (by omega)] at h
                                                            exact h
                                                          exact ⟨1#64, Or.inr rfl, fun _ => hGLen1,
                                                            by fperm⟩
                                                      · ftactic =>
                                                          exact ⟨0#64, Or.inl rfl,
                                                            fun h => absurd h (by decide),
                                                            by fperm hm6Post⟩
                                        · intro _ hm6
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              have hm6Fail := fmpzPolyBinFail_disjoint (st := st2)
                                                (A := H) (B := zPolyDeriv H) (alloc := allocG)
                                                (dRes := dG1) hgNeH hgNeDh hhNeDh (m := m6)
                                                (R := FlintPolyCtxAt ctxPtr st2 ar4 ⋆
                                                  cell64 simplePtr 0#64 ⋆ R) (by fperm hm6)
                                              obtain ⟨Dret, hm6Ret⟩ := flintPolyCtx_retire_any
                                                (ctxPtr := ctxPtr) (st := st2) (ar := ar4)
                                                (P := WithDom (FmpzPolySlotCap g allocG) dG1 ⋆
                                                  FmpzPolyAt st2 dh (zPolyDeriv H))
                                                (R := cell64 simplePtr 0#64 ⋆
                                                  FmpzPolyAt st2 hPtr H ⋆ R) m6 (by fperm hm6Fail)
                                              exact hQ 0#64 0#64 st2 (ar4.retire Dret) m6
                                                (Or.inl rfl) (Or.inl rfl) hSt2Wf hSt02Ext
                                                (ArenaState.Wf.retire hAr4Wf)
                                                (ArenaState.Extends.trans hAr04Ext
                                                  (ArenaState.Extends.retire _ _))
                                                (fun h => absurd h (by decide)) (by fperm hm6Ret)
                                  · intro _ hm5
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have hm5Fail := fmpzPolyUnaryFail_disjoint (st := st1)
                                          (A := H) (alloc := allocDh) (dRes := dDh1) hdhNeH
                                          (m := m5) (R := FlintPolyCtxAt ctxPtr st1 ar3 ⋆
                                            WithDom (FmpzPolySlotCap g 0) dG0 ⋆
                                            cell64 simplePtr 0#64 ⋆ R) (by fperm hm5)
                                        obtain ⟨Dret, hm5Ret⟩ := flintPolyCtx_retire_any
                                          (ctxPtr := ctxPtr) (st := st1) (ar := ar3)
                                          (P := WithDom (FmpzPolySlotCap dh allocDh) dDh1 ⋆
                                            WithDom (FmpzPolySlotCap g 0) dG0)
                                          (R := cell64 simplePtr 0#64 ⋆ FmpzPolyAt st1 hPtr H ⋆ R)
                                          m5 (by fperm hm5Fail)
                                        exact hQ 0#64 0#64 st1 (ar3.retire Dret) m5
                                          (Or.inl rfl) (Or.inl rfl) hSt1Wf hSt01Ext
                                          (ArenaState.Wf.retire hAr3Wf)
                                          (ArenaState.Extends.trans hAr03Ext
                                            (ArenaState.Extends.retire _ _))
                                          (fun h => absurd h (by decide)) (by fperm hm5Ret)

#assert_std3 brep_ray_poly_is_simple_wp

/-! ## 4. Private Helpers & `brep_ray_plane_exact_wp` -/

private theorem bv64_kf_toInt {kBv : BitVec 64} (hk : kBv.toNat < 2 ^ 28) :
    (kBv + 1#64).toInt = Int.ofNat (kBv.toNat + 1) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * (kBv.toNat + 1) < 2 ^ 64 by omega, ↓reduceIte]; rfl

private theorem bv64_kf2_toInt {kBv : BitVec 64} (hk : kBv.toNat < 2 ^ 28) :
    ((kBv + 1#64) * (kBv + 1#64)).toInt = Int.ofNat ((kBv.toNat + 1) * (kBv.toNat + 1)) := by
  have h1 : (kBv + 1#64).toNat = kBv.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hprod : (kBv.toNat + 1) * (kBv.toNat + 1) ≤ 2 ^ 28 * 2 ^ 28 :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_mul, h1, Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * ((kBv.toNat + 1) * (kBv.toNat + 1)) < 2 ^ 64 by omega, ↓reduceIte]; rfl

private def OptBr (st : PoolState) (p : BitVec 64) : Option BigRat → Mem 64 → Prop
  | none => BigRat.Slot p
  | some q => BigRat.At st p q

private theorem brAt_eq_atRat (st : PoolState) (p : BitVec 64) (q : BigRat) :
    BigRat.At st p q = BigRat.AtRat st p q.toRat := by
  simp [BigRat.AtRat, BigRat.ofRat_toRat]

private theorem brAt_to_slot {st : PoolState} {p : BitVec 64} {q : BigRat} {m : Mem 64}
    (hm : BigRat.At st p q m) : BigRat.Slot p m := by
  rcases hm with ⟨hn, hd, hcells, _, _⟩; exact ⟨hn, hd, hcells⟩

private theorem optBr_to_slot {st : PoolState} {p : BitVec 64} {o : Option BigRat} {m : Mem 64}
    (hm : OptBr st p o m) : BigRat.Slot p m := by
  cases o with | none => exact hm | some q => exact brAt_to_slot hm

private theorem optBr_mono {st st' : PoolState} {p : BitVec 64} {o : Option BigRat} {m : Mem 64}
    (hExt : st.Extends st') (hm : OptBr st p o m) : OptBr st' p o m := by
  cases o with | none => exact hm | some q => exact BigRat.At.mono hExt hm

private theorem optBr_to_slot_sep {st : PoolState} {p : BitVec 64} {o : Option BigRat}
    {R : Mem 64 → Prop} (m : Mem 64) (hm : (OptBr st p o ⋆ R) m) : (BigRat.Slot p ⋆ R) m :=
  sep_mono (fun _ h => optBr_to_slot h) hm

private theorem optBr_mono_sep {st st' : PoolState} {p : BitVec 64} {o : Option BigRat}
    {R : Mem 64 → Prop} (m : Mem 64) (hExt : st.Extends st')
    (hm : (OptBr st p o ⋆ R) m) : (OptBr st' p o ⋆ R) m :=
  sep_mono (fun _ h => optBr_mono hExt h) hm

private theorem brAt_to_slot_sep {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64) (hm : (BigRat.At st p q ⋆ R) m) : (BigRat.Slot p ⋆ R) m :=
  sep_mono (fun _ h => brAt_to_slot h) hm

private theorem brAt_mono_sep {st st' : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64) (hExt : st.Extends st')
    (hm : (BigRat.At st p q ⋆ R) m) : (BigRat.At st' p q ⋆ R) m :=
  sep_mono (fun _ h => BigRat.At.mono hExt h) hm

private theorem brSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.Slot p ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩
  refine ⟨w0, w1, ?_⟩; have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm h12

private theorem brAt_pack {st : PoolState} {p hn hd : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64)
    (hdn : BigInt.Denotes st hn q.num) (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m) : (BigRat.At st p q ⋆ R) m := by
  have h0 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hdisj, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩

private theorem brAt_unpack {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64) (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64, BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  refine ⟨hn, hd, hdn, hdd, ?_⟩
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hdisj, hm1, hm2⟩; fperm h12

private theorem brSlot_sep_ne {p q : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.Slot p ⋆ BigRat.Slot q ⋆ R) m) : p ≠ q := by
  obtain ⟨w0, w1, hm1⟩ := brSlot_unpack (p := p) (R := BigRat.Slot q ⋆ R) m (by fperm hm)
  obtain ⟨u0, u1, hm2⟩ := brSlot_unpack (p := q)
    (R := cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m (by fperm hm1)
  exact cell64_sep_ne (p := p) (q := q) (v1 := w0) (v2 := u0) (m := m)
    (R := cell64 (p + 8#64) w1 ⋆ cell64 (q + 8#64) u1 ⋆ R) (by fperm hm2)

private theorem brAt_sep_ne {st : PoolState} {p q : BitVec 64} {qa qb : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.At st p qa ⋆ BigRat.At st q qb ⋆ R) m) : p ≠ q := by
  have h1 := brAt_to_slot_sep (st := st) (p := p) (q := qa)
    (R := BigRat.At st q qb ⋆ R) m (by fperm hm)
  have h2 := brAt_to_slot_sep (st := st) (p := q) (q := qb)
    (R := BigRat.Slot p ⋆ R) m (by fperm h1)
  exact brSlot_sep_ne (p := p) (q := q) (R := R) m (by fperm h2)

private theorem brSlot_at_sep_ne {st : PoolState} {p q : BitVec 64} {qb : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.Slot p ⋆ BigRat.At st q qb ⋆ R) m) : p ≠ q := by
  have h1 := brAt_to_slot_sep (st := st) (p := q) (q := qb)
    (R := BigRat.Slot p ⋆ R) m (by fperm hm)
  exact brSlot_sep_ne (p := p) (q := q) (R := R) m (by fperm h1)

private theorem brBinPre_disj {st : PoolState} {out a b : BitVec 64} {qa qb : BigRat}
    {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m) :
    out ≠ a ∧ out ≠ b ∧ a ≠ b ∧ (BigRatBinPre st out a b qa.toRat qb.toRat ⋆ R) m := by
  have h1 := brSlot_at_sep_ne (st := st) (p := out) (q := a) (qb := qa)
    (R := BigRat.At st b qb ⋆ R) m (by fperm hm)
  have h2 := brSlot_at_sep_ne (st := st) (p := out) (q := b) (qb := qb)
    (R := BigRat.At st a qa ⋆ R) m (by fperm hm)
  have h3 := brAt_sep_ne (st := st) (p := a) (q := b) (qa := qa) (qb := qb)
    (R := BigRat.Slot out ⋆ R) m (by fperm hm)
  refine ⟨h1, h2, h3, ?_⟩
  unfold BigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]
  rw [← brAt_eq_atRat, ← brAt_eq_atRat]; fperm hm

private theorem brMul_disj_spec {Γ : Env} (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : BigRat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (0#64, ()) m') :
    Γ "br_mul" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  obtain ⟨h1, h2, h3, hPre⟩ := brBinPre_disj (st := st) (out := out) (a := a) (b := b)
    (qa := qa) (qb := qb) (R := BiPool.At pool st ⋆ R) m (by fperm hm)
  apply hBrMul; refine ⟨st, qa.toRat, qb.toRat, R, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hSt'Wf hExt; constructor
  · intro _ hm'
    unfold BigRatBinPost BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← BigRat.toRat_mul, ← brAt_eq_atRat, ← brAt_eq_atRat, ← brAt_eq_atRat] at hm'
    exact hOk st' m' hSt'Wf hExt (by fperm hm')
  · intro _ hm'
    unfold BigRatBinFail BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← brAt_eq_atRat, ← brAt_eq_atRat] at hm'; exact hOom st' m' hSt'Wf hExt (by fperm hm')

private theorem brAdd_disj_spec {Γ : Env} (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : BigRat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (0#64, ()) m') :
    Γ "br_add" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  obtain ⟨h1, h2, h3, hPre⟩ := brBinPre_disj (st := st) (out := out) (a := a) (b := b)
    (qa := qa) (qb := qb) (R := BiPool.At pool st ⋆ R) m (by fperm hm)
  apply hBrAdd; refine ⟨st, qa.toRat, qb.toRat, R, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hSt'Wf hExt; constructor
  · intro _ hm'
    unfold BigRatBinPost BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← BigRat.toRat_add, ← brAt_eq_atRat, ← brAt_eq_atRat, ← brAt_eq_atRat] at hm'
    exact hOk st' m' hSt'Wf hExt (by fperm hm')
  · intro _ hm'
    unfold BigRatBinFail BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← brAt_eq_atRat, ← brAt_eq_atRat] at hm'; exact hOom st' m' hSt'Wf hExt (by fperm hm')

private theorem brSub_disj_spec {Γ : Env} (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : BigRat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (0#64, ()) m') :
    Γ "br_sub" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  obtain ⟨h1, h2, h3, hPre⟩ := brBinPre_disj (st := st) (out := out) (a := a) (b := b)
    (qa := qa) (qb := qb) (R := BiPool.At pool st ⋆ R) m (by fperm hm)
  apply hBrSub; refine ⟨st, qa.toRat, qb.toRat, R, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hSt'Wf hExt; constructor
  · intro _ hm'
    unfold BigRatBinPost BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← BigRat.toRat_sub, ← brAt_eq_atRat, ← brAt_eq_atRat, ← brAt_eq_atRat] at hm'
    exact hOk st' m' hSt'Wf hExt (by fperm hm')
  · intro _ hm'
    unfold BigRatBinFail BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← brAt_eq_atRat, ← brAt_eq_atRat] at hm'; exact hOom st' m' hSt'Wf hExt (by fperm hm')

private theorem brDiv_disj_spec {Γ : Env} (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : BigRat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf) (hb : qb.num ≠ 0)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (0#64, ()) m') :
    Γ "br_div" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  obtain ⟨h1, h2, h3, hPre⟩ := brBinPre_disj (st := st) (out := out) (a := a) (b := b)
    (qa := qa) (qb := qb) (R := BiPool.At pool st ⋆ R) m (by fperm hm)
  apply hBrDiv; refine ⟨st, qa.toRat, qb.toRat, R, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hSt'Wf hExt; constructor
  · intro _ _ hm'
    unfold BigRatBinPost BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← BigRat.toRat_div qa qb hb, ← brAt_eq_atRat, ← brAt_eq_atRat, ← brAt_eq_atRat] at hm'
    exact hOk st' m' hSt'Wf hExt (by fperm hm')
  · intro _ hm'
    unfold BigRatBinFail BigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    rw [← brAt_eq_atRat, ← brAt_eq_atRat] at hm'; exact hOom st' m' hSt'Wf hExt (by fperm hm')

private theorem bv64_sext_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
private theorem bv64_0_mul_16 :
    BitVec.signExtend 64 (0 : BitVec 32) * (16 : BitVec 64) = 0#64 := by decide
private theorem bv64_1_mul_16 :
    BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 := by decide
private theorem bv64_2_mul_16 :
    BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
private theorem bv64_3_mul_16 :
    BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = 48#64 := by decide
private theorem bv64_4_mul_16 :
    BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = 64#64 := by decide
private theorem bv64_5_mul_16 :
    BitVec.signExtend 64 (5 : BitVec 32) * (16 : BitVec 64) = 80#64 := by decide
private theorem bv64_6_mul_16 :
    BitVec.signExtend 64 (6 : BitVec 32) * (16 : BitVec 64) = 96#64 := by decide

private theorem bigRatSlots7_unpack {p : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRatSlotsAt p 7 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
     BigRat.Slot (p + 96#64) ⋆ R) m := by
  simp only [BigRatSlotsAt] at hm
  have h32 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have h64 : p + 48#64 + 16#64 = p + 64#64 := by bv_omega
  have h80 : p + 64#64 + 16#64 = p + 80#64 := by bv_omega
  have h96 : p + 80#64 + 16#64 = p + 96#64 := by bv_omega
  rw [h32, h48, h64, h80, h96] at hm; fperm hm

private theorem bigRatSlots7_repack {p : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
     BigRat.Slot (p + 96#64) ⋆ R) m) : (BigRatSlotsAt p 7 ⋆ R) m := by
  simp only [BigRatSlotsAt]
  have h32 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have h64 : p + 48#64 + 16#64 = p + 64#64 := by bv_omega
  have h80 : p + 64#64 + 16#64 = p + 80#64 := by bv_omega
  have h96 : p + 80#64 + 16#64 = p + 96#64 := by bv_omega
  rw [h32, h48, h64, h80, h96]; fperm hm

private theorem brScr7_to_slots {st : PoolState}
    {s0 s1 s2 s3 s4 s5 s6 : Option BigRat} {p : BitVec 64} {R : Mem 64 → Prop} (m : Mem 64)
    (hm : (OptBr st p s0 ⋆ OptBr st (p + 16#64) s1 ⋆ OptBr st (p + 32#64) s2 ⋆
           OptBr st (p + 48#64) s3 ⋆ OptBr st (p + 64#64) s4 ⋆
           OptBr st (p + 80#64) s5 ⋆ OptBr st (p + 96#64) s6 ⋆ R) m) :
    (BigRatSlotsAt p 7 ⋆ R) m := by
  have h0 := optBr_to_slot_sep (p := p) (o := s0) m (by fperm hm)
  have h1 := optBr_to_slot_sep (p := p + 16#64) (o := s1) m (by fperm h0)
  have h2 := optBr_to_slot_sep (p := p + 32#64) (o := s2) m (by fperm h1)
  have h3 := optBr_to_slot_sep (p := p + 48#64) (o := s3) m (by fperm h2)
  have h4 := optBr_to_slot_sep (p := p + 64#64) (o := s4) m (by fperm h3)
  have h5 := optBr_to_slot_sep (p := p + 80#64) (o := s5) m (by fperm h4)
  have h6 := optBr_to_slot_sep (p := p + 96#64) (o := s6) m (by fperm h5)
  exact bigRatSlots7_repack (p := p) (R := R) m (by fperm h6)

private theorem sep_mono_right {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m', Q m' → R m') (hm : (P ⋆ Q) m) : (P ⋆ R) m := by
  have h1 := sep_mono h (by fperm hm : (Q ⋆ P) m)
  fperm h1

private theorem sep_mono_both {P1 P2 Q1 Q2 : Mem 64 → Prop} {m : Mem 64}
    (hP : ∀ m', P1 m' → P2 m') (hQ : ∀ m', Q1 m' → Q2 m') (hm : (P1 ⋆ Q1) m) :
    (P2 ⋆ Q2) m :=
  sep_mono hP (sep_mono_right hQ hm)

private def PlaneAt (st : PoolState) (p : BitVec 64) (a b c d : BigRat) : Mem 64 → Prop :=
  BigRat.At st p a ⋆ BigRat.At st (p + 16#64) b ⋆
  BigRat.At st (p + 32#64) c ⋆ BigRat.At st (p + 48#64) d

private def OrigAt (st : PoolState) (p : BitVec 64) (ox oy oz : BigRat) : Mem 64 → Prop :=
  BigRat.At st p ox ⋆ BigRat.At st (p + 16#64) oy ⋆ BigRat.At st (p + 32#64) oz

private class PoolMono (F : PoolState → Mem 64 → Prop) : Prop where
  mono : ∀ {st st' m}, st.Extends st' → F st m → F st' m

private instance {p : BitVec 64} {q : BigRat} : PoolMono (fun st => BigRat.At st p q) :=
  ⟨fun hE h => BigRat.At.mono hE h⟩

private instance {p : BitVec 64} {o : Option BigRat} : PoolMono (fun st => OptBr st p o) :=
  ⟨fun hE h => optBr_mono hE h⟩

private instance (priority := low) {P : Mem 64 → Prop} : PoolMono (fun _ => P) :=
  ⟨fun _ h => h⟩

private instance {F G : PoolState → Mem 64 → Prop} [PoolMono F] [PoolMono G] :
    PoolMono (fun st => F st ⋆ G st) :=
  ⟨fun hE hm => sep_mono_both (fun _ => PoolMono.mono hE) (fun _ => PoolMono.mono hE) hm⟩

private instance {p : BitVec 64} {a b c d : BigRat} :
    PoolMono (fun st => PlaneAt st p a b c d) :=
  ⟨fun hE hm => by
    unfold PlaneAt at hm ⊢
    exact sep_mono_both
      (fun _ => sep_mono_both
        (fun _ => sep_mono_both (fun _ => BigRat.At.mono hE) (fun _ => BigRat.At.mono hE))
        (fun _ => BigRat.At.mono hE))
      (fun _ => BigRat.At.mono hE) hm⟩

private instance {p : BitVec 64} {ox oy oz : BigRat} :
    PoolMono (fun st => OrigAt st p ox oy oz) :=
  ⟨fun hE hm => by
    unfold OrigAt at hm ⊢
    exact sep_mono_both
      (fun _ => sep_mono_both (fun _ => BigRat.At.mono hE) (fun _ => BigRat.At.mono hE))
      (fun _ => BigRat.At.mono hE) hm⟩

private abbrev ifZeroRet0 (next : Expr Val Cont [i64]) : Tup Val [i64] → Expr Val Cont [i64] :=
  fun (rc, ()) => Expr.let_ (ts := [.bool]) ⟨.cmp .eq i64, (Arg.var rc, Arg.imm 0, ())⟩
    (fun (c, ()) => Expr.jnz (Arg.var c) (Expr.ret (Arg.imm 0, ())) next)

private theorem wp_ifZeroRet0_one {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : wp Γ Q X next m) :
    wp Γ Q X (ifZeroRet0 next (1#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun h0 => absurd h0 (by decide), fun _ => h⟩

private theorem wp_ifZeroRet0_zero {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : Q (0#64, ()) m) :
    wp Γ Q X (ifZeroRet0 next (0#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun _ => h, fun h0 => absurd rfl h0⟩

private theorem brMul_mono_spec {Γ : Env} (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest]
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m') :
    Γ "br_mul" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  have hm0 := optBr_to_slot_sep (p := out) (o := oOut)
    (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ Rest st) m (by fperm hm)
  refine brMul_disj_spec hBrMul hWf (by fperm hm0) ?_ ?_
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOk st' m' hWf' hExt (by fperm hR)
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOom st' m' hWf' hExt (by fperm hR)

private theorem brAdd_mono_spec {Γ : Env} (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest]
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m') :
    Γ "br_add" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  have hm0 := optBr_to_slot_sep (p := out) (o := oOut)
    (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ Rest st) m (by fperm hm)
  refine brAdd_disj_spec hBrAdd hWf (by fperm hm0) ?_ ?_
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOk st' m' hWf' hExt (by fperm hR)
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOom st' m' hWf' hExt (by fperm hR)

private theorem brSub_mono_spec {Γ : Env} (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest]
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m') :
    Γ "br_sub" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  have hm0 := optBr_to_slot_sep (p := out) (o := oOut)
    (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ Rest st) m (by fperm hm)
  refine brSub_disj_spec hBrSub hWf (by fperm hm0) ?_ ?_
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOk st' m' hWf' hExt (by fperm hR)
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOom st' m' hWf' hExt (by fperm hR)

private theorem brDiv_mono_spec {Γ : Env} (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec)
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest]
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hWf : st.Wf) (hb : qb.num ≠ 0)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (1#64, ()) m')
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m') :
    Γ "br_div" [i64, i64, i64, i64] [i64] (pool, out, a, b, ()) m Q X := by
  have hm0 := optBr_to_slot_sep (p := out) (o := oOut)
    (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ Rest st) m (by fperm hm)
  refine brDiv_disj_spec hBrDiv hWf hb (by fperm hm0) ?_ ?_
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOk st' m' hWf' hExt (by fperm hR)
  · intro st' m' hWf' hExt hm'
    have hR := sep_mono (P := Rest st) (fun _ hr => PoolMono.mono hExt hr)
      (by fperm hm' : (Rest st ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
        BigRat.At st' a qa ⋆ BigRat.At st' b qb)) m')
    exact hOom st' m' hWf' hExt (by fperm hR)

private theorem wp_br_mul_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest] {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "br_mul"
      (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) (ifZeroRet0 next)) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact brMul_mono_spec hBrMul Rest hWf hm
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk st' m' h1 h2 hm'))
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom st' m' h1 h2 hm'))

private theorem wp_br_add_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest] {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "br_add"
      (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) (ifZeroRet0 next)) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact brAdd_mono_spec hBrAdd Rest hWf hm
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk st' m' h1 h2 hm'))
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom st' m' h1 h2 hm'))

private theorem wp_br_sub_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest] {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "br_sub"
      (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) (ifZeroRet0 next)) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact brSub_mono_spec hBrSub Rest hWf hm
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk st' m' h1 h2 hm'))
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom st' m' h1 h2 hm'))

private theorem wp_br_div_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} {oOut : Option BigRat} {qa qb : BigRat}
    (Rest : PoolState → Mem 64 → Prop) [PoolMono Rest] {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf) (hb : qb.num ≠ 0)
    (hm : (BiPool.At pool st ⋆ OptBr st out oOut ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆
      Rest st) m)
    (hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "br_div"
      (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) (ifZeroRet0 next)) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact brDiv_mono_spec hBrDiv Rest hWf hb hm
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk st' m' h1 h2 hm'))
    (fun st' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom st' m' h1 h2 hm'))

private theorem brSlot_store_rat {st : PoolState} {p hn : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hdn : BigInt.Denotes st hn q.num) (hqd : q.den = 1)
    (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p hn) i64 (p + 8#64) ∧
    (BigRat.At st p q ⋆ R) (storeMem (storeMem m i64 p hn) i64 (p + 8#64) 3#64) := by
  obtain ⟨w0, w1, hm1⟩ := brSlot_unpack (p := p) (R := R) m hm
  obtain ⟨hst0, hm2⟩ := store_cell64 hn
    (by fperm hm1 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ R)) m)
  obtain ⟨hst1, hm3⟩ := store_cell64 3#64 (by
    fperm hm2 : (cell64 (p + 8#64) w1 ⋆ (cell64 p hn ⋆ R)) _)
  refine ⟨hst0, hst1, brAt_pack (st := st) (p := p) (q := q) (R := R) _ hdn ?_ (by fperm hm3)⟩
  rw [hqd]; exact BigInt.Denotes.one st

private def RayPlaneHeap (poolPtr tPtr sgnPtr planePtr origPtr scrPtr : BitVec 64)
    (a b c d ox oy oz : BigRat) (st : PoolState) (sgnCur : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 : Option BigRat) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  BiPool.At poolPtr st ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnCur ⋆
  PlaneAt st planePtr a b c d ⋆ OrigAt st origPtr ox oy oz ⋆
  OptBr st scrPtr s0 ⋆ OptBr st (scrPtr + 16#64) s1 ⋆
  OptBr st (scrPtr + 32#64) s2 ⋆ OptBr st (scrPtr + 48#64) s3 ⋆
  OptBr st (scrPtr + 64#64) s4 ⋆ OptBr st (scrPtr + 80#64) s5 ⋆
  OptBr st (scrPtr + 96#64) s6 ⋆ Rtail

private theorem rayPlaneHeap_to_oom {poolPtr tPtr sgnPtr planePtr origPtr scrPtr : BitVec 64}
    {a b c d ox oy oz : BigRat} {st : PoolState} {sgnCur : BitVec 64}
    {s0 s1 s2 s3 s4 s5 s6 : Option BigRat} {Rtail : Mem 64 → Prop} (m : Mem 64)
    (hm : RayPlaneHeap poolPtr tPtr sgnPtr planePtr origPtr scrPtr a b c d ox oy oz
      st sgnCur s0 s1 s2 s3 s4 s5 s6 Rtail m) :
    (BiPool.At poolPtr st ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnCur ⋆
     BigRat.At st planePtr a ⋆ BigRat.At st (planePtr + 16#64) b ⋆
     BigRat.At st (planePtr + 32#64) c ⋆ BigRat.At st (planePtr + 48#64) d ⋆
     BigRat.At st origPtr ox ⋆ BigRat.At st (origPtr + 16#64) oy ⋆
     BigRat.At st (origPtr + 32#64) oz ⋆ BigRatSlotsAt scrPtr 7 ⋆ Rtail) m := by
  unfold RayPlaneHeap PlaneAt OrigAt at hm
  have h := brScr7_to_slots (st := st) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3)
    (s4 := s4) (s5 := s5) (s6 := s6) (p := scrPtr)
    (R := BiPool.At poolPtr st ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnCur ⋆
      BigRat.At st planePtr a ⋆ BigRat.At st (planePtr + 16#64) b ⋆
      BigRat.At st (planePtr + 32#64) c ⋆ BigRat.At st (planePtr + 48#64) d ⋆
      BigRat.At st origPtr ox ⋆ BigRat.At st (origPtr + 16#64) oy ⋆
      BigRat.At st (origPtr + 32#64) oz ⋆ Rtail) m (by fperm hm)
  fperm h

set_option maxRecDepth 2048 in
public theorem brep_ray_plane_exact_wp (Γ : Env)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, brepRayPlaneExactSpec xs m Q X →
      Func.wp Γ brep_ray_plane_exact.body xs m Q X := by
  dsimp [brep_ray_plane_exact]
  rintro ⟨poolPtr, tPtr, sgnPtr, planePtr, origPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, oldSgn, kBv, scr7Den, a, b, c, d, ox, oy, oz, R, hStWf, hm, hQ⟩
  let kf : BigRat := BigRat.ofInt (Int.ofNat (kBv.toNat + 1))
  let kf2 : BigRat := BigRat.ofInt (Int.ofNat ((kBv.toNat + 1) * (kBv.toNat + 1)))
  let den : BigRat := rayPlaneDenRat a b c kBv.toNat
  let eval0 : BigRat := rayPlaneOrigEvalRat a b c d ox oy oz
  let Rtail : Mem 64 → Prop := cell64 (scrPtr + 112#64) kBv ⋆ cell64 (scrPtr + 120#64) scr7Den ⋆ R
  let Rinit (stX : PoolState) : Mem 64 → Prop :=
    BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
    PlaneAt stX planePtr a b c d ⋆ OrigAt stX origPtr ox oy oz ⋆ BigRatSlotsAt scrPtr 7 ⋆ Rtail
  have hm0 : (BiPool.At poolPtr st ⋆ Rinit st) m := by
    dsimp only [Rinit, PlaneAt, OrigAt, Rtail]; fperm hm
  have hLdK : loadVal m i64 (scrPtr + BitVec.signExtend 64 (7 : BitVec 32) * (16 : BitVec 64)) =
      some kBv := by
    rw [show BitVec.signExtend 64 (7 : BitVec 32) * (16 : BitVec 64) = 112#64 by decide]
    exact loadVal_cell64 (by fperm hm : (cell64 (scrPtr + 112#64) kBv ⋆ _) m)
  unfold Func.wp brep_ray_plane_exact_body; wp_unfold
  refine ⟨kBv, hLdK, ?_⟩
  constructor
  · intro hkGeBv
    have hkGe : 2 ^ 28 ≤ kBv.toNat := by
      have h1 := bv64_ule_true_toNat hkGeBv
      have h2 : (268435456 : BitVec 64).toNat = 2 ^ 28 := by decide
      omega
    exact (hQ 6#64 oldSgn st m (Or.inr (Or.inr (Or.inr rfl))) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hkGe, fun _ => rfl⟩ (fun h => absurd h (by decide))).2 (by decide) hm
  · intro hkLtBv
    have hkLt : kBv.toNat < 2 ^ 28 := by
      have h1 := bv64_ule_false_toNat hkLtBv
      have h2 : (268435456 : BitVec 64).toNat = 2 ^ 28 := by decide
      omega
    have hIff6 : ∀ {rc : BitVec 64}, rc ≠ 6#64 → (rc = 6#64 ↔ 2 ^ 28 ≤ kBv.toNat) :=
      fun hne => ⟨fun h => absurd h hne, fun h => by omega⟩
    let H := RayPlaneHeap poolPtr tPtr sgnPtr planePtr origPtr scrPtr a b c d ox oy oz
    have hOom : ∀ {st' sgnCur s0 s1 s2 s3 s4 s5 s6 m'},
        st'.Wf → st.Extends st' → H st' sgnCur s0 s1 s2 s3 s4 s5 s6 Rtail m' →
        Q (0#64, ()) m' := fun hWf' hExt' hm' =>
      (hQ 0#64 _ _ _ (Or.inl rfl) hWf' hExt' (hIff6 (by decide))
        (fun h => absurd h (by decide))).2 (by decide)
        (by have h := rayPlaneHeap_to_oom _ hm'; dsimp only [Rtail] at h; fperm h)
    apply wp_call_of_spec; apply hFromI64; dsimp only [vals, Arg.val]
    refine ⟨st, Rinit st, hStWf, hm0, ?_⟩
    intro hKf st1 m1 hSt1Wf hExt01 hKfRes hm1; wp_unfold
    apply wp_call_of_spec; apply hFromI64; dsimp only [vals, Arg.val]
    refine ⟨st1, Rinit st, hSt1Wf, hm1, ?_⟩
    intro hKf2 st2 m2 hSt2Wf hExt12 hKf2Res hm2
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    have hm2Up : (BiPool.At poolPtr st2 ⋆ Rinit st2) m2 :=
      sep_mono_right (fun _ => PoolMono.mono hExt02) hm2
    have hm2S := bigRatSlots7_unpack (p := scrPtr)
      (R := BiPool.At poolPtr st2 ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        PlaneAt st2 planePtr a b c d ⋆ OrigAt st2 origPtr ox oy oz ⋆ Rtail)
      m2 (by dsimp only [Rinit] at hm2Up; fperm hm2Up)
    have hEarlyOom2 : Q (0#64, ()) m2 :=
      hOom (s0 := none) (s1 := none) (s2 := none) (s3 := none) (s4 := none) (s5 := none)
        (s6 := none) hSt2Wf hExt02 (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm2S)
    wp_unfold
    refine ⟨fun _ => hEarlyOom2, fun hKfNe => ⟨fun _ => hEarlyOom2, fun hKf2Ne => ?_⟩⟩
    have hKfDen : BigInt.Denotes st2 hKf kf.num := by
      have h := hKfRes.resolve_left hKfNe; rw [bv64_sext_1, bv64_kf_toInt hkLt] at h
      exact BigInt.Denotes.mono hExt12 h
    have hKf2Den : BigInt.Denotes st2 hKf2 kf2.num := by
      have h := hKf2Res.resolve_left hKf2Ne; rwa [bv64_sext_1, bv64_kf2_toInt hkLt] at h
    obtain ⟨hs0a, hs0b, hm2a⟩ := brSlot_store_rat (st := st2) (p := scrPtr) (q := kf)
      (R := BiPool.At poolPtr st2 ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        PlaneAt st2 planePtr a b c d ⋆ OrigAt st2 origPtr ox oy oz ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
        BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
        BigRat.Slot (scrPtr + 80#64) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hKfDen rfl (by fperm hm2S)
    obtain ⟨hs1a, hs1b, hm3b⟩ := brSlot_store_rat (st := st2) (p := scrPtr + 16#64) (q := kf2)
      (R := BigRat.At st2 scrPtr kf ⋆ BiPool.At poolPtr st2 ⋆ BigRat.Slot tPtr ⋆
        cell64 sgnPtr oldSgn ⋆ PlaneAt st2 planePtr a b c d ⋆ OrigAt st2 origPtr ox oy oz ⋆
        BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆
        BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hKf2Den rfl (by fperm hm2a)
    rw [bv64_0_mul_16, BitVec.add_zero, bv64_1_mul_16]
    refine ⟨hs0a, hs0b, hs1a, hs1b, ?_⟩
    -- Step 1: scr[2] = b * kf
    rw [bv64_2_mul_16]
    apply wp_br_mul_oom (oOut := none) (qa := b) (qb := kf)
      (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        BigRat.At stX planePtr a ⋆ BigRat.At stX (planePtr + 32#64) c ⋆
        BigRat.At stX (planePtr + 48#64) d ⋆ OrigAt stX origPtr ox oy oz ⋆
        BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.Slot (scrPtr + 48#64) ⋆
        BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hBrMul hSt2Wf (by dsimp only [PlaneAt, OptBr] at hm3b ⊢; fperm hm3b)
      (fun st3 m4 hWf hE hm4 => hOom (s0 := some kf) (s1 := some kf2) (s2 := none) (s3 := none)
        (s4 := none) (s5 := none) (s6 := none) hWf (PoolState.Extends.trans hExt02 hE)
        (by dsimp only [H, RayPlaneHeap, PlaneAt, OptBr]; fperm hm4))
    intro st3 m4 hSt3Wf hExt23 hm4; have hExt03 := PoolState.Extends.trans hExt02 hExt23
    -- Step 2: scr[3] = c * kf2
    wp_unfold; rw [bv64_3_mul_16, bv64_2_mul_16, bv64_1_mul_16]
    apply wp_br_mul_oom (oOut := none) (qa := c) (qb := kf2)
      (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        BigRat.At stX planePtr a ⋆ BigRat.At stX (planePtr + 16#64) b ⋆
        BigRat.At stX (planePtr + 48#64) d ⋆ OrigAt stX origPtr ox oy oz ⋆
        BigRat.At stX scrPtr kf ⋆ BigRat.At stX (scrPtr + 32#64) (b.mul kf) ⋆
        BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hBrMul hSt3Wf (by dsimp only [OptBr]; fperm hm4)
      (fun st4 m5 hWf hE hm5 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (b.mul kf))
        (s3 := none) (s4 := none) (s5 := none) (s6 := none) hWf (PoolState.Extends.trans hExt03 hE)
        (by dsimp only [H, RayPlaneHeap, PlaneAt, OptBr]; fperm hm5))
    intro st4 m5 hSt4Wf hExt34 hm5; have hExt04 := PoolState.Extends.trans hExt03 hExt34
    -- Step 3: scr[4] = a + scr[2]
    wp_unfold; rw [bv64_4_mul_16, bv64_2_mul_16]
    apply wp_br_add_oom (oOut := none) (qa := a) (qb := b.mul kf)
      (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        BigRat.At stX (planePtr + 16#64) b ⋆ BigRat.At stX (planePtr + 32#64) c ⋆
        BigRat.At stX (planePtr + 48#64) d ⋆ OrigAt stX origPtr ox oy oz ⋆
        BigRat.At stX scrPtr kf ⋆ BigRat.At stX (scrPtr + 16#64) kf2 ⋆
        BigRat.At stX (scrPtr + 48#64) (c.mul kf2) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hBrAdd hSt4Wf (by dsimp only [OptBr]; fperm hm5)
      (fun st5 m6 hWf hE hm6 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (b.mul kf))
        (s3 := some (c.mul kf2)) (s4 := none) (s5 := none) (s6 := none) hWf
        (PoolState.Extends.trans hExt04 hE)
        (by dsimp only [H, RayPlaneHeap, PlaneAt, OptBr]; fperm hm6))
    intro st5 m6 hSt5Wf hExt45 hm6; have hExt05 := PoolState.Extends.trans hExt04 hExt45
    -- Step 4: scr[5] = scr[4] + scr[3] = den
    wp_unfold; rw [bv64_5_mul_16, bv64_4_mul_16, bv64_3_mul_16]
    apply wp_br_add_oom (oOut := none) (qa := a.add (b.mul kf)) (qb := c.mul kf2)
      (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        PlaneAt stX planePtr a b c d ⋆ OrigAt stX origPtr ox oy oz ⋆
        BigRat.At stX scrPtr kf ⋆ BigRat.At stX (scrPtr + 16#64) kf2 ⋆
        BigRat.At stX (scrPtr + 32#64) (b.mul kf) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      hBrAdd hSt5Wf (by dsimp only [PlaneAt, OptBr]; fperm hm6)
      (fun st6 m7 hWf hE hm7 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (b.mul kf))
        (s3 := some (c.mul kf2)) (s4 := some (a.add (b.mul kf))) (s5 := none) (s6 := none) hWf
        (PoolState.Extends.trans hExt05 hE) (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm7))
    intro st6 m7 hSt6Wf hExt56 hm7
    have hDenEq : (a.add (b.mul kf)).add (c.mul kf2) = den := rfl; rw [hDenEq] at hm7
    have hExt06 := PoolState.Extends.trans hExt05 hExt56
    obtain ⟨denN, denD, hDenN, hDenD, hm7Den⟩ := brAt_unpack (st := st6) (p := scrPtr + 80#64)
      (q := den) (R := BiPool.At poolPtr st6 ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
        PlaneAt st6 planePtr a b c d ⋆ OrigAt st6 origPtr ox oy oz ⋆ BigRat.At st6 scrPtr kf ⋆
        BigRat.At st6 (scrPtr + 16#64) kf2 ⋆ BigRat.At st6 (scrPtr + 32#64) (b.mul kf) ⋆
        BigRat.At st6 (scrPtr + 48#64) (c.mul kf2) ⋆
        BigRat.At st6 (scrPtr + 64#64) (a.add (b.mul kf)) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
      m7 (by fperm hm7)
    have hLdDenN : loadVal m7 i64
        (scrPtr + BitVec.signExtend 64 (5 : BitVec 32) * (16 : BitVec 64)) = some denN := by
      rw [bv64_5_mul_16]
      exact loadVal_cell64 (by fperm hm7Den : (cell64 (scrPtr + 80#64) denN ⋆ _) m7)
    wp_unfold; refine ⟨denN, hLdDenN, ?_⟩
    constructor
    · intro hDenN1
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
      have hDenZero : den.num = 0 := (BigInt.Denotes.eq_one_iff hDenN).mp hDenN1
      obtain ⟨hstS0, hmDeg⟩ := store_cell64 0#64
        (by fperm hm7 : (cell64 sgnPtr oldSgn ⋆ _) m7)
      refine ⟨hstS0, ?_⟩
      have hSl := rayPlaneHeap_to_oom (s0 := some kf) (s1 := some kf2) (s2 := some (b.mul kf))
        (s3 := some (c.mul kf2)) (s4 := some (a.add (b.mul kf))) (s5 := some den) (s6 := none) _
        (by dsimp only [RayPlaneHeap, OptBr]; fperm hmDeg)
      exact (hQ 3#64 0#64 st6 _ (Or.inr (Or.inr (Or.inl rfl))) hSt6Wf hExt06 (hIff6 (by decide))
        (fun _ => ⟨hDenZero, rfl⟩)).2 (by decide) (by dsimp only [Rtail] at hSl; fperm hSl)
    · intro hDenNNe1
      have hden : den.num ≠ 0 := fun h0 => hDenNNe1 ((BigInt.Denotes.eq_one_iff hDenN).mpr h0)
      let sgnVal32 : BitVec 32 := if den.num < 0 then (-1 : BitVec 32) else 1#32
      let sgnVal : BitVec 64 := if den.num < 0 then BitVec.ofInt 64 (-1) else 1#64
      have hSgnSext : BitVec.signExtend 64 sgnVal32 = sgnVal := by
        dsimp only [sgnVal32, sgnVal]; split <;> decide
      apply wp_join_vars1 (t1 := i32) (Inv := fun sv ml => sv = sgnVal32 ∧ m7 = ml)
      · intro _ sv ml ⟨rfl, rfl⟩
        wp_unfold; rw [hSgnSext]
        obtain ⟨hstSgn, hm8⟩ := store_cell64 sgnVal
          (by fperm hm7 : (cell64 sgnPtr oldSgn ⋆ _) m7)
        refine ⟨hstSgn, ?_⟩
        -- Step 5: scr[2] = a * ox
        rw [bv64_2_mul_16]
        apply wp_br_mul_oom (oOut := some (b.mul kf)) (qa := a) (qb := ox)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆
            BigRat.At stX (planePtr + 16#64) b ⋆ BigRat.At stX (planePtr + 32#64) c ⋆
            BigRat.At stX (planePtr + 48#64) d ⋆ BigRat.At stX (origPtr + 16#64) oy ⋆
            BigRat.At stX (origPtr + 32#64) oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.At stX (scrPtr + 48#64) (c.mul kf2) ⋆
            BigRat.At stX (scrPtr + 64#64) (a.add (b.mul kf)) ⋆
            BigRat.At stX (scrPtr + 80#64) den ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrMul hSt6Wf (by dsimp only [PlaneAt, OrigAt, OptBr] at hm8 ⊢; fperm hm8)
          (fun st7 m9 hWf hE hm9 => hOom (s0 := some kf) (s1 := some kf2) (s2 := none)
            (s3 := some (c.mul kf2)) (s4 := some (a.add (b.mul kf))) (s5 := some den) (s6 := none)
            hWf (PoolState.Extends.trans hExt06 hE)
            (by dsimp only [H, RayPlaneHeap, PlaneAt, OrigAt, OptBr]; fperm hm9))
        intro st7 m9 hSt7Wf hExt67 hm9; have hExt07 := PoolState.Extends.trans hExt06 hExt67
        -- Step 6: scr[3] = b * oy
        wp_unfold; rw [bv64_3_mul_16, bv64_1_mul_16]
        apply wp_br_mul_oom (oOut := some (c.mul kf2)) (qa := b) (qb := oy)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆
            BigRat.At stX planePtr a ⋆ BigRat.At stX (planePtr + 32#64) c ⋆
            BigRat.At stX (planePtr + 48#64) d ⋆ BigRat.At stX origPtr ox ⋆
            BigRat.At stX (origPtr + 32#64) oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.At stX (scrPtr + 32#64) (a.mul ox) ⋆
            BigRat.At stX (scrPtr + 64#64) (a.add (b.mul kf)) ⋆
            BigRat.At stX (scrPtr + 80#64) den ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrMul hSt7Wf (by dsimp only [OptBr]; fperm hm9)
          (fun st8 m10 hWf hE hm10 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (a.mul ox))
            (s3 := none) (s4 := some (a.add (b.mul kf))) (s5 := some den) (s6 := none) hWf
            (PoolState.Extends.trans hExt07 hE)
            (by dsimp only [H, RayPlaneHeap, PlaneAt, OrigAt, OptBr]; fperm hm10))
        intro st8 m10 hSt8Wf hExt78 hm10; have hExt08 := PoolState.Extends.trans hExt07 hExt78
        -- Step 7: scr[4] = scr[2] + scr[3]
        wp_unfold; rw [bv64_4_mul_16, bv64_2_mul_16, bv64_3_mul_16]
        apply wp_br_add_oom (oOut := some (a.add (b.mul kf))) (qa := a.mul ox) (qb := b.mul oy)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆ PlaneAt stX planePtr a b c d ⋆
            OrigAt stX origPtr ox oy oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.At stX (scrPtr + 80#64) den ⋆
            BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrAdd hSt8Wf (by dsimp only [PlaneAt, OrigAt, OptBr]; fperm hm10)
          (fun st9 m11 hWf hE hm11 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (a.mul ox))
            (s3 := some (b.mul oy)) (s4 := none) (s5 := some den) (s6 := none) hWf
            (PoolState.Extends.trans hExt08 hE)
            (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm11))
        intro st9 m11 hSt9Wf hExt89 hm11; have hExt09 := PoolState.Extends.trans hExt08 hExt89
        -- Step 8: scr[2] = c * oz
        wp_unfold; rw [bv64_2_mul_16]
        apply wp_br_mul_oom (oOut := some (a.mul ox)) (qa := c) (qb := oz)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆ BigRat.At stX planePtr a ⋆
            BigRat.At stX (planePtr + 16#64) b ⋆ BigRat.At stX (planePtr + 48#64) d ⋆
            BigRat.At stX origPtr ox ⋆ BigRat.At stX (origPtr + 16#64) oy ⋆
            BigRat.At stX scrPtr kf ⋆ BigRat.At stX (scrPtr + 16#64) kf2 ⋆
            BigRat.At stX (scrPtr + 48#64) (b.mul oy) ⋆
            BigRat.At stX (scrPtr + 64#64) ((a.mul ox).add (b.mul oy)) ⋆
            BigRat.At stX (scrPtr + 80#64) den ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrMul hSt9Wf (by dsimp only [PlaneAt, OrigAt, OptBr] at hm11 ⊢; fperm hm11)
          (fun st10 m12 hWf hE hm12 => hOom (s0 := some kf) (s1 := some kf2) (s2 := none)
            (s3 := some (b.mul oy)) (s4 := some ((a.mul ox).add (b.mul oy))) (s5 := some den)
            (s6 := none) hWf (PoolState.Extends.trans hExt09 hE)
            (by dsimp only [H, RayPlaneHeap, PlaneAt, OrigAt, OptBr]; fperm hm12))
        intro st10 m12 hSt10Wf hExt910 hm12; have hExt010 := PoolState.Extends.trans hExt09 hExt910
        -- Step 9: scr[3] = scr[4] + scr[2]
        wp_unfold; rw [bv64_3_mul_16, bv64_4_mul_16, bv64_2_mul_16]
        apply wp_br_add_oom (oOut := some (b.mul oy)) (qa := (a.mul ox).add (b.mul oy))
          (qb := c.mul oz)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆ PlaneAt stX planePtr a b c d ⋆
            OrigAt stX origPtr ox oy oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.At stX (scrPtr + 80#64) den ⋆
            BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrAdd hSt10Wf (by dsimp only [PlaneAt, OrigAt, OptBr]; fperm hm12)
          (fun st11 m13 hWf hE hm13 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (c.mul oz))
            (s3 := none) (s4 := some ((a.mul ox).add (b.mul oy))) (s5 := some den) (s6 := none) hWf
            (PoolState.Extends.trans hExt010 hE)
            (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm13))
        intro st11 m13 hSt11Wf hExt1011 hm13
        have hExt011 := PoolState.Extends.trans hExt010 hExt1011
        -- Step 10: scr[4] = scr[3] + d = eval0
        wp_unfold; rw [bv64_4_mul_16, bv64_3_mul_16]
        apply wp_br_add_oom (oOut := some ((a.mul ox).add (b.mul oy)))
          (qa := ((a.mul ox).add (b.mul oy)).add (c.mul oz)) (qb := d)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆ BigRat.At stX planePtr a ⋆
            BigRat.At stX (planePtr + 16#64) b ⋆ BigRat.At stX (planePtr + 32#64) c ⋆
            OrigAt stX origPtr ox oy oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆ BigRat.At stX (scrPtr + 32#64) (c.mul oz) ⋆
            BigRat.At stX (scrPtr + 80#64) den ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail)
          hBrAdd hSt11Wf (by dsimp only [PlaneAt, OptBr] at hm13 ⊢; fperm hm13)
          (fun st12 m14 hWf hE hm14 => hOom (s0 := some kf) (s1 := some kf2) (s2 := some (c.mul oz))
            (s3 := some (((a.mul ox).add (b.mul oy)).add (c.mul oz))) (s4 := none) (s5 := some den)
            (s6 := none) hWf (PoolState.Extends.trans hExt011 hE)
            (by dsimp only [H, RayPlaneHeap, PlaneAt, OptBr]; fperm hm14))
        intro st12 m14 hSt12Wf hExt1112 hm14
        have hEvalEq : (((a.mul ox).add (b.mul oy)).add (c.mul oz)).add d = eval0 := rfl
        rw [hEvalEq] at hm14
        have hExt012 := PoolState.Extends.trans hExt011 hExt1112
        obtain ⟨hs6a, hs6b, hm15z⟩ := brSlot_store_rat (st := st12) (p := scrPtr + 96#64)
          (q := BigRat.ofInt 0) (R := BiPool.At poolPtr st12 ⋆ BigRat.Slot tPtr ⋆
            cell64 sgnPtr sgnVal ⋆ PlaneAt st12 planePtr a b c d ⋆ OrigAt st12 origPtr ox oy oz ⋆
            BigRat.At st12 scrPtr kf ⋆ BigRat.At st12 (scrPtr + 16#64) kf2 ⋆
            BigRat.At st12 (scrPtr + 32#64) (c.mul oz) ⋆
            BigRat.At st12 (scrPtr + 48#64) (((a.mul ox).add (b.mul oy)).add (c.mul oz)) ⋆
            BigRat.At st12 (scrPtr + 64#64) eval0 ⋆ BigRat.At st12 (scrPtr + 80#64) den ⋆ Rtail)
          (BigInt.Denotes.zero st12) rfl (by dsimp only [PlaneAt]; fperm hm14)
        wp_unfold; rw [bv64_6_mul_16]; refine ⟨hs6a, hs6b, ?_⟩
        -- Step 11: scr[2] = 0 - eval0
        rw [bv64_2_mul_16, bv64_4_mul_16]
        apply wp_br_sub_oom (oOut := some (c.mul oz)) (qa := BigRat.ofInt 0) (qb := eval0)
          (fun stX => BigRat.Slot tPtr ⋆ cell64 sgnPtr sgnVal ⋆ PlaneAt stX planePtr a b c d ⋆
            OrigAt stX origPtr ox oy oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆
            BigRat.At stX (scrPtr + 48#64) (((a.mul ox).add (b.mul oy)).add (c.mul oz)) ⋆
            BigRat.At stX (scrPtr + 80#64) den ⋆ Rtail)
          hBrSub hSt12Wf (by dsimp only [OptBr]; fperm hm15z)
          (fun st13 m16 hWf hE hm16 => hOom (s0 := some kf) (s1 := some kf2) (s2 := none)
            (s3 := some (((a.mul ox).add (b.mul oy)).add (c.mul oz))) (s4 := some eval0)
            (s5 := some den) (s6 := some (BigRat.ofInt 0)) hWf (PoolState.Extends.trans hExt012 hE)
            (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm16))
        intro st13 m16 hSt13Wf hExt1213 hm16
        have hExt013 := PoolState.Extends.trans hExt012 hExt1213
        -- Step 12: t_out = scr[2] / den
        wp_unfold; rw [bv64_2_mul_16, bv64_5_mul_16]
        apply wp_br_div_oom (oOut := none) (qa := (BigRat.ofInt 0).sub eval0) (qb := den)
          (fun stX => cell64 sgnPtr sgnVal ⋆ PlaneAt stX planePtr a b c d ⋆
            OrigAt stX origPtr ox oy oz ⋆ BigRat.At stX scrPtr kf ⋆
            BigRat.At stX (scrPtr + 16#64) kf2 ⋆
            BigRat.At stX (scrPtr + 48#64) (((a.mul ox).add (b.mul oy)).add (c.mul oz)) ⋆
            BigRat.At stX (scrPtr + 64#64) eval0 ⋆
            BigRat.At stX (scrPtr + 96#64) (BigRat.ofInt 0) ⋆ Rtail)
          hBrDiv hSt13Wf hden (by dsimp only [OptBr]; fperm hm16)
          (fun st14 m17 hWf hE hm17 => hOom (s0 := some kf) (s1 := some kf2)
            (s2 := some ((BigRat.ofInt 0).sub eval0))
            (s3 := some (((a.mul ox).add (b.mul oy)).add (c.mul oz))) (s4 := some eval0)
            (s5 := some den) (s6 := some (BigRat.ofInt 0)) hWf (PoolState.Extends.trans hExt013 hE)
            (by dsimp only [H, RayPlaneHeap, OptBr]; fperm hm17))
        intro st14 m17 hSt14Wf hExt1314 hm17; wp_unfold
        have hm17Sl := brScr7_to_slots (st := st14) (s0 := some kf) (s1 := some kf2)
          (s2 := some ((BigRat.ofInt 0).sub eval0))
          (s3 := some (((a.mul ox).add (b.mul oy)).add (c.mul oz))) (s4 := some eval0)
          (s5 := some den) (s6 := some (BigRat.ofInt 0)) (p := scrPtr)
          (R := BiPool.At poolPtr st14 ⋆ BigRat.At st14 tPtr (((BigRat.ofInt 0).sub eval0).div den
            hden) ⋆ cell64 sgnPtr sgnVal ⋆ PlaneAt st14 planePtr a b c d ⋆
            OrigAt st14 origPtr ox oy oz ⋆ Rtail) m17 (by dsimp only [OptBr]; fperm hm17)
        exact (hQ 1#64 sgnVal st14 m17 (Or.inr (Or.inl rfl)) hSt14Wf
          (PoolState.Extends.trans hExt013 hExt1314) (hIff6 (by decide))
          (fun h => absurd h (by decide))).1 rfl hden rfl
          (by dsimp only [PlaneAt, OrigAt, Rtail] at hm17Sl; fperm hm17Sl)
      · intro _ hJsgn; wp_unfold
        refine ⟨denN, hLdDenN, ?_⟩
        apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
        refine ⟨st6, den.num, cell64 (scrPtr + 80#64) denN ⋆ cell64 (scrPtr + 80#64 + 8#64) denD ⋆
          BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆ PlaneAt st6 planePtr a b c d ⋆
          OrigAt st6 origPtr ox oy oz ⋆ BigRat.At st6 scrPtr kf ⋆
          BigRat.At st6 (scrPtr + 16#64) kf2 ⋆ BigRat.At st6 (scrPtr + 32#64) (b.mul kf) ⋆
          BigRat.At st6 (scrPtr + 48#64) (c.mul kf2) ⋆
          BigRat.At st6 (scrPtr + 64#64) (a.add (b.mul kf)) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ Rtail,
          hSt6Wf, hDenN, by fperm hm7Den, ?_⟩
        wp_unfold
        by_cases hNeg : den.num < 0
        · simp only [hNeg, ↓reduceIte]
          exact ⟨fun _ => hJsgn (-1 : BitVec 32) m7 ⟨by dsimp [sgnVal32]; simp [hNeg], rfl⟩,
            fun h => absurd h (by decide)⟩
        · simp only [hNeg, ↓reduceIte]
          exact ⟨fun h => absurd rfl h,
            fun _ => hJsgn 1#32 m7 ⟨by dsimp [sgnVal32]; simp [hNeg], rfl⟩⟩

#assert_std3 brep_ray_plane_exact_wp

/-! ## 5. Reusable `SegCert` for All `3` Point-in-Face & Ray-Plane Exact Kernels -/

public theorem brepPointInFaceSegCert :
    SegCert (fmpqMatBigNumOomSpecs ++ fmpzPolySpecs ++ brepTier0Specs)
      brepPointInFace_fns brepPointInFaceSpecs := by
  intro Γ hDeps _hOwn
  have hBnZp : Γ.Sat (fmpqMatBigNumOomSpecs ++ fmpzPolySpecs) :=
    fun e he => hDeps e (List.mem_append_left _ he)
  have hTier0 : Γ.Sat brepTier0Specs :=
    fun e he => hDeps e (List.mem_append_right _ he)
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs :=
    fun e he => hBnZp e (List.mem_append_left _ he)
  have hZp : Γ.Sat fmpzPolySpecs :=
    fun e he => hBnZp e (List.mem_append_right _ he)
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBnOom)
  have hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec :=
    hTier0.has (e := ⟨"brep_orient2d_i128", [i64, i64, i64, i64, i64, i64], [i64],
      brepOrient2dI128Spec, false⟩) (by simp [brepTier0Specs]) (by xfree)
  have hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec :=
    hZp.has (e := ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩)
      (by simp [fmpzPolySpecs]) (by xfree)
  have hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec :=
    hZp.has (e := ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩)
      (by simp [fmpzPolySpecs]) (by xfree)
  have hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeSpec :=
    hZp.has (e := ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64], fmpzPolyDerivativeSpec, false⟩)
      (by simp [fmpzPolySpecs]) (by xfree)
  have hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdSpec :=
    hZp.has (e := ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64], fmpzPolyGcdSpec, false⟩)
      (by simp [fmpzPolySpecs]) (by xfree)
  have hFromI64 := has_bi_from_i64_oom hBnOom
  have hIsNeg := has_bi_is_neg hBi
  have hBrAdd := has_br_add_oom_alias hBnMat
  have hBrSub := has_br_sub_oom_alias hBnMat
  have hBrMul := has_br_mul_oom_alias hBnMat
  have hBrDiv := has_br_div_oom_alias hBnMat
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_point_in_poly_uv_i128_wp Γ hOrient⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_ray_poly_is_simple_wp Γ hIsZero hAlloc hDeriv hGcd⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_ray_plane_exact_wp Γ hFromI64 hIsNeg hBrAdd hBrSub hBrMul hBrDiv⟩,
         trivial⟩

#assert_std3 brepPointInFaceSegCert

end LeanQbe.T.Examples.BRep.Proofs
