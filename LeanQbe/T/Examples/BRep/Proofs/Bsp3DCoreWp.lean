/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Bsp3D
public import LeanQbe.T.Examples.BRep.Spec.Bsp3D
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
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
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.10 Core WP Proofs for Phase 5a 3D Polyhedral BSP/Nef (`BRep/Proofs/Bsp3DCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`5`
of `BRep/Src/Bsp3D.lean`:
1. `brep_bsp3d_eval_plane_wp`
2. `brep_bsp3d_check_tree_wf_wp`
3. `brep_bsp3d_point_in_tree_wp`
4. `brep_bsp3d_complement_wp` (in-place AND out-buffer!)
5. `brep_bsp3d_prune_inplace_wp`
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
open LeanQbe.T.Examples.BRep.Src.Bsp3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (bv64_add_stride bv64_eq0_nat_b3
  bv64_ofInt_add_bz bv64_ofInt_sub_bz bv64_ofInt_toInt_eq_b3 bv64_or_eq_zero_iff_b3
  bv64_pos_of_ne bv64_zero_sub_ofInt_b3 bv_sub1_toNat n_pred_lt n_sub_succ_lt
  nat_lt_of_lt_succ_ne_v2 nat_pos_of_bv64_ne_v2)

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Array Helpers -/

public theorem wp_load64_b3 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_store64_b3 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem bv64_ofNat_toNat_b3 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add1_toNat_b3 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv64_mul64_b3 (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul32_b3 (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bsp3dInI64Range_zero : bsp3dInI64Range 0 := ⟨by decide, by decide⟩

private theorem bsp3dInI64Range_two : bsp3dInI64Range 2 := ⟨by decide, by decide⟩

private theorem lt64_of_lt57 {n : Nat} (h : n < 2 ^ 57) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem lt64_of_le_max {n : Nat} (h : n ≤ bsp3dMaxCount) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem succ_lt64_of_lt57 {i n : Nat} (hi : i < n) (hn : n < 2 ^ 57) : i + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) (lt64_of_lt57 hn)

private theorem bv64_stride64_add (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (64 * k) + 64#64 = p + BitVec.ofNat 64 (64 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem bspIntSign_inRange (v : Int) : bsp3dInI64Range (bspIntSign v) := by
  unfold bspIntSign; split
  · exact ⟨by decide, by decide⟩
  · split <;> exact ⟨by decide, by decide⟩

private theorem bspIntSign_ne_two (v : Int) : bspIntSign v ≠ 2 := by
  unfold bspIntSign; split
  · decide
  · split <;> decide

private theorem bspIntSign_eq_zero {v : Int} (h : bspIntSign v = 0) : v = 0 := by
  by_cases h1 : v < 0
  · simp [bspIntSign, h1] at h
  · by_cases h2 : 0 < v
    · simp [bspIntSign, h1, h2] at h
    · exact Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)

private theorem bspIntSign_neg_of_lt {v : Int} (h : bspIntSign v < 0) : v < 0 := by
  by_cases h1 : v < 0
  · exact h1
  · by_cases h2 : 0 < v <;> simp [bspIntSign, h1, h2] at h

private theorem bspIntSign_pos_of_ge_ne {v : Int}
    (hge : 0 ≤ bspIntSign v) (hne : bspIntSign v ≠ 0) : 0 < v := by
  by_cases h1 : v < 0
  · simp [bspIntSign, h1] at hge
  · by_cases h2 : 0 < v
    · exact h2
    · simp [bspIntSign, h1, h2] at hne

private theorem bspIntSign_pos {v : Int} (h : 0 < v) : bspIntSign v = 1 := by
  unfold bspIntSign; simp [h, Int.not_lt.mpr (Int.le_of_lt h)]

private theorem le1_eq0_or_eq1 {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ _ => exact absurd h (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

public theorem bv64_ofInt_toInt_b3 {v : Int} (hv : bsp3dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hPow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have hHalf : ((2 ^ 64 : Int) + 1) / 2 = (2 ^ 63 : Int) := by decide
  rw [hPow, hHalf]
  by_cases h0 : 0 ≤ v
  · have hlt : v < (2 ^ 64 : Int) := Int.lt_trans hv.2 (by decide)
    rw [Int.emod_eq_of_lt h0 hlt]
    simp only [hv.2, ↓reduceIte]
  · have hneg : v < 0 := Int.lt_of_not_ge h0
    have hge : 0 ≤ v + (2 ^ 64 : Int) :=
      Int.le_trans (by decide : (0 : Int) ≤ -(2 ^ 63 : Int) + (2 ^ 64 : Int))
        (Int.add_le_add_right hv.1 _)
    have hlt : v + (2 ^ 64 : Int) < (2 ^ 64 : Int) :=
      Int.zero_add (2 ^ 64 : Int) ▸ Int.add_lt_add_right hneg (2 ^ 64 : Int)
    have hmod : v % (2 ^ 64 : Int) = v + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hge hlt]
    have hnotlt : ¬ (v + (2 ^ 64 : Int) < (2 ^ 63 : Int)) :=
      Int.not_lt.mpr (Int.le_trans (by decide : (2 ^ 63 : Int) ≤ -(2 ^ 63 : Int) + (2 ^ 64 : Int))
        (Int.add_le_add_right hv.1 _))
    rw [hmod]
    simp only [hnotlt, ↓reduceIte, Int.add_sub_cancel]

public theorem bv64_toInt_inRange_b3 (x : BitVec 64) : bsp3dInI64Range x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩

private theorem bv64_ofInt_toNat_int_b3 {v : Int} (hv : bsp3dInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_b3 hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hPow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have hlt : ((BitVec.ofInt 64 v).toNat : Int) < (2 ^ 64 : Int) :=
    hPow ▸ Int.ofNat_lt.mpr (BitVec.ofInt 64 v).isLt
  rw [hPow] at h1
  split at h1
  · have hv0 : 0 ≤ v := h1 ▸ Int.natCast_nonneg _
    simp only [hv0, ↓reduceIte]; exact h1
  · have hvneg : v < 0 := h1 ▸ Int.sub_neg_of_lt hlt
    have hnot : ¬ (0 ≤ v) := Int.not_le.mpr hvneg
    simp only [hnot, ↓reduceIte]
    exact (Int.sub_add_cancel _ _).symm.trans (congrArg (· + (2 ^ 64 : Int)) h1)

public theorem bv64_ofInt_eq_iff_b3 {a b : Int}
    (ha : bsp3dInI64Range a) (hb : bsp3dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_b3 ha, bv64_ofInt_toInt_b3 hb] at hi; exact hi
  · intro h; subst h; rfl

public theorem bv64_ofInt_eq_zero_iff_b3 {v : Int} (hv : bsp3dInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_b3 hv bsp3dInI64Range_zero

public theorem bv64_ofInt_slt_true_iff_b3 {a b : Int}
    (ha : bsp3dInI64Range a) (hb : bsp3dInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_b3 ha, bv64_ofInt_toInt_b3 hb]

public theorem bv64_ofInt_slt_false_iff_b3 {a b : Int}
    (ha : bsp3dInI64Range a) (hb : bsp3dInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, bv64_ofInt_slt_true_iff_b3 ha hb, Int.not_lt]

public theorem bv64_ofInt_mul_b3 (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_add_b3 (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  bv64_ofInt_add_bz a b

private theorem bv64_shift_le_iff_b3 {v : Int} (hv : bsp3dInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_b3 hv
  generalize (BitVec.ofInt 64 v).toNat = x at h ⊢
  by_cases hv0 : 0 ≤ v
  · simp only [hv0, ↓reduceIte] at h
    have hx63 : x < 2 ^ 63 := Int.ofNat_lt.mp (h.symm ▸ hv.2)
    have hlt : x + B < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add hx63 hB) (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.two_mul, Nat.add_le_add_iff_right]
    have hneg : -(B : Int) ≤ v :=
      Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) hv0
    exact ⟨fun hle => ⟨hneg, h ▸ Int.ofNat_le.mpr hle⟩,
      fun ⟨_, hle⟩ => Int.ofNat_le.mp (h.symm ▸ hle)⟩
  · simp only [hv0, ↓reduceIte] at h
    have hvneg : v < 0 := Int.lt_of_not_ge hv0
    have hvleB : v ≤ (B : Int) :=
      Int.le_trans (Int.le_of_lt hvneg) (Int.natCast_nonneg B)
    by_cases hge : -(B : Int) ≤ v
    · have hvb0 : 0 ≤ v + (B : Int) := by
        have := Int.add_le_add_right hge (B : Int)
        rwa [Int.add_left_neg] at this
      let d := (v + (B : Int)).toNat
      have hdInt : (d : Int) = v + (B : Int) := Int.toNat_of_nonneg hvb0
      have hdLtB : d < B := Int.ofNat_lt.mp (by
        rw [hdInt]; simpa using Int.add_lt_add_right hvneg (B : Int))
      have hdLt64 : d < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans hdLtB hB) (by decide)
      have hxB : x + B = d + 2 ^ 64 := Int.ofNat.inj (by
        have hPow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, h, hdInt, hPow, Int.add_right_comm])
      rw [hxB, Nat.add_mod_right, Nat.mod_eq_of_lt hdLt64]
      have hdLe2B : d ≤ 2 * B :=
        Nat.le_trans (Nat.le_of_lt hdLtB) (Nat.le_mul_of_pos_left B (by decide))
      exact ⟨fun _ => ⟨hge, hvleB⟩, fun _ => hdLe2B⟩
    · have hltNeg : v < -(B : Int) := Int.lt_of_not_ge hge
      have hvbNeg : v + (B : Int) < 0 := by
        have := Int.add_lt_add_right hltNeg (B : Int)
        rwa [Int.add_left_neg] at this
      have hxBLt : x + B < 2 ^ 64 := Int.ofNat_lt.mp (by
        have hPow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
        rw [Int.natCast_add, h, Int.add_right_comm, hPow]
        exact Int.zero_add (2 ^ 64 : Int) ▸ Int.add_lt_add_right hvbNeg (2 ^ 64 : Int))
      rw [Nat.mod_eq_of_lt hxBLt]
      have hxGe63 : 2 ^ 63 ≤ x := Int.ofNat_le.mp (by
        rw [h]
        exact Int.le_trans (by decide : ((2 ^ 63 : Nat) : Int) ≤ -(2 ^ 63 : Int) + 2 ^ 64)
          (Int.add_le_add_right hv.1 _))
      have h2BLt : 2 * B < x + B := Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hB (by decide))
          (by decide : 2 * 2 ^ 60 ≤ 2 ^ 63))
        (Nat.le_trans hxGe63 (Nat.le_add_right x B))
      exact ⟨fun hle => absurd hle (Nat.not_le_of_gt h2BLt), fun ⟨h1, _⟩ => absurd h1 hge⟩

public theorem bv64_coord_ok_b3 {v : Int} (hv : bsp3dInI64Range v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    -bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound := by
  have h1 : BitVec.toNat (262144 : BitVec 64) = 262144 := rfl
  have h2 : BitVec.toNat (524288 : BitVec 64) = 524288 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_b3 hv (B := 262144) (by decide)).mp (Nat.le_of_not_lt h)

public theorem bv64_coord_fail_b3 {v : Int} (hv : bsp3dInI64Range v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound) := by
  have h1 : BitVec.toNat (262144 : BitVec 64) = 262144 := rfl
  have h2 : BitVec.toNat (524288 : BitVec 64) = 524288 := rfl
  rw [h1, h2] at h
  intro hb
  have hle := (bv64_shift_le_iff_b3 hv (B := 262144) (by decide)).mpr hb
  exact Nat.not_lt_of_ge hle h

private theorem bv64_bv_coord_ok_b3 {x : BitVec 64}
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    -bsp3dCoordBound ≤ x.toInt ∧ x.toInt ≤ bsp3dCoordBound := by
  have h' : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 x.toInt).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
    rw [BitVec.ofInt_toInt]; exact h
  exact bv64_coord_ok_b3 (bv64_toInt_inRange_b3 x) h'

private theorem bv64_bv_coord_fail_b3 {x : BitVec 64}
    (h : BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dCoordBound ≤ x.toInt ∧ x.toInt ≤ bsp3dCoordBound) := by
  have h' : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 x.toInt).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
    rw [BitVec.ofInt_toInt]; exact h
  exact bv64_coord_fail_b3 (bv64_toInt_inRange_b3 x) h'

public theorem bv64_planeD_ok_b3 {v : Int} (hv : bsp3dInI64Range v)
    (h : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    -bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound := by
  have h1 : BitVec.toNat (274877906944 : BitVec 64) = 274877906944 := rfl
  have h2 : BitVec.toNat (549755813888 : BitVec 64) = 549755813888 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_b3 hv (B := 274877906944) (by decide)).mp (Nat.le_of_not_lt h)

public theorem bv64_planeD_fail_b3 {v : Int} (hv : bsp3dInI64Range v)
    (h : BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound) := by
  have h1 : BitVec.toNat (274877906944 : BitVec 64) = 274877906944 := rfl
  have h2 : BitVec.toNat (549755813888 : BitVec 64) = 549755813888 := rfl
  rw [h1, h2] at h
  intro hb
  have hle := (bv64_shift_le_iff_b3 hv (B := 274877906944) (by decide)).mpr hb
  exact Nat.not_lt_of_ge hle h

public theorem bv64_or3_eq_zero_iff_b3 (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [bv64_or_eq_zero_iff_b3, bv64_or_eq_zero_iff_b3, and_assoc]

public theorem fail6_iff_b3 {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem nodeRoArr_at_bv {p : BitVec 64} {nodes : List Bsp3DNodeModel} {m : Mem 64}
    (hArr : Bsp3DNodeRoArrayAt p nodes m) (k : BitVec 64) (hk : k.toNat < nodes.length) :
    Bsp3DNodeRoAt (p + k * (64 : BitVec 64)) (nodes[k.toNat]'hk) m := by
  rw [bv64_mul64_b3]; exact hArr.2 k.toNat hk

public theorem array64_eight_eq_b3 (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem array64_four_eq_b3 (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem bsp3dNodeAt_to_slot {p : BitVec 64} {nd : Bsp3DNodeModel} {m : Mem 64}
    (h : Bsp3DNodeAt p nd m) : Bsp3DNodeSlot p m :=
  ⟨_, rfl, h.2.2.2.2.2.2.2.2⟩

public theorem bsp3dNodeSlot_store {p : BitVec 64} (nd : Bsp3DNodeModel)
    (ha : bsp3dInI64Range nd.a) (hb : bsp3dInI64Range nd.b)
    (hc : bsp3dInI64Range nd.c) (hd : bsp3dInI64Range nd.d)
    (hl : nd.isLeaf < 2 ^ 64) (hs : nd.solid < 2 ^ 64)
    (hcn : nd.childNeg < 2 ^ 64) (hcp : nd.childPos < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DNodeSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 nd.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 nd.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 nd.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 nd.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 nd.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DNodeAt p nd ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdisj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_b3] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdisj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 nd.a) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofInt 64 nd.b)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofInt 64 nd.c)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofInt 64 nd.d)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (BitVec.ofNat 64 nd.isLeaf)
      (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (BitVec.ofNat 64 nd.solid)
      (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (BitVec.ofNat 64 nd.childNeg)
      (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (BitVec.ofNat 64 nd.childPos)
      (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    have hmArr : (array64 p
        [ BitVec.ofInt 64 nd.a, BitVec.ofInt 64 nd.b
        , BitVec.ofInt 64 nd.c, BitVec.ofInt 64 nd.d
        , BitVec.ofNat 64 nd.isLeaf, BitVec.ofNat 64 nd.solid
        , BitVec.ofNat 64 nd.childNeg, BitVec.ofNat 64 nd.childPos ] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
          (storeMem m i64 p (BitVec.ofInt 64 nd.a))
          i64 (p + 8#64) (BitVec.ofInt 64 nd.b))
          i64 (p + 16#64) (BitVec.ofInt 64 nd.c))
          i64 (p + 24#64) (BitVec.ofInt 64 nd.d))
          i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf))
          i64 (p + 40#64) (BitVec.ofNat 64 nd.solid))
          i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg))
          i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)) := by
      rw [array64_eight_eq_b3]; exact fperm% m8
    obtain ⟨mA, mB, hu', hdisj', hA', hB'⟩ := sep_iff.mp hmArr
    exact sep_iff.mpr ⟨mA, mB, hu', hdisj', ⟨ha, hb, hc, hd, hl, hs, hcn, hcp, hA'⟩, hB'⟩

public theorem bsp3dNodeAt_store_children {p : BitVec 64} {nd : Bsp3DNodeModel}
    (cn cp : Nat) (hcn : cn < 2 ^ 64) (hcp : cp < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DNodeAt p nd ⋆ R) m) :
    let m1 := storeMem m i64 (p + 48#64) (BitVec.ofNat 64 cn)
    let m2 := storeMem m1 i64 (p + 56#64) (BitVec.ofNat 64 cp)
    storeOk m i64 (p + 48#64) ∧ storeOk m1 i64 (p + 56#64) ∧
    (Bsp3DNodeAt p { nd with childNeg := cn, childPos := cp } ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdisj, ⟨ha, hb, hc, hd, hl, hs, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_eight_eq_b3] at harr
  have h0 : ((cell64 p (BitVec.ofInt 64 nd.a) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 nd.b) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 nd.c) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 nd.d) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf) ⋆
      cell64 (p + 40#64) (BitVec.ofNat 64 nd.solid) ⋆
      cell64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg) ⋆
      cell64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)) ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdisj, harr, hmb⟩
  obtain ⟨ok6, m1⟩ := store_cell64 (BitVec.ofNat 64 cn)
    (fperm% h0 : (cell64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg) ⋆ _) m)
  obtain ⟨ok7, m2⟩ := store_cell64 (BitVec.ofNat 64 cp)
    (fperm% m1 : (cell64 (p + 56#64) (BitVec.ofNat 64 nd.childPos) ⋆ _) _)
  refine ⟨ok6, ok7, ?_⟩
  have hmArr : (array64 p
      [ BitVec.ofInt 64 nd.a, BitVec.ofInt 64 nd.b
      , BitVec.ofInt 64 nd.c, BitVec.ofInt 64 nd.d
      , BitVec.ofNat 64 nd.isLeaf, BitVec.ofNat 64 nd.solid
      , BitVec.ofNat 64 cn, BitVec.ofNat 64 cp ] ⋆ R)
      (storeMem (storeMem m i64 (p + 48#64) (BitVec.ofNat 64 cn))
        i64 (p + 56#64) (BitVec.ofNat 64 cp)) := by
    rw [array64_eight_eq_b3]; exact fperm% m2
  obtain ⟨mA, mB, hu', hdisj', hA', hB'⟩ := sep_iff.mp hmArr
  exact sep_iff.mpr ⟨mA, mB, hu', hdisj', ⟨ha, hb, hc, hd, hl, hs, hcn, hcp, hA'⟩, hB'⟩

public theorem bsp3dNodeArrayAt_append {p : BitVec 64} (xs ys : List Bsp3DNodeModel) :
    Bsp3DNodeArrayAt p (xs ++ ys) =
      (Bsp3DNodeArrayAt p xs ⋆ Bsp3DNodeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => funext m; simp only [List.nil_append, Bsp3DNodeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) :=
      bv64_add_stride p 64 xs.length
    simp only [List.cons_append, Bsp3DNodeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem bsp3dNodeArrayAt_split {p : BitVec 64} (nodes : List Bsp3DNodeModel)
    {i : Nat} (hi : i < nodes.length) :
    Bsp3DNodeArrayAt p nodes =
      (Bsp3DNodeAt (p + BitVec.ofNat 64 (64 * i)) (nodes[i]'hi) ⋆
       (Bsp3DNodeArrayAt p (nodes.take i) ⋆
        Bsp3DNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) (nodes.drop (i + 1)))) := by
  have hEq : nodes = nodes.take i ++ (nodes[i]'hi :: nodes.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hLen : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hPtr : p + BitVec.ofNat 64 (64 * i) + 64#64 = p + BitVec.ofNat 64 (64 * (i + 1)) :=
    bv64_stride64_add p i
  have hLhs : Bsp3DNodeArrayAt p nodes =
      Bsp3DNodeArrayAt p (nodes.take i ++ (nodes[i]'hi :: nodes.drop (i + 1))) :=
    congrArg (Bsp3DNodeArrayAt p) hEq
  rw [hLhs, bsp3dNodeArrayAt_append, hLen]
  simp only [Bsp3DNodeArrayAt, hPtr]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem bsp3dNodeArrayAt_set {p : BitVec 64} (nodes : List Bsp3DNodeModel)
    {i : Nat} (hi : i < nodes.length) (nd' : Bsp3DNodeModel) :
    Bsp3DNodeArrayAt p (nodes.set i nd') =
      (Bsp3DNodeAt (p + BitVec.ofNat 64 (64 * i)) nd' ⋆
       (Bsp3DNodeArrayAt p (nodes.take i) ⋆
        Bsp3DNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) (nodes.drop (i + 1)))) := by
  have hi' : i < (nodes.set i nd').length := by rw [List.length_set]; exact hi
  rw [bsp3dNodeArrayAt_split (nodes.set i nd') hi']
  rw [List.getElem_set_self, List.take_set_of_le (Nat.le_refl i),
      List.drop_set_of_lt (Nat.lt_succ_self i)]

public theorem bsp3dNodeArrayAt_roAt {p : BitVec 64} {nodes : List Bsp3DNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DNodeArrayAt p nodes ⋆ R) m)
    {i : Nat} (hi : i < nodes.length) :
    Bsp3DNodeRoAt (p + BitVec.ofNat 64 (64 * i)) (nodes[i]'hi) m := by
  have hsp := bsp3dNodeArrayAt_split (p := p) nodes hi
  rw [hsp] at hm
  have hm1 : (Bsp3DNodeAt (p + BitVec.ofNat 64 (64 * i)) (nodes[i]'hi) ⋆
      (Bsp3DNodeArrayAt p (nodes.take i) ⋆
       Bsp3DNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) (nodes.drop (i + 1)) ⋆ R)) m := by
    fperm hm
  obtain ⟨ma, mb, hu, hdisj, ⟨h0, h1, h2, h3, h4, h5, h6, h7, harr⟩, hmb⟩ := sep_iff.mp hm1
  have hArr : (array64 (p + BitVec.ofNat 64 (64 * i))
      [ BitVec.ofInt 64 (nodes[i]'hi).a, BitVec.ofInt 64 (nodes[i]'hi).b
      , BitVec.ofInt 64 (nodes[i]'hi).c, BitVec.ofInt 64 (nodes[i]'hi).d
      , BitVec.ofNat 64 (nodes[i]'hi).isLeaf, BitVec.ofNat 64 (nodes[i]'hi).solid
      , BitVec.ofNat 64 (nodes[i]'hi).childNeg, BitVec.ofNat 64 (nodes[i]'hi).childPos ] ⋆
      (Bsp3DNodeArrayAt p (nodes.take i) ⋆
       Bsp3DNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) (nodes.drop (i + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdisj, harr, hmb⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hArr
  · simpa using loadVal_array64 (i := 1) (by simp) hArr
  · simpa using loadVal_array64 (i := 2) (by simp) hArr
  · simpa using loadVal_array64 (i := 3) (by simp) hArr
  · simpa using loadVal_array64 (i := 4) (by simp) hArr
  · simpa using loadVal_array64 (i := 5) (by simp) hArr
  · simpa using loadVal_array64 (i := 6) (by simp) hArr
  · simpa using loadVal_array64 (i := 7) (by simp) hArr

public theorem bsp3dNodeArrayAt_to_roArray {p : BitVec 64} {nodes : List Bsp3DNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : nodes.length < 2 ^ 57)
    (hm : (Bsp3DNodeArrayAt p nodes ⋆ R) m) :
    Bsp3DNodeRoArrayAt p nodes m :=
  ⟨hlen, fun _ hi => bsp3dNodeArrayAt_roAt hm hi⟩

public theorem bsp3dNodeRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {nodes : List Bsp3DNodeModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → Bsp3DNodeRoArrayAt base nodes mR) :
    Bsp3DNodeRoArrayAt base nodes m := by
  obtain ⟨mP, mR, hu, hdisj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdisj, hPm, rfl⟩
    fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem bsp3dNodeSlots_split_head {p : BitVec 64} {n : Nat} (hn : 0 < n) :
    Bsp3DNodeSlots p n = (Bsp3DNodeSlot p ⋆ Bsp3DNodeSlots (p + 64#64) (n - 1)) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => simp [Bsp3DNodeSlots]

public theorem bsp3dNodeArrayAt_snoc {p : BitVec 64} (xs : List Bsp3DNodeModel)
    (x : Bsp3DNodeModel) :
    Bsp3DNodeArrayAt p (xs ++ [x]) =
      (Bsp3DNodeArrayAt p xs ⋆ Bsp3DNodeAt (p + BitVec.ofNat 64 (64 * xs.length)) x) := by
  rw [bsp3dNodeArrayAt_append]
  simp only [Bsp3DNodeArrayAt]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

/-! ## 2. `brep_bsp3d_eval_plane_wp` (`1`) -/

public theorem brep_bsp3d_eval_plane_wp (Γ : Env) :
    ∀ xs m Q X, brepBsp3DEvalPlaneSpec xs m Q X →
      Func.wp Γ brep_bsp3d_eval_plane.body xs m Q X := by
  dsimp [brep_bsp3d_eval_plane]
  rintro ⟨ndPtr, xBv, yBv, zBv, ⟨⟩⟩ m Q X ⟨nd, hNd, hQ⟩
  rcases hNd with ⟨haR, hbR, hcR, hdR, _, _, _, _, la, lb, lc, ld, _, _, _, _⟩
  have hxR := bv64_toInt_inRange_b3 xBv
  have hyR := bv64_toInt_inRange_b3 yBv
  have hzR := bv64_toInt_inRange_b3 zBv
  have h0R : bsp3dInI64Range 0 := bsp3dInI64Range_zero
  let pt : Pt3Int := ⟨xBv.toInt, yBv.toInt, zBv.toInt⟩
  have hxEq : xBv = BitVec.ofInt 64 pt.x := (bv64_ofInt_toInt_eq_b3 xBv).symm
  have hyEq : yBv = BitVec.ofInt 64 pt.y := (bv64_ofInt_toInt_eq_b3 yBv).symm
  have hzEq : zBv = BitVec.ofInt 64 pt.z := (bv64_ofInt_toInt_eq_b3 zBv).symm
  dsimp only [Func.wp, brep_bsp3d_eval_plane_body]
  sym =>
    ftactic => apply wp_load64_b3 la
    fsteps_nogrp
    ftactic => apply wp_load64_b3 lb
    fsteps_nogrp
    ftactic => apply wp_load64_b3 lc
    fsteps_nogrp
    ftactic => apply wp_load64_b3 ld
    fsteps_nogrp
    · ftactic =>
        have hBad := bv64_coord_fail_b3 haR (by assumption)
        rintro ⟨hpl, _⟩; exact False.elim (hBad ⟨hpl.1, hpl.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_coord_fail_b3 hbR (by assumption)
        rintro ⟨hpl, _⟩; exact False.elim (hBad ⟨hpl.2.2.1, hpl.2.2.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_coord_fail_b3 hcR (by assumption)
        rintro ⟨hpl, _⟩; exact False.elim (hBad ⟨hpl.2.2.2.2.1, hpl.2.2.2.2.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 nd.a)
          (BitVec.ofInt 64 nd.b) (BitVec.ofInt 64 nd.c)).mp (by assumption)
        have haZ := (bv64_ofInt_eq_zero_iff_b3 haR).mp ha0
        have hbZ := (bv64_ofInt_eq_zero_iff_b3 hbR).mp hb0
        have hcZ := (bv64_ofInt_eq_zero_iff_b3 hcR).mp hc0
        rintro ⟨hpl, _⟩
        rcases hpl.2.2.2.2.2.2.2.2 with h | h | h
        · exact False.elim (h haZ)
        · exact False.elim (h hbZ)
        · exact False.elim (h hcZ)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_planeD_fail_b3 hdR (by assumption)
        rintro ⟨hpl, _⟩
        exact False.elim (hBad ⟨hpl.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := xBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.1, hpt.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := yBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.2.2.1, hpt.2.2.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := zBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.2.2.2.2.1, hpt.2.2.2.2.2⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        rintro ⟨hPlBnd, hPtBnd⟩
        have hEvalBnd := evalPlaneInt_in_i64 hPtBnd hPlBnd
        have hValR : bsp3dInI64Range (evalPlaneInt pt nd.plane) :=
          ⟨hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hValEq : BitVec.ofInt 64 nd.a * xBv + BitVec.ofInt 64 nd.b * yBv +
            BitVec.ofInt 64 nd.c * zBv + BitVec.ofInt 64 nd.d =
            BitVec.ofInt 64 (evalPlaneInt pt nd.plane) := by
          rw [hxEq, hyEq, hzEq, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3,
              bv64_ofInt_add_b3, bv64_ofInt_add_b3, bv64_ofInt_add_b3]; rfl
        have hslt : (BitVec.ofInt 64 nd.a * xBv + BitVec.ofInt 64 nd.b * yBv +
            BitVec.ofInt 64 nd.c * zBv + BitVec.ofInt 64 nd.d).slt 0#64 = true := by assumption
        rw [hValEq] at hslt
        have hNeg := (bv64_ofInt_slt_true_iff_b3 hValR h0R).mp hslt
        have hSgn : bspIntSign (evalPlaneInt pt nd.plane) = -1 := by
          unfold bspIntSign; simp [hNeg]
        rw [hSgn]; decide
    · ftactic =>
        rename_i hAOk hBOk hCOk hNzBv hDOk hXOk hYOk hZOk
        intro hn
        have haOk := bv64_coord_ok_b3 haR hAOk
        have hbOk := bv64_coord_ok_b3 hbR hBOk
        have hcOk := bv64_coord_ok_b3 hcR hCOk
        have hdOk := bv64_planeD_ok_b3 hdR hDOk
        have hNz : nd.plane.NonZero := by
          apply Classical.byContradiction; intro hAll
          have haZ : nd.a = 0 := Classical.byContradiction fun h => hAll (Or.inl h)
          have hbZ : nd.b = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))
          have hcZ : nd.c = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inr h))
          exact hNzBv
            ((bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 nd.a) (BitVec.ofInt 64 nd.b)
                (BitVec.ofInt 64 nd.c)).mpr
              ⟨(bv64_ofInt_eq_zero_iff_b3 haR).mpr haZ,
               (bv64_ofInt_eq_zero_iff_b3 hbR).mpr hbZ,
               (bv64_ofInt_eq_zero_iff_b3 hcR).mpr hcZ⟩)
        have hxOk := bv64_bv_coord_ok_b3 hXOk
        have hyOk := bv64_bv_coord_ok_b3 hYOk
        have hzOk := bv64_bv_coord_ok_b3 hZOk
        exact False.elim (hn ⟨⟨haOk.1, haOk.2, hbOk.1, hbOk.2, hcOk.1, hcOk.2,
          hdOk.1, hdOk.2, hNz⟩, ⟨hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2⟩⟩)
    · ftactic =>
        rintro ⟨hPlBnd, hPtBnd⟩
        have hEvalBnd := evalPlaneInt_in_i64 hPtBnd hPlBnd
        have hValR : bsp3dInI64Range (evalPlaneInt pt nd.plane) :=
          ⟨hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hValEq : BitVec.ofInt 64 nd.a * xBv + BitVec.ofInt 64 nd.b * yBv +
            BitVec.ofInt 64 nd.c * zBv + BitVec.ofInt 64 nd.d =
            BitVec.ofInt 64 (evalPlaneInt pt nd.plane) := by
          rw [hxEq, hyEq, hzEq, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3,
              bv64_ofInt_add_b3, bv64_ofInt_add_b3, bv64_ofInt_add_b3]; rfl
        have hslt : (0#64 : BitVec 64).slt (BitVec.ofInt 64 nd.a * xBv +
            BitVec.ofInt 64 nd.b * yBv + BitVec.ofInt 64 nd.c * zBv +
            BitVec.ofInt 64 nd.d) = true := by assumption
        rw [hValEq] at hslt
        have hPos := (bv64_ofInt_slt_true_iff_b3 h0R hValR).mp hslt
        have hSgn : bspIntSign (evalPlaneInt pt nd.plane) = 1 := bspIntSign_pos hPos
        rw [hSgn]; decide
    · ftactic =>
        rename_i hAOk hBOk hCOk hNzBv hDOk hXOk hYOk hZOk _
        intro hn
        have haOk := bv64_coord_ok_b3 haR hAOk
        have hbOk := bv64_coord_ok_b3 hbR hBOk
        have hcOk := bv64_coord_ok_b3 hcR hCOk
        have hdOk := bv64_planeD_ok_b3 hdR hDOk
        have hNz : nd.plane.NonZero := by
          apply Classical.byContradiction; intro hAll
          have haZ : nd.a = 0 := Classical.byContradiction fun h => hAll (Or.inl h)
          have hbZ : nd.b = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))
          have hcZ : nd.c = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inr h))
          exact hNzBv
            ((bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 nd.a) (BitVec.ofInt 64 nd.b)
                (BitVec.ofInt 64 nd.c)).mpr
              ⟨(bv64_ofInt_eq_zero_iff_b3 haR).mpr haZ,
               (bv64_ofInt_eq_zero_iff_b3 hbR).mpr hbZ,
               (bv64_ofInt_eq_zero_iff_b3 hcR).mpr hcZ⟩)
        have hxOk := bv64_bv_coord_ok_b3 hXOk
        have hyOk := bv64_bv_coord_ok_b3 hYOk
        have hzOk := bv64_bv_coord_ok_b3 hZOk
        exact False.elim (hn ⟨⟨haOk.1, haOk.2, hbOk.1, hbOk.2, hcOk.1, hcOk.2,
          hdOk.1, hdOk.2, hNz⟩, ⟨hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2⟩⟩)
    · ftactic =>
        rintro ⟨hPlBnd, hPtBnd⟩
        have hEvalBnd := evalPlaneInt_in_i64 hPtBnd hPlBnd
        have hValR : bsp3dInI64Range (evalPlaneInt pt nd.plane) :=
          ⟨hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvalBnd.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hValEq : BitVec.ofInt 64 nd.a * xBv + BitVec.ofInt 64 nd.b * yBv +
            BitVec.ofInt 64 nd.c * zBv + BitVec.ofInt 64 nd.d =
            BitVec.ofInt 64 (evalPlaneInt pt nd.plane) := by
          rw [hxEq, hyEq, hzEq, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3,
              bv64_ofInt_add_b3, bv64_ofInt_add_b3, bv64_ofInt_add_b3]; rfl
        have h1 : (BitVec.ofInt 64 nd.a * xBv + BitVec.ofInt 64 nd.b * yBv +
            BitVec.ofInt 64 nd.c * zBv + BitVec.ofInt 64 nd.d).slt 0#64 = false := by assumption
        have h2 : (0#64 : BitVec 64).slt (BitVec.ofInt 64 nd.a * xBv +
            BitVec.ofInt 64 nd.b * yBv + BitVec.ofInt 64 nd.c * zBv +
            BitVec.ofInt 64 nd.d) = false := by assumption
        rw [hValEq] at h1 h2
        have hGe := (bv64_ofInt_slt_false_iff_b3 hValR h0R).mp h1
        have hLe := (bv64_ofInt_slt_false_iff_b3 h0R hValR).mp h2
        have hZero : evalPlaneInt pt nd.plane = 0 := Int.le_antisymm hLe hGe
        have hSgn : bspIntSign (evalPlaneInt pt nd.plane) = 0 := by
          unfold bspIntSign; simp [hZero]
        rw [hSgn]; decide
    · ftactic =>
        rename_i hAOk hBOk hCOk hNzBv hDOk hXOk hYOk hZOk _
        intro hn
        have haOk := bv64_coord_ok_b3 haR hAOk
        have hbOk := bv64_coord_ok_b3 hbR hBOk
        have hcOk := bv64_coord_ok_b3 hcR hCOk
        have hdOk := bv64_planeD_ok_b3 hdR hDOk
        have hNz : nd.plane.NonZero := by
          apply Classical.byContradiction; intro hAll
          have haZ : nd.a = 0 := Classical.byContradiction fun h => hAll (Or.inl h)
          have hbZ : nd.b = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))
          have hcZ : nd.c = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inr h))
          exact hNzBv
            ((bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 nd.a) (BitVec.ofInt 64 nd.b)
                (BitVec.ofInt 64 nd.c)).mpr
              ⟨(bv64_ofInt_eq_zero_iff_b3 haR).mpr haZ,
               (bv64_ofInt_eq_zero_iff_b3 hbR).mpr hbZ,
               (bv64_ofInt_eq_zero_iff_b3 hcR).mpr hcZ⟩)
        have hxOk := bv64_bv_coord_ok_b3 hXOk
        have hyOk := bv64_bv_coord_ok_b3 hYOk
        have hzOk := bv64_bv_coord_ok_b3 hZOk
        exact False.elim (hn ⟨⟨haOk.1, haOk.2, hbOk.1, hbOk.2, hcOk.1, hcOk.2,
          hdOk.1, hdOk.2, hNz⟩, ⟨hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2⟩⟩)

#assert_std3 brep_bsp3d_eval_plane_wp

/-! ## 3. `brep_bsp3d_check_tree_wf_wp` (`2`) -/

public theorem brep_bsp3d_check_tree_wf_wp (Γ : Env) :
    ∀ xs m Q X, brepBsp3DCheckTreeWfSpec xs m Q X →
      Func.wp Γ brep_bsp3d_check_tree_wf.body xs m Q X := by
  dsimp [brep_bsp3d_check_tree_wf]
  rintro ⟨nodesPtr, nBv, ⟨⟩⟩ m Q X ⟨nodes, rfl, hArr, hQ⟩
  have hLenLt := hArr.1
  have hLen64 := bv64_ofNat_toNat_b3 (lt64_of_lt57 hLenLt)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = bsp3dMaxCount := rfl
  dsimp only [Func.wp, brep_bsp3d_check_tree_wf_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nodes.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 nodes.length = 0#64)
          rwa [hLen64] at hn
        exact fail6_iff_b3 fun hWf => Nat.ne_of_gt hWf.1 h0
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hGt : (0x0FFFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 nodes.length).toNat := by
          assumption
        rw [hMaxN, hLen64] at hGt
        exact fail6_iff_b3 fun hWf => Nat.not_le_of_gt hGt hWf.2.1
    ftactic =>
      have hPos : 0 < nodes.length :=
        nat_pos_of_bv64_ne_v2 (by assumption : BitVec.ofNat 64 nodes.length ≠ 0#64)
      have hNotGt : ¬ (0x0FFFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 nodes.length).toNat := by
        assumption
      rw [hMaxN, hLen64] at hNotGt
      have hLeMax : nodes.length ≤ bsp3dMaxCount := Nat.le_of_not_lt hNotGt
      have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ nodes.length ∧
          ∀ (k : Nat) (hk : k < nodes.length), k < i.toNat →
            Bsp3DNodeWf nodes.length k (nodes[k]'hk))
        (μ := fun (i, ()) => nodes.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < nodes.length := by rw [← hLen64]; assumption
              have hi1Nat := bv64_add1_toNat_b3 (x := i) (succ_lt64_of_lt57 hiLt hLenLt)
              have hNd := nodeRoArr_at_bv hArr i hiLt
              let nd := nodes[i.toNat]'hiLt
              rcases hNd with ⟨haR, hbR, hcR, hdR, hL64, hS64, hCn64, hCp64,
                la, lb, lc, ld, lL, lS, lCn, lCp⟩
              have hLtoN := bv64_ofNat_toNat_b3 hL64
              have hStoN := bv64_ofNat_toNat_b3 hS64
              have hCntoN := bv64_ofNat_toNat_b3 hCn64
              have hCptoN := bv64_ofNat_toNat_b3 hCp64
              sym =>
                ftactic => apply wp_load64_b3 lL
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lS
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCn
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCp
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [])
                    (P := fun () ml => m = ml ∧ Bsp3DNodeWf nodes.length i.toNat nd)
                  · rintro _J ⟨⟩ ml ⟨rfl, hCur⟩
                    have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hI1]; exact n_sub_succ_lt hiLt
                      · ftactic =>
                          refine ⟨rfl, hI1.symm ▸ Nat.succ_le_of_lt hiLt, fun k hk hlt => ?_⟩
                          by_cases hki : k = i.toNat
                          · subst hki; exact hCur
                          · exact hPrev k hk (nat_lt_of_lt_succ_ne_v2 (hI1 ▸ hlt) hki)
                  · intro J hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL1 : nd.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                            rwa [hLtoN] at h
                          have hSGt : (1 : BitVec 64).toNat <
                              (BitVec.ofNat 64 nd.solid).toNat := by assumption
                          rw [h1N, hStoN] at hSGt
                          dsimp only [nd] at hL1 hSGt
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨_, hSol, _, _⟩ | ⟨h0, _⟩
                            · exact Nat.not_le_of_gt hSGt hSol
                            · exact Nat.zero_ne_one (h0.symm.trans hL1)
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL1 : nd.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                            rwa [hLtoN] at h
                          have hCnNe : nd.childNeg ≠ 0 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.childNeg ≠ 0#64) (by simp [h])
                          dsimp only [nd] at hL1 hCnNe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨_, _, hCn0, _⟩ | ⟨h0, _⟩
                            · exact hCnNe hCn0
                            · exact Nat.zero_ne_one (h0.symm.trans hL1)
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL1 : nd.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                            rwa [hLtoN] at h
                          have hCpNe : nd.childPos ≠ 0 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.childPos ≠ 0#64) (by simp [h])
                          dsimp only [nd] at hL1 hCpNe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨_, _, _, hCp0⟩ | ⟨h0, _⟩
                            · exact hCpNe hCp0
                            · exact Nat.zero_ne_one (h0.symm.trans hL1)
                      · ftactic =>
                          have hL1 : nd.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                            rwa [hLtoN] at h
                          have hCn0 : nd.childNeg = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.childNeg = 0#64)
                            rwa [hCntoN] at h
                          have hCp0 : nd.childPos = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.childPos = 0#64)
                            rwa [hCptoN] at h
                          have hNotSGt : ¬ (1 : BitVec 64).toNat <
                              (BitVec.ofNat 64 nd.solid).toNat := by assumption
                          rw [h1N, hStoN] at hNotSGt
                          have hSolLe : nd.solid ≤ 1 := Nat.le_of_not_lt hNotSGt
                          exact ⟨rfl, Or.inl ⟨hL1, hSolLe, hCn0, hCp0⟩⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hLNe1 : nd.isLeaf ≠ 1 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 1#64) (by simp [h])
                          have hLNe0 : nd.isLeaf ≠ 0 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 0#64) (by simp [h])
                          dsimp only [nd] at hLNe1 hLNe0
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨h0, _⟩
                            · exact hLNe1 h1
                            · exact hLNe0 h0
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 0#64)
                            rwa [hLtoN] at h
                          have hSNe0 : nd.solid ≠ 0 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.solid ≠ 0#64) (by simp [h])
                          dsimp only [nd] at hL0 hSNe0
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, hS0, _⟩
                            · exact Nat.zero_ne_one (hL0.symm.trans h1)
                            · exact hSNe0 hS0
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 0#64)
                            rwa [hLtoN] at h
                          have hCnLe : (BitVec.ofNat 64 nd.childNeg).toNat ≤ i.toNat := by
                            assumption
                          rw [hCntoN] at hCnLe
                          dsimp only [nd] at hL0 hCnLe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, hGt, _⟩
                            · exact Nat.zero_ne_one (hL0.symm.trans h1)
                            · exact Nat.not_lt_of_ge hCnLe hGt
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 0#64)
                            rwa [hLtoN] at h
                          have hCnGe : (BitVec.ofNat 64 nodes.length).toNat ≤
                              (BitVec.ofNat 64 nd.childNeg).toNat := by assumption
                          rw [hLen64, hCntoN] at hCnGe
                          dsimp only [nd] at hL0 hCnGe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, hLt, _⟩
                            · exact Nat.zero_ne_one (hL0.symm.trans h1)
                            · exact Nat.not_lt_of_ge hCnGe hLt
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 0#64)
                            rwa [hLtoN] at h
                          have hCpLe : (BitVec.ofNat 64 nd.childPos).toNat ≤ i.toNat := by
                            assumption
                          rw [hCptoN] at hCpLe
                          dsimp only [nd] at hL0 hCpLe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, hGt, _⟩
                            · exact Nat.zero_ne_one (hL0.symm.trans h1)
                            · exact Nat.not_lt_of_ge hCpLe hGt
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 0#64)
                            rwa [hLtoN] at h
                          have hCpGe : (BitVec.ofNat 64 nodes.length).toNat ≤
                              (BitVec.ofNat 64 nd.childPos).toNat := by assumption
                          rw [hLen64, hCptoN] at hCpGe
                          dsimp only [nd] at hL0 hCpGe
                          exact fail6_iff_b3 fun hWf => by
                            rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, hLt, _⟩
                            · exact Nat.zero_ne_one (hL0.symm.trans h1)
                            · exact Nat.not_lt_of_ge hCpGe hLt
                      · ftactic =>
                          rename_i _ hL0Bv hS0Bv hCnGtBv hCnLtBv hCpGtBv
                          have hL0 : nd.isLeaf = 0 := by
                            have h := congrArg BitVec.toNat hL0Bv; rwa [hLtoN] at h
                          have hS0 : nd.solid = 0 := by
                            have h := congrArg BitVec.toNat hS0Bv; rwa [hStoN] at h
                          have hCnGt : i.toNat < nd.childNeg :=
                            Nat.lt_of_not_ge (by rwa [Nat.mod_eq_of_lt hCn64] at hCnGtBv)
                          have hCnLt : nd.childNeg < nodes.length :=
                            Nat.lt_of_not_ge (by
                              rwa [Nat.mod_eq_of_lt (lt64_of_lt57 hLenLt),
                                Nat.mod_eq_of_lt hCn64] at hCnLtBv)
                          have hCpGt : i.toNat < nd.childPos :=
                            Nat.lt_of_not_ge (by rwa [Nat.mod_eq_of_lt hCp64] at hCpGtBv)
                          have hCpLt : nd.childPos < nodes.length := by
                            have hCpNotGe : ¬ nodes.length % 2 ^ 64 ≤
                                nd.childPos % 2 ^ 64 := by assumption
                            rw [Nat.mod_eq_of_lt (lt64_of_lt57 hLenLt),
                              Nat.mod_eq_of_lt hCp64] at hCpNotGe
                            exact Nat.lt_of_not_ge hCpNotGe
                          sym =>
                            ftactic => apply wp_load64_b3 la
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 lb
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 lc
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 ld
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hBad := bv64_coord_fail_b3 haR (by assumption)
                                exact fail6_iff_b3 fun hWf => by
                                  rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hB⟩
                                  · exact Nat.zero_ne_one (hL0.symm.trans h1)
                                  · exact hBad ⟨hB.1, hB.2.1⟩
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hBad := bv64_coord_fail_b3 hbR (by assumption)
                                exact fail6_iff_b3 fun hWf => by
                                  rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hB⟩
                                  · exact Nat.zero_ne_one (hL0.symm.trans h1)
                                  · exact hBad ⟨hB.2.2.1, hB.2.2.2.1⟩
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hBad := bv64_coord_fail_b3 hcR (by assumption)
                                exact fail6_iff_b3 fun hWf => by
                                  rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hB⟩
                                  · exact Nat.zero_ne_one (hL0.symm.trans h1)
                                  · exact hBad ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_b3
                                  (BitVec.ofInt 64 nd.a) (BitVec.ofInt 64 nd.b)
                                  (BitVec.ofInt 64 nd.c)).mp (by assumption)
                                have haZ := (bv64_ofInt_eq_zero_iff_b3 haR).mp ha0
                                have hbZ := (bv64_ofInt_eq_zero_iff_b3 hbR).mp hb0
                                have hcZ := (bv64_ofInt_eq_zero_iff_b3 hcR).mp hc0
                                exact fail6_iff_b3 fun hWf => by
                                  rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hB⟩
                                  · exact Nat.zero_ne_one (hL0.symm.trans h1)
                                  · rcases hB.2.2.2.2.2.2.2.2 with h | h | h
                                    · exact h haZ
                                    · exact h hbZ
                                    · exact h hcZ
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hBad := bv64_planeD_fail_b3 hdR (by assumption)
                                exact fail6_iff_b3 fun hWf => by
                                  rcases hWf.2.2 i.toNat hiLt with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hB⟩
                                  · exact Nat.zero_ne_one (hL0.symm.trans h1)
                                  · exact hBad ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩
                            · ftactic =>
                                rename_i hAOk hBOk hCOk hNzBv
                                have haOk := bv64_coord_ok_b3 haR hAOk
                                have hbOk := bv64_coord_ok_b3 hbR hBOk
                                have hcOk := bv64_coord_ok_b3 hcR hCOk
                                have hdOk := bv64_planeD_ok_b3 hdR (by assumption)
                                have hNz : nd.plane.NonZero := by
                                  apply Classical.byContradiction; intro hAll
                                  have haZ : nd.a = 0 :=
                                    Classical.byContradiction fun h => hAll (Or.inl h)
                                  have hbZ : nd.b = 0 :=
                                    Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))
                                  have hcZ : nd.c = 0 :=
                                    Classical.byContradiction fun h => hAll (Or.inr (Or.inr h))
                                  exact hNzBv
                                    ((bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 nd.a)
                                      (BitVec.ofInt 64 nd.b) (BitVec.ofInt 64 nd.c)).mpr
                                      ⟨(bv64_ofInt_eq_zero_iff_b3 haR).mpr haZ,
                                       (bv64_ofInt_eq_zero_iff_b3 hbR).mpr hbZ,
                                       (bv64_ofInt_eq_zero_iff_b3 hcR).mpr hcZ⟩)
                                exact ⟨rfl, Or.inr ⟨hL0, hS0, hCnGt, hCnLt, hCpGt, hCpLt,
                                  ⟨haOk.1, haOk.2, hbOk.1, hbOk.2, hcOk.1, hcOk.2,
                                    hdOk.1, hdOk.2, hNz⟩⟩⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hNotLt : ¬ i.toNat < (BitVec.ofNat 64 nodes.length).toNat := by assumption
              rw [hLen64] at hNotLt
              have hiEnd : i.toNat = nodes.length := Nat.le_antisymm hiLe (Nat.le_of_not_lt hNotLt)
              exact ⟨fun _ => ⟨hPos, hLeMax, fun k hk => hPrev k hk (hiEnd.symm ▸ hk)⟩,
                fun _ => rfl⟩

#assert_std3 brep_bsp3d_check_tree_wf_wp

/-! ## 4. `brep_bsp3d_point_in_tree_wp` (`3`) -/

public theorem brep_bsp3d_point_in_tree_wp (Γ : Env)
    (hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec)
    (hEv : Γ.Has "brep_bsp3d_eval_plane" brepBsp3DEvalPlaneSpec) :
    ∀ xs m Q X, brepBsp3DPointInTreeSpec xs m Q X →
      Func.wp Γ brep_bsp3d_point_in_tree.body xs m Q X := by
  dsimp [brep_bsp3d_point_in_tree]
  rintro ⟨nodesPtr, nBv, xBv, yBv, zBv, ⟨⟩⟩ m Q X ⟨nodes, rfl, hArr, hQ⟩
  have hLenLt := hArr.1
  have hLen64 := bv64_ofNat_toNat_b3 (lt64_of_lt57 hLenLt)
  have hxR := bv64_toInt_inRange_b3 xBv
  have hyR := bv64_toInt_inRange_b3 yBv
  have hzR := bv64_toInt_inRange_b3 zBv
  let pt : Pt3Int := ⟨xBv.toInt, yBv.toInt, zBv.toInt⟩
  have hxEq : xBv = BitVec.ofInt 64 pt.x := (bv64_ofInt_toInt_eq_b3 xBv).symm
  have hyEq : yBv = BitVec.ofInt 64 pt.y := (bv64_ofInt_toInt_eq_b3 yBv).symm
  have hzEq : zBv = BitVec.ofInt 64 pt.z := (bv64_ofInt_toInt_eq_b3 zBv).symm
  dsimp only [Func.wp, brep_bsp3d_point_in_tree_body]
  apply wp_call_of_spec
  apply hWf; dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
  refine ⟨nodes, rfl, hArr, fun rcWf hRcWf hWfIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNotWf : ¬ Bsp3DFlatWf nodes := fun hw =>
          (by assumption : rcWf ≠ 1#64) (hWfIff.mpr hw)
        rintro ⟨hw, _⟩; exact False.elim (hNotWf hw)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := xBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.1, hpt.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := yBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.2.2.1, hpt.2.2.2.1⟩)
    · ftactic => intro _; rfl
    · ftactic =>
        have hBad := bv64_bv_coord_fail_b3 (x := zBv) (by assumption)
        rintro ⟨_, hpt⟩; exact False.elim (hBad ⟨hpt.2.2.2.2.1, hpt.2.2.2.2.2⟩)
    · ftactic => intro _; rfl
    ftactic =>
      rename_i hWfOk hXOk hYOk
      have hTreeWf : Bsp3DFlatWf nodes := hWfIff.mp hWfOk
      have hxOk := bv64_bv_coord_ok_b3 hXOk
      have hyOk := bv64_bv_coord_ok_b3 hYOk
      have hzOk := bv64_bv_coord_ok_b3 (by assumption)
      have hPtBnd : pt.Bounded := ⟨hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2⟩
      floop_inv
        (inv := fun (idx, ()) ml =>
          ml = m ∧ idx.toNat < nodes.length ∧
          bspTreeEvalInt (flatToBspTree nodes idx.toNat) pt =
            bspTreeEvalInt (flatToBspTree nodes 0) pt)
        (μ := fun (idx, ()) => nodes.length - idx.toNat)
      · fjump
        exact ⟨rfl, hTreeWf.1, rfl⟩
      · rename_i ih hIdxLt hEvalEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNd := nodeRoArr_at_bv hArr idx hIdxLt
              let nd := nodes[idx.toNat]'hIdxLt
              rcases hNd with ⟨_, _, _, _, hL64, hS64, hCn64, hCp64,
                _, _, _, _, lL, lS, lCn, lCp⟩
              have hLtoN := bv64_ofNat_toNat_b3 hL64
              have hCntoN := bv64_ofNat_toNat_b3 hCn64
              have hCptoN := bv64_ofNat_toNat_b3 hCp64
              sym =>
                ftactic => apply wp_load64_b3 lL
                fsteps_nogrp
                · ftactic =>
                    have hL1 : nd.isLeaf = 1 := by
                      have h := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                      rwa [hLtoN] at h
                    have hSolLe : nd.solid ≤ 1 := by
                      rcases hTreeWf.2.2 idx.toNat hIdxLt with ⟨_, hSol, _, _⟩ | ⟨h0, _⟩
                      · exact hSol
                      · exact absurd (h0.symm.trans hL1) Nat.zero_ne_one
                    sym =>
                      ftactic => apply wp_load64_b3 lS
                      fsteps_nogrp
                      · ftactic =>
                          intro _
                          rw [← hEvalEq, flatToBspTree_unfold hTreeWf hIdxLt]
                          simp only [nd] at hL1 hSolLe
                          simp only [hL1, ↓reduceIte, bspTreeEvalInt]
                          have hEq : (if ((nodes[idx.toNat]'hIdxLt).solid == 1) = true
                              then 1 else 0) = (nodes[idx.toNat]'hIdxLt).solid := by
                            rcases le1_eq0_or_eq1 hSolLe with h0 | h1
                            · simp [h0]
                            · simp [h1]
                          rw [hEq]
                      · ftactic => intro hn; exact False.elim (hn ⟨hTreeWf, hPtBnd⟩)
                · ftactic =>
                    have hLNe1 : nd.isLeaf ≠ 1 := fun h =>
                      (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 1#64) (by simp [h])
                    have hIntWf : nd.isLeaf = 0 ∧ nd.solid = 0 ∧
                        idx.toNat < nd.childNeg ∧ nd.childNeg < nodes.length ∧
                        idx.toNat < nd.childPos ∧ nd.childPos < nodes.length ∧
                        nd.plane.Bounded := by
                      rcases hTreeWf.2.2 idx.toNat hIdxLt with ⟨h1, _⟩ | hInt
                      · exact False.elim (hLNe1 h1)
                      · exact hInt
                    have hPlBnd := hIntWf.2.2.2.2.2.2
                    apply wp_call_of_spec
                    apply hEv; dsimp only [vals, Arg.val, brepBsp3DEvalPlaneSpec]
                    refine ⟨nd, nodeRoArr_at_bv hArr idx hIdxLt, fun s hSGood _ => ?_⟩
                    have hSEq : s = BitVec.ofInt 64 (bspIntSign (evalPlaneInt pt nd.plane)) :=
                      hSGood ⟨hPlBnd, hPtBnd⟩
                    have hSgnR := bspIntSign_inRange (evalPlaneInt pt nd.plane)
                    have h0R : bsp3dInI64Range 0 := bsp3dInI64Range_zero
                    have hSNe2 : s ≠ (2 : BitVec 64) := by
                      intro hS2; rw [hSEq] at hS2
                      exact bspIntSign_ne_two _
                        ((bv64_ofInt_eq_iff_b3 hSgnR bsp3dInI64Range_two).mp hS2)
                    sym =>
                      fsteps
                      · ftactic =>
                          intro _
                          have hS0 : s = (0 : BitVec 64) := by assumption
                          rw [hSEq] at hS0
                          have hEv0 := bspIntSign_eq_zero
                            ((bv64_ofInt_eq_zero_iff_b3 hSgnR).mp hS0)
                          rw [← hEvalEq, flatToBspTree_unfold hTreeWf hIdxLt]
                          have hL0 := hIntWf.1
                          simp only [nd] at hL0 hEv0
                          simp only [hL0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                                     bspTreeEvalInt, hEv0, show ¬ (0 : Int) < 0 by decide]
                          rfl
                      · ftactic => intro hn; exact False.elim (hn ⟨hTreeWf, hPtBnd⟩)
                      · ftactic =>
                          have hSlt : s.slt 0#64 = true := by assumption
                          rw [hSEq] at hSlt
                          have hEvNeg := bspIntSign_neg_of_lt
                            ((bv64_ofInt_slt_true_iff_b3 hSgnR h0R).mp hSlt)
                          have hUnf : bspTreeEvalInt (flatToBspTree nodes idx.toNat) pt =
                              bspTreeEvalInt (flatToBspTree nodes nd.childNeg) pt := by
                            rw [flatToBspTree_unfold hTreeWf hIdxLt]
                            have hL0 := hIntWf.1
                            simp only [nd] at hL0 hEvNeg ⊢
                            simp only [hL0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                                       bspTreeEvalInt, hEvNeg]
                          sym =>
                            ftactic => apply wp_load64_b3 lCn
                            fsteps_nogrp
                            · ftactic =>
                                rw [hCntoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.1
                            · ftactic =>
                                exact ⟨rfl, hCntoN.symm ▸ hIntWf.2.2.2.1,
                                  by rw [hCntoN, ← hUnf, hEvalEq]⟩
                      · ftactic =>
                          have hSge : s.slt 0#64 = false := by assumption
                          have hSne : s ≠ (0 : BitVec 64) := by assumption
                          rw [hSEq] at hSge hSne
                          have hGe := (bv64_ofInt_slt_false_iff_b3 hSgnR h0R).mp hSge
                          have hNe0 : bspIntSign (evalPlaneInt pt nd.plane) ≠ 0 :=
                            fun h => hSne ((bv64_ofInt_eq_zero_iff_b3 hSgnR).mpr h)
                          have hEvPos := bspIntSign_pos_of_ge_ne hGe hNe0
                          have hUnf : bspTreeEvalInt (flatToBspTree nodes idx.toNat) pt =
                              bspTreeEvalInt (flatToBspTree nodes nd.childPos) pt := by
                            rw [flatToBspTree_unfold hTreeWf hIdxLt]
                            have hL0 := hIntWf.1
                            have hNotNeg : ¬ evalPlaneInt pt nd.plane < 0 :=
                              Int.not_lt.mpr (Int.le_of_lt hEvPos)
                            simp only [nd] at hL0 hEvPos hNotNeg ⊢
                            simp only [hL0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                                       bspTreeEvalInt, hNotNeg, hEvPos]
                          sym =>
                            ftactic => apply wp_load64_b3 lCp
                            fsteps_nogrp
                            · ftactic =>
                                rw [hCptoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.2.2.1
                            · ftactic =>
                                exact ⟨rfl, hCptoN.symm ▸ hIntWf.2.2.2.2.2.1,
                                  by rw [hCptoN, ← hUnf, hEvalEq]⟩

#assert_std3 brep_bsp3d_point_in_tree_wp

/-! ## 5. `brep_bsp3d_complement_wp` (`4` — In-Place AND Out-Buffer!) -/

private def bsp3dCompInv (srcPtr dstPtr : BitVec 64) (nodes : List Bsp3DNodeModel)
    (cap k : Nat) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  (dstPtr = srcPtr ∧
    (Bsp3DNodeArrayAt srcPtr ((nodes.take k).map bsp3dCompNode ++ nodes.drop k) ⋆ R) ml) ∨
  ((Bsp3DNodeArrayAt dstPtr ((nodes.take k).map bsp3dCompNode) ⋆
    Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * k)) (cap - k) ⋆ R) ml ∧
   ∀ mR, R mR → Bsp3DNodeRoArrayAt srcPtr nodes mR)

private theorem bsp3dCompInv_step {srcPtr dstPtr : BitVec 64} {nodes : List Bsp3DNodeModel}
    {cap k : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    (hk : k < nodes.length) (hCap : nodes.length ≤ cap)
    (hInv : bsp3dCompInv srcPtr dstPtr nodes cap k R ml)
    (_hWfNd : Bsp3DNodeWf nodes.length k (nodes[k]'hk)) :
    let nd := nodes[k]'hk
    let ndC := bsp3dCompNode nd
    let p := dstPtr + BitVec.ofNat 64 (64 * k)
    let m1 := storeMem ml i64 p (BitVec.ofInt 64 ndC.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 ndC.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 ndC.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 ndC.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 ndC.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 ndC.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 ndC.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 ndC.childPos)
    Bsp3DNodeRoAt (srcPtr + BitVec.ofNat 64 (64 * k)) nd ml ∧
    storeOk ml i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    bsp3dCompInv srcPtr dstPtr nodes cap (k + 1) R m8 := by
  dsimp only
  have hTakeSucc : (nodes.take (k + 1)).map bsp3dCompNode =
      (nodes.take k).map bsp3dCompNode ++ [bsp3dCompNode (nodes[k]'hk)] := by
    rw [List.take_succ_eq_append_getElem hk, List.map_append]; rfl
  have hLenTake : ((nodes.take k).map bsp3dCompNode).length = k := by
    rw [List.length_map, List.length_take_of_le (Nat.le_of_lt hk)]
  have hNdCRange : ∀ (nd : Bsp3DNodeModel),
      bsp3dInI64Range nd.a → bsp3dInI64Range nd.b → bsp3dInI64Range nd.c → bsp3dInI64Range nd.d →
      nd.isLeaf < 2 ^ 64 → nd.solid < 2 ^ 64 → nd.childNeg < 2 ^ 64 → nd.childPos < 2 ^ 64 →
      bsp3dInI64Range (bsp3dCompNode nd).a ∧ bsp3dInI64Range (bsp3dCompNode nd).b ∧
      bsp3dInI64Range (bsp3dCompNode nd).c ∧ bsp3dInI64Range (bsp3dCompNode nd).d ∧
      (bsp3dCompNode nd).isLeaf < 2 ^ 64 ∧ (bsp3dCompNode nd).solid < 2 ^ 64 ∧
      (bsp3dCompNode nd).childNeg < 2 ^ 64 ∧ (bsp3dCompNode nd).childPos < 2 ^ 64 := by
    intro nd ha hb hc hd hl hs hcn hcp
    unfold bsp3dCompNode; split
    · exact ⟨ha, hb, hc, hd, hl,
        Nat.lt_of_le_of_lt (Nat.sub_le 1 nd.solid) (by decide), hcn, hcp⟩
    · exact ⟨ha, hb, hc, hd, hl, hs, hcn, hcp⟩
  rcases hInv with ⟨rfl, hInPlace⟩ | ⟨hOutBuf, hRro⟩
  · have hDrop : nodes.drop k = nodes[k]'hk :: nodes.drop (k + 1) :=
      List.drop_eq_getElem_cons hk
    have hRo : Bsp3DNodeRoAt (dstPtr + BitVec.ofNat 64 (64 * k)) (nodes[k]'hk) ml := by
      have hkL : k < ((nodes.take k).map bsp3dCompNode ++ nodes.drop k).length := by
        rw [List.length_append, hLenTake, List.length_drop, Nat.add_sub_of_le (Nat.le_of_lt hk)]
        exact hk
      have hElem : ((nodes.take k).map bsp3dCompNode ++ nodes.drop k)[k]'hkL = nodes[k]'hk := by
        simp only [List.getElem_append_right (Nat.le_of_eq hLenTake),
          hLenTake, Nat.sub_self, List.getElem_drop, Nat.add_zero]
      have hRaw := bsp3dNodeArrayAt_roAt hInPlace hkL
      rwa [hElem] at hRaw
    have ⟨ha, hb, hc, hd, hl, hs, hcn, hcp, _⟩ := hRo
    have hCR := hNdCRange (nodes[k]'hk) ha hb hc hd hl hs hcn hcp
    rw [hDrop, bsp3dNodeArrayAt_append, hLenTake] at hInPlace
    simp only [Bsp3DNodeArrayAt] at hInPlace
    have hSlot : (Bsp3DNodeSlot (dstPtr + BitVec.ofNat 64 (64 * k)) ⋆
        (Bsp3DNodeArrayAt dstPtr ((nodes.take k).map bsp3dCompNode) ⋆
         Bsp3DNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * k) + 64#64) (nodes.drop (k + 1)) ⋆
         R)) ml := by
      have h1 : (Bsp3DNodeAt (dstPtr + BitVec.ofNat 64 (64 * k)) (nodes[k]'hk) ⋆
          (Bsp3DNodeArrayAt dstPtr ((nodes.take k).map bsp3dCompNode) ⋆
           Bsp3DNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * k) + 64#64) (nodes.drop (k + 1)) ⋆
           R)) ml := by fperm hInPlace
      obtain ⟨m1, m2, hu, hd', hA, hB⟩ := sep_iff.mp h1
      exact sep_iff.mpr ⟨m1, m2, hu, hd', bsp3dNodeAt_to_slot hA, hB⟩
    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
      bsp3dNodeSlot_store (bsp3dCompNode (nodes[k]'hk))
        hCR.1 hCR.2.1 hCR.2.2.1 hCR.2.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1
        hCR.2.2.2.2.2.2.1 hCR.2.2.2.2.2.2.2 hSlot
    refine ⟨hRo, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Or.inl ⟨rfl, ?_⟩⟩
    rw [hTakeSucc, bsp3dNodeArrayAt_append, List.length_append, hLenTake, List.length_singleton,
        bsp3dNodeArrayAt_snoc, hLenTake]
    have hPtr := bv64_stride64_add dstPtr k
    rw [← hPtr]; fperm hm8
  · have hRoArr := bsp3dNodeRoArrayAt_frame
      (fperm% hOutBuf : ((Bsp3DNodeArrayAt dstPtr ((nodes.take k).map bsp3dCompNode) ⋆
        Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * k)) (cap - k)) ⋆ R) ml) hRro
    have hRo := hRoArr.2 k hk
    have ⟨ha, hb, hc, hd, hl, hs, hcn, hcp, _⟩ := hRo
    have hCR := hNdCRange (nodes[k]'hk) ha hb hc hd hl hs hcn hcp
    have hSlotsEq := bsp3dNodeSlots_split_head (p := dstPtr + BitVec.ofNat 64 (64 * k))
      (n := cap - k) (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hk hCap))
    rw [hSlotsEq] at hOutBuf
    have hSlot : (Bsp3DNodeSlot (dstPtr + BitVec.ofNat 64 (64 * k)) ⋆
        (Bsp3DNodeArrayAt dstPtr ((nodes.take k).map bsp3dCompNode) ⋆
         Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * k) + 64#64) (cap - k - 1) ⋆ R)) ml := by
      fperm hOutBuf
    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
      bsp3dNodeSlot_store (bsp3dCompNode (nodes[k]'hk))
        hCR.1 hCR.2.1 hCR.2.2.1 hCR.2.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1
        hCR.2.2.2.2.2.2.1 hCR.2.2.2.2.2.2.2 hSlot
    refine ⟨hRo, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Or.inr ⟨?_, hRro⟩⟩
    rw [hTakeSucc, bsp3dNodeArrayAt_snoc, hLenTake]
    have hPtr := bv64_stride64_add dstPtr k
    have hSub : cap - k - 1 = cap - (k + 1) := Nat.sub_sub cap k 1
    rw [← hPtr, ← hSub]; fperm hm8

public theorem brep_bsp3d_complement_wp (Γ : Env)
    (hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec) :
    ∀ xs m Q X, brepBsp3DComplementSpec xs m Q X →
      Func.wp Γ brep_bsp3d_complement.body xs m Q X := by
  dsimp [brep_bsp3d_complement]
  rintro ⟨srcPtr, nSrcBv, dstPtr, capBv, ⟨⟩⟩ m Q X ⟨nodes, R, rfl, hLenLt, hCapLt, hCompM, hQ⟩
  have hLen64 := bv64_ofNat_toNat_b3 (lt64_of_lt57 hLenLt)
  have hRoM : Bsp3DNodeRoArrayAt srcPtr nodes m := by
    rcases hCompM with ⟨_, hIn⟩ | ⟨hOut, hRro⟩
    · exact bsp3dNodeArrayAt_to_roArray hLenLt hIn
    · exact bsp3dNodeRoArrayAt_frame hOut hRro
  dsimp only [Func.wp, brep_bsp3d_complement_body]
  apply wp_call_of_spec
  apply hWf; dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
  refine ⟨nodes, rfl, hRoM, fun rcWf hRcWf hWfIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr (Or.inr rfl)
    · ftactic =>
        have hNotWf : ¬ Bsp3DFlatWf nodes := fun hw =>
          (by assumption : rcWf ≠ 1#64) (hWfIff.mpr hw)
        exact fail6_iff_b3 fun h => hNotWf h.1
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic => intro _; rfl
    · ftactic => exact Or.inr (Or.inl rfl)
    · ftactic =>
        have hCapFail : capBv.toNat < nodes.length := by rw [← hLen64]; assumption
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 (Nat.not_le_of_gt hCapFail)⟩
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic => intro _; rfl
    ftactic =>
      have hTreeWf : Bsp3DFlatWf nodes := hWfIff.mp (by assumption)
      have hNotCap : ¬ capBv.toNat < (BitVec.ofNat 64 nodes.length).toNat := by assumption
      rw [hLen64] at hNotCap
      have hCapOk : nodes.length ≤ capBv.toNat := Nat.le_of_not_lt hNotCap
      floop_inv
        (inv := fun (i, ()) ml =>
          i.toNat ≤ nodes.length ∧ bsp3dCompInv srcPtr dstPtr nodes capBv.toNat i.toNat R ml)
        (μ := fun (i, ()) => nodes.length - i.toNat)
      · fjump
        have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
        refine ⟨Nat.zero_le _, ?_⟩
        rw [h0N]
        rcases hCompM with ⟨rfl, hIn⟩ | ⟨hOut, hRro⟩
        · exact Or.inl ⟨rfl, by simpa using hIn⟩
        · refine Or.inr ⟨?_, hRro⟩
          simp only [List.take_zero, List.map_nil, Bsp3DNodeArrayAt, Nat.mul_zero,
            BitVec.add_zero, Nat.sub_zero]
          fperm hOut
      · rename_i ml ih hiLe hInv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < nodes.length := by rw [← hLen64]; assumption
              have hi1Nat := bv64_add1_toNat_b3 (x := i) (succ_lt64_of_lt57 hiLt hLenLt)
              have hStep := bsp3dCompInv_step hiLt hCapOk hInv (hTreeWf.2.2 i.toNat hiLt)
              rcases hStep with ⟨hRo, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hInvNext⟩
              rcases hRo with ⟨_, _, _, _, hL64, hS64, _, _, la, lb, lc, ld, lL, lS, lCn, lCp⟩
              have hLtoN := bv64_ofNat_toNat_b3 hL64
              have hStoN := bv64_ofNat_toNat_b3 hS64
              let nd := nodes[i.toNat]'hiLt
              have hPtrSrc : srcPtr + i * (64 : BitVec 64) =
                  srcPtr + BitVec.ofNat 64 (64 * i.toNat) := bv64_mul64_b3 srcPtr i
              have hPtrDst : dstPtr + i * (64 : BitVec 64) =
                  dstPtr + BitVec.ofNat 64 (64 * i.toNat) := bv64_mul64_b3 dstPtr i
              rw [← hPtrSrc] at la lb lc ld lL lS lCn lCp
              sym =>
                ftactic => apply wp_load64_b3 la
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lb
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lc
                fsteps_nogrp
                ftactic => apply wp_load64_b3 ld
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lL
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lS
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCn
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCp
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (sol', ()) m1 =>
                      m1 = ml ∧ sol' = BitVec.ofNat 64 (bsp3dCompNode nd).solid)
                  · rintro _J ⟨sol', ⟨⟩⟩ m1 ⟨rfl, rfl⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hEqA : BitVec.ofInt 64 nd.a =
                            BitVec.ofInt 64 (bsp3dCompNode nd).a := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqB : BitVec.ofInt 64 nd.b =
                            BitVec.ofInt 64 (bsp3dCompNode nd).b := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqC : BitVec.ofInt 64 nd.c =
                            BitVec.ofInt 64 (bsp3dCompNode nd).c := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqD : BitVec.ofInt 64 nd.d =
                            BitVec.ofInt 64 (bsp3dCompNode nd).d := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqL : BitVec.ofNat 64 nd.isLeaf =
                            BitVec.ofNat 64 (bsp3dCompNode nd).isLeaf := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqCn : BitVec.ofNat 64 nd.childNeg =
                            BitVec.ofNat 64 (bsp3dCompNode nd).childNeg := by
                          unfold bsp3dCompNode; split <;> rfl
                        have hEqCp : BitVec.ofNat 64 nd.childPos =
                            BitVec.ofNat 64 (bsp3dCompNode nd).childPos := by
                          unfold bsp3dCompNode; split <;> rfl
                        rw [hEqA, hEqB, hEqC, hEqD, hEqL, hEqCn, hEqCp]
                        rw [← hPtrDst] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hInvNext
                        apply wp_store64_b3 ok0
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok1
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok2
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok3
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok4
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok5
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok6
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok7
                        have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hI1]; exact n_sub_succ_lt hiLt
                          · ftactic =>
                              exact ⟨hI1.symm ▸ Nat.succ_le_of_lt hiLt, by rw [hI1]; exact hInvNext⟩
                  · intro J hJ
                    sym =>
                      fsteps
                      · ftactic =>
                          have hL1 : nd.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nd.isLeaf = 1#64)
                            rwa [hLtoN] at h
                          have hSolLe : nd.solid ≤ 1 := by
                            rcases hTreeWf.2.2 i.toNat hiLt with ⟨_, hs, _, _⟩ | ⟨h0, _⟩
                            · exact hs
                            · exact absurd (h0.symm.trans hL1) Nat.zero_ne_one
                          have hSub : 1#64 - BitVec.ofNat 64 nd.solid =
                              BitVec.ofNat 64 (1 - nd.solid) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hStoN]
                                  exact hSolLe)),
                                show (1#64 : BitVec 64).toNat = 1 from rfl, hStoN,
                                bv64_ofNat_toNat_b3
                                  (Nat.lt_of_le_of_lt (Nat.sub_le 1 nd.solid) (by decide))]
                          exact ⟨rfl, by unfold bsp3dCompNode; simp [hL1]; exact hSub⟩
                      · ftactic =>
                          have hLNe1 : nd.isLeaf ≠ 1 := fun h =>
                            (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 1#64) (by simp [h])
                          have hB : (nd.isLeaf == 1) = false := beq_false_of_ne hLNe1
                          exact ⟨rfl, by unfold bsp3dCompNode; simp [hB]; rfl⟩
          · ftactic => exact Or.inl rfl
          · ftactic => exact ⟨fun _ => ⟨hTreeWf, hCapOk⟩, fun _ => rfl⟩
          · ftactic =>
              intro _
              have hNotLt : ¬ i.toNat < (BitVec.ofNat 64 nodes.length).toNat := by assumption
              rw [hLen64] at hNotLt
              have hiEnd : i.toNat = nodes.length := Nat.le_antisymm hiLe (Nat.le_of_not_lt hNotLt)
              unfold bsp3dCompInv at hInv
              rw [hiEnd, List.take_length, List.drop_length, List.append_nil] at hInv
              rcases hInv with ⟨rfl, hIn⟩ | ⟨hOut, _⟩
              · exact Or.inl ⟨rfl, hIn⟩
              · exact Or.inr hOut
          · ftactic => intro h; exact False.elim (h rfl)

#assert_std3 brep_bsp3d_complement_wp

/-! ## 6. `brep_bsp3d_prune_inplace_wp` (`5`) -/

private theorem bv64_ofInt_eq_neg_iff_b3 {a b : Int}
    (ha : bsp3dInI64Range a) (hb : -bsp3dPlaneDBound ≤ b ∧ b ≤ bsp3dPlaneDBound) :
    BitVec.ofInt 64 a = 0#64 - BitVec.ofInt 64 b ↔ a = -b := by
  have hnbR : bsp3dInI64Range (-b) :=
    ⟨Int.le_trans (by decide : -(2 ^ 63 : Int) ≤ -bsp3dPlaneDBound) (Int.neg_le_neg hb.2),
     Int.lt_of_le_of_lt (Int.neg_neg bsp3dPlaneDBound ▸ Int.neg_le_neg hb.1)
       (by decide : bsp3dPlaneDBound < 2 ^ 63)⟩
  rw [bv64_zero_sub_ofInt_b3, bv64_ofInt_eq_iff_b3 ha hnbR]

private theorem bv64_xor_eq_zero_iff_b3 (x y : BitVec 64) :
    (x ^^^ y) = 0#64 ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq; intro k hk
    have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at h1
    cases hx : x[k]'hk <;> cases hy : y[k]'hk <;> simp_all
  · intro h; subst h; simp

private theorem bv64_xor4_eq_zero_iff_b3 (a1 b1 a2 b2 a3 b3 a4 b4 : BitVec 64) :
    (((a1 ^^^ b1) ||| (a2 ^^^ b2)) ||| ((a3 ^^^ b3) ||| (a4 ^^^ b4))) = 0#64 ↔
      a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  rw [bv64_or_eq_zero_iff_b3, bv64_or_eq_zero_iff_b3, bv64_or_eq_zero_iff_b3,
      bv64_xor_eq_zero_iff_b3, bv64_xor_eq_zero_iff_b3,
      bv64_xor_eq_zero_iff_b3, bv64_xor_eq_zero_iff_b3, and_assoc]

private theorem planeSame_iff_xor4 {p q : Plane3D}
    (ha : bsp3dInI64Range p.a) (hb : bsp3dInI64Range p.b)
    (hc : bsp3dInI64Range p.c) (hd : bsp3dInI64Range p.d)
    (qa : bsp3dInI64Range q.a) (qb : bsp3dInI64Range q.b)
    (qc : bsp3dInI64Range q.c) (qd : bsp3dInI64Range q.d) :
    planeSame p q = true ↔
      (((BitVec.ofInt 64 p.a ^^^ BitVec.ofInt 64 q.a) |||
        (BitVec.ofInt 64 p.b ^^^ BitVec.ofInt 64 q.b)) |||
       ((BitVec.ofInt 64 p.c ^^^ BitVec.ofInt 64 q.c) |||
        (BitVec.ofInt 64 p.d ^^^ BitVec.ofInt 64 q.d))) = 0#64 := by
  rw [bv64_xor4_eq_zero_iff_b3, bv64_ofInt_eq_iff_b3 ha qa, bv64_ofInt_eq_iff_b3 hb qb,
      bv64_ofInt_eq_iff_b3 hc qc, bv64_ofInt_eq_iff_b3 hd qd]
  unfold planeSame
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem planeOpp_iff_xor4 {p q : Plane3D}
    (ha : bsp3dInI64Range p.a) (hb : bsp3dInI64Range p.b)
    (hc : bsp3dInI64Range p.c) (hd : bsp3dInI64Range p.d)
    (qa : -bsp3dPlaneDBound ≤ q.a ∧ q.a ≤ bsp3dPlaneDBound)
    (qb : -bsp3dPlaneDBound ≤ q.b ∧ q.b ≤ bsp3dPlaneDBound)
    (qc : -bsp3dPlaneDBound ≤ q.c ∧ q.c ≤ bsp3dPlaneDBound)
    (qd : -bsp3dPlaneDBound ≤ q.d ∧ q.d ≤ bsp3dPlaneDBound) :
    planeOpp p q = true ↔
      (((BitVec.ofInt 64 p.a ^^^ (0#64 - BitVec.ofInt 64 q.a)) |||
        (BitVec.ofInt 64 p.b ^^^ (0#64 - BitVec.ofInt 64 q.b))) |||
       ((BitVec.ofInt 64 p.c ^^^ (0#64 - BitVec.ofInt 64 q.c)) |||
        (BitVec.ofInt 64 p.d ^^^ (0#64 - BitVec.ofInt 64 q.d)))) = 0#64 := by
  rw [bv64_xor4_eq_zero_iff_b3, bv64_ofInt_eq_neg_iff_b3 ha qa, bv64_ofInt_eq_neg_iff_b3 hb qb,
      bv64_ofInt_eq_neg_iff_b3 hc qc, bv64_ofInt_eq_neg_iff_b3 hd qd]
  unfold planeOpp
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem bsp3dPruneStep_store_eq {cur : List Bsp3DNodeModel}
    {idx : Nat} (hi : idx < cur.length)
    (hL0 : (cur[idx]'hi).isLeaf = 0)
    (cn cp : Nat) (hcn : idx < cn ∧ cn < cur.length) (hcp : idx < cp ∧ cp < cur.length)
    (hCnEq : cn =
      let nd := cur[idx]'hi
      let nNeg := cur.getD nd.childNeg default
      if nNeg.isLeaf == 0 then
        if planeSame nNeg.plane nd.plane then nNeg.childNeg
        else if planeOpp nNeg.plane nd.plane then nNeg.childPos
        else nd.childNeg
      else nd.childNeg)
    (hCpEq : cp =
      let nd := cur[idx]'hi
      let nPos := cur.getD nd.childPos default
      if nPos.isLeaf == 0 then
        if planeSame nPos.plane nd.plane then nPos.childPos
        else if planeOpp nPos.plane nd.plane then nPos.childNeg
        else nd.childPos
      else nd.childPos) :
    bsp3dPruneStep cur idx =
      let nd := cur[idx]'hi
      let fn := cur[cn]'hcn.2
      let fp := cur[cp]'hcp.2
      if fn.isLeaf == 1 && fp.isLeaf == 1 && fn.solid == fp.solid then
        cur.set idx (Bsp3DNodeModel.mk 0 0 0 0 1 fn.solid 0 0)
      else
        cur.set idx (Bsp3DNodeModel.mk nd.a nd.b nd.c nd.d nd.isLeaf nd.solid cn cp) := by
  unfold bsp3dPruneStep
  have hGetI : cur.getD idx default = cur[idx]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hGetI]
  simp only [hL0, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hGetN : cur.getD cn default = cur[cn]'hcn.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcn.2]; rfl
  have hGetP : cur.getD cp default = cur[cp]'hcp.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcp.2]; rfl
  simp only [← hCnEq, ← hCpEq, hGetN, hGetP]
  split <;> rfl

private theorem bsp3dPrune_cn1_bounds {cur : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf cur)
    {idx : Nat} (hi : idx < cur.length)
    (hGt : idx < (cur[idx]'hi).childNeg) (hLt : (cur[idx]'hi).childNeg < cur.length) :
    let nd := cur[idx]'hi
    let cn1 :=
      let nNeg := cur.getD nd.childNeg default
      if nNeg.isLeaf == 0 then
        if planeSame nNeg.plane nd.plane then nNeg.childNeg
        else if planeOpp nNeg.plane nd.plane then nNeg.childPos
        else nd.childNeg
      else nd.childNeg
    idx < cn1 ∧ cn1 < cur.length := by
  dsimp only
  rw [show cur.getD (cur[idx]'hi).childNeg default = cur[(cur[idx]'hi).childNeg]'hLt by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]; rfl]
  rcases hwf.2.2 (cur[idx]'hi).childNeg hLt with ⟨hLn, _⟩ |
      ⟨hLn, _, hGt1, hLt1, hGt2, hLt2, _⟩
  · simp only [hLn, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hGt, hLt⟩
  · simp only [hLn, beq_self_eq_true, ↓reduceIte]
    split
    · exact ⟨Nat.lt_trans hGt hGt1, hLt1⟩
    · split
      · exact ⟨Nat.lt_trans hGt hGt2, hLt2⟩
      · exact ⟨hGt, hLt⟩

private theorem bsp3dPrune_cp1_bounds {cur : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf cur)
    {idx : Nat} (hi : idx < cur.length)
    (hGt : idx < (cur[idx]'hi).childPos) (hLt : (cur[idx]'hi).childPos < cur.length) :
    let nd := cur[idx]'hi
    let cp1 :=
      let nPos := cur.getD nd.childPos default
      if nPos.isLeaf == 0 then
        if planeSame nPos.plane nd.plane then nPos.childPos
        else if planeOpp nPos.plane nd.plane then nPos.childNeg
        else nd.childPos
      else nd.childPos
    idx < cp1 ∧ cp1 < cur.length := by
  dsimp only
  rw [show cur.getD (cur[idx]'hi).childPos default = cur[(cur[idx]'hi).childPos]'hLt by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]; rfl]
  rcases hwf.2.2 (cur[idx]'hi).childPos hLt with ⟨hLp, _⟩ |
      ⟨hLp, _, hGt1, hLt1, hGt2, hLt2, _⟩
  · simp only [hLp, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hGt, hLt⟩
  · simp only [hLp, beq_self_eq_true, ↓reduceIte]
    split
    · exact ⟨Nat.lt_trans hGt hGt2, hLt2⟩
    · split
      · exact ⟨Nat.lt_trans hGt hGt1, hLt1⟩
      · exact ⟨hGt, hLt⟩

private theorem planeBounded_to_dBounds {pl : Plane3D} (h : pl.Bounded) :
    (-bsp3dPlaneDBound ≤ pl.a ∧ pl.a ≤ bsp3dPlaneDBound) ∧
    (-bsp3dPlaneDBound ≤ pl.b ∧ pl.b ≤ bsp3dPlaneDBound) ∧
    (-bsp3dPlaneDBound ≤ pl.c ∧ pl.c ≤ bsp3dPlaneDBound) ∧
    (-bsp3dPlaneDBound ≤ pl.d ∧ pl.d ≤ bsp3dPlaneDBound) := by
  rcases h with ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, _⟩
  have hC1 : -bsp3dPlaneDBound ≤ -bsp3dCoordBound := by decide
  have hC2 : bsp3dCoordBound ≤ bsp3dPlaneDBound := by decide
  exact ⟨⟨Int.le_trans hC1 ha1, Int.le_trans ha2 hC2⟩,
    ⟨Int.le_trans hC1 hb1, Int.le_trans hb2 hC2⟩,
    ⟨Int.le_trans hC1 hc1, Int.le_trans hc2 hC2⟩, ⟨hd1, hd2⟩⟩

private theorem planeSame_false_of_xor4_ne {p q : Plane3D}
    (pa : bsp3dInI64Range p.a) (pb : bsp3dInI64Range p.b)
    (pc : bsp3dInI64Range p.c) (pd : bsp3dInI64Range p.d)
    (qa : bsp3dInI64Range q.a) (qb : bsp3dInI64Range q.b)
    (qc : bsp3dInI64Range q.c) (qd : bsp3dInI64Range q.d)
    (hne : (((BitVec.ofInt 64 p.a ^^^ BitVec.ofInt 64 q.a) |||
             (BitVec.ofInt 64 p.b ^^^ BitVec.ofInt 64 q.b)) |||
            ((BitVec.ofInt 64 p.c ^^^ BitVec.ofInt 64 q.c) |||
             (BitVec.ofInt 64 p.d ^^^ BitVec.ofInt 64 q.d))) ≠ 0#64) :
    planeSame p q = false :=
  Bool.eq_false_iff.mpr fun ht => hne ((planeSame_iff_xor4 pa pb pc pd qa qb qc qd).mp ht)

private theorem planeOpp_false_of_xor4_ne {p q : Plane3D}
    (pa : bsp3dInI64Range p.a) (pb : bsp3dInI64Range p.b)
    (pc : bsp3dInI64Range p.c) (pd : bsp3dInI64Range p.d)
    (qa : -bsp3dPlaneDBound ≤ q.a ∧ q.a ≤ bsp3dPlaneDBound)
    (qb : -bsp3dPlaneDBound ≤ q.b ∧ q.b ≤ bsp3dPlaneDBound)
    (qc : -bsp3dPlaneDBound ≤ q.c ∧ q.c ≤ bsp3dPlaneDBound)
    (qd : -bsp3dPlaneDBound ≤ q.d ∧ q.d ≤ bsp3dPlaneDBound)
    (hne : (((BitVec.ofInt 64 p.a ^^^ (0#64 - BitVec.ofInt 64 q.a)) |||
             (BitVec.ofInt 64 p.b ^^^ (0#64 - BitVec.ofInt 64 q.b))) |||
            ((BitVec.ofInt 64 p.c ^^^ (0#64 - BitVec.ofInt 64 q.c)) |||
             (BitVec.ofInt 64 p.d ^^^ (0#64 - BitVec.ofInt 64 q.d)))) ≠ 0#64) :
    planeOpp p q = false :=
  Bool.eq_false_iff.mpr fun ht => hne ((planeOpp_iff_xor4 pa pb pc pd qa qb qc qd).mp ht)

private theorem bsp3dNodeAt_sep_to_slot {p : BitVec 64} {nd : Bsp3DNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DNodeAt p nd ⋆ R) m) :
    (Bsp3DNodeSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, bsp3dNodeAt_to_slot hA, hB⟩

private theorem bsp3dNodeSlot_store_leaf {p : BitVec 64} {sol : Nat} (hSol : sol < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DNodeSlot p ⋆ R) m) :
    let ndCol : Bsp3DNodeModel :=
      { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := sol, childNeg := 0, childPos := 0 }
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) 1#64
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 sol)
    let m7 := storeMem m6 i64 (p + 48#64) 0#64
    let m8 := storeMem m7 i64 (p + 56#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DNodeAt p ndCol ⋆ R) m8 := by
  exact bsp3dNodeSlot_store
    { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := sol, childNeg := 0, childPos := 0 }
    bsp3dInI64Range_zero bsp3dInI64Range_zero bsp3dInI64Range_zero bsp3dInI64Range_zero
    (by dsimp only; decide) hSol (by dsimp only; decide) (by dsimp only; decide) hm

private theorem bv64_eq1_nat_b3 {n : Nat} (hn : n < 2 ^ 64)
    (h : BitVec.ofNat 64 n = 1#64) : n = 1 := by
  have h1 := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_b3 hn] at h1

private theorem bv64_ne_ofNat_b3 {a b : Nat} (h : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) : a ≠ b :=
  fun hab => h (by rw [hab])

private theorem bv64_ne1_nat_b3 {a : Nat} (h : BitVec.ofNat 64 a ≠ 1#64) : a ≠ 1 :=
  fun ha => h (by simp [ha])

private theorem bv64_ne0_nat_b3 {a : Nat} (h : BitVec.ofNat 64 a ≠ 0#64) : a ≠ 0 :=
  fun ha => h (by simp [ha])

#assert_std3 wp_load64_b3
#assert_std3 wp_store64_b3
#assert_std3 bv64_ofNat_toNat_b3
#assert_std3 bv64_add1_toNat_b3
#assert_std3 bv64_mul64_b3
#assert_std3 bv64_mul32_b3
#assert_std3 bv64_ofInt_toInt_b3
#assert_std3 bv64_toInt_inRange_b3
#assert_std3 bv64_ofInt_eq_iff_b3
#assert_std3 bv64_ofInt_eq_zero_iff_b3
#assert_std3 bv64_ofInt_slt_true_iff_b3
#assert_std3 bv64_ofInt_slt_false_iff_b3
#assert_std3 bv64_ofInt_mul_b3
#assert_std3 bv64_ofInt_add_b3
#assert_std3 bv64_coord_ok_b3
#assert_std3 bv64_coord_fail_b3
#assert_std3 bv64_planeD_ok_b3
#assert_std3 bv64_planeD_fail_b3
#assert_std3 bv64_or3_eq_zero_iff_b3
#assert_std3 fail6_iff_b3
#assert_std3 nodeRoArr_at_bv
#assert_std3 array64_eight_eq_b3
#assert_std3 array64_four_eq_b3
#assert_std3 bsp3dNodeSlot_store
#assert_std3 bsp3dNodeAt_store_children
#assert_std3 bsp3dNodeArrayAt_append
#assert_std3 bsp3dNodeArrayAt_split
#assert_std3 bsp3dNodeArrayAt_set
#assert_std3 bsp3dNodeArrayAt_roAt
#assert_std3 bsp3dNodeArrayAt_to_roArray
#assert_std3 bsp3dNodeRoArrayAt_frame
#assert_std3 bsp3dNodeSlots_split_head
#assert_std3 bsp3dNodeArrayAt_snoc

public theorem brep_bsp3d_prune_inplace_wp (Γ : Env) :
    ∀ xs m Q X, brepBsp3DPruneInplaceSpec xs m Q X →
      Func.wp Γ brep_bsp3d_prune_inplace.body xs m Q X := by
  dsimp [brep_bsp3d_prune_inplace]
  rintro ⟨nodesPtr, nBv, ⟨⟩⟩ m Q X ⟨nodes, R, rfl, hCase, hm0, hQ⟩
  dsimp only [Func.wp, brep_bsp3d_prune_inplace_body]
  by_cases hEmp : nodes = []
  · subst hEmp
    sym =>
      fsteps_nogrp
      · ftactic => intro _; rfl
      · ftactic => intro h; have := h.1; simp at this
  have hTreeWf : Bsp3DFlatWf nodes := hCase.resolve_left hEmp
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hLenPos := hTreeWf.1; have hLenLe := hTreeWf.2.1
  have hLen64 := bv64_ofNat_toNat_b3 (lt64_of_le_max hLenLe)
  have hNotEmp : nodes.isEmpty = false := by cases nodes <;> simp at hLenPos ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (rem, ()) ml =>
          rem.toNat ≤ nodes.length ∧
          ∃ (cur : List Bsp3DNodeModel), cur.length = nodes.length ∧ Bsp3DFlatWf cur ∧
            bsp3dPruneDown cur rem.toNat = bsp3dPruneNodes nodes ∧
            (Bsp3DNodeArrayAt nodesPtr cur ⋆ R) ml)
        (μ := fun (rem, ()) => rem.toNat)
      · fjump
        exact ⟨Nat.le_of_eq hLen64, nodes, rfl, hTreeWf, by rw [hLen64]; rfl, hm0⟩
      · rename_i ml ih hRemLe cur hCurLen hCurWf hDownEq hCurM
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hRemPos : 0 < rem.toNat := by rw [← h0N]; assumption
              have hIdxNat : (rem - (1 : BitVec 64)).toNat = rem.toNat - 1 :=
                bv_sub1_toNat hRemPos
              let idx : Nat := rem.toNat - 1
              have hiLt : idx < cur.length := hCurLen.symm ▸ n_pred_lt hRemPos hRemLe
              have hRemSucc : rem.toNat = idx + 1 := (Nat.sub_add_cancel hRemPos).symm
              have hNextDown : bsp3dPruneDown (bsp3dPruneStep cur idx) idx =
                  bsp3dPruneNodes nodes := by
                rw [← hDownEq, hRemSucc]; rfl
              have ⟨hStLen, hStWf⟩ := bsp3dPruneStep_wf hCurWf idx
              have hCurRo := bsp3dNodeArrayAt_roAt hCurM hiLt
              let nd := cur[idx]'hiLt
              rcases hCurRo with ⟨haR, hbR, hcR, hdR, hL64, _, hCn64, hCp64,
                la, lb, lc, ld, lL, _, lCn, lCp⟩
              have hPtrI : nodesPtr + (rem - (1 : BitVec 64)) * (64 : BitVec 64) =
                  nodesPtr + BitVec.ofNat 64 (64 * idx) := by
                rw [bv64_mul64_b3, hIdxNat]
              rw [← hPtrI] at la lb lc ld lL lCn lCp
              have hLtoN := bv64_ofNat_toNat_b3 hL64
              have hCntoN := bv64_ofNat_toNat_b3 hCn64
              have hCptoN := bv64_ofNat_toNat_b3 hCp64
              apply wp_join_group (ts := [])
                (P := fun () ml' => (Bsp3DNodeArrayAt nodesPtr (bsp3dPruneStep cur idx) ⋆ R) ml')
              · rintro _Jend ⟨⟩ ml' hNextM
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hIdxNat]; exact Nat.sub_lt hRemPos Nat.zero_lt_one
                  · ftactic =>
                      exact ⟨hIdxNat.symm ▸ Nat.le_trans (Nat.sub_le _ _) hRemLe,
                        bsp3dPruneStep cur idx, hStLen.trans hCurLen, hStWf,
                        by rw [hIdxNat]; exact hNextDown, hNextM⟩
              · intro Jend hJend
                sym =>
                  fsteps_nogrp
                  ftactic => apply wp_load64_b3 lL
                  fsteps_nogrp
                  · ftactic =>
                      have hL0 : nd.isLeaf = 0 := bv64_eq0_nat_b3 hL64 (by assumption)
                      have hIntWf : nd.solid = 0 ∧
                          idx < nd.childNeg ∧ nd.childNeg < cur.length ∧
                          idx < nd.childPos ∧ nd.childPos < cur.length ∧
                          nd.plane.Bounded := by
                        rcases hCurWf.2.2 idx hiLt with ⟨h1, _⟩ | ⟨_, hRest⟩
                        · exact absurd (hL0.symm.trans h1) Nat.zero_ne_one
                        · exact hRest
                      obtain ⟨hPaD, hPbD, hPcD, hPdD⟩ :=
                        planeBounded_to_dBounds hIntWf.2.2.2.2.2
                      sym =>
                        ftactic => apply wp_load64_b3 la
                        fsteps_nogrp
                        ftactic => apply wp_load64_b3 lb
                        fsteps_nogrp
                        ftactic => apply wp_load64_b3 lc
                        fsteps_nogrp
                        ftactic => apply wp_load64_b3 ld
                        fsteps_nogrp
                        ftactic => apply wp_load64_b3 lCn
                        fsteps_nogrp
                        ftactic => apply wp_load64_b3 lCp
                        fsteps_nogrp
                        ftactic =>
                          obtain ⟨cn1, hCn1Def⟩ : ∃ cn1 : Nat, cn1 =
                              (let nNeg := cur.getD nd.childNeg default
                               if nNeg.isLeaf == 0 then
                                 if planeSame nNeg.plane nd.plane then nNeg.childNeg
                                 else if planeOpp nNeg.plane nd.plane then nNeg.childPos
                                 else nd.childNeg
                               else nd.childNeg) := ⟨_, rfl⟩
                          obtain ⟨cp1, hCp1Def⟩ : ∃ cp1 : Nat, cp1 =
                              (let nPos := cur.getD nd.childPos default
                               if nPos.isLeaf == 0 then
                                 if planeSame nPos.plane nd.plane then nPos.childPos
                                 else if planeOpp nPos.plane nd.plane then nPos.childNeg
                                 else nd.childPos
                               else nd.childPos) := ⟨_, rfl⟩
                          have hCn1Bnd : idx < cn1 ∧ cn1 < cur.length :=
                            hCn1Def.symm ▸ bsp3dPrune_cn1_bounds hCurWf hiLt hIntWf.2.1 hIntWf.2.2.1
                          have hCp1Bnd : idx < cp1 ∧ cp1 < cur.length :=
                            hCp1Def.symm ▸
                              bsp3dPrune_cp1_bounds hCurWf hiLt hIntWf.2.2.2.1 hIntWf.2.2.2.2.1
                          apply wp_join_group (ts := [i64])
                            (P := fun (cnV, ()) m1 => ml = m1 ∧ cnV = BitVec.ofNat 64 cn1)
                          · rintro _Jcn ⟨cnV, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_join_group (ts := [i64])
                                  (P := fun (cpV, ()) m2 => ml = m2 ∧ cpV = BitVec.ofNat 64 cp1)
                                · rintro _Jcp ⟨cpV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                                  have hFnRo := bsp3dNodeArrayAt_roAt hCurM hCn1Bnd.2
                                  have hFpRo := bsp3dNodeArrayAt_roAt hCurM hCp1Bnd.2
                                  let fn := cur[cn1]'hCn1Bnd.2; let fp := cur[cp1]'hCp1Bnd.2
                                  rcases hFnRo with ⟨_, _, _, _, hFnL64, hFnS64, _, _,
                                    _, _, _, _, lFnL, lFnS, _, _⟩
                                  rcases hFpRo with ⟨_, _, _, _, hFpL64, hFpS64, _, _,
                                    _, _, _, _, lFpL, lFpS, _, _⟩
                                  have hCurLt64 := hCurLen.symm ▸ lt64_of_le_max hLenLe
                                  have hCn1Lt64 := Nat.lt_trans hCn1Bnd.2 hCurLt64
                                  have hCp1Lt64 := Nat.lt_trans hCp1Bnd.2 hCurLt64
                                  have hPtrFn : nodesPtr + BitVec.ofNat 64 cn1 * (64 : BitVec 64) =
                                      nodesPtr + BitVec.ofNat 64 (64 * cn1) := by
                                    rw [bv64_mul64_b3, bv64_ofNat_toNat_b3 hCn1Lt64]
                                  have hPtrFp : nodesPtr + BitVec.ofNat 64 cp1 * (64 : BitVec 64) =
                                      nodesPtr + BitVec.ofNat 64 (64 * cp1) := by
                                    rw [bv64_mul64_b3, bv64_ofNat_toNat_b3 hCp1Lt64]
                                  rw [← hPtrFn] at lFnL lFnS; rw [← hPtrFp] at lFpL lFpS
                                  have hFnStoN := bv64_ofNat_toNat_b3 hFnS64
                                  have hFpStoN := bv64_ofNat_toNat_b3 hFpS64
                                  have hStepEq := bsp3dPruneStep_store_eq hiLt hL0
                                    cn1 cp1 hCn1Bnd hCp1Bnd hCn1Def hCp1Def
                                  let pNxt := nodesPtr + BitVec.ofNat 64 (64 * (idx + 1))
                                  have hCurSp : (Bsp3DNodeAt
                                      (nodesPtr + BitVec.ofNat 64 (64 * idx)) nd ⋆
                                      (Bsp3DNodeArrayAt nodesPtr (cur.take idx) ⋆
                                       Bsp3DNodeArrayAt pNxt (cur.drop (idx + 1)) ⋆ R)) ml := by
                                    rw [bsp3dNodeArrayAt_split (p := nodesPtr) cur hiLt] at hCurM
                                    fperm hCurM
                                  let ndKeep : Bsp3DNodeModel :=
                                    { nd with childNeg := cn1, childPos := cp1 }
                                  obtain ⟨okK6, okK7, hmK2⟩ := bsp3dNodeAt_store_children cn1 cp1
                                    hCn1Lt64 hCp1Lt64 hCurSp
                                  rw [← hPtrI] at okK6 okK7 hmK2
                                  clear hCurLt64 hCn1Lt64 hCp1Lt64 hTreeWf hLenPos hLenLe hLen64
                                    hNotEmp h0N ih hRemLe hCurLen hCurWf hDownEq hCurM hRemPos
                                    hIdxNat hRemSucc hNextDown hStLen hStWf haR hbR hcR hdR hL64
                                    hCn64 hCp64 la lb lc ld lL lCn lCp hLtoN hCntoN hCptoN hL0
                                    hIntWf hPaD hPbD hPcD hPdD hCn1Def hCp1Def hFpS64 hPtrFn hPtrFp
                                  sym =>
                                    fsteps
                                    ftactic => apply wp_load64_b3 lFnL
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hFnL1 := bv64_eq1_nat_b3 hFnL64 (by assumption)
                                        sym =>
                                          ftactic => apply wp_load64_b3 lFpL
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hFpL1 := bv64_eq1_nat_b3 hFpL64 (by assumption)
                                              sym =>
                                                ftactic => apply wp_load64_b3 lFnS
                                                fsteps_nogrp
                                                ftactic => apply wp_load64_b3 lFpS
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hSolEq : fn.solid = fp.solid := by
                                                      have h := congrArg BitVec.toNat (by assumption
                                                        : BitVec.ofNat 64 fn.solid =
                                                          BitVec.ofNat 64 fp.solid)
                                                      rwa [hFnStoN, hFpStoN] at h
                                                    sym =>
                                                      ftactic => apply wp_load64_b3 lFnS
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        let ndCol : Bsp3DNodeModel :=
                                                          ⟨0, 0, 0, 0, 1, fn.solid, 0, 0⟩
                                                        obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6,
                                                            ok7, hm8⟩ := bsp3dNodeSlot_store_leaf
                                                          hFnS64 (bsp3dNodeAt_sep_to_slot hCurSp)
                                                        have hCurEq : bsp3dPruneStep cur idx =
                                                            cur.set idx ndCol := by
                                                          rw [hStepEq]; simp [hFnL1, hFpL1, hSolEq,
                                                            fn, fp, ndCol]
                                                        rw [← hPtrI] at ok0 ok1 ok2 ok3 ok4 ok5
                                                        rw [← hPtrI] at ok6 ok7 hm8
                                                        sym =>
                                                          ftactic => apply wp_store64_b3 ok0
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok1
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok2
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok3
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok4
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok5
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok6
                                                          fsteps_nogrp
                                                          ftactic => apply wp_store64_b3 ok7
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rw [hCurEq,
                                                                bsp3dNodeArrayAt_set cur hiLt ndCol,
                                                                ← hPtrI]; fperm hm8
                                                · ftactic =>
                                                    have hB := beq_false_of_ne
                                                      (bv64_ne_ofNat_b3 (by assumption))
                                                    have hCurEq : bsp3dPruneStep cur idx =
                                                        cur.set idx ndKeep := by
                                                      rw [hStepEq]; simp [hB, nd, ndKeep]
                                                    sym =>
                                                      ftactic => apply wp_store64_b3 okK6
                                                      fsteps_nogrp
                                                      ftactic => apply wp_store64_b3 okK7
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rw [hCurEq, bsp3dNodeArrayAt_set cur hiLt
                                                          ndKeep, ← hPtrI]; fperm hmK2
                                          · ftactic =>
                                              have hB := beq_false_of_ne
                                                (bv64_ne1_nat_b3 (by assumption))
                                              have hCurEq : bsp3dPruneStep cur idx =
                                                  cur.set idx ndKeep := by
                                                rw [hStepEq]; simp [hB, nd, ndKeep]
                                              sym =>
                                                ftactic => apply wp_store64_b3 okK6
                                                fsteps_nogrp
                                                ftactic => apply wp_store64_b3 okK7
                                                fsteps_nogrp
                                                ftactic =>
                                                  rw [hCurEq, bsp3dNodeArrayAt_set cur hiLt ndKeep,
                                                      ← hPtrI]; fperm hmK2
                                    · ftactic =>
                                        have hB := beq_false_of_ne
                                          (bv64_ne1_nat_b3 (by assumption))
                                        have hCurEq : bsp3dPruneStep cur idx =
                                            cur.set idx ndKeep := by
                                          rw [hStepEq]; simp [hB, nd, ndKeep]
                                        sym =>
                                          ftactic => apply wp_store64_b3 okK6
                                          fsteps_nogrp
                                          ftactic => apply wp_store64_b3 okK7
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [hCurEq, bsp3dNodeArrayAt_set cur hiLt ndKeep,
                                                ← hPtrI]; fperm hmK2
                                · intro Jcp hJcp
                                  have hCpRo := bsp3dNodeArrayAt_roAt hCurM hIntWf.2.2.2.2.1
                                  let qnd := cur[nd.childPos]'hIntWf.2.2.2.2.1
                                  rcases hCpRo with ⟨qaR, qbR, qcR, qdR, qL64, _, qCn64, qCp64,
                                    lqa, lqb, lqc, lqd, lqL, _, lqCn, lqCp⟩
                                  have hPtrQ : nodesPtr + BitVec.ofNat 64 nd.childPos *
                                      (64 : BitVec 64) =
                                      nodesPtr + BitVec.ofNat 64 (64 * nd.childPos) := by
                                    rw [bv64_mul64_b3, hCptoN]
                                  rw [← hPtrQ] at lqa lqb lqc lqd lqL lqCn lqCp
                                  have hGetQ : cur.getD nd.childPos default = qnd := by
                                    rw [List.getD_eq_getElem?_getD,
                                        List.getElem?_eq_getElem hIntWf.2.2.2.2.1]; rfl
                                  clear hTreeWf hLenPos hLenLe hLen64 hNotEmp h0N ih hRemLe
                                    hCurLen hCurWf hDownEq hCurM hRemPos hIdxNat hRemSucc hNextDown
                                    hStLen hStWf hL64 hCn64 hCp64 la lb lc ld lL lCn lCp hLtoN
                                    hCntoN hCptoN hL0 hCn1Def hCn1Bnd hCp1Bnd qCn64 qCp64 hPtrQ
                                  sym =>
                                    ftactic => apply wp_load64_b3 lqL
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hqL0 : qnd.isLeaf = 0 :=
                                          bv64_eq0_nat_b3 qL64 (by assumption)
                                        sym =>
                                          ftactic => apply wp_load64_b3 lqa
                                          fsteps_nogrp
                                          ftactic => apply wp_load64_b3 lqb
                                          fsteps_nogrp
                                          ftactic => apply wp_load64_b3 lqc
                                          fsteps_nogrp
                                          ftactic => apply wp_load64_b3 lqd
                                          fsteps
                                          · ftactic =>
                                              have hSame := (planeSame_iff_xor4 (p := qnd.plane)
                                                (q := nd.plane) qaR qbR qcR qdR haR hbR hcR hdR).mpr
                                                (by assumption)
                                              sym =>
                                                ftactic => apply wp_load64_b3 lqCp
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact ⟨rfl, by rw [hCp1Def, hGetQ]
                                                                 simp [hqL0, hSame]; rfl⟩
                                          · ftactic =>
                                              rename_i hSameNe
                                              have hNS := planeSame_false_of_xor4_ne
                                                (p := qnd.plane) (q := nd.plane) qaR qbR qcR qdR
                                                haR hbR hcR hdR hSameNe
                                              have hOpp := (planeOpp_iff_xor4 (p := qnd.plane)
                                                (q := nd.plane) qaR qbR qcR qdR hPaD hPbD hPcD
                                                hPdD).mpr (by assumption)
                                              sym =>
                                                ftactic => apply wp_load64_b3 lqCn
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact ⟨rfl, by rw [hCp1Def, hGetQ]
                                                                 simp [hqL0, hNS, hOpp]; rfl⟩
                                          · ftactic =>
                                              rename_i hSameNe
                                              have hNS := planeSame_false_of_xor4_ne
                                                (p := qnd.plane) (q := nd.plane) qaR qbR qcR qdR
                                                haR hbR hcR hdR hSameNe
                                              have hNO := planeOpp_false_of_xor4_ne (p := qnd.plane)
                                                (q := nd.plane) qaR qbR qcR qdR hPaD hPbD hPcD hPdD
                                                (by assumption)
                                              exact ⟨rfl, by rw [hCp1Def, hGetQ]
                                                             simp [hqL0, hNS, hNO]; rfl⟩
                                    · ftactic =>
                                        have hqNe0 : qnd.isLeaf ≠ 0 :=
                                          bv64_ne0_nat_b3 (by assumption)
                                        exact ⟨rfl, by rw [hCp1Def, hGetQ]; simp [hqNe0]; rfl⟩
                          · intro Jcn hJcn
                            have hCnRo := bsp3dNodeArrayAt_roAt hCurM hIntWf.2.2.1
                            let nnd := cur[nd.childNeg]'hIntWf.2.2.1
                            rcases hCnRo with ⟨naR, nbR, ncR, ndR, nL64, _, nCn64, nCp64,
                              lna, lnb, lnc, lnd, lnL, _, lnCn, lnCp⟩
                            have hPtrN : nodesPtr + BitVec.ofNat 64 nd.childNeg * (64 : BitVec 64) =
                                nodesPtr + BitVec.ofNat 64 (64 * nd.childNeg) := by
                              rw [bv64_mul64_b3, hCntoN]
                            rw [← hPtrN] at lna lnb lnc lnd lnL lnCn lnCp
                            have hGetN : cur.getD nd.childNeg default = nnd := by
                              rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem hIntWf.2.2.1]; rfl
                            clear hTreeWf hLenPos hLenLe hLen64 hNotEmp h0N ih hRemLe hCurLen
                              hCurWf hDownEq hCurM hRemPos hIdxNat hRemSucc hNextDown hStLen hStWf
                              hL64 hCn64 hCp64 la lb lc ld lL lCn lCp hLtoN hCntoN hCptoN hL0
                              hCp1Def hCn1Bnd hCp1Bnd nCn64 nCp64 hPtrN
                            sym =>
                              ftactic => apply wp_load64_b3 lnL
                              fsteps_nogrp
                              · ftactic =>
                                  have hnL0 : nnd.isLeaf = 0 :=
                                    bv64_eq0_nat_b3 nL64 (by assumption)
                                  sym =>
                                    ftactic => apply wp_load64_b3 lna
                                    fsteps_nogrp
                                    ftactic => apply wp_load64_b3 lnb
                                    fsteps_nogrp
                                    ftactic => apply wp_load64_b3 lnc
                                    fsteps_nogrp
                                    ftactic => apply wp_load64_b3 lnd
                                    fsteps
                                    · ftactic =>
                                        have hSame := (planeSame_iff_xor4 (p := nnd.plane)
                                          (q := nd.plane) naR nbR ncR ndR haR hbR hcR hdR).mpr
                                          (by assumption)
                                        sym =>
                                          ftactic => apply wp_load64_b3 lnCn
                                          fsteps_nogrp
                                          ftactic =>
                                            exact ⟨rfl, by rw [hCn1Def, hGetN]
                                                           simp [hnL0, hSame]; rfl⟩
                                    · ftactic =>
                                        rename_i hSameNe
                                        have hNS := planeSame_false_of_xor4_ne (p := nnd.plane)
                                          (q := nd.plane) naR nbR ncR ndR haR hbR hcR hdR hSameNe
                                        have hOpp := (planeOpp_iff_xor4 (p := nnd.plane)
                                          (q := nd.plane) naR nbR ncR ndR hPaD hPbD hPcD hPdD).mpr
                                          (by assumption)
                                        sym =>
                                          ftactic => apply wp_load64_b3 lnCp
                                          fsteps_nogrp
                                          ftactic =>
                                            exact ⟨rfl, by rw [hCn1Def, hGetN]
                                                           simp [hnL0, hNS, hOpp]; rfl⟩
                                    · ftactic =>
                                        rename_i hSameNe
                                        have hNS := planeSame_false_of_xor4_ne (p := nnd.plane)
                                          (q := nd.plane) naR nbR ncR ndR haR hbR hcR hdR hSameNe
                                        have hNO := planeOpp_false_of_xor4_ne (p := nnd.plane)
                                          (q := nd.plane) naR nbR ncR ndR hPaD hPbD hPcD hPdD
                                          (by assumption)
                                        exact ⟨rfl, by rw [hCn1Def, hGetN]
                                                       simp [hnL0, hNS, hNO]; rfl⟩
                              · ftactic =>
                                  have hnNe0 : nnd.isLeaf ≠ 0 :=
                                    bv64_ne0_nat_b3 (by assumption)
                                  exact ⟨rfl, by rw [hCn1Def, hGetN]; simp [hnNe0]; rfl⟩
                  · ftactic =>
                      have hLNe0 := bv64_ne0_nat_b3 (by assumption)
                      have hL1 : nd.isLeaf = 1 :=
                        (hCurWf.2.2 idx hiLt).elim (·.1) (fun h => absurd h.1 hLNe0)
                      have hSameCur : bsp3dPruneStep cur idx = cur := by
                        unfold bsp3dPruneStep
                        rw [show cur.getD idx default = nd by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl]
                        simp [hL1]
                      rw [hSameCur]; exact hCurM
          · ftactic =>
              have hNotPos : ¬ (0 : BitVec 64).toNat < rem.toNat := by assumption
              rw [h0N] at hNotPos
              have hRem0 : rem.toNat = 0 := Nat.eq_zero_of_not_pos hNotPos
              rw [hRem0] at hDownEq; subst hDownEq
              have h0Lt : 0 < (bsp3dPruneNodes nodes).length := hCurLen.symm ▸ hLenPos
              have hRo0 := bsp3dNodeArrayAt_roAt hCurM h0Lt
              have hL0 := hRo0.2.2.2.2.2.2.2.2.2.2.2.2.1; have hL064 := hRo0.2.2.2.2.1
              rw [← show nodesPtr + (0#64 : BitVec 64) * (64 : BitVec 64) =
                  nodesPtr + BitVec.ofNat 64 (64 * 0) by congr 1] at hL0
              have hGet0 : (bsp3dPruneNodes nodes).getD 0 default =
                  (bsp3dPruneNodes nodes)[0]'h0Lt := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0Lt]; rfl
              have hRes := hQ ml (fun h => by subst h; simp at hLenPos) (fun _ => hCurM)
              simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte] at hRes
              sym =>
                ftactic => apply wp_load64_b3 hL0
                fsteps_nogrp
                · ftactic =>
                    have hIs1 := bv64_eq1_nat_b3 hL064 (by assumption)
                    have hCnt : bsp3dPrunedCount nodes = 1 := by
                      unfold bsp3dPrunedCount; dsimp only; rw [hGet0]; simp [hIs1]
                    simpa [hCnt] using hRes
                · ftactic =>
                    have hNe1 := bv64_ne1_nat_b3 (by assumption)
                    have hCnt : bsp3dPrunedCount nodes = nodes.length := by
                      unfold bsp3dPrunedCount; dsimp only; rw [hGet0]
                      simp [beq_false_of_ne hNe1, hCurLen]
                    simpa [hCnt] using hRes

#assert_std3 brep_bsp3d_prune_inplace_wp

end LeanQbe.T.Examples.BRep.Proofs
