/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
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
# FrameCalc V2.10 Core WP Proofs for Stage V5a `NativeBRepVKernelHlr`
  (`BRep/Proofs/VKernelHlrCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `1`–`6` & `9`–`11`
of `BRep/Src/VKernelHlr.lean`:
`cmp_mul_u64`, `sign_lin2`, `check_camera`, `classify_face`, `project_pt`, `project_edge_seg`,
`emit_cyl_silh`, `emit_sphere_silh`, and `emit_cone_silh`.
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

/-! ## 1. Shared Load/Store, BitVec, Range, & Separation-Logic Helpers -/

/-- Opaque wrapper hiding a postcondition from `fsteps_nogrp` auto-application. -/
public structure VkHlrHoldQ (P : Prop) : Prop where
  val : P

public theorem vkHlr_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkHlr_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkHlr_wp_store64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := hv ▸ ⟨hok, hk⟩

public theorem vkHlr_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkHlr_bv64_ofInt_toInt {v : Int} (hv : vkHlrInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkHlr_bv64_toInt_inI64 (x : BitVec 64) : vkHlrInI64 x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩

public theorem vkHlr_bv64_ofInt_eq_iff {a b : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [vkHlr_bv64_ofInt_toInt ha, vkHlr_bv64_ofInt_toInt hb] at hi; exact hi
  · intro h; subst h; rfl

public theorem vkHlr_bv64_ofInt_eq_zero_iff {v : Int} (hv : vkHlrInI64 v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  vkHlr_bv64_ofInt_eq_iff hv (b := 0) ⟨by decide, by decide⟩

public theorem vkHlr_bv64_ofInt_slt_true_iff {a b : Int}
    (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, vkHlr_bv64_ofInt_toInt ha, vkHlr_bv64_ofInt_toInt hb]

public theorem vkHlr_bv64_ofInt_slt_false_iff {a b : Int}
    (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, vkHlr_bv64_ofInt_slt_true_iff ha hb, Int.not_lt]

public theorem vkHlr_bv64_ofInt_sle_true_iff {a b : Int}
    (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, vkHlr_bv64_ofInt_toInt ha, vkHlr_bv64_ofInt_toInt hb]

public theorem vkHlr_bv64_ofInt_sle_false_iff {a b : Int}
    (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  rw [← Bool.not_eq_true, vkHlr_bv64_ofInt_sle_true_iff ha hb, Int.not_le]

public theorem vkHlr_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkHlr_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkHlr_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, vkHlr_bv64_ofInt_add, ← Int.sub_eq_add_neg]

public theorem vkHlr_bv64_ofNat_eq_ofInt (n : Nat) :
    BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) :=
  (BitVec.ofInt_natCast 64 n).symm

public theorem vkHlr_bv64_ofInt_toNat_of_nonneg {v : Int} (h0 : 0 ≤ v) (hLt : v < 2 ^ 64) :
    (BitVec.ofInt 64 v).toNat = v.toNat := by
  have hN : v.toNat < 2 ^ 64 := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hLt)
  conv => lhs; rw [← Int.toNat_of_nonneg h0, ← vkHlr_bv64_ofNat_eq_ofInt]
  exact vkHlr_bv64_ofNat_toNat hN

private theorem vkHlr_bv64_shift_le_iff {v : Int} (hv : vkHlrInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have hB64 : B < 2 ^ 64 := Nat.lt_trans hB (by decide)
  have hBi : (B : Int) < 2 ^ 60 := Int.ofNat_lt.mpr hB
  have hB0 : (0 : Int) ≤ (B : Int) := Int.natCast_nonneg B
  have hEq : (BitVec.ofInt 64 (v + (B : Int))).toNat = ((BitVec.ofInt 64 v).toNat +
    B) % 2 ^ 64 := by
    rw [← vkHlr_bv64_ofInt_add, ← vkHlr_bv64_ofNat_eq_ofInt, BitVec.toNat_add,
      vkHlr_bv64_ofNat_toNat hB64]
  rw [← hEq]
  by_cases hw0 : 0 ≤ v + (B : Int)
  · have hwLt : v + (B : Int) < ((2 ^ 64 : Nat) : Int) :=
      Int.lt_of_lt_of_le (Int.add_lt_add hv.2 hBi) (by decide)
    have hwN : (v + (B : Int)).toNat < 2 ^ 64 :=
      Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hw0]; exact hwLt)
    have hW : BitVec.ofInt 64 (v + (B : Int)) = BitVec.ofNat 64 (v + (B : Int)).toNat := by
      rw [vkHlr_bv64_ofNat_eq_ofInt, Int.toNat_of_nonneg hw0]
    rw [hW, vkHlr_bv64_ofNat_toNat hwN, ← Int.ofNat_le, Int.toNat_of_nonneg hw0, Nat.two_mul,
      Int.natCast_add, Int.add_le_add_iff_right]
    have hGe : -(B : Int) ≤ v := by omega
    exact ⟨fun h => ⟨hGe, h⟩, fun h => h.2⟩
  · have hwNeg := Int.lt_of_not_ge hw0
    have hNotGe : ¬ (-(B : Int) ≤ v) := by omega
    have hwR : vkHlrInI64 (v + (B : Int)) :=
      ⟨Int.le_trans hv.1 (by simpa using Int.add_le_add_left hB0 v), Int.lt_trans hwNeg (by decide)⟩
    have hToI : (BitVec.ofInt 64 (v + (B : Int))).toInt < 0 := by
      rw [vkHlr_bv64_ofInt_toInt hwR]; exact hwNeg
    rw [BitVec.toInt_eq_toNat_cond] at hToI
    constructor
    · intro hLe
      have hLt64 : 2 * (BitVec.ofInt 64 (v + (B : Int))).toNat < 2 ^ 64 := by
        have h1 : 2 * (2 * B) < 2 ^ 64 := by omega
        omega
      split at hToI
      · exact absurd (Int.natCast_nonneg _) (Int.not_le_of_gt hToI)
      · rename_i hNot; exact absurd hLt64 hNot
    · exact fun h => absurd h.1 hNotGe

private theorem vkHlr_bv64_range_ok {v : Int} {B S : Nat} (hv : vkHlrInI64 v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  subst hS
  rw [vkHlr_bv64_ofNat_toNat (Nat.lt_trans hB (by decide)),
    vkHlr_bv64_ofNat_toNat (by omega : 2 * B < 2 ^ 64)] at h
  exact (vkHlr_bv64_shift_le_iff hv hB).mp (Nat.not_lt.mp h)

private theorem vkHlr_bv64_range_fail {v : Int} {B S : Nat} (hv : vkHlrInI64 v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  subst hS
  rw [vkHlr_bv64_ofNat_toNat (Nat.lt_trans hB (by decide)),
    vkHlr_bv64_ofNat_toNat (by omega : 2 * B < 2 ^ 64)] at h
  exact fun hb => Nat.not_le_of_gt h ((vkHlr_bv64_shift_le_iff hv hB).mpr hb)

public theorem vkHlr_bv64_dot3_sub_toNat (ux uy uz x y z ox oy oz : Int) :
    ((BitVec.ofInt 64 ux).toNat *
        ((2 ^ 64 - (BitVec.ofInt 64 ox).toNat + (BitVec.ofInt 64 x).toNat) % 2 ^ 64) +
      (BitVec.ofInt 64 uy).toNat *
        ((2 ^ 64 - (BitVec.ofInt 64 oy).toNat + (BitVec.ofInt 64 y).toNat) % 2 ^ 64) +
      (BitVec.ofInt 64 uz).toNat *
        ((2 ^ 64 - (BitVec.ofInt 64 oz).toNat + (BitVec.ofInt 64 z).toNat) % 2 ^ 64) +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
    ((BitVec.ofInt 64 (ux * (x - ox) + uy * (y - oy) + uz * (z - oz))).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
  let k : BitVec 64 := (262144 : BitVec 64)
  let e : BitVec 64 :=
    BitVec.ofInt 64 ux * (BitVec.ofInt 64 x - BitVec.ofInt 64 ox) +
    BitVec.ofInt 64 uy * (BitVec.ofInt 64 y - BitVec.ofInt 64 oy) +
    BitVec.ofInt 64 uz * (BitVec.ofInt 64 z - BitVec.ofInt 64 oz) + k
  have hL : e.toNat =
      ((BitVec.ofInt 64 ux).toNat *
          ((2 ^ 64 - (BitVec.ofInt 64 ox).toNat + (BitVec.ofInt 64 x).toNat) % 2 ^ 64) +
        (BitVec.ofInt 64 uy).toNat *
          ((2 ^ 64 - (BitVec.ofInt 64 oy).toNat + (BitVec.ofInt 64 y).toNat) % 2 ^ 64) +
        (BitVec.ofInt 64 uz).toNat *
          ((2 ^ 64 - (BitVec.ofInt 64 oz).toNat + (BitVec.ofInt 64 z).toNat) % 2 ^ 64) +
        k.toNat) % 2 ^ 64 := by
    dsimp only [e]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
      BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  have hR : e.toNat =
      ((BitVec.ofInt 64 (ux * (x - ox) + uy * (y - oy) + uz * (z - oz))).toNat +
        k.toNat) % 2 ^ 64 := by
    dsimp only [e]
    simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
    rw [BitVec.toNat_add]
  exact hL.symm.trans hR

public theorem vkHlr_bv64_coord_ok {v : Int} (hv : vkHlrInI64 v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    vkHlrInCoord v := vkHlr_bv64_range_ok hv (B := 262144) (S := 524288) (by decide) rfl h

public theorem vkHlr_bv64_coord_fail {v : Int} (hv : vkHlrInI64 v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ vkHlrInCoord v := vkHlr_bv64_range_fail hv (B := 262144) (S := 524288) (by decide) rfl h

public theorem vkHlr_bv64_bv_coord_ok {x : BitVec 64}
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    vkHlrInCoord x.toInt :=
  vkHlr_bv64_coord_ok (vkHlr_bv64_toInt_inI64 x) (by rw [BitVec.ofInt_toInt]; exact h)

public theorem vkHlr_bv64_bv_coord_fail {x : BitVec 64}
    (h : BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ vkHlrInCoord x.toInt :=
  vkHlr_bv64_coord_fail (vkHlr_bv64_toInt_inI64 x) (by rw [BitVec.ofInt_toInt]; exact h)

public theorem vkHlr_bv64_cone_ok {v : Int} (hv : vkHlrInI64 v)
    (h : ¬ BitVec.toNat (16384 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) :
    vkHlrInConeCoord v := vkHlr_bv64_range_ok hv (B := 8192) (S := 16384) (by decide) rfl h

public theorem vkHlr_bv64_cone_fail {v : Int} (hv : vkHlrInI64 v)
    (h : BitVec.toNat (16384 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) :
    ¬ vkHlrInConeCoord v := vkHlr_bv64_range_fail hv (B := 8192) (S := 16384) (by decide) rfl h

public theorem vkHlr_bv64_or_eq_zero_iff (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h; constructor
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.1
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

public theorem vkHlr_bv64_or3_eq_zero_iff (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [vkHlr_bv64_or_eq_zero_iff, vkHlr_bv64_or_eq_zero_iff, and_assoc]

public theorem vkHlr_nz3_of_or3_ne {a b c : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b)
    (hc : vkHlrInI64 c)
    (h : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) ≠ 0#64) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 :=
  Classical.byContradiction fun hall => h <| (vkHlr_bv64_or3_eq_zero_iff _ _ _).mpr
    ⟨(vkHlr_bv64_ofInt_eq_zero_iff ha).mpr (Classical.byContradiction fun h0 => hall (Or.inl h0)),
     (vkHlr_bv64_ofInt_eq_zero_iff hb).mpr
       (Classical.byContradiction fun h0 => hall (Or.inr (Or.inl h0))),
     (vkHlr_bv64_ofInt_eq_zero_iff hc).mpr
       (Classical.byContradiction fun h0 => hall (Or.inr (Or.inr h0)))⟩

public theorem vkHlr_fail6_iff {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem vkHlr_fail5_iff {P : Prop} (hNot : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem vkHlr_inI64_of_coord {v : Int} (h : vkHlrInCoord v) : vkHlrInI64 v :=
  vkHlr_inI64_of_bound h (by decide)

public theorem vkHlr_cameraRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {cam : VkHlrCameraModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrCameraRoAt p cam mR) :
    VkHlrCameraRoAt p cam m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hI, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15⟩

public theorem vkHlr_pt3RoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {pt : VkHlrPt3Model}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrPt3RoAt p pt mR) :
    VkHlrPt3RoAt p pt m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem vkHlr_projEdgeRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {e : VkHlrProjEdgeModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrProjEdgeRoAt p e mR) :
    VkHlrProjEdgeRoAt p e m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem vkHlr_cylInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {cyl : VkHlrCylInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrCylInRoAt p cyl mR) :
    VkHlrCylInRoAt p cyl m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem vkHlr_sphereInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {sph : VkHlrSphereInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrSphereInRoAt p sph mR) :
    VkHlrSphereInRoAt p sph m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

private theorem vkHlr_coneInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {cone : VkHlrConeInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrConeInRoAt p cone mR) :
    VkHlrConeInRoAt p cone m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem vkHlr_array64_two_eq (p w0 w1 : BitVec 64) :
    array64 p [w0, w1] = (cell64 p w0 ⋆ cell64 (p + 8#64) w1) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem vkHlr_array64_four_eq (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem vkHlr_array64_eight_eq (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem vkHlr_array64_twelve_eq
    (p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆
       cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem vkHlr_array64_sixteen_eq
    (p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆
       cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆ cell64 (p + 96#64) w12 ⋆
       cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆ cell64 (p + 120#64) w15) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem vkHlr_fail6_ro_post {P : Prop} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr rfl) (vkHlr_fail6_iff hN)

private theorem vkHlr_fail6_cls_post {P : Prop} {f : Nat} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc, (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 6#64) →
      (rc = 6#64 ↔ ¬ P) → (P → rc = BitVec.ofNat 64 f) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr (Or.inr (Or.inr rfl))) ⟨fun _ => hN, fun _ => rfl⟩ (fun h =>
    False.elim (hN h))

private theorem vkHlr_fail6_mut_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr rfl) (vkHlr_fail6_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem vkHlr_fail6_ray_post {P : Prop} {b : Bool} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : VkHlrHoldQ (∀ rc, (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) → (rc = 6#64 ↔ ¬ P) →
      (P → (rc = 1#64 ↔ b = true) ∧ (rc = 0#64 ↔ b = false)) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr (Or.inr rfl)) ⟨fun _ => hN, fun _ => rfl⟩ (fun h => False.elim (hN h))

private theorem vkHlr_store_projPtSlot {p : BitVec 64} (pp : VkHlrProjPtModel)
    (hu : vkHlrInI64 pp.u) (hv : vkHlrInI64 pp.v) (hd : vkHlrInI64 pp.depth) (hs : vkHlrInI64 pp.s)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrProjPtSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 pp.u)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 pp.v)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 pp.depth)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 pp.s)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ (VkHlrProjPtAt p pp ⋆ R) m4 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkHlr_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bi pp.u) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bi pp.v) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi pp.depth) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi pp.s) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bi pp.u) ⋆ cell64 (p + 8#64) (bi pp.v) ⋆ cell64 (p + 16#64) (bi pp.depth) ⋆
        cell64 (p + 24#64) (bi pp.s)) ⋆ R) _; exact fperm% m4)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨hu, hv, hd, hs, by rw [vkHlr_array64_four_eq]; exact hA'⟩, hB'⟩

public theorem vkHlr_store_projEdgeSlot {p : BitVec 64} (e : VkHlrProjEdgeModel)
    (hu0 : vkHlrInI64 e.u0) (hv0 : vkHlrInI64 e.v0) (hz0 : vkHlrInI64 e.z0)
    (hu1 : vkHlrInI64 e.u1) (hv1 : vkHlrInI64 e.v1) (hz1 : vkHlrInI64 e.z1)
    (hk : e.edgeKind < 2 ^ 64) (hs : e.srcEdgeId < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrProjEdgeSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 e.u0)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 e.v0)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 e.z0)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 e.u1)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 e.v1)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 e.z1)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 e.edgeKind)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 e.srcEdgeId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (VkHlrProjEdgeAt p e ⋆ R) m8 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [vkHlr_array64_eight_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64; let bn := BitVec.ofNat 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bi e.u0) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bi e.v0) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi e.z0) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi e.u1) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (bi e.v1) (fperm% m4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (bi e.z1) (fperm% m5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (bn e.edgeKind) (fperm% m6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (bn e.srcEdgeId) (fperm% m7 : (cell64 (p + 56#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bi e.u0) ⋆ cell64 (p + 8#64) (bi e.v0) ⋆ cell64 (p + 16#64) (bi e.z0) ⋆
        cell64 (p + 24#64) (bi e.u1) ⋆ cell64 (p + 32#64) (bi e.v1) ⋆ cell64 (p + 40#64) (bi e.z1) ⋆
        cell64 (p + 48#64) (bn e.edgeKind) ⋆ cell64 (p + 56#64) (bn e.srcEdgeId)) ⋆ R) _
      exact fperm% m8)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨hu0, hv0, hz0, hu1, hv1, hz1, hk, hs, by rw [vkHlr_array64_eight_eq]; exact hA'⟩, hB'⟩

public theorem vkHlr_store_splitSlot {p : BitVec 64} (sp : VkHlrSplitModel)
    (hp : sp.p < 2 ^ 64) (hq : sp.q < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrSplitSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 sp.p)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 sp.q)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ (VkHlrSplitAt p sp ⋆ R) m2 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1], _, harr =>
    rw [vkHlr_array64_two_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bn := BitVec.ofNat 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bn sp.p) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bn sp.q) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bn sp.p) ⋆ cell64 (p + 8#64) (bn sp.q)) ⋆ R) _; exact fperm% m2)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj', ⟨hp, hq, by rw [vkHlr_array64_two_eq]; exact hA'⟩, hB'⟩

private theorem vkHlr_store_cylSilhOutSlot {p : BitVec 64} (o : VkHlrCylSilhOutModel)
    (h0 : o.hasSilh < 2 ^ 64) (h1 : vkHlrInI64 o.tx) (h2 : vkHlrInI64 o.ty) (h3 : vkHlrInI64 o.tz)
    (h4 : vkHlrInI64 o.cu) (h5 : vkHlrInI64 o.cv) (h6 : vkHlrInI64 o.cz) (h7 : vkHlrInI64 o.au)
    (h8 : vkHlrInI64 o.av) (h9 : vkHlrInI64 o.az) (h10 : vkHlrInI64 o.tu) (h11 : vkHlrInI64 o.tv)
    (h12 : vkHlrInI64 o.radius) (h13 : vkHlrInI64 o.camS)
    (h14 : vkHlrInI64 o.pad0) (h15 : vkHlrInI64 o.pad1)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrCylSilhOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 o.hasSilh)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 o.tx)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.ty)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.tz)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.cu)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 o.cv)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 o.cz)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 o.au)
    let m9 := storeMem m8 i64 (p + 64#64) (BitVec.ofInt 64 o.av)
    let m10 := storeMem m9 i64 (p + 72#64) (BitVec.ofInt 64 o.az)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofInt 64 o.tu)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofInt 64 o.tv)
    let m13 := storeMem m12 i64 (p + 96#64) (BitVec.ofInt 64 o.radius)
    let m14 := storeMem m13 i64 (p + 104#64) (BitVec.ofInt 64 o.camS)
    let m15 := storeMem m14 i64 (p + 112#64) (BitVec.ofInt 64 o.pad0)
    let m16 := storeMem m15 i64 (p + 120#64) (BitVec.ofInt 64 o.pad1)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    storeOk m12 i64 (p + 96#64) ∧ storeOk m13 i64 (p + 104#64) ∧ storeOk m14 i64 (p + 112#64) ∧
    storeOk m15 i64 (p + 120#64) ∧ (VkHlrCylSilhOutAt p o ⋆ R) m16 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, harr =>
    rw [vkHlr_array64_sixteen_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆
        cell64 (p + 96#64) w12 ⋆ cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆
        cell64 (p + 120#64) w15) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64; let bn := BitVec.ofNat 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bn o.hasSilh) (fperm% hInit : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bi o.tx) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi o.ty) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi o.tz) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (bi o.cu) (fperm% m4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (bi o.cv) (fperm% m5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (bi o.cz) (fperm% m6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (bi o.au) (fperm% m7 : (cell64 (p + 56#64) _ ⋆ _) _)
    obtain ⟨ok8, m9⟩ := store_cell64 (bi o.av) (fperm% m8 : (cell64 (p + 64#64) _ ⋆ _) _)
    obtain ⟨ok9, m10⟩ := store_cell64 (bi o.az) (fperm% m9 : (cell64 (p + 72#64) _ ⋆ _) _)
    obtain ⟨ok10, m11⟩ := store_cell64 (bi o.tu) (fperm% m10 : (cell64 (p + 80#64) _ ⋆ _) _)
    obtain ⟨ok11, m12⟩ := store_cell64 (bi o.tv) (fperm% m11 : (cell64 (p + 88#64) _ ⋆ _) _)
    obtain ⟨ok12, m13⟩ := store_cell64 (bi o.radius) (fperm% m12 : (cell64 (p + 96#64) _ ⋆ _) _)
    obtain ⟨ok13, m14⟩ := store_cell64 (bi o.camS) (fperm% m13 : (cell64 (p + 104#64) _ ⋆ _) _)
    obtain ⟨ok14, m15⟩ := store_cell64 (bi o.pad0) (fperm% m14 : (cell64 (p + 112#64) _ ⋆ _) _)
    obtain ⟨ok15, m16⟩ := store_cell64 (bi o.pad1) (fperm% m15 : (cell64 (p + 120#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15,
      ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bn o.hasSilh) ⋆ cell64 (p + 8#64) (bi o.tx) ⋆ cell64 (p + 16#64) (bi o.ty) ⋆
        cell64 (p + 24#64) (bi o.tz) ⋆ cell64 (p + 32#64) (bi o.cu) ⋆ cell64 (p + 40#64) (bi o.cv) ⋆
        cell64 (p + 48#64) (bi o.cz) ⋆ cell64 (p + 56#64) (bi o.au) ⋆ cell64 (p + 64#64) (bi o.av) ⋆
        cell64 (p + 72#64) (bi o.az) ⋆ cell64 (p + 80#64) (bi o.tu) ⋆ cell64 (p + 88#64) (bi o.tv) ⋆
        cell64 (p + 96#64) (bi o.radius) ⋆ cell64 (p + 104#64) (bi o.camS) ⋆
        cell64 (p + 112#64) (bi o.pad0) ⋆ cell64 (p + 120#64) (bi o.pad1)) ⋆ R) _
      exact fperm% m16)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
       by rw [vkHlr_array64_sixteen_eq]; exact hA'⟩, hB'⟩

private theorem vkHlr_store_sphereSilhOutSlot {p : BitVec 64} (o : VkHlrSphereSilhOutModel)
    (h0 : vkHlrInI64 o.cu) (h1 : vkHlrInI64 o.cv) (h2 : vkHlrInI64 o.cz)
    (h3 : vkHlrInI64 o.rScaled) (h4 : vkHlrInI64 o.radius) (h5 : vkHlrInI64 o.camS)
    (h6 : vkHlrInI64 o.pad0) (h7 : vkHlrInI64 o.pad1)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrSphereSilhOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 o.cu)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 o.cv)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.cz)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.rScaled)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.radius)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 o.camS)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 o.pad0)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 o.pad1)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (VkHlrSphereSilhOutAt p o ⋆ R) m8 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [vkHlr_array64_eight_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bi o.cu) (fperm% hInit : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bi o.cv) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi o.cz) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi o.rScaled) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (bi o.radius) (fperm% m4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (bi o.camS) (fperm% m5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (bi o.pad0) (fperm% m6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (bi o.pad1) (fperm% m7 : (cell64 (p + 56#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bi o.cu) ⋆ cell64 (p + 8#64) (bi o.cv) ⋆ cell64 (p + 16#64) (bi o.cz) ⋆
        cell64 (p + 24#64) (bi o.rScaled) ⋆ cell64 (p + 32#64) (bi o.radius) ⋆
        cell64 (p + 40#64) (bi o.camS) ⋆ cell64 (p + 48#64) (bi o.pad0) ⋆
        cell64 (p + 56#64) (bi o.pad1)) ⋆ R) _; exact fperm% m8)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, by rw [vkHlr_array64_eight_eq]; exact hA'⟩, hB'⟩

private theorem vkHlr_store_coneSilhOutSlot {p : BitVec 64} (o : VkHlrConeSilhOutModel)
    (h0 : o.nGen < 2 ^ 64) (h1 : vkHlrInI64 o.tx) (h2 : vkHlrInI64 o.ty) (h3 : vkHlrInI64 o.tz)
    (h4 : vkHlrInI64 o.da) (h5 : o.crossNormSq < 2 ^ 64)
    (h6 : vkHlrInI64 o.vu) (h7 : vkHlrInI64 o.vv) (h8 : vkHlrInI64 o.vz)
    (h9 : vkHlrInI64 o.au) (h10 : vkHlrInI64 o.av) (h11 : vkHlrInI64 o.az)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrConeSilhOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 o.nGen)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 o.tx)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.ty)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.tz)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.da)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 o.crossNormSq)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 o.vu)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 o.vv)
    let m9 := storeMem m8 i64 (p + 64#64) (BitVec.ofInt 64 o.vz)
    let m10 := storeMem m9 i64 (p + 72#64) (BitVec.ofInt 64 o.au)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofInt 64 o.av)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofInt 64 o.az)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    (VkHlrConeSilhOutAt p o ⋆ R) m12 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _, harr =>
    rw [vkHlr_array64_twelve_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64; let bn := BitVec.ofNat 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bn o.nGen) (fperm% hInit : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bi o.tx) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi o.ty) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi o.tz) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (bi o.da) (fperm% m4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (bn o.crossNormSq) (fperm% m5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (bi o.vu) (fperm% m6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (bi o.vv) (fperm% m7 : (cell64 (p + 56#64) _ ⋆ _) _)
    obtain ⟨ok8, m9⟩ := store_cell64 (bi o.vz) (fperm% m8 : (cell64 (p + 64#64) _ ⋆ _) _)
    obtain ⟨ok9, m10⟩ := store_cell64 (bi o.au) (fperm% m9 : (cell64 (p + 72#64) _ ⋆ _) _)
    obtain ⟨ok10, m11⟩ := store_cell64 (bi o.av) (fperm% m10 : (cell64 (p + 80#64) _ ⋆ _) _)
    obtain ⟨ok11, m12⟩ := store_cell64 (bi o.az) (fperm% m11 : (cell64 (p + 88#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bn o.nGen) ⋆ cell64 (p + 8#64) (bi o.tx) ⋆ cell64 (p + 16#64) (bi o.ty) ⋆
        cell64 (p + 24#64) (bi o.tz) ⋆ cell64 (p + 32#64) (bi o.da) ⋆
        cell64 (p + 40#64) (bn o.crossNormSq) ⋆ cell64 (p + 48#64) (bi o.vu) ⋆
        cell64 (p + 56#64) (bi o.vv) ⋆ cell64 (p + 64#64) (bi o.vz) ⋆
        cell64 (p + 72#64) (bi o.au) ⋆ cell64 (p + 80#64) (bi o.av) ⋆
        cell64 (p + 88#64) (bi o.az)) ⋆ R) _; exact fperm% m12)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
       by rw [vkHlr_array64_twelve_eq]; exact hA'⟩, hB'⟩

/-! ## 2. Straight-Line WP Proofs (`1`–`6`, `9`–`12`, `15`) -/

private theorem vkHlr_hi_toNat_expand (a b : BitVec 64) :
    ((a >>> (32 : BitVec 64)) * (b >>> (32 : BitVec 64)) +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)) +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
      (((((a &&& (4294967295 : BitVec 64)) * (b &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64))).toNat =
    ((a >>> (32 : BitVec 64)).toNat * (b >>> (32 : BitVec 64)).toNat +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((a &&& (4294967295 : BitVec 64)) * (b &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [Nat.mod_add_mod]

private theorem vkHlr_cmp128_hi_lt {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (hlo : lo1 < 2 ^ 64) (hlt : hi1 < hi2) : p1 < p2 := by omega

private theorem vkHlr_cmp128_lo_lt {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (hge : ¬ hi1 < hi2) (hle : ¬ hi2 < hi1) (hlt : lo1 < lo2) : p1 < p2 := by omega

private theorem vkHlr_cmp128_eq {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (h1' : ¬ hi1 < hi2) (h2' : ¬ hi2 < hi1) (h3' : ¬ lo1 < lo2) (h4' : ¬ lo2 < lo1) :
    p1 = p2 := by omega

/-- 1. WP proof for `brep_vkhlr_cmp_mul_u64`. -/
public theorem brep_vkhlr_cmp_mul_u64_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrCmpMulU64Spec xs m Q X →
      Func.wp Γ brep_vkhlr_cmp_mul_u64.body xs m Q X := by
  dsimp only [brep_vkhlr_cmp_mul_u64]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ0
  dsimp only [brepVkHlrCmpMulU64Spec] at hQ0
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hAB := vkHlr_mul128_split a b
  have hCD := vkHlr_mul128_split c d
  dsimp only at hAB hCD
  have hAB' : ((a >>> (32 : BitVec 64)).toNat * (b >>> (32 : BitVec 64)).toNat +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((a &&& (4294967295 : BitVec 64)) * (b &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 * 2 ^ 64 +
      (((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64)) &&&
        (4294967295 : BitVec 64)) |||
        ((((a &&& (4294967295 : BitVec 64)) * (b &&&
          (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
          (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) &&&
            (4294967295 : BitVec 64)) +
          (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) &&&
            (4294967295 : BitVec 64))) <<<
          (32 : BitVec 64)).toNat = a.toNat * b.toNat := by
    rw [← vkHlr_hi_toNat_expand a b]; exact hAB
  have hCD' : ((c >>> (32 : BitVec 64)).toNat * (d >>> (32 : BitVec 64)).toNat +
      (((c &&& (4294967295 : BitVec 64)) * (d >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((c >>> (32 : BitVec 64)) * (d &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((c &&& (4294967295 : BitVec 64)) * (d &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((c &&& (4294967295 : BitVec 64)) * (d >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((c >>> (32 : BitVec 64)) * (d &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 * 2 ^ 64 +
      (((c &&& (4294967295 : BitVec 64)) * (d &&& (4294967295 : BitVec 64)) &&&
        (4294967295 : BitVec 64)) |||
        ((((c &&& (4294967295 : BitVec 64)) * (d &&&
          (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
          (((c &&& (4294967295 : BitVec 64)) * (d >>> (32 : BitVec 64))) &&&
            (4294967295 : BitVec 64)) +
          (((c >>> (32 : BitVec 64)) * (d &&& (4294967295 : BitVec 64))) &&&
            (4294967295 : BitVec 64))) <<<
          (32 : BitVec 64)).toNat = c.toNat * d.toNat := by
    rw [← vkHlr_hi_toNat_expand c d]; exact hCD
  have haloLt : (((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64)) &&&
    (4294967295 : BitVec 64)) |||
      ((((a &&& (4294967295 : BitVec 64)) * (b &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) <<<
        (32 : BitVec 64)).toNat < 2 ^ 64 := BitVec.isLt _
  have hcloLt : (((c &&& (4294967295 : BitVec 64)) * (d &&& (4294967295 : BitVec 64)) &&&
    (4294967295 : BitVec 64)) |||
      ((((c &&& (4294967295 : BitVec 64)) * (d &&&
        (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((c &&& (4294967295 : BitVec 64)) * (d >>> (32 : BitVec 64))) &&&
          (4294967295 : BitVec 64)) +
        (((c >>> (32 : BitVec 64)) * (d &&& (4294967295 : BitVec 64))) &&&
          (4294967295 : BitVec 64))) <<<
        (32 : BitVec 64)).toNat < 2 ^ 64 := BitVec.isLt _
  dsimp only [Func.wp, brep_vkhlr_cmp_mul_u64_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : a.toNat * b.toNat < c.toNat * d.toNat := vkHlr_cmp128_hi_lt hAB' hCD' haloLt hc
        have hEq : vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat = 1 := by
          unfold vkHlrCmpMulNat; simp only [hlt, ite_true]
        have hv := hQ.val; rwa [hEq] at hv
    · ftactic =>
        have hgt : c.toNat * d.toNat < a.toNat * b.toNat := vkHlr_cmp128_hi_lt hCD' hAB' hcloLt hc
        have hEq : vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat = 2 := by
          unfold vkHlrCmpMulNat
          have hnl : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
          simp only [hnl, hgt, ite_false, ite_true]
        have hv := hQ.val; rwa [hEq] at hv
    · ftactic =>
        rename_i h1 h2
        have hlt : a.toNat * b.toNat < c.toNat * d.toNat := vkHlr_cmp128_lo_lt hAB' hCD' h1 h2 hc
        have hEq : vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat = 1 := by
          unfold vkHlrCmpMulNat; simp only [hlt, ite_true]
        have hv := hQ.val; rwa [hEq] at hv
    · ftactic =>
        rename_i h1 h2 h3
        have hgt : c.toNat * d.toNat < a.toNat * b.toNat := vkHlr_cmp128_lo_lt hCD' hAB' h2 h1 hc
        have hEq : vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat = 2 := by
          unfold vkHlrCmpMulNat
          have hnl : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
          simp only [hnl, hgt, ite_false, ite_true]
        have hv := hQ.val; rwa [hEq] at hv
    · ftactic =>
        rename_i h1 h2 h3
        have heq : a.toNat * b.toNat = c.toNat * d.toNat := vkHlr_cmp128_eq hAB' hCD' h1 h2 h3 hc
        have hEq : vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat = 0 := by
          unfold vkHlrCmpMulNat
          have h1' : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
          have h2' : ¬ (c.toNat * d.toNat < a.toNat * b.toNat) := by omega
          simp only [h1', h2', ite_false]
        have hv := hQ.val; rwa [hEq] at hv

private theorem vkHlr_fin_sign {a x b y : BitVec 64} {Q : Cont [i64]} {m : Mem 64} (r : Nat)
    (hr : vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt = r)
    (hQ : VkHlrHoldQ (Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m)) :
    Q (BitVec.ofNat 64 r, ()) m := by
  have hv := hQ.val; rwa [hr] at hv

private theorem vkHlr_sign_pos_branch {a x b y : BitVec 64} {Q : Cont [i64]} {m : Mem 64}
    (hx0 : 0 ≤ x.toInt) (hy0 : 0 ≤ y.toInt)
    (hOr : (a ≠ 0#64 ∧ x ≠ 0#64) ∨ (b ≠ 0#64 ∧ y ≠ 0#64))
    (hQ : VkHlrHoldQ (Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m)) :
    Q (2#64, ()) m := by
  have hPos : 0 < (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt := by
    have ha0 : (0 : Int) ≤ a.toNat * x.toInt := Int.mul_nonneg (Int.natCast_nonneg _) hx0
    have hb0 : (0 : Int) ≤ b.toNat * y.toInt := Int.mul_nonneg (Int.natCast_nonneg _) hy0
    rcases hOr with ⟨haN, hxN⟩ | ⟨hbN, hyN⟩
    · have haP : (0 : Int) < a.toNat :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h => haN (BitVec.eq_of_toNat_eq h))
      have hxP : 0 < x.toInt := by
        have hne : x.toInt ≠ 0 := fun h0 => hxN (by rw [← BitVec.ofInt_toInt (x := x), h0]; rfl)
        omega
      have := Int.mul_pos haP hxP; omega
    · have hbP : (0 : Int) < b.toNat :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h => hbN (BitVec.eq_of_toNat_eq h))
      have hyP : 0 < y.toInt := by
        have hne : y.toInt ≠ 0 := fun h0 => hyN (by rw [← BitVec.ofInt_toInt (x := y), h0]; rfl)
        omega
      have := Int.mul_pos hbP hyP; omega
  exact vkHlr_fin_sign 2 (by unfold vkHlrSignLin2; dsimp only; simp only [hPos, ite_true]) hQ

private theorem vkHlr_sign_neg_branch {a x b y : BitVec 64} {Q : Cont [i64]} {m : Mem 64}
    (hx0 : x.toInt ≤ 0) (hy0 : y.toInt ≤ 0)
    (hOr : (a ≠ 0#64 ∧ x ≠ 0#64) ∨ (b ≠ 0#64 ∧ y ≠ 0#64))
    (hQ : VkHlrHoldQ (Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m)) :
    Q (0#64, ()) m := by
  have hNeg : (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt < 0 := by
    have ha0 : (a.toNat : Int) * x.toInt ≤ 0 := by
      have := Int.mul_nonneg (Int.natCast_nonneg a.toNat) (show 0 ≤ -x.toInt by omega); grind
    have hb0 : (b.toNat : Int) * y.toInt ≤ 0 := by
      have := Int.mul_nonneg (Int.natCast_nonneg b.toNat) (show 0 ≤ -y.toInt by omega); grind
    rcases hOr with ⟨haN, hxN⟩ | ⟨hbN, hyN⟩
    · have haP : (0 : Int) < a.toNat :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h => haN (BitVec.eq_of_toNat_eq h))
      have hxP : 0 < -x.toInt := by
        have hne : x.toInt ≠ 0 := fun h0 => hxN (by rw [← BitVec.ofInt_toInt (x := x), h0]; rfl)
        omega
      have := Int.mul_pos haP hxP; grind
    · have hbP : (0 : Int) < b.toNat :=
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h => hbN (BitVec.eq_of_toNat_eq h))
      have hyP : 0 < -y.toInt := by
        have hne : y.toInt ≠ 0 := fun h0 => hyN (by rw [← BitVec.ofInt_toInt (x := y), h0]; rfl)
        omega
      have := Int.mul_pos hbP hyP; grind
  exact vkHlr_fin_sign 0 (by
    unfold vkHlrSignLin2; dsimp only
    have hnp : ¬ (0 < (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt) := by omega
    simp only [hnp, hNeg, ite_false, ite_true]) hQ

private theorem vkHlr_sign_zero_branch {a x b y : BitVec 64} {Q : Cont [i64]} {m : Mem 64}
    (ha : a = 0#64 ∨ x = 0#64) (hb : b = 0#64 ∨ y = 0#64)
    (hQ : VkHlrHoldQ (Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m)) :
    Q (1#64, ()) m := by
  have h1 : (a.toNat : Int) * x.toInt = 0 := by rcases ha with rfl | rfl <;> simp
  have h2 : (b.toNat : Int) * y.toInt = 0 := by rcases hb with rfl | rfl <;> simp
  exact vkHlr_fin_sign 1 (by unfold vkHlrSignLin2; dsimp only; rw [h1, h2]; rfl) hQ

private theorem vkHlr_sign_cmp_done {a x b y : BitVec 64} {Q : Cont [i64]} {m : Mem 64}
    (hxPos : 0 < x.toInt) (hyNeg : y.toInt < 0) (hyGt : -(2 ^ 63 : Int) < y.toInt)
    (hQ : VkHlrHoldQ (Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m)) :
    (BitVec.ofNat 64 (vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat) = 2#64 → Q (2#64,
      ()) m) ∧
    (BitVec.ofNat 64 (vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat) = 1#64 → Q (0#64,
      ()) m) ∧
    (BitVec.ofNat 64 (vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat) ≠ 2#64 →
     BitVec.ofNat 64 (vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat) ≠ 1#64 →
     Q (1#64, ()) m) := by
  have hxNat : (x.toNat : Int) = x.toInt := by
    have h0 : 0 ≤ x.toInt := Int.le_of_lt hxPos
    conv => lhs; rw [← BitVec.ofInt_toInt (x := x),
      vkHlr_bv64_ofInt_toNat_of_nonneg h0 (Int.lt_trans x.toInt_lt (by decide))]
    exact Int.toNat_of_nonneg h0
  have hnyNat : ((0#64 - y).toNat : Int) = -y.toInt := by
    have hEq : (0#64 : BitVec 64) - y = BitVec.ofInt 64 (-y.toInt) := by
      conv => lhs; rw [← BitVec.ofInt_toInt (x := y)]
      rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
        vkHlr_bv64_ofInt_sub, Int.zero_sub]
    rw [hEq, vkHlr_bv64_ofInt_toNat_of_nonneg (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
  have hDiff : (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt =
      ((a.toNat * x.toNat : Nat) : Int) - ((b.toNat * (0#64 - y).toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hxNat, hnyNat]; grind
  have hCmpLt : vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat < 2 ^ 64 := by
    unfold vkHlrCmpMulNat; split <;> (try split) <;> decide
  refine ⟨fun h2 => ?_, fun h1 => ?_, fun hne2 hne1 => ?_⟩
  · have hC : vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat = 2 := by
      have h := congrArg BitVec.toNat h2; rwa [vkHlr_bv64_ofNat_toNat hCmpLt] at h
    have hgt : b.toNat * (0#64 - y).toNat < a.toNat * x.toNat := by
      unfold vkHlrCmpMulNat at hC; split at hC
      · exact absurd hC (by decide)
      · split at hC
        · assumption
        · exact absurd hC (by decide)
    have hP : 0 < (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt := by
      rw [hDiff]; exact Int.sub_pos.mpr (Int.ofNat_lt.mpr hgt)
    exact vkHlr_fin_sign 2 (by unfold vkHlrSignLin2; dsimp only; simp only [hP, ite_true]) hQ
  · have hC : vkHlrCmpMulNat a.toNat x.toNat b.toNat (0#64 - y).toNat = 1 := by
      have h := congrArg BitVec.toNat h1; rwa [vkHlr_bv64_ofNat_toNat hCmpLt] at h
    have hlt : a.toNat * x.toNat < b.toNat * (0#64 - y).toNat := by
      unfold vkHlrCmpMulNat at hC; split at hC
      · assumption
      · split at hC <;> exact absurd hC (by decide)
    have hN : (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt < 0 := by
      rw [hDiff]; have := Int.ofNat_lt.mpr hlt; omega
    exact vkHlr_fin_sign 0 (by
      unfold vkHlrSignLin2; dsimp only
      have hnp : ¬ (0 < (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt) := by omega
      simp only [hnp, hN, ite_false, ite_true]) hQ
  · have heq : a.toNat * x.toNat = b.toNat * (0#64 - y).toNat := by
      by_cases h1 : a.toNat * x.toNat < b.toNat * (0#64 - y).toNat
      · exact False.elim (hne1 (by unfold vkHlrCmpMulNat; simp only [h1, ite_true]))
      · by_cases h2 : b.toNat * (0#64 - y).toNat < a.toNat * x.toNat
        · exact False.elim (hne2 (by
            unfold vkHlrCmpMulNat
            simp only [h1, h2, ite_false, ite_true]))
        · omega
    have h0 : (a.toNat : Int) * x.toInt + (b.toNat : Int) * y.toInt = 0 := by
      rw [hDiff, heq, Int.sub_self]
    exact vkHlr_fin_sign 1 (by unfold vkHlrSignLin2; dsimp only; rw [h0]; rfl) hQ

/-- 2. WP proof for `brep_vkhlr_sign_lin2`. -/
public theorem brep_vkhlr_sign_lin2_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec) :
    ∀ xs m Q X, brepVkHlrSignLin2Spec xs m Q X →
      Func.wp Γ brep_vkhlr_sign_lin2.body xs m Q X := by
  dsimp only [brep_vkhlr_sign_lin2]
  rintro ⟨a, x, b, y, ⟨⟩⟩ m Q X ⟨hxGt, hyGt, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have h0I : BitVec.toInt (0 : BitVec 64) = 0 := rfl
  have hQComm : VkHlrHoldQ
      (Q (BitVec.ofNat 64 (vkHlrSignLin2 b.toNat y.toInt a.toNat x.toInt), ()) m) :=
    ⟨by have h := hQ.val; unfold vkHlrSignLin2 at h ⊢; dsimp only at h ⊢
        rwa [Int.add_comm ((a.toNat : Int) * x.toInt)] at h⟩
  dsimp only [Func.wp, brep_vkhlr_sign_lin2_body]
  apply wp_join_group (ts := []) (P := fun () m1 => m1 = m ∧ ¬ (0 ≤ x.toInt ∧ 0 ≤ y.toInt))
  · rintro _J1 ⟨⟩ m1 ⟨rfl, hNotGe⟩
    apply wp_join_group (ts := [])
      (P := fun () m2 => m2 = m1 ∧ ¬ (0 ≤ x.toInt ∧ 0 ≤ y.toInt) ∧ ¬ (x.toInt ≤ 0 ∧ y.toInt ≤ 0))
    · rintro _J2 ⟨⟩ m2 ⟨rfl, _, hNotLe⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hxPos : 0 < x.toInt := by rw [BitVec.slt_iff_toInt_lt, h0I] at hc; exact hc
            have hyNeg : y.toInt < 0 :=
              Classical.byContradiction fun h => hNotGe ⟨by omega, by omega⟩
            have hD := vkHlr_sign_cmp_done hxPos hyNeg hyGt hQ
            apply wp_call_of_spec; apply hCmp
            dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
            sym =>
              fsteps_nogrp
              · ftactic => exact hD.1 hc
              · ftactic => exact hD.2.1 hc
              · ftactic => rename_i hne2; exact hD.2.2 hne2 hc
        · ftactic =>
            have hxLe : x.toInt ≤ 0 := by
              rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, h0I] at hc; omega
            have hxNeg : x.toInt < 0 := Classical.byContradiction fun h => by
              rcases Int.le_total 0 y.toInt with hy0 | hy0
              · exact hNotGe ⟨by omega, hy0⟩
              · exact hNotLe ⟨by omega, hy0⟩
            have hyPos : 0 < y.toInt :=
              Classical.byContradiction fun h => hNotLe ⟨by omega, by omega⟩
            have hD := vkHlr_sign_cmp_done hyPos hxNeg hxGt hQComm
            apply wp_call_of_spec; apply hCmp
            dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
            sym =>
              fsteps_nogrp
              · ftactic => exact hD.1 hc
              · ftactic => exact hD.2.1 hc
              · ftactic => rename_i hne2; exact hD.2.2 hne2 hc
    · intro _J2 _hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hxLeBv
            have hxLe : x.toInt ≤ 0 := by rw [BitVec.sle_iff_toInt_le, h0I] at hxLeBv; exact hxLeBv
            have hyLe : y.toInt ≤ 0 := by rw [BitVec.sle_iff_toInt_le, h0I] at hc; exact hc
            apply wp_join_group (ts := []) (P := fun () m2 => m2 = m1 ∧ (a = 0#64 ∨ x = 0#64))
            · rintro _J3 ⟨⟩ m2 ⟨rfl, ha0⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                  rename_i hbNe; exact vkHlr_sign_neg_branch hxLe hyLe (Or.inr ⟨hbNe, hc⟩) hQ
                · ftactic => exact vkHlr_sign_zero_branch ha0 (Or.inr hc) hQ
                · ftactic => exact vkHlr_sign_zero_branch ha0 (Or.inl hc) hQ
            · intro _J3 _hJ3
              sym =>
                fsteps_nogrp
                · ftactic =>
                  rename_i haNe; exact vkHlr_sign_neg_branch hxLe hyLe (Or.inl ⟨haNe, hc⟩) hQ
                · ftactic => exact ⟨rfl, Or.inr hc⟩
                · ftactic => exact ⟨rfl, Or.inl hc⟩
        · ftactic =>
            exact ⟨rfl, hNotGe, fun ⟨_, hy0⟩ => by
              rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, h0I] at hc; omega⟩
        · ftactic =>
            exact ⟨rfl, hNotGe, fun ⟨hx0, _⟩ => by
              rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, h0I] at hc; omega⟩
  · intro _J1 _hJ1
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i hxGeBv
          have hxGe : 0 ≤ x.toInt := by rw [BitVec.sle_iff_toInt_le, h0I] at hxGeBv; exact hxGeBv
          have hyGe : 0 ≤ y.toInt := by rw [BitVec.sle_iff_toInt_le, h0I] at hc; exact hc
          apply wp_join_group (ts := []) (P := fun () m2 => m2 = m ∧ (a = 0#64 ∨ x = 0#64))
          · rintro _J3 ⟨⟩ m2 ⟨rfl, ha0⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                rename_i hbNe; exact vkHlr_sign_pos_branch hxGe hyGe (Or.inr ⟨hbNe, hc⟩) hQ
              · ftactic => exact vkHlr_sign_zero_branch ha0 (Or.inr hc) hQ
              · ftactic => exact vkHlr_sign_zero_branch ha0 (Or.inl hc) hQ
          · intro _J3 _hJ3
            sym =>
              fsteps_nogrp
              · ftactic =>
                rename_i haNe; exact vkHlr_sign_pos_branch hxGe hyGe (Or.inl ⟨haNe, hc⟩) hQ
              · ftactic => exact ⟨rfl, Or.inr hc⟩
              · ftactic => exact ⟨rfl, Or.inl hc⟩
      · ftactic =>
          exact ⟨rfl, fun ⟨_, hy0⟩ => by
            rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, h0I] at hc; omega⟩
      · ftactic =>
          exact ⟨rfl, fun ⟨hx0, _⟩ => by
            rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, h0I] at hc; omega⟩

/-- 3. WP proof for `brep_vkhlr_check_camera`. -/
public theorem brep_vkhlr_check_camera_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrCheckCameraSpec xs m Q X →
      Func.wp Γ brep_vkhlr_check_camera.body xs m Q X := by
  dsimp only [brep_vkhlr_check_camera]
  rintro ⟨camPtr, ⟨⟩⟩ m Q X ⟨cam, hRo, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hRo with ⟨hI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, ls, _, _, _⟩
  rcases hI with ⟨hoxI, hoyI, hozI, huxI, huyI, huzI, hvxI, hvyI, hvzI, hdxI, hdyI, hdzI, hsI, _,
    _, _⟩
  have h1I : vkHlrInI64 1 := ⟨by decide, by decide⟩
  have hMI : vkHlrInI64 262144 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_check_camera_body]
  sym =>
    fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ls
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_ro_post (fun h => by
        have := (vkHlr_bv64_ofInt_slt_true_iff hsI h1I).mp hc; have := h.1.1.1; omega) hQ
    · ftactic => exact vkHlr_fail6_ro_post (fun h => by
        have := (vkHlr_bv64_ofInt_slt_true_iff hMI hsI).mp hc
        have := h.1.1.2; unfold vkHlrCoordBound at this; omega) hQ
    ftactic =>
    rename_i hSGe
    have hsOk : vkHlrValidScale cam.s :=
      ⟨(vkHlr_bv64_ofInt_slt_false_iff hsI h1I).mp hSGe,
       (vkHlr_bv64_ofInt_slt_false_iff hMI hsI).mp hc⟩
    clear hSGe hc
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
      ftactic =>
      have hDotR : ∀ a1 a2 a3 b1 b2 b3 : Int, vkHlrInCoord a1 → vkHlrInCoord a2 → vkHlrInCoord a3 →
          vkHlrInCoord b1 → vkHlrInCoord b2 → vkHlrInCoord b3 →
          vkHlrInI64 (a1 * b1 + a2 * b2 + a3 * b3) :=
            fun a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3 => by
        have m1 := vkHlr_abs_mul_le ha1 hb1; have m2 := vkHlr_abs_mul_le ha2 hb2
        have m3 := vkHlr_abs_mul_le ha3 hb3
        exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 36)
          ⟨by unfold vkHlrCoordBound at m1 m2 m3; omega,
           by unfold vkHlrCoordBound at m1 m2 m3; omega⟩ (by decide)
      have hsC : vkHlrInCoord cam.s := ⟨by have := hsOk.1; unfold vkHlrCoordBound; omega, hsOk.2⟩
      have hs2R : vkHlrInI64 (cam.s * cam.s) :=
        vkHlr_inI64_of_bound (vkHlr_abs_mul_le hsC hsC) (by decide)
      have hs3R : vkHlrInI64 (cam.s * cam.s * cam.s) :=
        vkHlr_inI64_of_bound (vkHlr_abs_mul_le (vkHlr_abs_mul_le hsC hsC) hsC) (by decide)
      have h0R : vkHlrInI64 0 := ⟨by decide, by decide⟩
      have hDetR_of : vkHlrInCoord cam.ux → vkHlrInCoord cam.uy → vkHlrInCoord cam.uz →
          vkHlrInCoord cam.vx → vkHlrInCoord cam.vy → vkHlrInCoord cam.vz →
          vkHlrInCoord cam.dx → vkHlrInCoord cam.dy → vkHlrInCoord cam.dz →
          vkHlrInI64 cam.detInt := fun hux huy huz hvx hvy hvz hdx hdy hdz => by
        have m0 := vkHlr_abs_mul_le hvy hdz; have m1 := vkHlr_abs_mul_le hvz hdy
        have m2 := vkHlr_abs_mul_le hvx hdz; have m3 := vkHlr_abs_mul_le hvz hdx
        have m4 := vkHlr_abs_mul_le hvx hdy; have m5 := vkHlr_abs_mul_le hvy hdx
        have c0B : -(2 ^ 37 : Int) ≤ cam.vy * cam.dz - cam.vz * cam.dy ∧
            cam.vy * cam.dz - cam.vz * cam.dy ≤ 2 ^ 37 := by unfold vkHlrCoordBound at m0 m1; omega
        have c1B : -(2 ^ 37 : Int) ≤ cam.vx * cam.dz - cam.vz * cam.dx ∧
            cam.vx * cam.dz - cam.vz * cam.dx ≤ 2 ^ 37 := by unfold vkHlrCoordBound at m2 m3; omega
        have c2B : -(2 ^ 37 : Int) ≤ cam.vx * cam.dy - cam.vy * cam.dx ∧
            cam.vx * cam.dy - cam.vy * cam.dx ≤ 2 ^ 37 := by unfold vkHlrCoordBound at m4 m5; omega
        have t0 := vkHlr_abs_mul_le hux c0B; have t1 := vkHlr_abs_mul_le huy c1B
        have t2 := vkHlr_abs_mul_le huz c2B
        unfold VkHlrCameraModel.detInt
        exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 55)
          ⟨by unfold vkHlrCoordBound at t0 t1 t2; omega,
           by unfold vkHlrCoordBound at t0 t1 t2; omega⟩ (by decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact vkHlr_fail6_ro_post (fun h => vkHlr_bv64_coord_fail hoxI hc h.1.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h => vkHlr_bv64_coord_fail hoyI hc h.1.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hozI hc h.1.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail huxI hc h.1.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail huyI hc h.1.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail huzI hc h.1.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hvxI hc h.1.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hvyI hc h.1.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hvzI hc h.1.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hdxI hc h.1.2.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hdyI hc h.1.2.2.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_ro_post (fun h =>
          vkHlr_bv64_coord_fail hdzI hc h.1.2.2.2.2.2.2.2.2.2.2.2.2) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1
                h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1) hs2R).mpr h.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1) hs2R).mpr
                  h.2.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.2.2 h.1.2.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.2) hs2R).mpr h.2.2.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1) h0R).mpr
                  h.2.2.2.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.2.2) h0R).mpr h.2.2.2.2.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDotR _ _ _ _ _ _ h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.2.2) h0R).mpr h.2.2.2.2.2.2.1)) hQ
        · ftactic =>
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add, vkHlr_bv64_ofInt_sub] at hc
            exact vkHlr_fail6_ro_post (fun h => hc ((vkHlr_bv64_ofInt_eq_iff
              (hDetR_of h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.1
                h.1.2.2.2.2.2.2.2.2.2.2.2.2) hs3R).mpr h.2.2.2.2.2.2.2)) hQ
        · ftactic =>
            rename_i hoxB hoyB hozB huxB huyB huzB hvxB hvyB hvzB hdxB hdyB hdzB
              huuE hvvE hddE huvE hudE hvdE
            have hox := vkHlr_bv64_coord_ok hoxI hoxB; have hoy := vkHlr_bv64_coord_ok hoyI hoyB
            have hoz := vkHlr_bv64_coord_ok hozI hozB; have hux := vkHlr_bv64_coord_ok huxI huxB
            have huy := vkHlr_bv64_coord_ok huyI huyB; have huz := vkHlr_bv64_coord_ok huzI huzB
            have hvx := vkHlr_bv64_coord_ok hvxI hvxB; have hvy := vkHlr_bv64_coord_ok hvyI hvyB
            have hvz := vkHlr_bv64_coord_ok hvzI hvzB; have hdx := vkHlr_bv64_coord_ok hdxI hdxB
            have hdy := vkHlr_bv64_coord_ok hdyI hdyB; have hdz := vkHlr_bv64_coord_ok hdzI hdzB
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add,
              vkHlr_bv64_ofInt_sub] at huuE hvvE hddE huvE hudE hvdE hc
            have hOk : VkHlrCameraOk cam :=
              ⟨⟨hsOk, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hdx, hdy, hdz⟩,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hux huy huz hux huy huz) hs2R).mp huuE,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hvx hvy hvz hvx hvy hvz) hs2R).mp hvvE,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hdx hdy hdz hdx hdy hdz) hs2R).mp hddE,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hux huy huz hvx hvy hvz) h0R).mp huvE,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hux huy huz hdx hdy hdz) h0R).mp hudE,
               (vkHlr_bv64_ofInt_eq_iff (hDotR _ _ _ _ _ _ hvx hvy hvz hdx hdy hdz) h0R).mp hvdE,
               (vkHlr_bv64_ofInt_eq_iff (hDetR_of hux huy huz hvx hvy hvz hdx hdy hdz) hs3R).mp hc⟩
            exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩

/-- 4. WP proof for `brep_vkhlr_classify_face`. -/
public theorem brep_vkhlr_classify_face_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrClassifyFaceSpec xs m Q X →
      Func.wp Γ brep_vkhlr_classify_face.body xs m Q X := by
  dsimp only [brep_vkhlr_classify_face]
  rintro ⟨camPtr, nx, ny, nz, ⟨⟩⟩ m Q X ⟨cam, hRo, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  dsimp only [Func.wp, brep_vkhlr_classify_face_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRo, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_cls_post (fun h => hc (hIff.mpr h.1)) hQ
    · ftactic => exact vkHlr_fail6_cls_post (fun h => vkHlr_bv64_bv_coord_fail hc h.2.1) hQ
    · ftactic => exact vkHlr_fail6_cls_post (fun h => vkHlr_bv64_bv_coord_fail hc h.2.2.1) hQ
    · ftactic => exact vkHlr_fail6_cls_post (fun h => vkHlr_bv64_bv_coord_fail hc h.2.2.2.1) hQ
    · ftactic =>
        have ⟨h0x, h0y, h0z⟩ := (vkHlr_bv64_or3_eq_zero_iff nx ny nz).mp hc
        exact vkHlr_fail6_cls_post (fun h => by
          rcases h.2.2.2.2 with h1 | h1 | h1
          · exact h1 (by rw [h0x]; rfl)
          · exact h1 (by rw [h0y]; rfl)
          · exact h1 (by rw [h0z]; rfl)) hQ
    ftactic =>
    rename_i hCam1 hnxB hnyB hnzB
    have hNzBv := hc
    have hCamOk : VkHlrCameraOk cam := hIff.mp hCam1
    have hnx := vkHlr_bv64_bv_coord_ok hnxB
    have hny := vkHlr_bv64_bv_coord_ok hnyB
    have hnz := vkHlr_bv64_bv_coord_ok hnzB
    have hNz : nx.toInt ≠ 0 ∨ ny.toInt ≠ 0 ∨ nz.toInt ≠ 0 := by
      rw [← BitVec.ofInt_toInt (x := nx), ← BitVec.ofInt_toInt (x := ny),
        ← BitVec.ofInt_toInt (x := nz)] at hNzBv
      exact vkHlr_nz3_of_or3_ne (vkHlr_bv64_toInt_inI64 nx) (vkHlr_bv64_toInt_inI64 ny)
        (vkHlr_bv64_toInt_inI64 nz) hNzBv
    have hNwf : VkHlrNormalWf nx.toInt ny.toInt nz.toInt := ⟨hnx, hny, hnz, hNz⟩
    rcases hRo with ⟨_, _, _, _, _, _, _, _, _, _, ldx, ldy, ldz, _, _, _, _⟩
    have hdx := hCamOk.1.2.2.2.2.2.2.2.2.2.2.1
    have hdy := hCamOk.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hdz := hCamOk.1.2.2.2.2.2.2.2.2.2.2.2.2
    have hDotI : vkHlrInI64 (nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz) := by
      have m1 := vkHlr_abs_mul_le hnx hdx; have m2 := vkHlr_abs_mul_le hny hdy
      have m3 := vkHlr_abs_mul_le hnz hdz
      exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 36)
        ⟨by unfold vkHlrCoordBound at m1 m2 m3; omega,
         by unfold vkHlrCoordBound at m1 m2 m3; omega⟩ (by decide)
    have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldz
      fsteps_nogrp
      · ftactic =>
          have hPos : 0 < nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz := by
            rw [← BitVec.ofInt_toInt (x := nx), ← BitVec.ofInt_toInt (x := ny),
              ← BitVec.ofInt_toInt (x := nz), vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_mul,
              vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add, vkHlr_bv64_ofInt_add] at hc
            exact (vkHlr_bv64_ofInt_slt_true_iff h0I hDotI).mp hc
          exact hQ.val 1#64 (Or.inr (Or.inl rfl))
            ⟨fun h => absurd h (by decide), fun h => False.elim (h ⟨hCamOk, hNwf⟩)⟩
            (fun _ => by unfold vkHlrClassifyFaceCode; dsimp only; simp only [hPos, ite_true]; rfl)
      · ftactic =>
          rename_i hNotPos
          have hEq0 : nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz = 0 := by
            rw [← BitVec.ofInt_toInt (x := nx), ← BitVec.ofInt_toInt (x := ny),
              ← BitVec.ofInt_toInt (x := nz), vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_mul,
              vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add, vkHlr_bv64_ofInt_add] at hc
            exact (vkHlr_bv64_ofInt_eq_zero_iff hDotI).mp hc
          exact hQ.val 2#64 (Or.inr (Or.inr (Or.inl rfl)))
            ⟨fun h => absurd h (by decide), fun h => False.elim (h ⟨hCamOk, hNwf⟩)⟩
            (fun _ => by unfold vkHlrClassifyFaceCode; dsimp only; rw [hEq0]; rfl)
      · ftactic =>
          rename_i hNotPos
          have hLe : nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz ≤ 0 := by
            rw [← BitVec.ofInt_toInt (x := nx), ← BitVec.ofInt_toInt (x := ny),
              ← BitVec.ofInt_toInt (x := nz), vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_mul,
              vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add, vkHlr_bv64_ofInt_add] at hNotPos
            exact (vkHlr_bv64_ofInt_slt_false_iff h0I hDotI).mp hNotPos
          have hNe : nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz ≠ 0 := by
            rw [← BitVec.ofInt_toInt (x := nx), ← BitVec.ofInt_toInt (x := ny),
              ← BitVec.ofInt_toInt (x := nz), vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_mul,
              vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add, vkHlr_bv64_ofInt_add] at hc
            exact fun h0 => hc ((vkHlr_bv64_ofInt_eq_zero_iff hDotI).mpr h0)
          exact hQ.val 0#64 (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun h => False.elim (h ⟨hCamOk, hNwf⟩)⟩
            (fun _ => by
              unfold vkHlrClassifyFaceCode; dsimp only
              have hnp : ¬ (0 < nx.toInt * cam.dx + ny.toInt * cam.dy + nz.toInt * cam.dz) :=
                by omega
              simp only [hnp, hNe, ite_false]; rfl)

/-- 5. WP proof for `brep_vkhlr_project_pt`. -/
public theorem brep_vkhlr_project_pt_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrProjectPtSpec xs m Q X →
      Func.wp Γ brep_vkhlr_project_pt.body xs m Q X := by
  dsimp only [brep_vkhlr_project_pt]
  rintro ⟨camPtr, ptPtr, outPtr, ⟨⟩⟩ m Q X ⟨cam, pt, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoP := vkHlr_pt3RoAt_frame hm (fun mR h => (hRoR mR h).2)
  dsimp only [Func.wp, brep_vkhlr_project_pt_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_mut_post (fun h => hc (hIff.mpr h.1)) hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIff.mp hc
    rcases hRoP with ⟨hxI, hyI, hzI, _, lx, ly, lz, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hxI hc h.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hyI hc h.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hzI hc h.2.2.2) hQ
      ftactic =>
      rename_i hxB hyB
      have hPtWf : VkHlrPt3Wf pt :=
        ⟨vkHlr_bv64_coord_ok hxI hxB, vkHlr_bv64_coord_ok hyI hyB, vkHlr_bv64_coord_ok hzI hc⟩
      rcases hRoC with ⟨hCI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, ls, _,
        _, _⟩
      let pp := vkHlrProjectPt cam pt.x pt.y pt.z
      have hBnd := vkHlr_projectPt_bound hCamOk.1 hPtWf.1 hPtWf.2.1 hPtWf.2.2
      obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := vkHlr_store_projPtSlot pp
        (vkHlr_inI64_of_bound hBnd.1 (by decide))
        (vkHlr_inI64_of_bound hBnd.2.1 (by decide))
        (vkHlr_inI64_of_bound hBnd.2.2 (by decide))
        hCI.2.2.2.2.2.2.2.2.2.2.2.2.1 hm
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
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ls
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 pp.u)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok0
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 pp.v)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok1
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 pp.depth)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok2
        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok3
        fsteps_nogrp
        ftactic =>
        exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hCamOk, hPtWf⟩, fun _ => rfl⟩
          (fun _ => hm4) (fun h => absurd rfl h)

/-- 6. WP proof for `brep_vkhlr_project_edge_seg`. -/
public theorem brep_vkhlr_project_edge_seg_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrProjectEdgeSegSpec xs m Q X →
      Func.wp Γ brep_vkhlr_project_edge_seg.body xs m Q X := by
  dsimp only [brep_vkhlr_project_edge_seg]
  rintro ⟨camPtr, p0Ptr, p1Ptr, kindBv, outPtr, ⟨⟩⟩ m Q X ⟨cam, p0, p1, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRo0 := vkHlr_pt3RoAt_frame hm (fun mR h => (hRoR mR h).2.1)
  have hRo1 := vkHlr_pt3RoAt_frame hm (fun mR h => (hRoR mR h).2.2)
  let q0 := vkHlrProjectPt cam p0.x p0.y p0.z
  let q1 := vkHlrProjectPt cam p1.x p1.y p1.z
  dsimp only [Func.wp, brep_vkhlr_project_edge_seg_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_mut_post (fun h => hc (hIff.mpr h.1)) hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIff.mp hc
    rcases hRo0 with ⟨hx0I, hy0I, hz0I, _, lx0, ly0, lz0, _⟩
    rcases hRo1 with ⟨hx1I, hy1I, hz1I, _, lx1, ly1, lz1, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz0
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lx1
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ly1
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lz1
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hx0I hc h.2.1.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hy0I hc h.2.1.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hz0I hc h.2.1.2.2) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hx1I hc h.2.2.1.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h =>
        vkHlr_bv64_coord_fail hy1I hc h.2.2.1.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h =>
        vkHlr_bv64_coord_fail hz1I hc h.2.2.1.2.2) hQ
      ftactic =>
      rename_i hx0B hy0B hz0B hx1B hy1B
      have hp0Wf : VkHlrPt3Wf p0 :=
        ⟨vkHlr_bv64_coord_ok hx0I hx0B, vkHlr_bv64_coord_ok hy0I hy0B,
          vkHlr_bv64_coord_ok hz0I hz0B⟩
      have hp1Wf : VkHlrPt3Wf p1 :=
        ⟨vkHlr_bv64_coord_ok hx1I hx1B, vkHlr_bv64_coord_ok hy1I hy1B, vkHlr_bv64_coord_ok hz1I hc⟩
      have hB0 := vkHlr_projectPt_bound hCamOk.1 hp0Wf.1 hp0Wf.2.1 hp0Wf.2.2
      have hB1 := vkHlr_projectPt_bound hCamOk.1 hp1Wf.1 hp1Wf.2.1 hp1Wf.2.2
      have hu0I := vkHlr_inI64_of_bound hB0.1 (by decide)
      have hv0I := vkHlr_inI64_of_bound hB0.2.1 (by decide)
      have hz0I' := vkHlr_inI64_of_bound hB0.2.2 (by decide)
      have hu1I := vkHlr_inI64_of_bound hB1.1 (by decide)
      have hv1I := vkHlr_inI64_of_bound hB1.2.1 (by decide)
      have hz1I' := vkHlr_inI64_of_bound hB1.2.2 (by decide)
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
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hu0I hc h.2.2.2.1.1) hQ
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hv0I hc h.2.2.2.1.2.1) hQ
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hz0I' hc h.2.2.2.1.2.2) hQ
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hu1I hc h.2.2.2.2.1) hQ
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hv1I hc h.2.2.2.2.2.1) hQ
        · ftactic =>
            rw [vkHlr_bv64_dot3_sub_toNat] at hc
            exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hz1I' hc h.2.2.2.2.2.2) hQ
        ftactic =>
        rename_i hu0B hv0B hz0B hu1B hv1B
        rw [vkHlr_bv64_dot3_sub_toNat] at hu0B hv0B hz0B hu1B hv1B hc
        have hq0B : VkHlrProjPtBounded q0 :=
          ⟨vkHlr_bv64_coord_ok hu0I hu0B, vkHlr_bv64_coord_ok hv0I hv0B,
            vkHlr_bv64_coord_ok hz0I' hz0B⟩
        have hq1B : VkHlrProjPtBounded q1 :=
          ⟨vkHlr_bv64_coord_ok hu1I hu1B, vkHlr_bv64_coord_ok hv1I hv1B,
            vkHlr_bv64_coord_ok hz1I' hc⟩
        let outE : VkHlrProjEdgeModel :=
          { u0 := q0.u, v0 := q0.v, z0 := q0.depth, u1 := q1.u, v1 := q1.v, z1 := q1.depth
            edgeKind := kindBv.toNat, srcEdgeId := 0 }
        have hZeroLt : (0 : Nat) < 2 ^ 64 := by decide
        obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ := vkHlr_store_projEdgeSlot outE
          hu0I hv0I hz0I' hu1I hv1I hz1I' kindBv.isLt hZeroLt hm
        sym =>
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.u0)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok0
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.v0)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok1
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.z0)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok2
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.u1)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok3
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.v1)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok4
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 outE.z1)
              (by
                simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                rfl) ok5
          fsteps_nogrp; ftactic =>
            apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 kindBv.toNat)
              (BitVec.eq_of_toNat_eq (vkHlr_bv64_ofNat_toNat kindBv.isLt).symm) ok6
          fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok7
          fsteps_nogrp
          ftactic =>
          exact hQ.val 1#64 _ (Or.inl rfl)
            ⟨fun _ => ⟨hCamOk, hp0Wf, hp1Wf, hq0B, hq1B⟩, fun _ => rfl⟩
            (fun _ => hm8) (fun h => absurd rfl h)

/-- 9. WP proof for `brep_vkhlr_emit_cyl_silh`. -/
public theorem brep_vkhlr_emit_cyl_silh_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrEmitCylSilhSpec xs m Q X →
      Func.wp Γ brep_vkhlr_emit_cyl_silh.body xs m Q X := by
  dsimp only [brep_vkhlr_emit_cyl_silh]
  rintro ⟨camPtr, cylPtr, outPtr, ⟨⟩⟩ m Q X ⟨cam, cyl, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoCyl := vkHlr_cylInRoAt_frame hm (fun mR h => (hRoR mR h).2)
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  have h1I : vkHlrInI64 1 := ⟨by decide, by decide⟩
  have hMI : vkHlrInI64 262144 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_emit_cyl_silh_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_mut_post (fun h => hc (hIff.mpr h.1)) hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIff.mp hc
    rcases hRoCyl with ⟨hcxI, hcyI, hczI, haxI, hayI, hazI, hrI, _, lcx, lcy, lcz, lax, lay, laz,
      lr, _⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lax
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lay
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 laz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hcxI hc h.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hcyI hc h.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hczI hc h.2.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h =>
        vkHlr_bv64_coord_fail haxI hc h.2.2.2.2.1.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h =>
        vkHlr_bv64_coord_fail hayI hc h.2.2.2.2.1.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h =>
        vkHlr_bv64_coord_fail hazI hc h.2.2.2.2.1.2.2.1) hQ
      · ftactic =>
          have ⟨h0x, h0y, h0z⟩ := (vkHlr_bv64_or3_eq_zero_iff _ _ _).mp hc
          exact vkHlr_fail6_mut_post (fun h => by
            rcases h.2.2.2.2.1.2.2.2 with h1 | h1 | h1
            · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff haxI).mp h0x)
            · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff hayI).mp h0y)
            · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff hazI).mp h0z)) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => by
          have := (vkHlr_bv64_ofInt_slt_true_iff hrI h1I).mp hc; have := h.2.2.2.2.2.1; omega) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => by
          have := (vkHlr_bv64_ofInt_slt_true_iff hMI hrI).mp hc
          have := h.2.2.2.2.2.2; unfold vkHlrCoordBound at this; omega) hQ
      ftactic =>
      rename_i hcxB hcyB hczB haxB hayB hazB haNzBv hrGe
      have hcx := vkHlr_bv64_coord_ok hcxI hcxB; have hcy := vkHlr_bv64_coord_ok hcyI hcyB
      have hcz := vkHlr_bv64_coord_ok hczI hczB; have hax := vkHlr_bv64_coord_ok haxI haxB
      have hay := vkHlr_bv64_coord_ok hayI hayB; have haz := vkHlr_bv64_coord_ok hazI hazB
      have haNz := vkHlr_nz3_of_or3_ne haxI hayI hazI haNzBv
      have hrOk : vkHlrValidScale cyl.radius :=
        ⟨(vkHlr_bv64_ofInt_slt_false_iff hrI h1I).mp hrGe,
         (vkHlr_bv64_ofInt_slt_false_iff hMI hrI).mp hc⟩
      have hCylWf : VkHlrCylInWf cyl := ⟨hcx, hcy, hcz, ⟨hax, hay, haz, haNz⟩, hrOk⟩
      rcases hRoC with ⟨hCI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, ls, _,
        _, _⟩
      let o := vkHlrEmitCylSilh cam cyl
      have hBndC := vkHlr_projectPt_bound hCamOk.1 hcx hcy hcz
      have hux := hCamOk.1.2.2.2.2.1; have huy := hCamOk.1.2.2.2.2.2.1
      have huz := hCamOk.1.2.2.2.2.2.2.1; have hvx := hCamOk.1.2.2.2.2.2.2.2.1
      have hvy := hCamOk.1.2.2.2.2.2.2.2.2.1; have hvz := hCamOk.1.2.2.2.2.2.2.2.2.2.1
      have hdx := hCamOk.1.2.2.2.2.2.2.2.2.2.2.1; have hdy := hCamOk.1.2.2.2.2.2.2.2.2.2.2.2.1
      have hdz := hCamOk.1.2.2.2.2.2.2.2.2.2.2.2.2
      have hCrossB : ∀ p1 p2 q1 q2 : Int, vkHlrInCoord p1 → vkHlrInCoord p2 →
          vkHlrInCoord q1 → vkHlrInCoord q2 → -(2 ^ 37 : Int) ≤ p1 * q2 - p2 * q1 ∧
            p1 * q2 - p2 * q1 ≤ 2 ^ 37 := fun p1 p2 q1 q2 hp1 hp2 hq1 hq2 => by
        have m1 := vkHlr_abs_mul_le hp1 hq2; have m2 := vkHlr_abs_mul_le hp2 hq1
        unfold vkHlrCoordBound at m1 m2; omega
      have htxB : -(2 ^ 37 : Int) ≤ o.tx ∧ o.tx ≤ 2 ^ 37 :=
        hCrossB cyl.ay cyl.az cam.dy cam.dz hay haz hdy hdz
      have htyB : -(2 ^ 37 : Int) ≤ o.ty ∧ o.ty ≤ 2 ^ 37 :=
        hCrossB cyl.az cyl.ax cam.dz cam.dx haz hax hdz hdx
      have htzB : -(2 ^ 37 : Int) ≤ o.tz ∧ o.tz ≤ 2 ^ 37 :=
        hCrossB cyl.ax cyl.ay cam.dx cam.dy hax hay hdx hdy
      have htxI := vkHlr_inI64_of_bound htxB (by decide)
      have htyI := vkHlr_inI64_of_bound htyB (by decide)
      have htzI := vkHlr_inI64_of_bound htzB (by decide)
      have hDotA : ∀ b1 b2 b3 : Int, vkHlrInCoord b1 → vkHlrInCoord b2 → vkHlrInCoord b3 →
          vkHlrInI64 (b1 * cyl.ax + b2 * cyl.ay + b3 * cyl.az) := fun b1 b2 b3 hb1 hb2 hb3 => by
        have m1 := vkHlr_abs_mul_le hb1 hax; have m2 := vkHlr_abs_mul_le hb2 hay
        have m3 := vkHlr_abs_mul_le hb3 haz
        exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 36)
          ⟨by unfold vkHlrCoordBound at m1 m2 m3; omega,
           by unfold vkHlrCoordBound at m1 m2 m3; omega⟩ (by decide)
      have hDotT : ∀ b1 b2 b3 : Int, vkHlrInCoord b1 → vkHlrInCoord b2 → vkHlrInCoord b3 →
          vkHlrInI64 (o.tx * b1 + o.ty * b2 + o.tz * b3) := fun b1 b2 b3 hb1 hb2 hb3 => by
        have m1 := vkHlr_abs_mul_le htxB hb1; have m2 := vkHlr_abs_mul_le htyB hb2
        have m3 := vkHlr_abs_mul_le htzB hb3
        exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 55)
          ⟨by unfold vkHlrCoordBound at m1 m2 m3; omega,
           by unfold vkHlrCoordBound at m1 m2 m3; omega⟩ (by decide)
      have hHasLt : o.hasSilh < 2 ^ 64 := by dsimp only [o, vkHlrEmitCylSilh]; split <;> decide
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14,
        ok15, hm16⟩ :=
        vkHlr_store_cylSilhOutSlot o hHasLt htxI htyI htzI
          (vkHlr_inI64_of_bound hBndC.1 (by decide))
          (vkHlr_inI64_of_bound hBndC.2.1 (by decide))
          (vkHlr_inI64_of_bound hBndC.2.2 (by decide))
          (hDotA _ _ _ hux huy huz) (hDotA _ _ _ hvx hvy hvz) (hDotA _ _ _ hdx hdy hdz)
          (hDotT _ _ _ hux huy huz) (hDotT _ _ _ hvx hvy hvz) hrI
          hCI.2.2.2.2.2.2.2.2.2.2.2.2.1 h0I h0I hm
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
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ls
        fsteps_nogrp
        ftactic =>
        apply wp_join_group (ts := [i64])
          (P := fun (hasBv, ()) m1 => m1 = m ∧ hasBv = BitVec.ofNat 64 o.hasSilh)
        · rintro _Jp ⟨hasBv, ⟨⟩⟩ m1 ⟨rfl, hHasEq⟩
          sym =>
            fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hHasEq ok0
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tx)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok1
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.ty)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok2
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tz)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok3
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cu)
                (by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                  rfl) ok4
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cv)
                (by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                  rfl) ok5
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cz)
                (by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                  rfl) ok6
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.au)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok7
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.av)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok8
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.az)
                (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok9
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tu)
                (by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                  rfl) ok10
            fsteps_nogrp; ftactic =>
              apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tv)
                (by
                  simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                  rfl) ok11
            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok12
            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok13
            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok14
            fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok15
            fsteps_nogrp
            ftactic =>
            exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hCamOk, hCylWf⟩, fun _ => rfl⟩
              (fun _ => hm16) (fun h => absurd rfl h)
        · intro _Jp _hJp
          sym =>
            fsteps_nogrp
            · ftactic =>
                have ⟨h0x, h0y, h0z⟩ := (vkHlr_bv64_or3_eq_zero_iff _ _ _).mp hc
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub] at h0x h0y h0z
                have ht0 : o.tx = 0 ∧ o.ty = 0 ∧ o.tz = 0 :=
                  ⟨(vkHlr_bv64_ofInt_eq_zero_iff htxI).mp h0x,
                   (vkHlr_bv64_ofInt_eq_zero_iff htyI).mp h0y,
                   (vkHlr_bv64_ofInt_eq_zero_iff htzI).mp h0z⟩
                refine ⟨rfl, ?_⟩
                dsimp only [o, vkHlrEmitCylSilh] at ht0 ⊢; simp only [ht0]; rfl
            · ftactic =>
                have hNzBv : ((BitVec.ofInt 64 o.tx ||| BitVec.ofInt 64 o.ty) |||
                  BitVec.ofInt 64 o.tz) ≠ 0#64 := by
                  intro h0; apply hc
                  dsimp only [o, vkHlrEmitCylSilh] at h0
                  have h1 : BitVec.ofInt 64 cyl.ay * BitVec.ofInt 64 cam.dz -
                      BitVec.ofInt 64 cyl.az * BitVec.ofInt 64 cam.dy |||
                    BitVec.ofInt 64 cyl.az * BitVec.ofInt 64 cam.dx -
                      BitVec.ofInt 64 cyl.ax * BitVec.ofInt 64 cam.dz |||
                    BitVec.ofInt 64 cyl.ax * BitVec.ofInt 64 cam.dy -
                      BitVec.ofInt 64 cyl.ay * BitVec.ofInt 64 cam.dx = 0#64 := by
                    simpa only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub] using h0
                  exact h1
                have hNz := vkHlr_nz3_of_or3_ne htxI htyI htzI hNzBv
                have hNot0 : ¬ (o.tx = 0 ∧ o.ty = 0 ∧ o.tz = 0) := by
                  rintro ⟨a, b, c⟩; rcases hNz with h | h | h <;> exact h (by assumption)
                refine ⟨rfl, ?_⟩
                dsimp only [o, vkHlrEmitCylSilh] at hNot0 ⊢; simp only [hNot0, ite_false]; rfl

/-- 10. WP proof for `brep_vkhlr_emit_sphere_silh`. -/
public theorem brep_vkhlr_emit_sphere_silh_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec) :
    ∀ xs m Q X, brepVkHlrEmitSphereSilhSpec xs m Q X →
      Func.wp Γ brep_vkhlr_emit_sphere_silh.body xs m Q X := by
  dsimp only [brep_vkhlr_emit_sphere_silh]
  rintro ⟨camPtr, sphPtr, outPtr, ⟨⟩⟩ m Q X ⟨cam, sph, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoS := vkHlr_sphereInRoAt_frame hm (fun mR h => (hRoR mR h).2)
  have h0I : vkHlrInI64 0 := ⟨by decide, by decide⟩
  have h1I : vkHlrInI64 1 := ⟨by decide, by decide⟩
  have hMI : vkHlrInI64 262144 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_emit_sphere_silh_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_mut_post (fun h => hc (hIff.mpr h.1)) hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIff.mp hc
    rcases hRoS with ⟨hcxI, hcyI, hczI, hrI, lcx, lcy, lcz, lr⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcx
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcy
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcz
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hcxI hc h.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hcyI hc h.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hczI hc h.2.2.2.1) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => by
          have := (vkHlr_bv64_ofInt_slt_true_iff hrI h1I).mp hc; have := h.2.2.2.2.1; omega) hQ
      · ftactic => exact vkHlr_fail6_mut_post (fun h => by
          have := (vkHlr_bv64_ofInt_slt_true_iff hMI hrI).mp hc
          have := h.2.2.2.2.2; unfold vkHlrCoordBound at this; omega) hQ
      ftactic =>
      rename_i hcxB hcyB hczB hrGe
      have hcx := vkHlr_bv64_coord_ok hcxI hcxB; have hcy := vkHlr_bv64_coord_ok hcyI hcyB
      have hcz := vkHlr_bv64_coord_ok hczI hczB
      have hrOk : vkHlrValidScale sph.radius :=
        ⟨(vkHlr_bv64_ofInt_slt_false_iff hrI h1I).mp hrGe,
         (vkHlr_bv64_ofInt_slt_false_iff hMI hrI).mp hc⟩
      have hSphWf : VkHlrSphereInWf sph := ⟨hcx, hcy, hcz, hrOk⟩
      rcases hRoC with ⟨hCI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, ls, _,
        _, _⟩
      let o := vkHlrEmitSphereSilh cam sph
      have hBnd := vkHlr_projectPt_bound hCamOk.1 hcx hcy hcz
      have hsC : vkHlrInCoord cam.s :=
        ⟨by have := hCamOk.1.1.1; unfold vkHlrCoordBound; omega, hCamOk.1.1.2⟩
      have hrC : vkHlrInCoord sph.radius :=
        ⟨by have := hrOk.1; unfold vkHlrCoordBound; omega, hrOk.2⟩
      have hrsI : vkHlrInI64 (cam.s * sph.radius) :=
        vkHlr_inI64_of_bound (vkHlr_abs_mul_le hsC hrC) (by decide)
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ := vkHlr_store_sphereSilhOutSlot o
        (vkHlr_inI64_of_bound hBnd.1 (by decide))
        (vkHlr_inI64_of_bound hBnd.2.1 (by decide))
        (vkHlr_inI64_of_bound hBnd.2.2 (by decide)) hrsI hrI
        hCI.2.2.2.2.2.2.2.2.2.2.2.2.1 h0I h0I hm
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
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ls
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cu)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok0
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cv)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok1
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.cz)
            (by
              simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
              rfl) ok2
        fsteps_nogrp; ftactic =>
          apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.rScaled)
            (by simp only [vkHlr_bv64_ofInt_mul]; rfl) ok3
        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok4
        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok5
        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok6
        fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok7
        fsteps_nogrp
        ftactic =>
        exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hCamOk, hSphWf⟩, fun _ => rfl⟩
          (fun _ => hm8) (fun h => absurd rfl h)

/-- 11. WP proof for `brep_vkhlr_emit_cone_silh`. -/
public theorem brep_vkhlr_emit_cone_silh_wp (Γ : Env)
    (hCam : Γ.Has "brep_vkhlr_check_camera" brepVkHlrCheckCameraSpec)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec) :
    ∀ xs m Q X, brepVkHlrEmitConeSilhSpec xs m Q X →
      Func.wp Γ brep_vkhlr_emit_cone_silh.body xs m Q X := by
  dsimp only [brep_vkhlr_emit_cone_silh]
  rintro ⟨camPtr, conePtr, outPtr, ⟨⟩⟩ m Q X ⟨cam, cone, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoC := vkHlr_cameraRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoK := vkHlr_coneInRoAt_frame hm (fun mR h => (hRoR mR h).2)
  have h1I : vkHlrInI64 1 := ⟨by decide, by decide⟩
  have hCI8 : vkHlrInI64 8192 := ⟨by decide, by decide⟩
  dsimp only [Func.wp, brep_vkhlr_emit_cone_silh_body]
  apply wp_call_of_spec; apply hCam
  dsimp only [vals, Arg.val, brepVkHlrCheckCameraSpec]
  refine ⟨cam, hRoC, fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact vkHlr_fail6_mut_post (fun h => hc (hIff.mpr h.1)) hQ
    ftactic =>
    have hCamOk : VkHlrCameraOk cam := hIff.mp hc
    rcases hRoC with ⟨hCamI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, ldx, ldy, ldz, ls, _,
      _, _⟩
    rcases hRoK with ⟨hvxI, hvyI, hvzI, haxI, hayI, hazI, hrbI, hhcI,
      lvx0, lvy0, lvz0, lax, lay, laz, lrb, lhc⟩
    sym =>
      fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ls
      fsteps_nogrp
      · ftactic => exact vkHlr_fail6_mut_post (fun h => by
          have := (vkHlr_bv64_ofInt_slt_true_iff hCI8 hCamI.2.2.2.2.2.2.2.2.2.2.2.2.1).mp hc
          have := h.2.1; unfold vkHlrConeBound at this; omega) hQ
      ftactic =>
      have hsLe8 : cam.s ≤ vkHlrConeBound :=
        (vkHlr_bv64_ofInt_slt_false_iff hCI8 hCamI.2.2.2.2.2.2.2.2.2.2.2.2.1).mp hc
      sym =>
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvx0
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvy0
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvz0
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lax
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lay
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 laz
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lrb
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lhc
        fsteps_nogrp
        · ftactic => exact vkHlr_fail6_mut_post (fun h => vkHlr_bv64_coord_fail hvxI hc h.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h =>
          vkHlr_bv64_coord_fail hvyI hc h.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h =>
          vkHlr_bv64_coord_fail hvzI hc h.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h =>
          vkHlr_bv64_cone_fail haxI hc h.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h =>
          vkHlr_bv64_cone_fail hayI hc h.2.2.2.2.2.2.1) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h =>
          vkHlr_bv64_cone_fail hazI hc h.2.2.2.2.2.2.2.1) hQ
        · ftactic =>
            have ⟨h0x, h0y, h0z⟩ := (vkHlr_bv64_or3_eq_zero_iff _ _ _).mp hc
            exact vkHlr_fail6_mut_post (fun h => by
              rcases h.2.2.2.2.2.2.2.2.1 with h1 | h1 | h1
              · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff haxI).mp h0x)
              · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff hayI).mp h0y)
              · exact h1 ((vkHlr_bv64_ofInt_eq_zero_iff hazI).mp h0z)) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h => by
            have := (vkHlr_bv64_ofInt_slt_true_iff hrbI h1I).mp hc
            have := h.2.2.2.2.2.2.2.2.2.1.1; omega) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h => by
            have := (vkHlr_bv64_ofInt_slt_true_iff hCI8 hrbI).mp hc
            have := h.2.2.2.2.2.2.2.2.2.1.2; unfold vkHlrConeBound at this; omega) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h => by
            have := (vkHlr_bv64_ofInt_slt_true_iff hhcI h1I).mp hc
            have := h.2.2.2.2.2.2.2.2.2.2.1; omega) hQ
        · ftactic => exact vkHlr_fail6_mut_post (fun h => by
            have := (vkHlr_bv64_ofInt_slt_true_iff hCI8 hhcI).mp hc
            have := h.2.2.2.2.2.2.2.2.2.2.2; unfold vkHlrConeBound at this; omega) hQ
        ftactic =>
        rename_i hvxB hvyB hvzB haxB hayB hazB haNzBv hrbGe hrbLe hhcGe
        have hvx := vkHlr_bv64_coord_ok hvxI hvxB; have hvy := vkHlr_bv64_coord_ok hvyI hvyB
        have hvz := vkHlr_bv64_coord_ok hvzI hvzB
        have hax := vkHlr_bv64_cone_ok haxI haxB; have hay := vkHlr_bv64_cone_ok hayI hayB
        have haz := vkHlr_bv64_cone_ok hazI hazB
        have haNz := vkHlr_nz3_of_or3_ne haxI hayI hazI haNzBv
        have hrbOk : vkHlrValidConePos cone.rBase :=
          ⟨(vkHlr_bv64_ofInt_slt_false_iff hrbI h1I).mp hrbGe,
           (vkHlr_bv64_ofInt_slt_false_iff hCI8 hrbI).mp hrbLe⟩
        have hhcOk : vkHlrValidConePos cone.hCone :=
          ⟨(vkHlr_bv64_ofInt_slt_false_iff hhcI h1I).mp hhcGe,
           (vkHlr_bv64_ofInt_slt_false_iff hCI8 hhcI).mp hc⟩
        have hConeWf : VkHlrConeInWf cam cone :=
          ⟨hsLe8, hvx, hvy, hvz, hax, hay, haz, haNz, hrbOk, hhcOk⟩
        have ⟨hdxS, hdyS, hdzS⟩ := vkHlr_camera_viewDir_le_scale hCamOk
        have hdx8 : vkHlrInConeCoord cam.dx := ⟨by omega, by omega⟩
        have hdy8 : vkHlrInConeCoord cam.dy := ⟨by omega, by omega⟩
        have hdz8 : vkHlrInConeCoord cam.dz := ⟨by omega, by omega⟩
        let o := vkHlrEmitConeSilh cam cone
        have htxB : -(2 ^ 27 : Int) ≤ o.tx ∧ o.tx ≤ 2 ^ 27 := by
          have m1 := vkHlr_abs_mul_le hay hdz8; have m2 := vkHlr_abs_mul_le haz hdy8
          dsimp only [o, vkHlrEmitConeSilh]; unfold vkHlrConeBound at m1 m2; omega
        have htyB : -(2 ^ 27 : Int) ≤ o.ty ∧ o.ty ≤ 2 ^ 27 := by
          have m1 := vkHlr_abs_mul_le haz hdx8; have m2 := vkHlr_abs_mul_le hax hdz8
          dsimp only [o, vkHlrEmitConeSilh]; unfold vkHlrConeBound at m1 m2; omega
        have htzB : -(2 ^ 27 : Int) ≤ o.tz ∧ o.tz ≤ 2 ^ 27 := by
          have m1 := vkHlr_abs_mul_le hax hdy8; have m2 := vkHlr_abs_mul_le hay hdx8
          dsimp only [o, vkHlrEmitConeSilh]; unfold vkHlrConeBound at m1 m2; omega
        have hdaB : -(3 * 2 ^ 26 : Int) ≤ o.da ∧ o.da ≤ 3 * 2 ^ 26 := by
          have m1 := vkHlr_abs_mul_le hax hdx8; have m2 := vkHlr_abs_mul_le hay hdy8
          have m3 := vkHlr_abs_mul_le haz hdz8
          dsimp only [o, vkHlrEmitConeSilh]; unfold vkHlrConeBound at m1 m2 m3; omega
        have hNonneg : ∀ v : Int, 0 ≤ v * v := fun v => by
          rcases Int.le_total 0 v with h | h
          · exact Int.mul_nonneg h h
          · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
        have hCrossBnd : 0 ≤ o.tx * o.tx + o.ty * o.ty + o.tz * o.tz ∧
            o.tx * o.tx + o.ty * o.ty + o.tz * o.tz < 2 ^ 64 := by
          have m1 := vkHlr_abs_mul_le htxB htxB; have m2 := vkHlr_abs_mul_le htyB htyB
          have m3 := vkHlr_abs_mul_le htzB htzB
          have n1 := hNonneg o.tx; have n2 := hNonneg o.ty; have n3 := hNonneg o.tz; omega
        have hDa2Bnd : 0 ≤ o.da * o.da ∧ o.da * o.da < 2 ^ 64 := by
          have m := vkHlr_abs_mul_le hdaB hdaB; have n := hNonneg o.da; omega
        have hR2Bnd : 0 ≤ cone.rBase * cone.rBase ∧ cone.rBase * cone.rBase < 2 ^ 64 := by
          have hr8 : -(8192 : Int) ≤ cone.rBase ∧ cone.rBase ≤ 8192 := by
            have := hrbOk.1; have := hrbOk.2; unfold vkHlrConeBound at this; omega
          have m := vkHlr_abs_mul_le hr8 hr8; have n := hNonneg cone.rBase; omega
        have hH2Bnd : 0 ≤ cone.hCone * cone.hCone ∧ cone.hCone * cone.hCone < 2 ^ 64 := by
          have hh8 : -(8192 : Int) ≤ cone.hCone ∧ cone.hCone ≤ 8192 := by
            have := hhcOk.1; have := hhcOk.2; unfold vkHlrConeBound at this; omega
          have m := vkHlr_abs_mul_le hh8 hh8; have n := hNonneg cone.hCone; omega
        have hBndV := vkHlr_projectPt_bound hCamOk.1 hvx hvy hvz
        have haxC : vkHlrInCoord cone.ax := by
          unfold vkHlrInConeCoord vkHlrConeBound at hax; unfold vkHlrInCoord vkHlrCoordBound; omega
        have hayC : vkHlrInCoord cone.ay := by
          unfold vkHlrInConeCoord vkHlrConeBound at hay; unfold vkHlrInCoord vkHlrCoordBound; omega
        have hazC : vkHlrInCoord cone.az := by
          unfold vkHlrInConeCoord vkHlrConeBound at haz; unfold vkHlrInCoord vkHlrCoordBound; omega
        have hDotA : ∀ b1 b2 b3 : Int, vkHlrInCoord b1 → vkHlrInCoord b2 → vkHlrInCoord b3 →
            vkHlrInI64 (b1 * cone.ax + b2 * cone.ay + b3 * cone.az) :=
              fun b1 b2 b3 hb1 hb2 hb3 => by
          have m1 := vkHlr_abs_mul_le hb1 haxC; have m2 := vkHlr_abs_mul_le hb2 hayC
          have m3 := vkHlr_abs_mul_le hb3 hazC
          exact vkHlr_inI64_of_bound (A := 3 * 2 ^ 36)
            ⟨by unfold vkHlrCoordBound at m1 m2 m3; omega,
             by unfold vkHlrCoordBound at m1 m2 m3; omega⟩ (by decide)
        have hNGenLt : o.nGen < 2 ^ 64 := by
          dsimp only [o, vkHlrEmitConeSilh]; split <;> (try split) <;> decide
        have hCrossLt : o.crossNormSq < 2 ^ 64 :=
          Int.ofNat_lt.mp (by
            dsimp only [o, vkHlrEmitConeSilh] at hCrossBnd ⊢
            rw [Int.toNat_of_nonneg hCrossBnd.1]; exact hCrossBnd.2)
        have hazEqDa : o.az = o.da := by dsimp only [o, vkHlrEmitConeSilh]; grind
        obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, hm12⟩ :=
          vkHlr_store_coneSilhOutSlot o hNGenLt
            (vkHlr_inI64_of_bound htxB (by decide))
            (vkHlr_inI64_of_bound htyB (by decide))
            (vkHlr_inI64_of_bound htzB (by decide))
            (vkHlr_inI64_of_bound hdaB (by decide)) hCrossLt
            (vkHlr_inI64_of_bound hBndV.1 (by decide))
            (vkHlr_inI64_of_bound hBndV.2.1 (by decide))
            (vkHlr_inI64_of_bound hBndV.2.2 (by decide))
            (hDotA _ _ _ hCamOk.1.2.2.2.2.1 hCamOk.1.2.2.2.2.2.1 hCamOk.1.2.2.2.2.2.2.1)
            (hDotA _ _ _ hCamOk.1.2.2.2.2.2.2.2.1 hCamOk.1.2.2.2.2.2.2.2.2.1
              hCamOk.1.2.2.2.2.2.2.2.2.2.1)
            (hazEqDa ▸ vkHlr_inI64_of_bound hdaB (by decide)) hm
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
          apply wp_call_of_spec; apply hCmp
          dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
          have hArg1 : (BitVec.ofInt 64 cone.rBase * BitVec.ofInt 64 cone.rBase).toNat =
              (cone.rBase * cone.rBase).toNat := by
            rw [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_toNat_of_nonneg hR2Bnd.1 hR2Bnd.2]
          have hArg2 : ((BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dx +
              BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dy +
              BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dz) *
              (BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dx +
              BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dy +
              BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dz)).toNat = (o.da * o.da).toNat := by
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
            exact vkHlr_bv64_ofInt_toNat_of_nonneg hDa2Bnd.1 hDa2Bnd.2
          have hArg3 : (BitVec.ofInt 64 cone.hCone * BitVec.ofInt 64 cone.hCone).toNat =
              (cone.hCone * cone.hCone).toNat := by
            rw [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_toNat_of_nonneg hH2Bnd.1 hH2Bnd.2]
          have hArg4 :
              ((BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dz -
                BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dy) *
               (BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dz -
                BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dy) +
               (BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dx -
                BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dz) *
               (BitVec.ofInt 64 cone.az * BitVec.ofInt 64 cam.dx -
                BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dz) +
               (BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dy -
                BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dx) *
               (BitVec.ofInt 64 cone.ax * BitVec.ofInt 64 cam.dy -
                BitVec.ofInt 64 cone.ay * BitVec.ofInt 64 cam.dx)).toNat = o.crossNormSq := by
            simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_add]
            exact vkHlr_bv64_ofInt_toNat_of_nonneg hCrossBnd.1 hCrossBnd.2
          rw [hArg1, hArg2, hArg3, hArg4]
          apply wp_join_group (ts := [i64])
            (P := fun (ngBv, ()) m1 => m1 = m ∧ ngBv = BitVec.ofNat 64 o.nGen)
          · rintro _Jp ⟨ngBv, ⟨⟩⟩ m1 ⟨rfl, hNgEq⟩
            sym =>
              fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hNgEq ok0
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tx)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok1
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.ty)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok2
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.tz)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl) ok3
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.da)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok4
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofNat 64 o.crossNormSq)
                  (BitVec.eq_of_toNat_eq (by rw [hArg4, vkHlr_bv64_ofNat_toNat hCrossLt])) ok5
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.vu)
                  (by simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                    vkHlr_bv64_ofInt_add]; rfl) ok6
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.vv)
                  (by simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                    vkHlr_bv64_ofInt_add]; rfl) ok7
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.vz)
                  (by simp only [vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_mul,
                    vkHlr_bv64_ofInt_add]; rfl) ok8
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.au)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok9
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.av)
                  (by simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl) ok10
              fsteps_nogrp; ftactic =>
                apply vkHlr_wp_store64_eq (v' := BitVec.ofInt 64 o.az)
                  (by
                    rw [hazEqDa]; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                    rfl) ok11
              fsteps_nogrp
              ftactic =>
              exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hCamOk, hConeWf⟩, fun _ => rfl⟩
                (fun _ => hm12) (fun h => absurd rfl h)
          · intro _Jp _hJp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine ⟨rfl, ?_⟩
                  have h1 : vkHlrCmpMulNat (cone.rBase * cone.rBase).toNat (o.da * o.da).toNat
                      (cone.hCone * cone.hCone).toNat o.crossNormSq = 1 := by
                    have h := congrArg BitVec.toNat hc
                    rw [vkHlr_bv64_ofNat_toNat (by
                      unfold vkHlrCmpMulNat
                      split <;> (try split) <;> decide)] at h
                    exact h
                  dsimp only [o, vkHlrEmitConeSilh] at h1 ⊢
                  unfold vkHlrCmpMulNat at h1
                  split at h1
                  · rename_i hlt; simp only [hlt, ite_true]; rfl
                  · split at h1 <;> exact absurd h1 (by decide)
              · ftactic =>
                  have hNe1 := hc
                  apply wp_join_group (ts := [i64])
                    (P := fun (ngBv, ()) m1 => m1 = m ∧ ngBv = BitVec.ofNat 64 o.nGen)
                  · rintro _J2 ⟨ngBv, ⟨⟩⟩ m1 hEq; sym => fsteps_nogrp; ftactic => exact hEq
                  · intro _J2 _hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ?_⟩
                          have h0 : vkHlrCmpMulNat (cone.rBase * cone.rBase).toNat (o.da *
                            o.da).toNat
                              (cone.hCone * cone.hCone).toNat o.crossNormSq = 0 := by
                            have h := congrArg BitVec.toNat hc
                            rw [vkHlr_bv64_ofNat_toNat (by
                              unfold vkHlrCmpMulNat
                              split <;> (try split) <;> decide)] at h
                            exact h
                          dsimp only [o, vkHlrEmitConeSilh] at h0 ⊢
                          unfold vkHlrCmpMulNat at h0
                          split at h0
                          · exact absurd h0 (by decide)
                          · split at h0
                            · exact absurd h0 (by decide)
                            · rename_i hnl hng
                              have heq : (cone.rBase * cone.rBase).toNat * (o.da * o.da).toNat =
                                  (cone.hCone * cone.hCone).toNat * o.crossNormSq := by
                                dsimp only [o, vkHlrEmitConeSilh]; omega
                              dsimp only [o, vkHlrEmitConeSilh] at heq
                              rw [heq]; simp only [Nat.lt_irrefl, ite_false, ite_true]; rfl
                      · ftactic =>
                          refine ⟨rfl, ?_⟩
                          dsimp only [o, vkHlrEmitConeSilh] at hNe1 hc ⊢
                          by_cases hlt : (cone.rBase * cone.rBase).toNat *
                              ((cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz) *
                               (cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz)).toNat <
                              (cone.hCone * cone.hCone).toNat *
                              ((cone.ay * cam.dz - cone.az * cam.dy) * (cone.ay * cam.dz -
                                cone.az * cam.dy) +
                               (cone.az * cam.dx - cone.ax * cam.dz) * (cone.az * cam.dx -
                                 cone.ax * cam.dz) +
                               (cone.ax * cam.dy - cone.ay * cam.dx) * (cone.ax * cam.dy -
                                 cone.ay * cam.dx)).toNat
                          · exact False.elim (hNe1 (by
                              unfold vkHlrCmpMulNat
                              simp only [hlt, ite_true]; rfl))
                          · by_cases heq : (cone.rBase * cone.rBase).toNat *
                                ((cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz) *
                                 (cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz)).toNat =
                                (cone.hCone * cone.hCone).toNat *
                                ((cone.ay * cam.dz - cone.az * cam.dy) * (cone.ay * cam.dz -
                                  cone.az * cam.dy) +
                                 (cone.az * cam.dx - cone.ax * cam.dz) * (cone.az * cam.dx -
                                   cone.ax * cam.dz) +
                                 (cone.ax * cam.dy - cone.ay * cam.dx) * (cone.ax * cam.dy -
                                   cone.ay * cam.dx)).toNat
                            · have hng : ¬ ((cone.hCone * cone.hCone).toNat *
                                  ((cone.ay * cam.dz - cone.az * cam.dy) * (cone.ay * cam.dz -
                                    cone.az * cam.dy) +
                                   (cone.az * cam.dx - cone.ax * cam.dz) * (cone.az * cam.dx -
                                     cone.ax * cam.dz) +
                                   (cone.ax * cam.dy - cone.ay * cam.dx) * (cone.ax * cam.dy -
                                     cone.ay * cam.dx)).toNat <
                                  (cone.rBase * cone.rBase).toNat *
                                  ((cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz) *
                                   (cone.ax * cam.dx + cone.ay * cam.dy +
                                     cone.az * cam.dz)).toNat) := by omega
                              exact False.elim (hc (by
                                unfold vkHlrCmpMulNat
                                simp only [hlt, hng, ite_false]; rfl))
                            · simp only [hlt, heq, ite_false]; rfl

/-! ## 3. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 VkHlrHoldQ
#assert_std3 vkHlr_wp_load64
#assert_std3 vkHlr_wp_store64
#assert_std3 vkHlr_wp_store64_eq
#assert_std3 vkHlr_bv64_ofNat_toNat
#assert_std3 vkHlr_bv64_ofInt_toInt
#assert_std3 vkHlr_bv64_toInt_inI64
#assert_std3 vkHlr_bv64_ofInt_eq_iff
#assert_std3 vkHlr_bv64_ofInt_eq_zero_iff
#assert_std3 vkHlr_bv64_ofInt_slt_true_iff
#assert_std3 vkHlr_bv64_ofInt_slt_false_iff
#assert_std3 vkHlr_bv64_ofInt_sle_true_iff
#assert_std3 vkHlr_bv64_ofInt_sle_false_iff
#assert_std3 vkHlr_bv64_ofInt_mul
#assert_std3 vkHlr_bv64_ofInt_add
#assert_std3 vkHlr_bv64_ofInt_sub
#assert_std3 vkHlr_bv64_ofNat_eq_ofInt
#assert_std3 vkHlr_bv64_ofInt_toNat_of_nonneg
#assert_std3 vkHlr_bv64_dot3_sub_toNat
#assert_std3 vkHlr_bv64_coord_ok
#assert_std3 vkHlr_bv64_coord_fail
#assert_std3 vkHlr_bv64_bv_coord_ok
#assert_std3 vkHlr_bv64_bv_coord_fail
#assert_std3 vkHlr_bv64_cone_ok
#assert_std3 vkHlr_bv64_cone_fail
#assert_std3 vkHlr_bv64_or_eq_zero_iff
#assert_std3 vkHlr_bv64_or3_eq_zero_iff
#assert_std3 vkHlr_nz3_of_or3_ne
#assert_std3 vkHlr_fail6_iff
#assert_std3 vkHlr_fail5_iff
#assert_std3 vkHlr_inI64_of_coord
#assert_std3 vkHlr_cameraRoAt_frame
#assert_std3 vkHlr_pt3RoAt_frame
#assert_std3 vkHlr_projEdgeRoAt_frame
#assert_std3 vkHlr_array64_two_eq
#assert_std3 vkHlr_array64_four_eq
#assert_std3 vkHlr_array64_eight_eq
#assert_std3 vkHlr_array64_twelve_eq
#assert_std3 vkHlr_store_projEdgeSlot
#assert_std3 vkHlr_store_splitSlot
#assert_std3 brep_vkhlr_cmp_mul_u64_wp
#assert_std3 brep_vkhlr_sign_lin2_wp
#assert_std3 brep_vkhlr_check_camera_wp
#assert_std3 brep_vkhlr_classify_face_wp
#assert_std3 brep_vkhlr_project_pt_wp
#assert_std3 brep_vkhlr_project_edge_seg_wp
#assert_std3 brep_vkhlr_emit_cyl_silh_wp
#assert_std3 brep_vkhlr_emit_sphere_silh_wp
#assert_std3 brep_vkhlr_emit_cone_silh_wp

end LeanQbe.T.Examples.BRep.Proofs
