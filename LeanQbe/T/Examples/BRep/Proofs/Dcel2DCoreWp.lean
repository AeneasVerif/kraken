/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Spec.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Proofs.Dcel2DMath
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
# FrameCalc V2.10 Core WP Proofs for Phase 3b 2D Line+Conic DCEL (`BRep/Proofs/Dcel2DCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`4`
of `BRep/Src/Dcel2DCert.lean`:
1. `brep_dcel2d_angle_lt_wp`
2. `brep_dcel2d_check_one_cycle_wp`
3. `brep_dcel2d_check_vertex_star_wp`
4. `brep_dcel2d_check_twins_wp`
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
open LeanQbe.T.Examples.BRep.Src.Dcel2DCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec & Array-Accessor Helpers -/

private theorem wp_load32_dc {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_dc {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_dc (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_dc {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_dc {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_dc (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul64_dc (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_dc {v : Int} (hv : dcel2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold dcel2dInI64Range at hv; omega

private theorem bv64_ofInt_toNat_int_dc {v : Int} (hv : dcel2dInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_dc hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold dcel2dInI64Range at hv
  split at h1 <;> split <;> omega

private theorem bv64_ofInt_eq_iff_dc {a b : Int}
    (ha : dcel2dInI64Range a) (hb : dcel2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_dc ha, bv64_ofInt_toInt_dc hb] at hi; exact hi
  · intro h; subst h; rfl

private theorem bv64_ofInt_eq_zero_iff_dc {v : Int} (hv : dcel2dInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_dc hv (by unfold dcel2dInI64Range; omega)

private theorem bv64_ofInt_slt_true_iff_dc {a b : Int}
    (ha : dcel2dInI64Range a) (hb : dcel2dInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_dc ha, bv64_ofInt_toInt_dc hb]

private theorem bv64_ofInt_slt_false_iff_dc {a b : Int}
    (ha : dcel2dInI64Range a) (hb : dcel2dInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_dc ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

private theorem bv64_ofInt_mul_dc (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

private theorem bv64_ofInt_sub_dc (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_shift_le_iff_dc {v : Int} (hv : dcel2dInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_dc hv
  unfold dcel2dInI64Range at hv
  split at h
  · have hnat : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    have hlt : (BitVec.ofInt 64 v).toNat + B < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B =
        if (-(B : Int) ≤ v) then (v + (B : Int)).toNat + 2 ^ 64
        else (v + (B : Int) + 2 ^ 64).toNat := by
      split <;> omega
    rw [hsum]
    split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shift_not_gt_1m_dc {v : Int} (hv : dcel2dInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    -dcel2dTangentBound ≤ v ∧ v ≤ dcel2dTangentBound := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_dc hv (B := 1048576) (by omega)).mp (by omega)

private theorem bv64_shift_gt_1m_dc {v : Int} (hv : dcel2dInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ (-dcel2dTangentBound ≤ v ∧ v ≤ dcel2dTangentBound) := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  intro hb
  have hle := (bv64_shift_le_iff_dc hv (B := 1048576) (by omega)).mpr hb
  omega

private theorem zext32_eq_iff_dc {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_dc a ha, bv32_zext64_toNat_dc b hb] at hn; exact hn
  · intro h; subst h; rfl

private theorem zext32_eq_bv_iff_dc {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_dc a ha] at hn; exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_dc a ha]; exact h

private theorem bv32_ofNat_eq_iff_dc {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
    exact hn
  · intro h; subst h; rfl

private theorem bv64_or_eq_zero_iff_dc (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.1
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_and1_eq_zero_iff_dc (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    exact h

private theorem fail0_iff_dc {P : Prop} (hNot : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_iff_dc {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem getD_he_dc (hes : List Dcel2DHeModel) {i : Nat} (hi : i < hes.length) :
    hes.getD i default = hes[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem getD_star_dc (stars : List Dcel2DStarEntryModel) {i : Nat} (hi : i < stars.length) :
    stars.getD i default = stars[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ### Compact Zero-Context-Bloat `Dcel2DHeArrayAt` & `Dcel2DStarArrayAt` Accessors -/

private theorem heArr_at_bv {p : BitVec 64} {hes : List Dcel2DHeModel} {m : Mem 64}
    (hArr : Dcel2DHeArrayAt p hes m) (k : BitVec 64) (hk : k.toNat < hes.length) :
    Dcel2DHeAt (p + k * (32 : BitVec 64)) (hes[k.toNat]'hk) m := by
  rw [bv64_mul32_dc]; exact hArr.2 k.toNat hk

private theorem heArr_at_zext {p : BitVec 64} {hes : List Dcel2DHeModel} {m : Mem 64}
    (hArr : Dcel2DHeArrayAt p hes m) {n : Nat} (hn32 : n < 2 ^ 32) (hn : n < hes.length) :
    Dcel2DHeAt (p + BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * (32 : BitVec 64))
      (hes[n]'hn) m := by
  rw [bv64_mul32_dc, bv32_zext64_toNat_dc n hn32]; exact hArr.2 n hn

private theorem heArr_at_ofNat {p : BitVec 64} {hes : List Dcel2DHeModel} {m : Mem 64}
    (hArr : Dcel2DHeArrayAt p hes m) {n : Nat} (hn : n < hes.length) :
    Dcel2DHeAt (p + BitVec.ofNat 64 n * (32 : BitVec 64)) (hes[n]'hn) m := by
  have hLen := hArr.1
  rw [bv64_mul32_dc, bv64_ofNat_toNat_dc (by omega)]; exact hArr.2 n hn

private theorem starArr_at_bv {p : BitVec 64} {stars : List Dcel2DStarEntryModel} {m : Mem 64}
    (hArr : Dcel2DStarArrayAt p stars m) (k : BitVec 64) (hk : k.toNat < stars.length) :
    Dcel2DStarEntryAt (p + k * (64 : BitVec 64)) (stars[k.toNat]'hk) m := by
  rw [bv64_mul64_dc]; exact hArr.2 k.toNat hk

private theorem starArr_at_idx {p : BitVec 64} {stars : List Dcel2DStarEntryModel} {m : Mem 64}
    (hArr : Dcel2DStarArrayAt p stars m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < stars.length) :
    Dcel2DStarEntryAt (p + k * (64 : BitVec 64)) (stars[idx]'hk) m := by
  rw [bv64_mul64_dc, hEq]; exact hArr.2 idx hk

/-! ## 2. `brep_dcel2d_angle_lt_wp` (`1`) -/

private theorem dcel2dHalfPlane_eq_zero_iff (tx ty : Int) :
    dcel2dHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold dcel2dHalfPlane; split <;> simp [*]

private theorem dcel2dHalfPlane_eq_one_iff (tx ty : Int) :
    dcel2dHalfPlane tx ty = 1 ↔ ¬ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold dcel2dHalfPlane; split <;> simp [*]

public theorem brep_dcel2d_angle_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DAngleLtSpec xs m Q X →
      Func.wp Γ brep_dcel2d_angle_lt.body xs m Q X := by
  dsimp [brep_dcel2d_angle_lt]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haBnd, hbBnd, hQ⟩
  rcases hA with ⟨_, _, _, _, haxR, hayR, hakR, _, _, _, _, _, lax, lay, lak, _⟩
  rcases hB with ⟨_, _, _, _, hbxR, hbyR, hbkR, _, _, _, _, _, lbx, lby, lbk, _⟩
  have h0R : dcel2dInI64Range 0 := by unfold dcel2dInI64Range; omega
  have hCrBnd := dcel2dAngleLt_cross_in_i64 haBnd hbBnd
  have hCrR : dcel2dInI64Range (a.tx * b.ty - a.ty * b.tx) := by
    unfold dcel2dInI64Range; omega
  have hHaLt : dcel2dHalfPlane a.tx a.ty < 2 := by unfold dcel2dHalfPlane; split <;> omega
  have hHbLt : dcel2dHalfPlane b.tx b.ty < 2 := by unfold dcel2dHalfPlane; split <;> omega
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [bv64_ofInt_mul_dc, bv64_ofInt_mul_dc, bv64_ofInt_sub_dc]
  unfold Func.wp brep_dcel2d_angle_lt_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lax; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lay; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lak; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lbx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lby; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_dc lbk
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (dcel2dHalfPlane a.tx a.ty))
      · rintro _J0 ⟨ha, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (hb, ()) ml =>
                m = ml ∧ hb = BitVec.ofNat 64 (dcel2dHalfPlane b.tx b.ty))
            · rintro _J1 ⟨hb, ⟨⟩⟩ ml ⟨rfl, rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt : dcel2dHalfPlane a.tx a.ty < dcel2dHalfPlane b.tx b.ty := by omega
                    exact ⟨fun _ => Or.inl hlt, fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hgt : dcel2dHalfPlane b.tx b.ty < dcel2dHalfPlane a.tx a.ty := by omega
                    exact fail0_iff_dc fun h => by
                      unfold dcel2dAngleLt at h; rcases h with h1 | ⟨h2, _⟩ <;> omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH : dcel2dHalfPlane a.tx a.ty = dcel2dHalfPlane b.tx b.ty := by omega
                    have hslt : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = true := by assumption
                    rw [hCrEq] at hslt
                    have hpos := (bv64_ofInt_slt_true_iff_dc h0R hCrR).mp hslt
                    exact ⟨fun _ => Or.inr ⟨hEqH, Or.inl hpos⟩, fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH : dcel2dHalfPlane a.tx a.ty = dcel2dHalfPlane b.tx b.ty := by omega
                    have hslt : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = true := by
                      assumption
                    rw [hCrEq] at hslt
                    have hneg := (bv64_ofInt_slt_true_iff_dc hCrR h0R).mp hslt
                    exact fail0_iff_dc fun h => by
                      unfold dcel2dAngleLt at h
                      rcases h with h1 | ⟨_, h2 | ⟨h3, _⟩⟩ <;> omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH : dcel2dHalfPlane a.tx a.ty = dcel2dHalfPlane b.tx b.ty := by omega
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hle := (bv64_ofInt_slt_false_iff_dc h0R hCrR).mp h1
                    have hge := (bv64_ofInt_slt_false_iff_dc hCrR h0R).mp h2
                    have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
                    have hkLt := (bv64_ofInt_slt_true_iff_dc hakR hbkR).mp (by assumption)
                    exact ⟨fun _ => Or.inr ⟨hEqH, Or.inr ⟨hCr0, hkLt⟩⟩, fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH : dcel2dHalfPlane a.tx a.ty = dcel2dHalfPlane b.tx b.ty := by omega
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hle := (bv64_ofInt_slt_false_iff_dc h0R hCrR).mp h1
                    have hge := (bv64_ofInt_slt_false_iff_dc hCrR h0R).mp h2
                    have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
                    have hkGe := (bv64_ofInt_slt_false_iff_dc hakR hbkR).mp (by assumption)
                    exact fail0_iff_dc fun h => by
                      unfold dcel2dAngleLt at h
                      rcases h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩ <;> omega
            · intro J1 hJ1
              sym =>
                fsteps
                · ftactic =>
                    have hbyPos := (bv64_ofInt_slt_true_iff_dc h0R hbyR).mp (by assumption)
                    have hb0 := (dcel2dHalfPlane_eq_zero_iff b.tx b.ty).mpr (Or.inl hbyPos)
                    exact ⟨rfl, by rw [hb0]; rfl⟩
                · ftactic =>
                    have hby0 := (bv64_ofInt_eq_zero_iff_dc hbyR).mp (by assumption)
                    have hbxPos := (bv64_ofInt_slt_true_iff_dc h0R hbxR).mp (by assumption)
                    have hb0 := (dcel2dHalfPlane_eq_zero_iff b.tx b.ty).mpr (Or.inr ⟨hby0, hbxPos⟩)
                    exact ⟨rfl, by rw [hb0]; rfl⟩
                · ftactic =>
                    have hbyLe := (bv64_ofInt_slt_false_iff_dc h0R hbyR).mp (by assumption)
                    have hbxLe := (bv64_ofInt_slt_false_iff_dc h0R hbxR).mp (by assumption)
                    have hb1 := (dcel2dHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)
                    exact ⟨rfl, by rw [hb1]; rfl⟩
                · ftactic =>
                    have hbyLe := (bv64_ofInt_slt_false_iff_dc h0R hbyR).mp (by assumption)
                    have hbyNe : b.ty ≠ 0 := fun h =>
                      (by assumption : BitVec.ofInt 64 b.ty ≠ 0#64)
                        ((bv64_ofInt_eq_zero_iff_dc hbyR).mpr h)
                    have hb1 := (dcel2dHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)
                    exact ⟨rfl, by rw [hb1]; rfl⟩
      · intro J0 hJ0
        sym =>
          fsteps
          · ftactic =>
              have hayPos := (bv64_ofInt_slt_true_iff_dc h0R hayR).mp (by assumption)
              have ha0 := (dcel2dHalfPlane_eq_zero_iff a.tx a.ty).mpr (Or.inl hayPos)
              exact ⟨rfl, by rw [ha0]; rfl⟩
          · ftactic =>
              have hay0 := (bv64_ofInt_eq_zero_iff_dc hayR).mp (by assumption)
              have haxPos := (bv64_ofInt_slt_true_iff_dc h0R haxR).mp (by assumption)
              have ha0 := (dcel2dHalfPlane_eq_zero_iff a.tx a.ty).mpr (Or.inr ⟨hay0, haxPos⟩)
              exact ⟨rfl, by rw [ha0]; rfl⟩
          · ftactic =>
              have hayLe := (bv64_ofInt_slt_false_iff_dc h0R hayR).mp (by assumption)
              have haxLe := (bv64_ofInt_slt_false_iff_dc h0R haxR).mp (by assumption)
              have ha1 := (dcel2dHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)
              exact ⟨rfl, by rw [ha1]; rfl⟩
          · ftactic =>
              have hayLe := (bv64_ofInt_slt_false_iff_dc h0R hayR).mp (by assumption)
              have hayNe : a.ty ≠ 0 := fun h =>
                (by assumption : BitVec.ofInt 64 a.ty ≠ 0#64)
                  ((bv64_ofInt_eq_zero_iff_dc hayR).mpr h)
              have ha1 := (dcel2dHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)
              exact ⟨rfl, by rw [ha1]; rfl⟩

#assert_std3 brep_dcel2d_angle_lt_wp

/-! ## 3. `brep_dcel2d_check_one_cycle_wp` (`2`) -/

private theorem dcel2dNextIter_succ_right (hes : List Dcel2DHeModel) (k start : Nat) :
    dcel2dNextIter hes (k + 1) start = (hes.getD (dcel2dNextIter hes k start) default).next := by
  induction k generalizing start with
  | zero => rfl
  | succ m ih =>
    change dcel2dNextIter hes (m + 1) (hes.getD start default).next =
      (hes.getD (dcel2dNextIter hes m (hes.getD start default).next) default).next
    exact ih _

private theorem dcel2dCycleHasConic_succ_right (hes : List Dcel2DHeModel) (k start : Nat) :
    dcel2dCycleHasConic hes (k + 1) start ↔
      dcel2dCycleHasConic hes k start ∨
      ((hes.getD (dcel2dNextIter hes k start) default).flags &&& dcel2dHeConicFlag) ≠ 0#32 := by
  induction k generalizing start with
  | zero => simp [dcel2dCycleHasConic, dcel2dNextIter]
  | succ m ih =>
    change ((hes.getD start default).flags &&& dcel2dHeConicFlag) ≠ 0#32 ∨
      dcel2dCycleHasConic hes (m + 1) (hes.getD start default).next ↔
      (((hes.getD start default).flags &&& dcel2dHeConicFlag) ≠ 0#32 ∨
        dcel2dCycleHasConic hes m (hes.getD start default).next) ∨
      ((hes.getD (dcel2dNextIter hes m (hes.getD start default).next) default).flags &&&
        dcel2dHeConicFlag) ≠ 0#32
    rw [ih, ← or_assoc]

private theorem bv32_bit2_cases_dc (fl : BitVec 32) :
    fl &&& 4#32 = 0#32 ∨ fl &&& 4#32 = 4#32 := by
  have h4i : ∀ i : Nat, (hi : i < 32) → i ≠ 2 → (4#32 : BitVec 32)[i] = false := by
    intro i hi hi2
    rcases i with _ | _ | _ | k
    · rw [← BitVec.getLsbD_eq_getElem hi]; decide
    · rw [← BitVec.getLsbD_eq_getElem hi]; decide
    · exact absurd rfl hi2
    · rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 8 ≤ 2 ^ (k + 3) := by
        induction k with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; omega
      have hdiv : 4 / 2 ^ (k + 3) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; rfl
  cases h2 : fl[2]
  · left
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases hi2 : i = 2
    · subst hi2; simp [h2]
    · simp [h4i i hi hi2]
  · right
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and]
    by_cases hi2 : i = 2
    · subst hi2; simp [h2]
    · simp [h4i i hi hi2]

private theorem bv32_bit2_zext64_eq_iff_dc (fl : BitVec 32) {ori : Nat} (hori : ori ≤ 1) :
    BitVec.zeroExtend 64 ((fl &&& 4#32) >>> 2#32) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 ori) ↔
    ((fl &&& dcel2dHeOuterFlag) ≠ 0#32 ↔ ori = 1) := by
  change _ ↔ ((fl &&& 4#32) ≠ 0#32 ↔ ori = 1)
  rcases bv32_bit2_cases_dc fl with h0 | h4
  · rw [h0]
    have hl : BitVec.zeroExtend 64 ((0#32 : BitVec 32) >>> 2#32) = 0#64 := by decide
    rw [hl]
    rcases (show ori = 0 ∨ ori = 1 by omega) with rfl | rfl <;> simp
  · rw [h4]
    have hl : BitVec.zeroExtend 64 ((4#32 : BitVec 32) >>> 2#32) = 1#64 := by decide
    rw [hl]
    rcases (show ori = 0 ∨ ori = 1 by omega) with rfl | rfl <;> simp

private theorem bv32_bit0_cases_dc (fl : BitVec 32) :
    fl &&& 1#32 = 0#32 ∨ fl &&& 1#32 = 1#32 := by
  have h1 : (fl &&& 1#32).toNat = 0 ∨ (fl &&& 1#32).toNat = 1 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  rcases h1 with h0 | h1
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq h1

private theorem bv32_bit0_zext64_eq_iff_dc (fl : BitVec 32) {hc : BitVec 64}
    (h01 : hc = 0#64 ∨ hc = 1#64) :
    BitVec.zeroExtend 64 (fl &&& 1#32) = hc ↔
    ((fl &&& dcel2dCycHasConicFlag) ≠ 0#32 ↔ hc = 1#64) := by
  change _ ↔ ((fl &&& 1#32) ≠ 0#32 ↔ hc = 1#64)
  rcases bv32_bit0_cases_dc fl with h0 | h1
  · rw [h0]
    rcases h01 with rfl | rfl <;> simp
  · rw [h1]
    rcases h01 with rfl | rfl <;> simp

public theorem brep_dcel2d_check_one_cycle_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckOneCycleSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_one_cycle.body xs m Q X := by
  dsimp [brep_dcel2d_check_one_cycle]
  rintro ⟨hesPtr, nHeBv, cycPtr, ⟨⟩⟩ m Q X ⟨hes, cyc, rfl, hArrH, hCyc, hQ⟩
  have hLenH := hArrH.1
  rcases hCyc with ⟨hFid32, hRep32, hClen32, hOri32, _, _, _,
    lFid, lRep, lClen, lOri, _, lCfl, _, _⟩
  have hRepN := bv32_zext64_toNat_dc cyc.repHe hRep32
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  unfold Func.wp brep_dcel2d_check_one_cycle_body
  apply wp_load32_dc lRep; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lClen; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lFid; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lOri; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lCfl
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic => exact fail0_iff_dc fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inl rfl
    · ftactic => exact fail0_iff_dc fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inl rfl
    · ftactic => exact fail0_iff_dc fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inl rfl
    · ftactic => exact fail0_iff_dc fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic =>
        have hRepLt : cyc.repHe < hes.length := by omega
        have hClenGe2 : 2 ≤ cyc.cycleLen := by omega
        have hClenLe : cyc.cycleLen ≤ hes.length := by omega
        have hOriLe1 : cyc.orient ≤ 1 := by omega
        floop_inv
          (inv := fun (cur, hasConic, step, ()) ml =>
            ml = m ∧ step.toNat ≤ cyc.cycleLen ∧
            cur.toNat = dcel2dNextIter hes step.toNat cyc.repHe ∧
            (hasConic = 0#64 ∨ hasConic = 1#64) ∧
            (hasConic = 1#64 ↔ dcel2dCycleHasConic hes step.toNat cyc.repHe) ∧
            ∀ s : Nat, s < step.toNat →
              let e := dcel2dNextIter hes s cyc.repHe
              e < hes.length ∧
              (hes.getD e default).faceId = cyc.faceId ∧
              (0 < s → cyc.repHe < e) ∧
              (((hes.getD e default).flags &&& dcel2dHeOuterFlag) ≠ 0#32 ↔ cyc.orient = 1) ∧
              (hes.getD e default).next < hes.length)
          (μ := fun (_, _, step, ()) => cyc.cycleLen - step.toNat)
        · fjump
          refine ⟨rfl, by omega, by simp [hRepN, dcel2dNextIter], Or.inl rfl,
            ⟨fun hc => absurd hc (by decide), fun hf => by simp [dcel2dCycleHasConic] at hf⟩,
            fun s hs => by omega⟩
        · rename_i ih hStLe hCurEq hHc01 hHcIff hPrev
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hStLt : step.toNat < cyc.cycleLen := by omega
                exact fail0_iff_dc fun hOk => by
                  have := (hOk.2.2.2.2.1 step.toNat hStLt).1; omega
            · ftactic =>
                have hStLt : step.toNat < cyc.cycleLen := by omega
                have hSt1Nat := bv64_add1_toNat_dc (x := step) (by omega)
                have hCurLt : cur.toNat < hes.length := by omega
                have hH := heArr_at_bv hArrH cur hCurLt
                have hNx32 := hH.2.2.2.1
                have hHFid32 := hH.2.2.2.2.2.1
                let he := hes[cur.toNat]'hCurLt
                have hHeEq : hes.getD (dcel2dNextIter hes step.toNat cyc.repHe) default = he := by
                  rw [← hCurEq, getD_he_dc hes hCurLt]
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      have hne : he.faceId ≠ cyc.faceId :=
                        fun h => (by assumption : BitVec.zeroExtend 64
                          (BitVec.ofNat 32 he.faceId) ≠
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.faceId))
                          ((zext32_eq_iff_dc hHFid32 hFid32).mpr h)
                      exact fail0_iff_dc fun hOk =>
                        hne (by rw [← hHeEq]; exact (hOk.2.2.2.2.1 step.toNat hStLt).2.1)
                  · ftactic =>
                      have hFidOk : (hes.getD (dcel2dNextIter hes step.toNat cyc.repHe)
                          default).faceId = cyc.faceId := by
                        rw [hHeEq]
                        exact (zext32_eq_iff_dc hHFid32 hFid32).mp (by assumption)
                      apply wp_join_group (ts := [])
                        (P := fun _ ml => m = ml ∧
                          (0 < step.toNat → cyc.repHe < dcel2dNextIter hes step.toNat cyc.repHe))
                      · rintro _Jm ⟨⟩ ml ⟨rfl, hMinOk⟩
                        dsimp only [Blocks.get]
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hNotOut : ¬ (((he.flags &&& dcel2dHeOuterFlag) ≠ 0#32) ↔
                                  cyc.orient = 1) := fun h =>
                                (by assumption :
                                  BitVec.zeroExtend 64 ((he.flags &&& 4#32) >>> 2#32) ≠
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient))
                                  ((bv32_bit2_zext64_eq_iff_dc he.flags hOriLe1).mpr h)
                              exact fail0_iff_dc fun hOk =>
                                hNotOut (by
                                  rw [← hHeEq]
                                  exact (hOk.2.2.2.2.1 step.toNat hStLt).2.2.2.1)
                          · ftactic =>
                              have hOutOk : (((hes.getD (dcel2dNextIter hes step.toNat cyc.repHe)
                                  default).flags &&& dcel2dHeOuterFlag) ≠ 0#32 ↔
                                  cyc.orient = 1) := by
                                rw [hHeEq]
                                exact (bv32_bit2_zext64_eq_iff_dc he.flags hOriLe1).mp
                                  (by assumption)
                              apply wp_join_group (ts := [i64])
                                (P := fun (hc', ()) ml =>
                                  m = ml ∧ (hc' = 0#64 ∨ hc' = 1#64) ∧
                                  (hc' = 1#64 ↔
                                    dcel2dCycleHasConic hes (step.toNat + 1) cyc.repHe))
                              · rintro _J0 ⟨hc', ⟨⟩⟩ ml ⟨rfl, hHc'01, hHc'Iff⟩
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inl rfl
                                  · ftactic =>
                                      exact fail0_iff_dc fun hOk => by
                                        have := (hOk.2.2.2.2.1 step.toNat hStLt).2.2.2.2
                                        rw [hHeEq] at this; dsimp only [he] at this; omega
                                  · ftactic =>
                                      change cyc.cycleLen - (step + 1#64).toNat <
                                        cyc.cycleLen - step.toNat
                                      omega
                                  · ftactic =>
                                      have hNxLt : he.next < hes.length := by dsimp only [he]; omega
                                      refine ⟨rfl, ?_, ?_, hHc'01, ?_, fun s hs => ?_⟩
                                      · change (step + 1#64).toNat ≤ cyc.cycleLen; omega
                                      · change (BitVec.zeroExtend 64
                                            (BitVec.ofNat 32 he.next)).toNat =
                                          dcel2dNextIter hes (step + 1#64).toNat cyc.repHe
                                        rw [hSt1Nat, dcel2dNextIter_succ_right, hHeEq]
                                        exact bv32_zext64_toNat_dc _ hNx32
                                      · change hc' = 1#64 ↔
                                          dcel2dCycleHasConic hes (step + 1#64).toNat cyc.repHe
                                        rw [hSt1Nat]; exact hHc'Iff
                                      · change s < (step + 1#64).toNat at hs
                                        by_cases hseq : s = step.toNat
                                        · subst hseq
                                          exact ⟨by omega, hFidOk, hMinOk, hOutOk,
                                            by rw [hHeEq]; exact hNxLt⟩
                                        · exact hPrev s (by omega)
                              · intro J0 hJ0
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hFlNz : (he.flags &&& dcel2dHeConicFlag) ≠ 0#32 := by
                                        assumption
                                      refine ⟨rfl, Or.inr rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
                                      rw [dcel2dCycleHasConic_succ_right, hHeEq]
                                      exact Or.inr hFlNz
                                  · ftactic =>
                                      have hFlZ : (he.flags &&& dcel2dHeConicFlag) = 0#32 := by
                                        assumption
                                      refine ⟨rfl, hHc01, ?_⟩
                                      rw [dcel2dCycleHasConic_succ_right, hHeEq, hFlZ]
                                      simpa using hHcIff
                      · intro Jm hJm
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hStPos : 0 < step.toNat := by omega
                              exact fail0_iff_dc fun hOk => by
                                have := (hOk.2.2.2.2.1 step.toNat hStLt).2.2.1 hStPos; omega
                          · ftactic => exact ⟨rfl, fun _ => by omega⟩
                          · ftactic => exact ⟨rfl, fun h => by omega⟩
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hStEnd : step.toNat = cyc.cycleLen := by omega
                rw [hStEnd] at hCurEq
                have hne : dcel2dNextIter hes cyc.cycleLen cyc.repHe ≠ cyc.repHe := by
                  intro hEq
                  apply (by assumption :
                    cur ≠ BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.repHe))
                  apply BitVec.eq_of_toNat_eq; rw [hCurEq, hRepN]; exact hEq
                exact fail0_iff_dc fun hOk => hne hOk.2.2.2.2.2.1
            · ftactic =>
                have hStEnd : step.toNat = cyc.cycleLen := by omega
                rw [hStEnd] at hCurEq hHcIff hPrev
                have hClose : dcel2dNextIter hes cyc.cycleLen cyc.repHe = cyc.repHe := by
                  have hn := congrArg BitVec.toNat
                    (by assumption : cur = BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.repHe))
                  rw [hCurEq, hRepN] at hn; exact hn
                apply wp_join_group (ts := [])
                  (P := fun _ ml => m = ml ∧
                    (cyc.cycleLen = 2 → dcel2dCycleHasConic hes cyc.cycleLen cyc.repHe))
                · rintro _Jc ⟨⟩ ml ⟨rfl, hConic⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                        have hNotFl : ¬ (((cyc.flags &&& dcel2dCycHasConicFlag) ≠ 0#32) ↔
                            hasConic = 1#64) := fun h =>
                          (by assumption : BitVec.zeroExtend 64 (cyc.flags &&& 1#32) ≠ hasConic)
                            ((bv32_bit0_zext64_eq_iff_dc cyc.flags hHc01).mpr h)
                        exact fail0_iff_dc fun hOk =>
                          hNotFl (hOk.2.2.2.2.2.2.2.trans hHcIff.symm)
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hFlCyc : (cyc.flags &&& dcel2dCycHasConicFlag) ≠ 0#32 ↔
                            dcel2dCycleHasConic hes cyc.cycleLen cyc.repHe :=
                          ((bv32_bit0_zext64_eq_iff_dc cyc.flags hHc01).mp
                            (by assumption)).trans hHcIff
                        exact ⟨fun _ => ⟨hRepLt, hClenGe2, hClenLe, hOriLe1,
                          hPrev, hClose, hConic, hFlCyc⟩, fun _ => rfl⟩
                · intro Jc hJc
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                        have hLen2 : cyc.cycleLen = 2 :=
                          (zext32_eq_bv_iff_dc hClen32 (b := 2#64)).mp (by assumption)
                        have hHc0 : hasConic = 0#64 := by assumption
                        exact fail0_iff_dc fun hOk => by
                          have h1 := hHcIff.mpr (hOk.2.2.2.2.2.2.1 hLen2)
                          rw [hHc0] at h1; exact absurd h1 (by decide)
                    · ftactic =>
                        refine ⟨rfl, fun _ => ?_⟩
                        have hne0 : hasConic ≠ 0#64 := by assumption
                        rcases hHc01 with h0 | h1
                        · exact absurd h0 hne0
                        · exact hHcIff.mp h1
                    · ftactic =>
                        have hNe2 : cyc.cycleLen ≠ 2 := fun h2 =>
                          (by assumption :
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.cycleLen) ≠ 2#64)
                            ((zext32_eq_bv_iff_dc hClen32 (b := 2#64)).mpr h2)
                        exact ⟨rfl, fun h2 => absurd h2 hNe2⟩

#assert_std3 brep_dcel2d_check_one_cycle_wp

/-! ## 4. `brep_dcel2d_check_vertex_star_wp` (`3`) -/

private def StarEntryStepOk (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (pos deg v k : Nat) : Prop :=
  let st := stars.getD (pos + k) default
  st.vertId = v ∧ st.starFirst = pos ∧ st.starDeg = deg ∧
  dcel2dTangentBounded st.tx st.ty st.kappa ∧
  st.heId < hes.length ∧
  (hes.getD st.heId default).vFrom = v ∧
  (0 < k →
    let st0 := stars.getD pos default
    let stPrev := stars.getD (pos + k - 1) default
    st.heId ≠ st0.heId ∧ dcel2dAngleLt stPrev st) ∧
  let nxtIdx := if k + 1 < deg then pos + k + 1 else pos
  let nxtHe := (stars.getD nxtIdx default).heId
  nxtHe < hes.length ∧
  (hes.getD st.heId default).prev = (hes.getD nxtHe default).twin

public theorem brep_dcel2d_check_vertex_star_wp (Γ : Env)
    (hAng : Γ.Has "brep_dcel2d_angle_lt" brepDcel2DAngleLtSpec) :
    ∀ xs m Q X, brepDcel2DCheckVertexStarSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_vertex_star.body xs m Q X := by
  dsimp [brep_dcel2d_check_vertex_star]
  rintro ⟨hesPtr, nHeBv, starsPtr, posBv, degBv, vBv, ⟨⟩⟩ m Q X
    ⟨hes, stars, rfl, hStLen, hArrH, hArrS, hQ⟩
  have hLenH := hArrH.1
  have hLenH64 := bv64_ofNat_toNat_dc (n := hes.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  unfold Func.wp brep_dcel2d_check_vertex_star_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic => exact fail0_iff_dc fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h0 : degBv.toNat = 0 := by rw [(by assumption : degBv = 0#64)]; rfl
        exact fail0_iff_dc fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hPosLe : posBv.toNat ≤ hes.length := by omega
        exact fail0_iff_dc fun hOk => by have := hOk.2.1; omega
    · ftactic =>
        have hPosLe : posBv.toNat ≤ hes.length := by omega
        have hDegPos : 0 < degBv.toNat := Classical.byContradiction fun h0 =>
          (by assumption : degBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change degBv.toNat = (0 : BitVec 64).toNat; omega))
        have hSumLe : posBv.toNat + degBv.toNat ≤ hes.length := by omega
        have hPosLtS : posBv.toNat < stars.length := by omega
        have hS0 := starArr_at_bv hArrS posBv hPosLtS
        have hHe0_64 := hS0.2.1
        let st0 := stars[posBv.toNat]'hPosLtS
        have hSt0Eq : stars.getD posBv.toNat default = st0 := getD_star_dc stars hPosLtS
        apply wp_load64_dc hS0.2.2.2.2.2.2.2.2.2.1
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hge : hes.length ≤ st0.heId := by dsimp only [st0]; omega
              exact fail0_iff_dc fun hOk => by
                have h0 := (hOk.2.2 0 hDegPos).2.2.2.2.1
                simp only [Nat.add_zero, hSt0Eq] at h0; omega
          · ftactic =>
              have hHe0Lt : st0.heId < hes.length := by dsimp only [st0]; omega
              floop_inv
                (inv := fun (k, ()) ml =>
                  ml = m ∧ k.toNat ≤ degBv.toNat ∧
                  ∀ j : Nat, j < k.toNat →
                    StarEntryStepOk hes stars posBv.toNat degBv.toNat vBv.toNat j)
                (μ := fun (k, ()) => degBv.toNat - k.toNat)
              · fjump
                exact ⟨rfl, by omega, fun j hj => by omega⟩
              · rename_i ih hkLe hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < degBv.toNat := by assumption
                      have hk1Nat := bv64_add1_toNat_dc (x := k) (by omega)
                      have hIdxNat : (posBv + k).toNat = posBv.toNat + k.toNat := by
                        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                      have hIdxLtS : posBv.toNat + k.toNat < stars.length := by omega
                      have hSk := starArr_at_idx hArrS (posBv + k) hIdxNat hIdxLtS
                      have hV64 := hSk.1; have hHe64 := hSk.2.1
                      have hSf64 := hSk.2.2.1; have hSd64 := hSk.2.2.2.1
                      have hTxR := hSk.2.2.2.2.1; have hTyR := hSk.2.2.2.2.2.1
                      have hKpR := hSk.2.2.2.2.2.2.1
                      let st := stars[posBv.toNat + k.toNat]'hIdxLtS
                      have hStEq : stars.getD (posBv.toNat + k.toNat) default = st :=
                        getD_star_dc stars hIdxLtS
                      sym =>
                        ftactic => apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hne : st.vertId ≠ vBv.toNat := fun hEq =>
                              (by assumption : BitVec.ofNat 64 st.vertId ≠ vBv)
                                (BitVec.eq_of_toNat_eq
                                  (by rw [bv64_ofNat_toNat_dc hV64]; exact hEq))
                            exact fail0_iff_dc fun hOk =>
                              hne (by rw [← hStEq]; exact (hOk.2.2 k.toNat hkLt).1)
                        ftactic =>
                          have hVOk : st.vertId = vBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.vertId = vBv)
                            rwa [bv64_ofNat_toNat_dc hV64] at hn
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hne : st.starFirst ≠ posBv.toNat := fun hEq =>
                              (by assumption : BitVec.ofNat 64 st.starFirst ≠ posBv)
                                (BitVec.eq_of_toNat_eq
                                  (by rw [bv64_ofNat_toNat_dc hSf64]; exact hEq))
                            exact fail0_iff_dc fun hOk =>
                              hne (by rw [← hStEq]; exact (hOk.2.2 k.toNat hkLt).2.1)
                        ftactic =>
                          have hSfOk : st.starFirst = posBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.starFirst = posBv)
                            rwa [bv64_ofNat_toNat_dc hSf64] at hn
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hne : st.starDeg ≠ degBv.toNat := fun hEq =>
                              (by assumption : BitVec.ofNat 64 st.starDeg ≠ degBv)
                                (BitVec.eq_of_toNat_eq
                                  (by rw [bv64_ofNat_toNat_dc hSd64]; exact hEq))
                            exact fail0_iff_dc fun hOk =>
                              hne (by rw [← hStEq]; exact (hOk.2.2 k.toNat hkLt).2.2.1)
                        ftactic =>
                          have hSdOk : st.starDeg = degBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.starDeg = degBv)
                            rwa [bv64_ofNat_toNat_dc hSd64] at hn
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hNot := bv64_shift_gt_1m_dc hTxR (by assumption)
                            exact fail0_iff_dc fun hOk => by
                              have hb := (hOk.2.2 k.toNat hkLt).2.2.2.1
                              rw [hStEq] at hb; exact hNot ⟨hb.1, hb.2.1⟩
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hNot := bv64_shift_gt_1m_dc hTyR (by assumption)
                            exact fail0_iff_dc fun hOk => by
                              have hb := (hOk.2.2 k.toNat hkLt).2.2.2.1
                              rw [hStEq] at hb; exact hNot ⟨hb.2.2.1, hb.2.2.2.1⟩
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hor0 := (bv64_or_eq_zero_iff_dc _ _).mp (by assumption)
                            have hx0 := (bv64_ofInt_eq_zero_iff_dc hTxR).mp hor0.1
                            have hy0 := (bv64_ofInt_eq_zero_iff_dc hTyR).mp hor0.2
                            exact fail0_iff_dc fun hOk => by
                              have hb := (hOk.2.2 k.toNat hkLt).2.2.2.1
                              rw [hStEq] at hb; dsimp only [st] at hb
                              rcases hb.2.2.2.2.1 with h | h <;> omega
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hNot := bv64_shift_gt_1m_dc hKpR (by assumption)
                            exact fail0_iff_dc fun hOk => by
                              have hb := (hOk.2.2 k.toNat hkLt).2.2.2.1
                              rw [hStEq] at hb; exact hNot ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
                        ftactic =>
                          rename_i hTxHc hTyHc hOrHc
                          have hTxOk := bv64_shift_not_gt_1m_dc hTxR hTxHc
                          have hTyOk := bv64_shift_not_gt_1m_dc hTyR hTyHc
                          have hKpOk := bv64_shift_not_gt_1m_dc hKpR (by assumption)
                          have hNz : st.tx ≠ 0 ∨ st.ty ≠ 0 := by
                            by_cases hx0 : st.tx = 0
                            · right; intro hy0; apply hOrHc
                              exact (bv64_or_eq_zero_iff_dc _ _).mpr
                                ⟨(bv64_ofInt_eq_zero_iff_dc hTxR).mpr hx0,
                                 (bv64_ofInt_eq_zero_iff_dc hTyR).mpr hy0⟩
                            · exact Or.inl hx0
                          have hTanOk : dcel2dTangentBounded st.tx st.ty st.kappa :=
                            ⟨hTxOk.1, hTxOk.2, hTyOk.1, hTyOk.2, hNz, hKpOk.1, hKpOk.2⟩
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hge : hes.length ≤ st.heId := by dsimp only [st]; omega
                            exact fail0_iff_dc fun hOk => by
                              have := (hOk.2.2 k.toNat hkLt).2.2.2.2.1
                              rw [hStEq] at this; omega
                        ftactic =>
                          have hHeLt : st.heId < hes.length := by dsimp only [st]; omega
                          have hHeAt := heArr_at_ofNat hArrH hHeLt
                          let heRec := hes[st.heId]'hHeLt
                          have hHeRecEq : hes.getD st.heId default = heRec :=
                            getD_he_dc hes hHeLt
                          apply wp_load32_dc hHeAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hne : heRec.vFrom ≠ vBv.toNat := fun h =>
                              (by assumption : BitVec.zeroExtend 64
                                (BitVec.ofNat 32 heRec.vFrom) ≠ vBv)
                                ((zext32_eq_bv_iff_dc hHeAt.1).mpr h)
                            exact fail0_iff_dc fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.1
                              rw [hStEq, hHeRecEq] at h; exact hne h
                        ftactic =>
                          have hVfOk : heRec.vFrom = vBv.toNat :=
                            (zext32_eq_bv_iff_dc hHeAt.1).mp (by assumption)
                          apply wp_join_group (ts := [])
                            (P := fun _ ml =>
                              m = ml ∧
                              (0 < k.toNat → st.heId ≠ st0.heId ∧
                                dcel2dAngleLt (stars.getD (posBv.toNat + k.toNat - 1) default) st))
                          · rintro _J1 ⟨⟩ ml ⟨rfl, hAngOk⟩
                            apply wp_join_group (ts := [i64])
                              (P := fun (nxtHeBv, ()) ml =>
                                m = ml ∧
                                let nxtIdx :=
                                  if k.toNat + 1 < degBv.toNat then
                                    posBv.toNat + k.toNat + 1
                                  else posBv.toNat
                                let nxtHe := (stars.getD nxtIdx default).heId
                                nxtHe < hes.length ∧ nxtHeBv = BitVec.ofNat 64 nxtHe)
                            · rintro _J2 ⟨nxtHeBv, ⟨⟩⟩ ml ⟨rfl, hNxtLt, rfl⟩
                              dsimp only [Blocks.get]
                              let nxtIdx :=
                                if k.toNat + 1 < degBv.toNat then
                                  posBv.toNat + k.toNat + 1
                                else posBv.toNat
                              let nxtHe := (stars.getD nxtIdx default).heId
                              have hNxtAt := heArr_at_ofNat hArrH hNxtLt
                              have hNxtRecEq : hes.getD nxtHe default = hes[nxtHe]'hNxtLt :=
                                getD_he_dc hes hNxtLt
                              sym =>
                                fsteps_nogrp
                                ftactic => apply wp_load32_dc hHeAt.2.2.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply wp_load32_dc hNxtAt.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                · ftactic => exact Or.inl rfl
                                · ftactic =>
                                    have hne : heRec.prev ≠ (hes[nxtHe]'hNxtLt).twin := fun h =>
                                      (by assumption : BitVec.ofNat 32 heRec.prev ≠
                                        BitVec.ofNat 32 (hes[nxtHe]'hNxtLt).twin)
                                        ((bv32_ofNat_eq_iff_dc hHeAt.2.2.2.2.1 hNxtAt.2.2.1).mpr h)
                                    exact fail0_iff_dc fun hOk => by
                                      have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.2.2
                                      rw [hStEq, hHeRecEq] at h; rw [← hNxtRecEq] at hne
                                      exact hne h
                                · ftactic =>
                                    change degBv.toNat - (k + 1#64).toNat < degBv.toNat - k.toNat
                                    omega
                                · ftactic =>
                                    have hRotOk :=
                                      (bv32_ofNat_eq_iff_dc hHeAt.2.2.2.2.1 hNxtAt.2.2.1).mp
                                        (by assumption)
                                    refine ⟨rfl, ?_, fun j hj => ?_⟩
                                    · change (k + 1#64).toNat ≤ degBv.toNat; omega
                                    · have hj' : j < (k + 1#64).toNat := hj
                                      by_cases hjeq : j = k.toNat
                                      · subst hjeq; unfold StarEntryStepOk; dsimp only
                                        rw [hStEq, hHeRecEq, hSt0Eq]
                                        refine ⟨hVOk, hSfOk, hSdOk, hTanOk, hHeLt, hVfOk,
                                          hAngOk, hNxtLt, ?_⟩
                                        rw [hNxtRecEq]; exact hRotOk
                                      · exact hPrev j (by omega)
                            · intro J2 hJ2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk1Lt : k.toNat + 1 < degBv.toNat := by omega
                                    have h1' : (1#64 : BitVec 64).toNat = 1 := rfl
                                    have hNxtIdxNat :
                                        (posBv + k + 1#64).toNat = posBv.toNat + k.toNat + 1 := by
                                      rw [BitVec.toNat_add, h1', hIdxNat,
                                        Nat.mod_eq_of_lt (by omega)]
                                    have hNxtLtS : posBv.toNat + k.toNat + 1 < stars.length := by
                                      omega
                                    have hSn := starArr_at_idx hArrS (posBv + k + 1#64)
                                      hNxtIdxNat hNxtLtS
                                    let stN := stars[posBv.toNat + k.toNat + 1]'hNxtLtS
                                    have hSnEq :
                                        stars.getD (posBv.toNat + k.toNat + 1) default = stN :=
                                      getD_star_dc stars hNxtLtS
                                    apply wp_load64_dc hSn.2.2.2.2.2.2.2.2.2.1
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact Or.inl rfl
                                      · ftactic =>
                                          have hge : hes.length ≤ stN.heId := by
                                            have := hSn.2.1; dsimp only [stN]; omega
                                          exact fail0_iff_dc fun hOk => by
                                            have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.2.1
                                            simp only [hk1Lt, ↓reduceIte, hSnEq] at h; omega
                                      · ftactic =>
                                          have hlt : stN.heId < hes.length := by
                                            have := hSn.2.1; dsimp only [stN]; omega
                                          simp only [hk1Lt, ↓reduceIte, hSnEq]
                                          exact ⟨trivial, hlt, rfl⟩
                                · ftactic =>
                                    have hk1Ge : ¬ k.toNat + 1 < degBv.toNat := by omega
                                    simp only [hk1Ge, ↓reduceIte, hSt0Eq]
                                    exact ⟨trivial, hHe0Lt, rfl⟩
                          · intro J1 hJ1
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inl rfl
                              · ftactic =>
                                  have hkPos : 0 < k.toNat := by omega
                                  have hEq0 : st.heId = st0.heId := by
                                    have hn := congrArg BitVec.toNat
                                      (by assumption :
                                        BitVec.ofNat 64 st.heId = BitVec.ofNat 64 st0.heId)
                                    have h1 := bv64_ofNat_toNat_dc hHe64
                                    have h2 := bv64_ofNat_toNat_dc hHe0_64
                                    rw [h1, h2] at hn; exact hn
                                  exact fail0_iff_dc fun hOk => by
                                    have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.1 hkPos
                                    rw [hStEq, hSt0Eq] at h; exact h.1 hEq0
                              · ftactic =>
                                  have hkPos : 0 < k.toNat := by omega
                                  have hNe0 : st.heId ≠ st0.heId := fun hEq =>
                                    (by assumption :
                                      BitVec.ofNat 64 st.heId ≠ BitVec.ofNat 64 st0.heId)
                                      (by rw [hEq])
                                  have h1' : (1#64 : BitVec 64).toNat = 1 := rfl
                                  have hPrevIdxNat :
                                      (posBv + k - 1#64).toNat = posBv.toNat + k.toNat - 1 := by
                                    rw [BitVec.toNat_sub_of_le
                                      (BitVec.le_def.mpr (by rw [hIdxNat, h1']; omega)),
                                      hIdxNat, h1']
                                  have hPrevLtS : posBv.toNat + k.toNat - 1 < stars.length := by
                                    omega
                                  have hSpAt := starArr_at_idx hArrS (posBv + k - 1#64)
                                    hPrevIdxNat hPrevLtS
                                  let stP := stars[posBv.toNat + k.toNat - 1]'hPrevLtS
                                  have hSpEq :
                                      stars.getD (posBv.toNat + k.toNat - 1) default = stP :=
                                    getD_star_dc stars hPrevLtS
                                  have hPrevTan := (hPrev (k.toNat - 1) (by omega)).2.2.2.1
                                  have hPrevAdd :
                                      posBv.toNat + (k.toNat - 1) = posBv.toNat + k.toNat - 1 := by
                                    omega
                                  rw [hPrevAdd, hSpEq] at hPrevTan
                                  apply wp_call_of_spec; apply hAng
                                  dsimp only [vals, Arg.val, brepDcel2DAngleLtSpec]
                                  refine ⟨stP, st, hSpAt, hSk, hPrevTan, hTanOk, ?_⟩
                                  intro rc hrc hiff
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact Or.inl rfl
                                    · ftactic =>
                                        have hNotA : ¬ dcel2dAngleLt stP st := fun ha =>
                                          (by assumption : rc ≠ 1#64) (hiff.mpr ha)
                                        exact fail0_iff_dc fun hOk => by
                                          have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.1 hkPos
                                          rw [hStEq, hSpEq] at h; exact hNotA h.2
                                    · ftactic =>
                                        have hA1 := hiff.mp (by assumption)
                                        refine ⟨rfl, fun _ => ⟨hNe0, ?_⟩⟩
                                        rw [hSpEq]; exact hA1
                              · ftactic => exact ⟨rfl, fun h => by omega⟩
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hkEnd : k.toNat = degBv.toNat := by omega
                      exact ⟨fun _ => ⟨hDegPos, by omega, fun j hj => hPrev j (by omega)⟩,
                        fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_vertex_star_wp

/-! ## 5. `brep_dcel2d_check_twins_wp` (`4`) -/

private def TwinHeOk (hes : List Dcel2DHeModel) (nVerts nFaces e : Nat) (he : e < hes.length) :
    Prop :=
  let h := hes[e]'he
  h.vFrom < nVerts ∧ h.vTo < nVerts ∧ h.vFrom ≠ h.vTo ∧ h.faceId < nFaces ∧
  (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 ∧
  ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
    let tw := hes[h.twin]'htw
    let nx := hes[h.next]'hnx
    let pr := hes[h.prev]'hpr
    h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
    tw.curveId = h.curveId ∧
    (tw.flags &&& 11#32) = (h.flags &&& 11#32) ∧
    h.next ≠ e ∧ h.prev ≠ e ∧ nx.prev = e ∧ pr.next = e ∧
    nx.vFrom = h.vTo ∧ nx.faceId = h.faceId ∧ pr.faceId = h.faceId

public theorem brep_dcel2d_check_twins_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckTwinsSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_twins.body xs m Q X := by
  dsimp [brep_dcel2d_check_twins]
  rintro ⟨hesPtr, nHeBv, nVertsBv, nFacesBv, ⟨⟩⟩ m Q X ⟨hes, rfl, hArrH, hQ⟩
  have hLenH := hArrH.1
  have hLenH64 := bv64_ofNat_toNat_dc (n := hes.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  unfold Func.wp brep_dcel2d_check_twins_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hes.length = 0#64)
          rwa [hLenH64] at hn
        exact fail6_iff_dc fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_dc fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hodd : hes.length % 2 ≠ 0 := fun h =>
          (by assumption : (BitVec.ofNat 64 hes.length &&& 1#64) ≠ 0#64)
            ((bv64_and1_eq_zero_iff_dc _).mpr (by rw [hLenH64]; exact h))
        exact fail6_iff_dc fun hOk => hodd hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nVertsBv.toNat = 0 := by rw [(by assumption : nVertsBv = 0#64)]; rfl
        exact fail6_iff_dc fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_dc fun hOk => by have := hOk.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nFacesBv.toNat = 0 := by rw [(by assumption : nFacesBv = 0#64)]; rfl
        exact fail6_iff_dc fun hOk => by have := hOk.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_dc fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
    · ftactic =>
        have hHePos : 0 < hes.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 hes.length ≠ 0#64 := by assumption
          have hz : hes.length = 0 := by omega
          exact hne (by simp [hz])
        have hHeLe : hes.length ≤ dcel2dMaxCount := by omega
        have hHeEven : hes.length % 2 = 0 := by
          have h := (bv64_and1_eq_zero_iff_dc (BitVec.ofNat 64 hes.length)).mp (by assumption)
          rwa [hLenH64] at h
        have hVPos : 0 < nVertsBv.toNat := Classical.byContradiction fun h0 =>
          (by assumption : nVertsBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change nVertsBv.toNat = (0 : BitVec 64).toNat; omega))
        have hVLe : nVertsBv.toNat ≤ dcel2dMaxCount := by omega
        have hFPos : 0 < nFacesBv.toNat := Classical.byContradiction fun h0 =>
          (by assumption : nFacesBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change nFacesBv.toNat = (0 : BitVec 64).toNat; omega))
        have hFLe : nFacesBv.toNat ≤ dcel2dMaxCount := by omega
        floop_inv
          (inv := fun (e, ()) ml =>
            ml = m ∧ e.toNat ≤ hes.length ∧
            ∀ (k : Nat) (hk : k < hes.length), k < e.toNat →
              TwinHeOk hes nVertsBv.toNat nFacesBv.toNat k hk)
          (μ := fun (e, ()) => hes.length - e.toNat)
        · fjump
          exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
        · rename_i ih heLe hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heLt : e.toNat < hes.length := by omega
                have he1Nat := bv64_add1_toNat_dc (x := e) (by omega)
                have hH := heArr_at_bv hArrH e heLt
                let h := hes[e.toNat]'heLt
                have hVf32 := hH.1; have hVt32 := hH.2.1; have hTw32 := hH.2.2.1
                have hNx32 := hH.2.2.2.1; have hPr32 := hH.2.2.2.2.1
                have hFid32 := hH.2.2.2.2.2.1; have hCid32 := hH.2.2.2.2.2.2.1
                apply wp_load32_dc hH.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                clear hH
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        have := (hOk.2.2.2.2.2.2.2 e.toNat heLt).1; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        have := (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.1; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have heq := (zext32_eq_iff_dc hVf32 hVt32).mp (by assumption)
                      exact fail6_iff_dc fun hOk =>
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.1 heq
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        have := (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.1; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨htw, _⟩; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨_, hnx, _⟩; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨_, _, hpr, _⟩
                        omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hZ : (h.flags &&& dcel2dHeActiveFlag) = 0#32 := by assumption
                      exact fail6_iff_dc fun hOk =>
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.1 hZ
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hEq := (zext32_eq_bv_iff_dc hTw32).mp (by assumption)
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨_, _, _, hne, _⟩
                        exact hne hEq
                  · ftactic =>
                      have hVfLt : h.vFrom < nVertsBv.toNat := by dsimp only [h]; omega
                      have hVtLt : h.vTo < nVertsBv.toNat := by dsimp only [h]; omega
                      have hVfNeVt : h.vFrom ≠ h.vTo := fun heq =>
                        (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vFrom) ≠
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vTo))
                          ((zext32_eq_iff_dc hVf32 hVt32).mpr heq)
                      have hFidLt : h.faceId < nFacesBv.toNat := by dsimp only [h]; omega
                      have hTwLt : h.twin < hes.length := by dsimp only [h]; omega
                      have hNxLt : h.next < hes.length := by dsimp only [h]; omega
                      have hPrLt : h.prev < hes.length := by dsimp only [h]; omega
                      have hAct : (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 := by assumption
                      have hTwNe : h.twin ≠ e.toNat := fun heq =>
                        (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.twin) ≠ e)
                          ((zext32_eq_bv_iff_dc hTw32).mpr heq)
                      have hTwAt := heArr_at_zext hArrH hTw32 hTwLt
                      let tw := hes[h.twin]'hTwLt
                      sym =>
                        ftactic => apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : tw.twin ≠ e.toNat := fun heq =>
                              (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 tw.twin) ≠ e)
                                ((zext32_eq_bv_iff_dc hTwAt.2.2.1).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, hinv, _⟩
                              exact hne hinv
                        ftactic =>
                          have hTwInv := (zext32_eq_bv_iff_dc hTwAt.2.2.1).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : tw.vFrom ≠ h.vTo := fun heq =>
                              (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 tw.vFrom) ≠
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vTo))
                                ((zext32_eq_iff_dc hTwAt.1 hVt32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, hvf, _⟩
                              exact hne hvf
                        ftactic =>
                          have hTwVfOk := (zext32_eq_iff_dc hTwAt.1 hVt32).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : tw.vTo ≠ h.vFrom := fun heq =>
                              (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 tw.vTo) ≠
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vFrom))
                                ((zext32_eq_iff_dc hTwAt.2.1 hVf32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, hvt, _⟩
                              exact hne hvt
                        ftactic =>
                          have hTwVtOk := (zext32_eq_iff_dc hTwAt.2.1 hVf32).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : tw.curveId ≠ h.curveId := fun heq =>
                              (by assumption : BitVec.ofNat 32 tw.curveId ≠
                                BitVec.ofNat 32 h.curveId)
                                ((bv32_ofNat_eq_iff_dc hTwAt.2.2.2.2.2.2.1 hCid32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, hcid, _⟩
                              exact hne hcid
                        ftactic =>
                          have hTwCidOk :=
                            (bv32_ofNat_eq_iff_dc hTwAt.2.2.2.2.2.2.1 hCid32).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                          clear hTwAt
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : (tw.flags &&& 11#32) ≠ (h.flags &&& 11#32) := by assumption
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, hfl, _⟩
                              exact hne hfl
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have heq := (zext32_eq_bv_iff_dc hNx32).mp (by assumption)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, hne, _⟩
                              exact hne heq
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have heq := (zext32_eq_bv_iff_dc hPr32).mp (by assumption)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, hne, _⟩
                              exact hne heq
                        ftactic =>
                          have hTwFlOk : (tw.flags &&& 11#32) = (h.flags &&& 11#32) := by assumption
                          have hNxNe : h.next ≠ e.toNat := fun heq =>
                            (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.next) ≠ e)
                              ((zext32_eq_bv_iff_dc hNx32).mpr heq)
                          have hPrNe : h.prev ≠ e.toNat := fun heq =>
                            (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.prev) ≠ e)
                              ((zext32_eq_bv_iff_dc hPr32).mpr heq)
                          have hNxAt := heArr_at_zext hArrH hNx32 hNxLt
                          let nx := hes[h.next]'hNxLt
                          apply wp_load32_dc hNxAt.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : nx.prev ≠ e.toNat := fun heq =>
                              (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 nx.prev) ≠ e)
                                ((zext32_eq_bv_iff_dc hNxAt.2.2.2.2.1).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, hnp, _⟩
                              exact hne hnp
                        ftactic =>
                          have hNxPrOk := (zext32_eq_bv_iff_dc hNxAt.2.2.2.2.1).mp (by assumption)
                          have hPrAt := heArr_at_zext hArrH hPr32 hPrLt
                          let pr := hes[h.prev]'hPrLt
                          apply wp_load32_dc hPrAt.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : pr.next ≠ e.toNat := fun heq =>
                              (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 pr.next) ≠ e)
                                ((zext32_eq_bv_iff_dc hPrAt.2.2.2.1).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpn, _⟩
                              exact hne hpn
                        ftactic =>
                          have hPrNxOk := (zext32_eq_bv_iff_dc hPrAt.2.2.2.1).mp (by assumption)
                          apply wp_load32_dc hNxAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : nx.vFrom ≠ h.vTo := fun heq =>
                              (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 nx.vFrom) ≠
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vTo))
                                ((zext32_eq_iff_dc hNxAt.1 hVt32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnvf, _⟩
                              exact hne hnvf
                        ftactic =>
                          have hNxVfOk := (zext32_eq_iff_dc hNxAt.1 hVt32).mp (by assumption)
                          apply wp_load32_dc hNxAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : nx.faceId ≠ h.faceId := fun heq =>
                              (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 nx.faceId) ≠
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 h.faceId))
                                ((zext32_eq_iff_dc hNxAt.2.2.2.2.2.1 hFid32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnf, _⟩
                              exact hne hnf
                        ftactic =>
                          have hNxFidOk :=
                            (zext32_eq_iff_dc hNxAt.2.2.2.2.2.1 hFid32).mp (by assumption)
                          apply wp_load32_dc hPrAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : pr.faceId ≠ h.faceId := fun heq =>
                              (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 pr.faceId) ≠
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 h.faceId))
                                ((zext32_eq_iff_dc hPrAt.2.2.2.2.2.1 hFid32).mpr heq)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩
                              exact hne hpf
                        · ftactic =>
                            change hes.length - (e + 1#64).toNat < hes.length - e.toNat; omega
                        · ftactic =>
                            have hPrFidOk :=
                              (zext32_eq_iff_dc hPrAt.2.2.2.2.2.1 hFid32).mp (by assumption)
                            refine ⟨rfl, ?_, fun k hk hkl => ?_⟩
                            · change (e + 1#64).toNat ≤ hes.length; omega
                            · change k < (e + 1#64).toNat at hkl
                              by_cases hkeq : k = e.toNat
                              · subst hkeq
                                exact ⟨hVfLt, hVtLt, hVfNeVt, hFidLt, hAct, hTwLt, hNxLt, hPrLt,
                                  hTwNe, hTwInv, hTwVfOk, hTwVtOk, hTwCidOk, hTwFlOk, hNxNe, hPrNe,
                                  hNxPrOk, hPrNxOk, hNxVfOk, hNxFidOk, hPrFidOk⟩
                              · exact hPrev k hk (by omega)
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have heEnd : e.toNat = hes.length := by omega
                exact ⟨fun _ => ⟨hHePos, hHeLe, hHeEven, hVPos, hVLe, hFPos, hFLe,
                  fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_twins_wp

end LeanQbe.T.Examples.BRep.Proofs
