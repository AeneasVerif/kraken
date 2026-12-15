/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BezierCert
public import LeanQbe.T.Examples.BRep.Spec.BezierCert
public import LeanQbe.T.Examples.BRep.Proofs.BezierCertMath
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
# FrameCalc V2.8 WP Proofs & Closed `QbeUnit` for Phase-2 `BezierCert`
  (`BRep/Proofs/BezierCertWp.lean`)

Complete `<= std3`, `0 sorry`, `0` externs, zero `maxHeartbeats` verification of all `5`
pure-GPR dual-arch C0 certificate checkers in `BRep/Src/BezierCert.lean`:
* `brep_bezier_check_ctrl_net_box_wp`: exact iff `CtrlNetBoxCertOk`, backing
  `bezier_cert_convex_hull_sound`, `bezier_cubic_bernstein_convex_hull`, and
  `bezier_bicubic_bernstein_convex_hull`.
* `brep_bezier_check_de_casteljau_mid_wp`: exact iff `DeCasteljauMidCertOk`, backing
  `de_casteljau_mid_exact`.
* `brep_bezier_check_c1_join_wp`: exact iff `BezierC1JoinCertOk`, backing `bezier_c1_join_sound`.
* `brep_lathe_check_pinch_guard_wp`: exact 3-way `{0, 1, 2}` `R08` classifier, backing
  `lathe_pinch_guard_sound` and `lathe_cubic_no_interior_pinch`.
* `brep_helix_check_rational_guard_wp`: exact fail-closed `R03` transcendental helix gate,
  backing `helix_rational_guard_fail_closed`.
* Closed `brepBezierCertSegCert`, `brepBezierCertMod_ok`, and `brepBezierCertUnit : QbeUnit`
  (immediately dual-arch `Amd64` + `Arm64` `Realization byteSem`-ready!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BezierCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Signed `BitVec 64`, Load, & Range-Check Helpers -/

private theorem wp_load64_bz {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_eq_bz {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a a' : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (heq : a' = a) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a') k) m := by
  rw [heq]; exact ⟨v, h, hk⟩

private theorem bv64_mul32_bz (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofNat_toNat_bz {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_bz {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_ofInt_toInt_bz {v : Int} (hv : bezierInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rcases hv with ⟨hlo, hhi⟩
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

private theorem bv64_ofInt_toNat_bz {v : Int} (hv : bezierInI64Range v) :
    (BitVec.ofInt 64 v).toNat = if 0 ≤ v then v.toNat else (2 ^ 64 + v).toNat := by
  rcases hv with ⟨hlo, hhi⟩
  rw [BitVec.toNat_ofInt]
  have hpow : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  rw [hpow]
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte]
    have hmod : v % (18446744073709551616 : Int) = v := by omega
    rw [hmod]
  · simp only [h0, ↓reduceIte]
    have hmod : v % (18446744073709551616 : Int) = 2 ^ 64 + v := by omega
    rw [hmod]

private theorem bv64_ofInt_eq_iff_bz {a b : Int}
    (ha : bezierInI64Range a) (hb : bezierInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_bz ha, bv64_ofInt_toInt_bz hb] at h1
    exact h1
  · intro h; subst h; rfl

private theorem bv64_ofInt_slt_true_iff_bz {a b : Int}
    (ha : bezierInI64Range a) (hb : bezierInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_bz ha, bv64_ofInt_toInt_bz hb]

private theorem bv64_ofInt_slt_false_iff_bz {a b : Int}
    (ha : bezierInI64Range a) (hb : bezierInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_bz ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

private theorem bv64_ofInt_sle_true_iff_bz {a b : Int}
    (ha : bezierInI64Range a) (hb : bezierInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_bz ha, bv64_ofInt_toInt_bz hb]

private theorem bv64_ofInt_sle_false_iff_bz {a b : Int}
    (ha : bezierInI64Range a) (hb : bezierInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_bz ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hlt => by omega⟩

private theorem bv64_pos_range_core {v : Int} {B : Nat}
    (hv : bezierInI64Range v) (hB1 : 1 ≤ B) (hB2 : B < 2 ^ 63) :
    ((2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (BitVec.ofInt 64 v).toNat) % 2 ^ 64 <
      BitVec.toNat (BitVec.ofNat 64 B)) ↔ (1 ≤ v ∧ v ≤ (B : Int)) := by
  rw [bv64_ofNat_toNat_bz (by omega), bv64_ofInt_toNat_bz hv]
  have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  rw [h1]
  rcases hv with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte]; constructor <;> omega
  · simp only [h0, ↓reduceIte]; constructor <;> omega

private theorem bv64_symm_range_core {v : Int} {B : Nat}
    (hv : bezierInI64Range v) (hB : 2 * B < 2 ^ 63) :
    (((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64 ≤
      BitVec.toNat (BitVec.ofNat 64 (2 * B))) ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [bv64_ofNat_toNat_bz (by omega), bv64_ofNat_toNat_bz (by omega), bv64_ofInt_toNat_bz hv]
  rcases hv with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte]; constructor <;> omega
  · simp only [h0, ↓reduceIte]; constructor <;> omega

private theorem bv64_nonneg_range_core {v : Int} {B : Nat}
    (hv : bezierInI64Range v) (hB : B < 2 ^ 63) :
    ((BitVec.ofInt 64 v).toNat ≤ BitVec.toNat (BitVec.ofNat 64 B)) ↔
      (0 ≤ v ∧ v ≤ (B : Int)) := by
  rw [bv64_ofNat_toNat_bz (by omega), bv64_ofInt_toNat_bz hv]
  rcases hv with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ v
  · have hite : (if 0 ≤ v then v.toNat else (2 ^ 64 + v).toNat) = v.toNat := by simp [h0]
    rw [hite]; constructor <;> omega
  · have hite : (if 0 ≤ v then v.toNat else (2 ^ 64 + v).toNat) = (2 ^ 64 + v).toNat := by
      simp [h0]
    rw [hite]; constructor <;> omega

private theorem fail_w20 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (1048576 : BitVec 64) ≤
      (2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    ¬ inBezierWeight v := by
  intro hw
  have hlt := (bv64_pos_range_core hv (B := 1048576) (by omega) (by omega)).mpr hw
  change _ < BitVec.toNat (1048576 : BitVec 64) at hlt; omega

private theorem ok_w20 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (1048576 : BitVec 64) ≤
      (2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    inBezierWeight v :=
  (bv64_pos_range_core hv (B := 1048576) (by omega) (by omega)).mp (by
    change _ < BitVec.toNat (1048576 : BitVec 64); omega)

private theorem fail_c30 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (2147483648 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64) :
    ¬ inBezierCoord v := by
  intro hc
  have hle := (bv64_symm_range_core hv (B := 1073741824) (by omega)).mpr hc
  change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64 ≤
    BitVec.toNat (2147483648 : BitVec 64) at hle; omega

private theorem ok_c30 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (2147483648 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64) :
    inBezierCoord v :=
  (bv64_symm_range_core hv (B := 1073741824) (by omega)).mp (by
    change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64 ≤
      BitVec.toNat (2147483648 : BitVec 64); omega)

private theorem fail_c20 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ inBezierMidCoord v := by
  intro hc
  have hle := (bv64_symm_range_core hv (B := 1048576) (by omega)).mpr hc
  change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64 ≤
    BitVec.toNat (2097152 : BitVec 64) at hle; omega

private theorem ok_c20 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    inBezierMidCoord v :=
  (bv64_symm_range_core hv (B := 1048576) (by omega)).mp (by
    change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64 ≤
      BitVec.toNat (2097152 : BitVec 64); omega)

private theorem fail_w14 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (16384 : BitVec 64) ≤
      (2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    ¬ inBezierJoinWeight v := by
  intro hw
  have hlt := (bv64_pos_range_core hv (B := 16384) (by omega) (by omega)).mpr hw
  change _ < BitVec.toNat (16384 : BitVec 64) at hlt; omega

private theorem ok_w14 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (16384 : BitVec 64) ≤
      (2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    inBezierJoinWeight v :=
  (bv64_pos_range_core hv (B := 16384) (by omega) (by omega)).mp (by
    change _ < BitVec.toNat (16384 : BitVec 64); omega)

private theorem fail_c14 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (32768 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (16384 : BitVec 64)) % 2 ^ 64) :
    ¬ inBezierJoinCoord v := by
  intro hc
  have hle := (bv64_symm_range_core hv (B := 16384) (by omega)).mpr hc
  change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (16384 : BitVec 64)) % 2 ^ 64 ≤
    BitVec.toNat (32768 : BitVec 64) at hle; omega

private theorem ok_c14 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (32768 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (16384 : BitVec 64)) % 2 ^ 64) :
    inBezierJoinCoord v :=
  (bv64_symm_range_core hv (B := 16384) (by omega)).mp (by
    change ((BitVec.ofInt 64 v).toNat + BitVec.toNat (16384 : BitVec 64)) % 2 ^ 64 ≤
      BitVec.toNat (32768 : BitVec 64); omega)

private theorem fail_r30 {v : Int} (hv : bezierInI64Range v)
    (h : BitVec.toNat (1073741824 : BitVec 64) < (BitVec.ofInt 64 v).toNat) :
    ¬ inLatheRadius v := by
  intro hr
  have hle := (bv64_nonneg_range_core hv (B := 1073741824) (by omega)).mpr hr
  change (BitVec.ofInt 64 v).toNat ≤ BitVec.toNat (1073741824 : BitVec 64) at hle; omega

private theorem ok_r30 {v : Int} (hv : bezierInI64Range v)
    (h : ¬ BitVec.toNat (1073741824 : BitVec 64) < (BitVec.ofInt 64 v).toNat) :
    inLatheRadius v :=
  (bv64_nonneg_range_core hv (B := 1073741824) (by omega)).mp (by
    change (BitVec.ofInt 64 v).toNat ≤ BitVec.toNat (1073741824 : BitVec 64); omega)

private theorem bv64_ofInt_add_bz (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm

private theorem bv64_ofInt_sub_bz (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]

private theorem bv64_ofInt_mul_bz (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) a b).symm

private theorem inI64_mul_bound_bz {a b : Int} {A B : Int}
    (hB : 0 ≤ B) (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases h0 : 0 ≤ a
  · have h1 : a * b ≤ a * B := Int.mul_le_mul_of_nonneg_left hb.2 h0
    have h2 : a * B ≤ A * B := Int.mul_le_mul_of_nonneg_right ha.2 hB
    have h3 : a * (-B) ≤ a * b := Int.mul_le_mul_of_nonneg_left hb.1 h0
    have h4 : A * (-B) ≤ a * (-B) := by
      have : a * (-B) = -(a * B) := by grind
      have : A * (-B) = -(A * B) := by grind
      omega
    have : A * (-B) = -(A * B) := by grind
    omega
  · have hna : 0 ≤ -a := by omega
    have hnaLe : -a ≤ A := by omega
    have h1 : (-a) * b ≤ (-a) * B := Int.mul_le_mul_of_nonneg_left hb.2 hna
    have h2 : (-a) * B ≤ A * B := Int.mul_le_mul_of_nonneg_right hnaLe hB
    have h3 : (-a) * (-B) ≤ (-a) * b := Int.mul_le_mul_of_nonneg_left hb.1 hna
    have h4 : A * (-B) ≤ (-a) * (-B) := by
      have : (-a) * (-B) = -((-a) * B) := by grind
      have : A * (-B) = -(A * B) := by grind
      omega
    have : (-a) * b = -(a * b) := by grind
    have : A * (-B) = -(A * B) := by grind
    omega

private theorem inI64_mul_box_bz {a b : Int}
    (ha : inBezierCoord a) (hb : inBezierWeight b) : bezierInI64Range (a * b) := by
  have ha' : -(1073741824 : Int) ≤ a ∧ a ≤ 1073741824 := by
    unfold inBezierCoord bezierCoordBound at ha; exact ha
  have hb' : -(1048576 : Int) ≤ b ∧ b ≤ 1048576 := by
    unfold inBezierWeight bezierWeightBound at hb; omega
  have h := inI64_mul_bound_bz (A := 1073741824) (B := 1048576) (by omega) ha' hb'
  unfold bezierInI64Range; omega

private theorem bz_ret0 {Q : Cont [i64]} {m : Mem 64} {P : Prop}
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)
    (hNot : ¬ P) : Q (0#64, ()) m :=
  hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun hp => absurd hp hNot⟩

private theorem bz_ret1 {Q : Cont [i64]} {m : Mem 64} {P : Prop}
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)
    (hOk : P) : Q (1#64, ()) m :=
  hQ 1#64 (Or.inr rfl) ⟨fun _ => hOk, fun _ => rfl⟩

private theorem bv64_mul_slt_fail {a b c d : Int}
    (h1 : bezierInI64Range (a * b)) (h2 : bezierInI64Range (c * d))
    (h : (BitVec.ofInt 64 a * BitVec.ofInt 64 b).slt
      (BitVec.ofInt 64 c * BitVec.ofInt 64 d) = true) :
    ¬ (c * d ≤ a * b) := by
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at h
  have hlt := (bv64_ofInt_slt_true_iff_bz h1 h2).mp h
  omega

private theorem bv64_mul_slt_ok {a b c d : Int}
    (h1 : bezierInI64Range (a * b)) (h2 : bezierInI64Range (c * d))
    (h : (BitVec.ofInt 64 a * BitVec.ofInt 64 b).slt
      (BitVec.ofInt 64 c * BitVec.ofInt 64 d) = false) :
    c * d ≤ a * b := by
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at h
  exact (bv64_ofInt_slt_false_iff_bz h1 h2).mp h

/-! ## 2. `brep_bezier_check_ctrl_net_box_wp` (`1`) -/

private theorem ctrl_box_check_step {pts : List RatCtrlPtModel} {box : BezierBox3Model}
    {i : Nat} (hi : i < pts.length)
    (hPrev : ∀ k, k < i → ∀ hk : k < pts.length,
      ratCtrlPtInBoxBound (pts[k]'hk) ∧ CtrlPtInBoxGeom (pts[k]'hk) box)
    (hCur : ratCtrlPtInBoxBound (pts[i]'hi) ∧ CtrlPtInBoxGeom (pts[i]'hi) box) :
    ∀ k, k < i + 1 → ∀ hk : k < pts.length,
      ratCtrlPtInBoxBound (pts[k]'hk) ∧ CtrlPtInBoxGeom (pts[k]'hk) box := by
  intro k hk hkL
  by_cases hkeq : k = i
  · subst hkeq; exact hCur
  · exact hPrev k (by omega) hkL

private theorem box_pt_not_ok {pts : List RatCtrlPtModel} {box : BezierBox3Model}
    {i : Nat} (hi : i < pts.length)
    (h : ¬ (ratCtrlPtInBoxBound (pts[i]'hi) ∧ CtrlPtInBoxGeom (pts[i]'hi) box)) :
    ¬ CtrlNetBoxCertOk pts box :=
  fun hOk => h (hOk.2.2.2.2.2 i hi)

public theorem brep_bezier_check_ctrl_net_box_wp (Γ : Env) :
    ∀ xs m Q X, brepBezierCheckCtrlNetBoxSpec xs m Q X →
      Func.wp Γ brep_bezier_check_ctrl_net_box.body xs m Q X := by
  dsimp [brep_bezier_check_ctrl_net_box]
  rintro ⟨ptsPtr, nBv, boxPtr, ⟨⟩⟩ m Q X ⟨pts, box, rfl, ⟨hLen, hArr⟩, hBox, hQ⟩
  rcases hBox with ⟨hXminR, hXmaxR, hYminR, hYmaxR, hZminR, hZmaxR, hSR, _hPadR,
    lXmin, lXmax, lYmin, lYmax, lZmin, lZmax, lS, _lPad⟩
  have hLen64 := bv64_ofNat_toNat_bz (n := pts.length) (by omega)
  have hRet0 := bz_ret0 hQ
  have hRet1 := bz_ret1 hQ
  clear hQ
  unfold Func.wp brep_bezier_check_ctrl_net_box_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hRet0; intro hOk
        have h0 : BitVec.ofNat 64 pts.length = 0#64 := by assumption
        have hn := congrArg BitVec.toNat h0
        have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hLen64, h0n] at hn; have := hOk.1; omega
    · ftactic =>
        have hPos : 0 < pts.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 pts.length ≠ 0#64 := by assumption
          have hz : pts.length = 0 := by omega
          exact hne (by simp [hz])
        apply wp_load64_bz lS
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0 fun hOk => fail_w20 hSR hc hOk.2.1.1
          · ftactic =>
              have hSbd : inBezierWeight box.scaleDen := ok_w20 hSR hc
              clear hc
              apply wp_load64_bz lXmin; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lXmax; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lYmin; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lYmax; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lZmin; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lZmax
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0 fun hOk => fail_c30 hXminR hc hOk.2.1.2.1
                · ftactic => exact hRet0 fun hOk => fail_c30 hXmaxR hc hOk.2.1.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c30 hYminR hc hOk.2.1.2.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c30 hYmaxR hc hOk.2.1.2.2.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c30 hZminR hc hOk.2.1.2.2.2.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c30 hZmaxR hc hOk.2.1.2.2.2.2.2.2
                · ftactic =>
                    apply hRet0; intro hOk
                    have := (bv64_ofInt_slt_true_iff_bz hXmaxR hXminR).mp hc
                    have := hOk.2.2.1; omega
                · ftactic =>
                    apply hRet0; intro hOk
                    have := (bv64_ofInt_slt_true_iff_bz hYmaxR hYminR).mp hc
                    have := hOk.2.2.2.1; omega
                · ftactic =>
                    apply hRet0; intro hOk
                    have := (bv64_ofInt_slt_true_iff_bz hZmaxR hZminR).mp hc
                    have := hOk.2.2.2.2.1; omega
                · ftactic =>
                    rename_i hcXmin hcXmax hcYmin hcYmax hcZmin hcZmax hcXle hcYle
                    have hXminBd := ok_c30 hXminR hcXmin
                    have hXmaxBd := ok_c30 hXmaxR hcXmax
                    have hYminBd := ok_c30 hYminR hcYmin
                    have hYmaxBd := ok_c30 hYmaxR hcYmax
                    have hZminBd := ok_c30 hZminR hcZmin
                    have hZmaxBd := ok_c30 hZmaxR hcZmax
                    have hBoxBd : bezierBoxInBound box :=
                      ⟨hSbd, hXminBd, hXmaxBd, hYminBd, hYmaxBd, hZminBd, hZmaxBd⟩
                    have hXle : box.xmin ≤ box.xmax :=
                      (bv64_ofInt_slt_false_iff_bz hXmaxR hXminR).mp hcXle
                    have hYle : box.ymin ≤ box.ymax :=
                      (bv64_ofInt_slt_false_iff_bz hYmaxR hYminR).mp hcYle
                    have hZle : box.zmin ≤ box.zmax :=
                      (bv64_ofInt_slt_false_iff_bz hZmaxR hZminR).mp hc
                    clear hcXmin hcXmax hcYmin hcYmax hcZmin hcZmax hcXle hcYle hc
                      lXmin lXmax lYmin lYmax lZmin lZmax lS _lPad
                      hXminR hXmaxR hYminR hYmaxR hZminR hZmaxR hSR _hPadR
                    floop_inv
                      (inv := fun (i, ()) ml =>
                        ml = m ∧ i.toNat ≤ pts.length ∧
                        ∀ k, k < i.toNat → ∀ hk : k < pts.length,
                          ratCtrlPtInBoxBound (pts[k]'hk) ∧ CtrlPtInBoxGeom (pts[k]'hk) box)
                      (μ := fun (i, ()) => pts.length - i.toNat)
                    · fjump
                      have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
                      exact ⟨rfl, Nat.zero_le _, fun k hk _ => by omega⟩
                    · rename_i ih hiLe hPrev
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiLt : i.toNat < pts.length := by
                              have : i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                              omega
                            have hi1Nat := bv64_add1_toNat_bz (x := i) (by omega)
                            let pt := pts[i.toNat]'hiLt
                            have hPtAt : RatCtrlPtAt (ptsPtr + i * (32 : BitVec 64)) pt m := by
                              rw [bv64_mul32_bz]; exact hArr i.toNat hiLt
                            rcases hPtAt with ⟨hWxR, hWyR, hWzR, hWR, lWx, lWy, lWz, lW⟩
                            apply wp_load64_bz lWx; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_bz lWy; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_bz lWz; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_bz lW
                            clear lWx lWy lWz lW
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hRet0 (box_pt_not_ok hiLt fun h => fail_w20 hWR hc h.1.1)
                              · ftactic =>
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    fail_c30 hWxR hc h.1.2.1)
                              · ftactic =>
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    fail_c30 hWyR hc h.1.2.2.1)
                              · ftactic =>
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    fail_c30 hWzR hc h.1.2.2.2)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz
                                  have hWbd := ok_w20 hWR hcW
                                  have hWxBd := ok_c30 hWxR hcWx
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hWxBd hSbd)
                                      (inI64_mul_box_bz hXminBd hWbd) hc h.2.2.2.1)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz _hcX1
                                  have hWbd := ok_w20 hWR hcW
                                  have hWxBd := ok_c30 hWxR hcWx
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hXmaxBd hWbd)
                                      (inI64_mul_box_bz hWxBd hSbd) hc h.2.2.2.2.1)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz _hcX1 _hcX2
                                  have hWbd := ok_w20 hWR hcW
                                  have hWyBd := ok_c30 hWyR hcWy
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hWyBd hSbd)
                                      (inI64_mul_box_bz hYminBd hWbd) hc h.2.2.2.2.2.1)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz _hcX1 _hcX2 _hcY1
                                  have hWbd := ok_w20 hWR hcW
                                  have hWyBd := ok_c30 hWyR hcWy
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hYmaxBd hWbd)
                                      (inI64_mul_box_bz hWyBd hSbd) hc h.2.2.2.2.2.2.1)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz _hcX1 _hcX2 _hcY1 _hcY2
                                  have hWbd := ok_w20 hWR hcW
                                  have hWzBd := ok_c30 hWzR hcWz
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hWzBd hSbd)
                                      (inI64_mul_box_bz hZminBd hWbd) hc h.2.2.2.2.2.2.2.1)
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz _hcX1 _hcX2 _hcY1 _hcY2 _hcZ1
                                  have hWbd := ok_w20 hWR hcW
                                  have hWzBd := ok_c30 hWzR hcWz
                                  exact hRet0 (box_pt_not_ok hiLt fun h =>
                                    bv64_mul_slt_fail (inI64_mul_box_bz hZmaxBd hWbd)
                                      (inI64_mul_box_bz hWzBd hSbd) hc h.2.2.2.2.2.2.2.2)
                              · ftactic =>
                                  change pts.length - (i + 1#64).toNat < pts.length - i.toNat
                                  omega
                              · ftactic =>
                                  rename_i hcW hcWx hcWy hcWz hcX1 hcX2 hcY1 hcY2 hcZ1
                                  have hWbd := ok_w20 hWR hcW
                                  have hWxBd := ok_c30 hWxR hcWx
                                  have hWyBd := ok_c30 hWyR hcWy
                                  have hWzBd := ok_c30 hWzR hcWz
                                  have hCur : ratCtrlPtInBoxBound pt ∧ CtrlPtInBoxGeom pt box :=
                                    ⟨⟨hWbd, hWxBd, hWyBd, hWzBd⟩,
                                     by unfold inBezierWeight at hWbd; omega,
                                     by unfold inBezierWeight at hSbd; omega,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hWxBd hSbd)
                                       (inI64_mul_box_bz hXminBd hWbd) hcX1,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hXmaxBd hWbd)
                                       (inI64_mul_box_bz hWxBd hSbd) hcX2,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hWyBd hSbd)
                                       (inI64_mul_box_bz hYminBd hWbd) hcY1,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hYmaxBd hWbd)
                                       (inI64_mul_box_bz hWyBd hSbd) hcY2,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hWzBd hSbd)
                                       (inI64_mul_box_bz hZminBd hWbd) hcZ1,
                                     bv64_mul_slt_ok (inI64_mul_box_bz hZmaxBd hWbd)
                                       (inI64_mul_box_bz hWzBd hSbd) hc⟩
                                  refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, ?_⟩
                                  change ∀ k < (i + 1#64).toNat, _
                                  rw [hi1Nat]
                                  exact ctrl_box_check_step hiLt hPrev hCur
                        · ftactic =>
                            have hEnd : i.toNat = pts.length := by
                              have : ¬ i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                              omega
                            exact hRet1 ⟨hPos, hBoxBd, hXle, hYle, hZle,
                              fun k hk => hPrev k (by omega) hk⟩

#assert_std3 brep_bezier_check_ctrl_net_box_wp

/-! ## 3. `brep_bezier_check_de_casteljau_mid_wp` (`2`) -/

private theorem inI64_mid_prod_bz {a b : Int}
    (ha : -1048576 ≤ a ∧ a ≤ 1048576) (hb : -8388608 ≤ b ∧ b ≤ 8388608) :
    bezierInI64Range (a * b) := by
  have h := inI64_mul_bound_bz (A := 1048576) (B := 8388608) (by omega) ha hb
  unfold bezierInI64Range; omega

private theorem bv64_mid_lincomb (v0 v1 v2 v3 : Int) :
    BitVec.ofInt 64 v0 + 3#64 * BitVec.ofInt 64 v1 +
      3#64 * BitVec.ofInt 64 v2 + BitVec.ofInt 64 v3 =
      BitVec.ofInt 64 (v0 + 3 * v1 + 3 * v2 + v3) := by
  change BitVec.ofInt 64 v0 + BitVec.ofInt 64 3 * BitVec.ofInt 64 v1 +
      BitVec.ofInt 64 3 * BitVec.ofInt 64 v2 + BitVec.ofInt 64 v3 = _
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_add_bz, bv64_ofInt_add_bz,
    bv64_ofInt_add_bz]

private theorem bv64_mid_axis_fail {v0 v1 v2 v3 mv w0 w1 w2 w3 mw : Int}
    (hv0 : inBezierMidCoord v0) (hv1 : inBezierMidCoord v1)
    (hv2 : inBezierMidCoord v2) (hv3 : inBezierMidCoord v3)
    (hmv : inBezierMidCoord mv)
    (hw0 : inBezierWeight w0) (hw1 : inBezierWeight w1)
    (hw2 : inBezierWeight w2) (hw3 : inBezierWeight w3)
    (hmw : inBezierWeight mw)
    (hne : ¬ BitVec.ofInt 64 mv *
        (BitVec.ofInt 64 w0 + 3#64 * BitVec.ofInt 64 w1 +
          3#64 * BitVec.ofInt 64 w2 + BitVec.ofInt 64 w3) =
      (BitVec.ofInt 64 v0 + 3#64 * BitVec.ofInt 64 v1 +
        3#64 * BitVec.ofInt 64 v2 + BitVec.ofInt 64 v3) * BitVec.ofInt 64 mw) :
    ¬ (mv * (w0 + 3 * w1 + 3 * w2 + w3) = (v0 + 3 * v1 + 3 * v2 + v3) * mw) := by
  intro heq
  rw [bv64_mid_lincomb, bv64_mid_lincomb, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at hne
  have h1 := inI64_mid_prod_bz (a := mv) (b := w0 + 3 * w1 + 3 * w2 + w3)
    (by unfold inBezierMidCoord bezierMidCoordBound at hmv; exact hmv)
    (by unfold inBezierWeight bezierWeightBound at hw0 hw1 hw2 hw3; omega)
  have h2 := inI64_mid_prod_bz (a := mw) (b := v0 + 3 * v1 + 3 * v2 + v3)
    (by unfold inBezierWeight bezierWeightBound at hmw; omega)
    (by unfold inBezierMidCoord bezierMidCoordBound at hv0 hv1 hv2 hv3; omega)
  exact hne ((bv64_ofInt_eq_iff_bz h1 (by simpa [Int.mul_comm] using h2)).mpr heq)

private theorem bv64_mid_axis_ok {v0 v1 v2 v3 mv w0 w1 w2 w3 mw : Int}
    (hv0 : inBezierMidCoord v0) (hv1 : inBezierMidCoord v1)
    (hv2 : inBezierMidCoord v2) (hv3 : inBezierMidCoord v3)
    (hmv : inBezierMidCoord mv)
    (hw0 : inBezierWeight w0) (hw1 : inBezierWeight w1)
    (hw2 : inBezierWeight w2) (hw3 : inBezierWeight w3)
    (hmw : inBezierWeight mw)
    (heq : BitVec.ofInt 64 mv *
        (BitVec.ofInt 64 w0 + 3#64 * BitVec.ofInt 64 w1 +
          3#64 * BitVec.ofInt 64 w2 + BitVec.ofInt 64 w3) =
      (BitVec.ofInt 64 v0 + 3#64 * BitVec.ofInt 64 v1 +
        3#64 * BitVec.ofInt 64 v2 + BitVec.ofInt 64 v3) * BitVec.ofInt 64 mw) :
    mv * (w0 + 3 * w1 + 3 * w2 + w3) = (v0 + 3 * v1 + 3 * v2 + v3) * mw := by
  rw [bv64_mid_lincomb, bv64_mid_lincomb, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at heq
  have h1 := inI64_mid_prod_bz (a := mv) (b := w0 + 3 * w1 + 3 * w2 + w3)
    (by unfold inBezierMidCoord bezierMidCoordBound at hmv; exact hmv)
    (by unfold inBezierWeight bezierWeightBound at hw0 hw1 hw2 hw3; omega)
  have h2 := inI64_mid_prod_bz (a := mw) (b := v0 + 3 * v1 + 3 * v2 + v3)
    (by unfold inBezierWeight bezierWeightBound at hmw; omega)
    (by unfold inBezierMidCoord bezierMidCoordBound at hv0 hv1 hv2 hv3; omega)
  exact (bv64_ofInt_eq_iff_bz h1 (by simpa [Int.mul_comm] using h2)).mp heq

public theorem brep_bezier_check_de_casteljau_mid_wp (Γ : Env) :
    ∀ xs m Q X, brepBezierCheckDeCasteljauMidSpec xs m Q X →
      Func.wp Γ brep_bezier_check_de_casteljau_mid.body xs m Q X := by
  dsimp [brep_bezier_check_de_casteljau_mid]
  rintro ⟨c4Ptr, midPtr, ⟨⟩⟩ m Q X ⟨c0, c1, c2, c3, midPt, ⟨hC0, hC1, hC2, hC3⟩, hMid, hQ⟩
  rcases hC0 with ⟨hx0R, hy0R, hz0R, hw0R, lx0, ly0, lz0, lw0⟩
  rcases hC1 with ⟨hx1R, hy1R, hz1R, hw1R, lx1, ly1, lz1, lw1⟩
  rcases hC2 with ⟨hx2R, hy2R, hz2R, hw2R, lx2, ly2, lz2, lw2⟩
  rcases hC3 with ⟨hx3R, hy3R, hz3R, hw3R, lx3, ly3, lz3, lw3⟩
  rcases hMid with ⟨hmxR, hmyR, hmzR, hmwR, lmx, lmy, lmz, lmw⟩
  have hRet0 := bz_ret0 hQ
  have hRet1 := bz_ret1 hQ
  clear hQ
  unfold Func.wp brep_bezier_check_de_casteljau_mid_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz lx0 (by simp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz ly0 (by simp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz lz0 (by simp); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz lw0 (by simp)
  clear lx0 ly0 lz0 lw0
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet0 fun hOk => fail_w20 hw0R hc hOk.1.1
    · ftactic => exact hRet0 fun hOk => fail_c20 hx0R hc hOk.1.2.1
    · ftactic => exact hRet0 fun hOk => fail_c20 hy0R hc hOk.1.2.2.1
    · ftactic => exact hRet0 fun hOk => fail_c20 hz0R hc hOk.1.2.2.2
    · ftactic =>
        rename_i hW hX hY
        have hB0 : ratCtrlPtInMidBound c0 :=
          ⟨ok_w20 hw0R hW, ok_c20 hx0R hX, ok_c20 hy0R hY, ok_c20 hz0R hc⟩
        clear hW hX hY hc hx0R hy0R hz0R hw0R
        apply wp_load64_eq_bz lx1 (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz ly1 (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz lz1 (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz lw1 (by rfl)
        clear lx1 ly1 lz1 lw1
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0 fun hOk => fail_w20 hw1R hc hOk.2.1.1
          · ftactic => exact hRet0 fun hOk => fail_c20 hx1R hc hOk.2.1.2.1
          · ftactic => exact hRet0 fun hOk => fail_c20 hy1R hc hOk.2.1.2.2.1
          · ftactic => exact hRet0 fun hOk => fail_c20 hz1R hc hOk.2.1.2.2.2
          · ftactic =>
              rename_i hW hX hY
              have hB1 : ratCtrlPtInMidBound c1 :=
                ⟨ok_w20 hw1R hW, ok_c20 hx1R hX, ok_c20 hy1R hY, ok_c20 hz1R hc⟩
              clear hW hX hY hc hx1R hy1R hz1R hw1R
              apply wp_load64_eq_bz lx2 (by rfl); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz ly2 (by rfl); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz lz2 (by rfl); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz lw2 (by rfl)
              clear lx2 ly2 lz2 lw2
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0 fun hOk => fail_w20 hw2R hc hOk.2.2.1.1
                · ftactic => exact hRet0 fun hOk => fail_c20 hx2R hc hOk.2.2.1.2.1
                · ftactic => exact hRet0 fun hOk => fail_c20 hy2R hc hOk.2.2.1.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c20 hz2R hc hOk.2.2.1.2.2.2
                · ftactic =>
                    rename_i hW hX hY
                    have hB2 : ratCtrlPtInMidBound c2 :=
                      ⟨ok_w20 hw2R hW, ok_c20 hx2R hX, ok_c20 hy2R hY, ok_c20 hz2R hc⟩
                    clear hW hX hY hc hx2R hy2R hz2R hw2R
                    apply wp_load64_eq_bz lx3 (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz ly3 (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz lz3 (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz lw3 (by rfl)
                    clear lx3 ly3 lz3 lw3
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0 fun hOk => fail_w20 hw3R hc hOk.2.2.2.1.1
                      · ftactic => exact hRet0 fun hOk => fail_c20 hx3R hc hOk.2.2.2.1.2.1
                      · ftactic => exact hRet0 fun hOk => fail_c20 hy3R hc hOk.2.2.2.1.2.2.1
                      · ftactic => exact hRet0 fun hOk => fail_c20 hz3R hc hOk.2.2.2.1.2.2.2
                      · ftactic =>
                          rename_i hW hX hY
                          have hB3 : ratCtrlPtInMidBound c3 :=
                            ⟨ok_w20 hw3R hW, ok_c20 hx3R hX, ok_c20 hy3R hY, ok_c20 hz3R hc⟩
                          clear hW hX hY hc hx3R hy3R hz3R hw3R
                          apply wp_load64_bz lmx; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_bz lmy; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_bz lmz; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_bz lmw
                          clear lmx lmy lmz lmw
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0 fun hOk => fail_w20 hmwR hc hOk.2.2.2.2.1.1
                            · ftactic => exact hRet0 fun hOk => fail_c20 hmxR hc hOk.2.2.2.2.1.2.1
                            · ftactic =>
                                exact hRet0 fun hOk => fail_c20 hmyR hc hOk.2.2.2.2.1.2.2.1
                            · ftactic =>
                                exact hRet0 fun hOk => fail_c20 hmzR hc hOk.2.2.2.2.1.2.2.2
                            · ftactic =>
                                rename_i hW hX hY hZ
                                have hBM : ratCtrlPtInMidBound midPt :=
                                  ⟨ok_w20 hmwR hW, ok_c20 hmxR hX, ok_c20 hmyR hY, ok_c20 hmzR hZ⟩
                                exact hRet0 fun h =>
                                  bv64_mid_axis_fail hB0.2.1 hB1.2.1 hB2.2.1 hB3.2.1 hBM.2.1
                                    hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hc h.2.2.2.2.2.2.2.2.2.2.1
                            · ftactic =>
                                rename_i hW hX hY hZ _hEqX
                                have hBM : ratCtrlPtInMidBound midPt :=
                                  ⟨ok_w20 hmwR hW, ok_c20 hmxR hX, ok_c20 hmyR hY, ok_c20 hmzR hZ⟩
                                exact hRet0 fun h =>
                                  bv64_mid_axis_fail hB0.2.2.1 hB1.2.2.1 hB2.2.2.1 hB3.2.2.1
                                    hBM.2.2.1 hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hc
                                    h.2.2.2.2.2.2.2.2.2.2.2.1
                            · ftactic =>
                                rename_i hW hX hY hZ _hEqX _hEqY
                                have hBM : ratCtrlPtInMidBound midPt :=
                                  ⟨ok_w20 hmwR hW, ok_c20 hmxR hX, ok_c20 hmyR hY, ok_c20 hmzR hZ⟩
                                exact hRet0 fun h =>
                                  bv64_mid_axis_fail hB0.2.2.2 hB1.2.2.2 hB2.2.2.2 hB3.2.2.2
                                    hBM.2.2.2 hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hc
                                    h.2.2.2.2.2.2.2.2.2.2.2.2
                            · ftactic =>
                                rename_i hW hX hY hZ hEqX hEqY
                                have hBM : ratCtrlPtInMidBound midPt :=
                                  ⟨ok_w20 hmwR hW, ok_c20 hmxR hX, ok_c20 hmyR hY, ok_c20 hmzR hZ⟩
                                exact hRet1 ⟨hB0, hB1, hB2, hB3, hBM,
                                  by rcases hB0.1 with ⟨_, _⟩; omega,
                                  by rcases hB1.1 with ⟨_, _⟩; omega,
                                  by rcases hB2.1 with ⟨_, _⟩; omega,
                                  by rcases hB3.1 with ⟨_, _⟩; omega,
                                  by rcases hBM.1 with ⟨_, _⟩; omega,
                                  bv64_mid_axis_ok hB0.2.1 hB1.2.1 hB2.2.1 hB3.2.1 hBM.2.1
                                    hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hEqX,
                                  bv64_mid_axis_ok hB0.2.2.1 hB1.2.2.1 hB2.2.2.1 hB3.2.2.1
                                    hBM.2.2.1 hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hEqY,
                                  bv64_mid_axis_ok hB0.2.2.2 hB1.2.2.2 hB2.2.2.2 hB3.2.2.2
                                    hBM.2.2.2 hB0.1 hB1.1 hB2.1 hB3.1 hBM.1 hc⟩

#assert_std3 brep_bezier_check_de_casteljau_mid_wp

/-! ## 4. `brep_bezier_check_c1_join_wp` (`3`) -/

private theorem inI64_join_mul_bz {a b : Int}
    (ha : inBezierJoinCoord a) (hb : inBezierJoinWeight b) :
    bezierInI64Range (a * b) := by
  have ha' : -(16384 : Int) ≤ a ∧ a ≤ 16384 := by
    unfold inBezierJoinCoord bezierJoinBound at ha; exact ha
  have hb' : -(16384 : Int) ≤ b ∧ b ≤ 16384 := by
    unfold inBezierJoinWeight bezierJoinBound at hb; omega
  have h := inI64_mul_bound_bz (A := 16384) (B := 16384) (by omega) ha' hb'
  unfold bezierInI64Range; omega

private theorem join_tang_bound_bz {p q wp wq : Int}
    (hwp : inBezierJoinWeight wp) (hwq : inBezierJoinWeight wq)
    (hp : inBezierJoinCoord p) (hq : inBezierJoinCoord q) :
    -536870912 ≤ wp * q - wq * p ∧ wp * q - wq * p ≤ 536870912 := by
  have hwp' : -(16384 : Int) ≤ wp ∧ wp ≤ 16384 := by
    unfold inBezierJoinWeight bezierJoinBound at hwp; omega
  have hwq' : -(16384 : Int) ≤ wq ∧ wq ≤ 16384 := by
    unfold inBezierJoinWeight bezierJoinBound at hwq; omega
  have hp' : -(16384 : Int) ≤ p ∧ p ≤ 16384 := by
    unfold inBezierJoinCoord bezierJoinBound at hp; exact hp
  have hq' : -(16384 : Int) ≤ q ∧ q ≤ 16384 := by
    unfold inBezierJoinCoord bezierJoinBound at hq; exact hq
  have h1 := inI64_mul_bound_bz (A := 16384) (B := 16384) (by omega) hwp' hq'
  have h2 := inI64_mul_bound_bz (A := 16384) (B := 16384) (by omega) hwq' hp'
  omega

private theorem inI64_cross_bz {a1 a2 b1 b2 : Int}
    (ha1 : -536870912 ≤ a1 ∧ a1 ≤ 536870912) (ha2 : -536870912 ≤ a2 ∧ a2 ≤ 536870912)
    (hb1 : -536870912 ≤ b1 ∧ b1 ≤ 536870912) (hb2 : -536870912 ≤ b2 ∧ b2 ≤ 536870912) :
    bezierInI64Range (a1 * b2 - a2 * b1) := by
  have h1 := inI64_mul_bound_bz (A := 536870912) (B := 536870912) (by omega) ha1 hb2
  have h2 := inI64_mul_bound_bz (A := 536870912) (B := 536870912) (by omega) ha2 hb1
  unfold bezierInI64Range; omega

private theorem inI64_dot_bz {ax ay az bx by_ bz : Int}
    (hax : -536870912 ≤ ax ∧ ax ≤ 536870912) (hay : -536870912 ≤ ay ∧ ay ≤ 536870912)
    (haz : -536870912 ≤ az ∧ az ≤ 536870912) (hbx : -536870912 ≤ bx ∧ bx ≤ 536870912)
    (hby : -536870912 ≤ by_ ∧ by_ ≤ 536870912) (hbz : -536870912 ≤ bz ∧ bz ≤ 536870912) :
    bezierInI64Range (ax * bx + ay * by_ + az * bz) := by
  have h1 := inI64_mul_bound_bz (A := 536870912) (B := 536870912) (by omega) hax hbx
  have h2 := inI64_mul_bound_bz (A := 536870912) (B := 536870912) (by omega) hay hby
  have h3 := inI64_mul_bound_bz (A := 536870912) (B := 536870912) (by omega) haz hbz
  unfold bezierInI64Range; omega

private theorem bv64_tang_eq (wp wq xp xq : Int) :
    BitVec.ofInt 64 wp * BitVec.ofInt 64 xq - BitVec.ofInt 64 wq * BitVec.ofInt 64 xp =
      BitVec.ofInt 64 (wp * xq - wq * xp) := by
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_sub_bz]

private theorem join_c0_fail {ax aw bx bw : Int}
    (hax : inBezierJoinCoord ax) (haw : inBezierJoinWeight aw)
    (hbx : inBezierJoinCoord bx) (hbw : inBezierJoinWeight bw)
    (hne : ¬ BitVec.ofInt 64 ax * BitVec.ofInt 64 bw = BitVec.ofInt 64 bx * BitVec.ofInt 64 aw) :
    ¬ (ax * bw = bx * aw) := by
  intro heq
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at hne
  exact hne ((bv64_ofInt_eq_iff_bz (inI64_join_mul_bz hax hbw) (inI64_join_mul_bz hbx haw)).mpr heq)

private theorem join_c0_ok {ax aw bx bw : Int}
    (hax : inBezierJoinCoord ax) (haw : inBezierJoinWeight aw)
    (hbx : inBezierJoinCoord bx) (hbw : inBezierJoinWeight bw)
    (heq : BitVec.ofInt 64 ax * BitVec.ofInt 64 bw = BitVec.ofInt 64 bx * BitVec.ofInt 64 aw) :
    ax * bw = bx * aw := by
  rw [bv64_ofInt_mul_bz, bv64_ofInt_mul_bz] at heq
  exact (bv64_ofInt_eq_iff_bz (inI64_join_mul_bz hax hbw) (inI64_join_mul_bz hbx haw)).mp heq

private theorem join_cross_fail {a2w a3w b0w b1w a2u a3u a2v a3v b0u b1u b0v b1v : Int}
    (ha2w : inBezierJoinWeight a2w) (ha3w : inBezierJoinWeight a3w)
    (hb0w : inBezierJoinWeight b0w) (hb1w : inBezierJoinWeight b1w)
    (ha2u : inBezierJoinCoord a2u) (ha3u : inBezierJoinCoord a3u)
    (ha2v : inBezierJoinCoord a2v) (ha3v : inBezierJoinCoord a3v)
    (hb0u : inBezierJoinCoord b0u) (hb1u : inBezierJoinCoord b1u)
    (hb0v : inBezierJoinCoord b0v) (hb1v : inBezierJoinCoord b1v)
    (hne : ¬ (BitVec.ofInt 64 a2w * BitVec.ofInt 64 a3u -
                BitVec.ofInt 64 a3w * BitVec.ofInt 64 a2u) *
              (BitVec.ofInt 64 b0w * BitVec.ofInt 64 b1v -
                BitVec.ofInt 64 b1w * BitVec.ofInt 64 b0v) -
             (BitVec.ofInt 64 a2w * BitVec.ofInt 64 a3v -
                BitVec.ofInt 64 a3w * BitVec.ofInt 64 a2v) *
              (BitVec.ofInt 64 b0w * BitVec.ofInt 64 b1u -
                BitVec.ofInt 64 b1w * BitVec.ofInt 64 b0u) = 0#64) :
    ¬ ((a2w * a3u - a3w * a2u) * (b0w * b1v - b1w * b0v) -
       (a2w * a3v - a3w * a2v) * (b0w * b1u - b1w * b0u) = 0) := by
  intro heq
  rw [bv64_tang_eq, bv64_tang_eq, bv64_tang_eq, bv64_tang_eq,
    bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_sub_bz] at hne
  have hCrR := inI64_cross_bz
    (join_tang_bound_bz ha2w ha3w ha2u ha3u) (join_tang_bound_bz ha2w ha3w ha2v ha3v)
    (join_tang_bound_bz hb0w hb1w hb0u hb1u) (join_tang_bound_bz hb0w hb1w hb0v hb1v)
  exact hne ((bv64_ofInt_eq_iff_bz hCrR (by unfold bezierInI64Range; omega)).mpr heq)

private theorem join_cross_ok {a2w a3w b0w b1w a2u a3u a2v a3v b0u b1u b0v b1v : Int}
    (ha2w : inBezierJoinWeight a2w) (ha3w : inBezierJoinWeight a3w)
    (hb0w : inBezierJoinWeight b0w) (hb1w : inBezierJoinWeight b1w)
    (ha2u : inBezierJoinCoord a2u) (ha3u : inBezierJoinCoord a3u)
    (ha2v : inBezierJoinCoord a2v) (ha3v : inBezierJoinCoord a3v)
    (hb0u : inBezierJoinCoord b0u) (hb1u : inBezierJoinCoord b1u)
    (hb0v : inBezierJoinCoord b0v) (hb1v : inBezierJoinCoord b1v)
    (heq : (BitVec.ofInt 64 a2w * BitVec.ofInt 64 a3u -
              BitVec.ofInt 64 a3w * BitVec.ofInt 64 a2u) *
            (BitVec.ofInt 64 b0w * BitVec.ofInt 64 b1v -
              BitVec.ofInt 64 b1w * BitVec.ofInt 64 b0v) -
           (BitVec.ofInt 64 a2w * BitVec.ofInt 64 a3v -
              BitVec.ofInt 64 a3w * BitVec.ofInt 64 a2v) *
            (BitVec.ofInt 64 b0w * BitVec.ofInt 64 b1u -
              BitVec.ofInt 64 b1w * BitVec.ofInt 64 b0u) = 0#64) :
    (a2w * a3u - a3w * a2u) * (b0w * b1v - b1w * b0v) -
    (a2w * a3v - a3w * a2v) * (b0w * b1u - b1w * b0u) = 0 := by
  rw [bv64_tang_eq, bv64_tang_eq, bv64_tang_eq, bv64_tang_eq,
    bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_sub_bz] at heq
  have hCrR := inI64_cross_bz
    (join_tang_bound_bz ha2w ha3w ha2u ha3u) (join_tang_bound_bz ha2w ha3w ha2v ha3v)
    (join_tang_bound_bz hb0w hb1w hb0u hb1u) (join_tang_bound_bz hb0w hb1w hb0v hb1v)
  exact (bv64_ofInt_eq_iff_bz hCrR (by unfold bezierInI64Range; omega)).mp heq

private theorem join_dot_fail {a2 a3 b0 b1 : RatCtrlPtModel}
    (ha2 : ratCtrlPtInJoinBound a2) (ha3 : ratCtrlPtInJoinBound a3)
    (hb0 : ratCtrlPtInJoinBound b0) (hb1 : ratCtrlPtInJoinBound b1)
    (hle : ((BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wx -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wx) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wx -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wx) +
           (BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wy -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wy) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wy -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wy) +
           (BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wz -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wz) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wz -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wz)).sle 0#64 = true) :
    ¬ (0 < (a2.w * a3.wx - a3.w * a2.wx) * (b0.w * b1.wx - b1.w * b0.wx) +
           (a2.w * a3.wy - a3.w * a2.wy) * (b0.w * b1.wy - b1.w * b0.wy) +
           (a2.w * a3.wz - a3.w * a2.wz) * (b0.w * b1.wz - b1.w * b0.wz)) := by
  rw [bv64_tang_eq, bv64_tang_eq, bv64_tang_eq, bv64_tang_eq,
    bv64_tang_eq, bv64_tang_eq, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz,
    bv64_ofInt_mul_bz, bv64_ofInt_add_bz, bv64_ofInt_add_bz] at hle
  have hDotR := inI64_dot_bz
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.1 ha3.2.1)
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.2.1 ha3.2.2.1)
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.2.2 ha3.2.2.2)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.1 hb1.2.1)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.2.1 hb1.2.2.1)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.2.2 hb1.2.2.2)
  have h := (bv64_ofInt_sle_true_iff_bz hDotR (b := 0) (by unfold bezierInI64Range; omega)).mp
    (by simpa using hle)
  omega

private theorem join_dot_ok {a2 a3 b0 b1 : RatCtrlPtModel}
    (ha2 : ratCtrlPtInJoinBound a2) (ha3 : ratCtrlPtInJoinBound a3)
    (hb0 : ratCtrlPtInJoinBound b0) (hb1 : ratCtrlPtInJoinBound b1)
    (hgt : ((BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wx -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wx) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wx -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wx) +
           (BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wy -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wy) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wy -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wy) +
           (BitVec.ofInt 64 a2.w * BitVec.ofInt 64 a3.wz -
              BitVec.ofInt 64 a3.w * BitVec.ofInt 64 a2.wz) *
            (BitVec.ofInt 64 b0.w * BitVec.ofInt 64 b1.wz -
              BitVec.ofInt 64 b1.w * BitVec.ofInt 64 b0.wz)).sle 0#64 = false) :
    0 < (a2.w * a3.wx - a3.w * a2.wx) * (b0.w * b1.wx - b1.w * b0.wx) +
        (a2.w * a3.wy - a3.w * a2.wy) * (b0.w * b1.wy - b1.w * b0.wy) +
        (a2.w * a3.wz - a3.w * a2.wz) * (b0.w * b1.wz - b1.w * b0.wz) := by
  rw [bv64_tang_eq, bv64_tang_eq, bv64_tang_eq, bv64_tang_eq,
    bv64_tang_eq, bv64_tang_eq, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz,
    bv64_ofInt_mul_bz, bv64_ofInt_add_bz, bv64_ofInt_add_bz] at hgt
  have hDotR := inI64_dot_bz
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.1 ha3.2.1)
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.2.1 ha3.2.2.1)
    (join_tang_bound_bz ha2.1 ha3.1 ha2.2.2.2 ha3.2.2.2)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.1 hb1.2.1)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.2.1 hb1.2.2.1)
    (join_tang_bound_bz hb0.1 hb1.1 hb0.2.2.2 hb1.2.2.2)
  exact (bv64_ofInt_sle_false_iff_bz hDotR (b := 0) (by unfold bezierInI64Range; omega)).mp
    (by simpa using hgt)

public theorem brep_bezier_check_c1_join_wp (Γ : Env) :
    ∀ xs m Q X, brepBezierCheckC1JoinSpec xs m Q X →
      Func.wp Γ brep_bezier_check_c1_join.body xs m Q X := by
  dsimp [brep_bezier_check_c1_join]
  rintro ⟨segAPtr, segBPtr, ⟨⟩⟩ m Q X ⟨a0, a1, a2, a3, b0, b1, b2, b3,
    ⟨_, _, hA2, hA3⟩, ⟨hB0, hB1, _, _⟩, hQ⟩
  rcases hA2 with ⟨ha2xR, ha2yR, ha2zR, ha2wR, la2x, la2y, la2z, la2w⟩
  rcases hA3 with ⟨ha3xR, ha3yR, ha3zR, ha3wR, la3x, la3y, la3z, la3w⟩
  rcases hB0 with ⟨hb0xR, hb0yR, hb0zR, hb0wR, lb0x, lb0y, lb0z, lb0w⟩
  rcases hB1 with ⟨hb1xR, hb1yR, hb1zR, hb1wR, lb1x, lb1y, lb1z, lb1w⟩
  have hRet0 := bz_ret0 hQ
  have hRet1 := bz_ret1 hQ
  clear hQ
  unfold Func.wp brep_bezier_check_c1_join_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz la2x (by rfl); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz la2y (by rfl); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz la2z (by rfl); sym => fsteps_nogrp; ftactic =>
  apply wp_load64_eq_bz la2w (by rfl)
  clear la2x la2y la2z la2w
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet0 fun hOk => fail_w14 ha2wR hc hOk.1.1
    · ftactic => exact hRet0 fun hOk => fail_c14 ha2xR hc hOk.1.2.1
    · ftactic => exact hRet0 fun hOk => fail_c14 ha2yR hc hOk.1.2.2.1
    · ftactic => exact hRet0 fun hOk => fail_c14 ha2zR hc hOk.1.2.2.2
    · ftactic =>
        rename_i hW hX hY
        have hBa2 : ratCtrlPtInJoinBound a2 :=
          ⟨ok_w14 ha2wR hW, ok_c14 ha2xR hX, ok_c14 ha2yR hY, ok_c14 ha2zR hc⟩
        clear hW hX hY hc ha2xR ha2yR ha2zR ha2wR
        apply wp_load64_eq_bz la3x (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz la3y (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz la3z (by rfl); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz la3w (by rfl)
        clear la3x la3y la3z la3w
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0 fun hOk => fail_w14 ha3wR hc hOk.2.1.1
          · ftactic => exact hRet0 fun hOk => fail_c14 ha3xR hc hOk.2.1.2.1
          · ftactic => exact hRet0 fun hOk => fail_c14 ha3yR hc hOk.2.1.2.2.1
          · ftactic => exact hRet0 fun hOk => fail_c14 ha3zR hc hOk.2.1.2.2.2
          · ftactic =>
              rename_i hW hX hY
              have hBa3 : ratCtrlPtInJoinBound a3 :=
                ⟨ok_w14 ha3wR hW, ok_c14 ha3xR hX, ok_c14 ha3yR hY, ok_c14 ha3zR hc⟩
              clear hW hX hY hc ha3xR ha3yR ha3zR ha3wR
              apply wp_load64_eq_bz lb0x (by simp); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz lb0y (by simp); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz lb0z (by simp); sym => fsteps_nogrp; ftactic =>
              apply wp_load64_eq_bz lb0w (by simp)
              clear lb0x lb0y lb0z lb0w
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0 fun hOk => fail_w14 hb0wR hc hOk.2.2.1.1
                · ftactic => exact hRet0 fun hOk => fail_c14 hb0xR hc hOk.2.2.1.2.1
                · ftactic => exact hRet0 fun hOk => fail_c14 hb0yR hc hOk.2.2.1.2.2.1
                · ftactic => exact hRet0 fun hOk => fail_c14 hb0zR hc hOk.2.2.1.2.2.2
                · ftactic =>
                    rename_i hW hX hY
                    have hBb0 : ratCtrlPtInJoinBound b0 :=
                      ⟨ok_w14 hb0wR hW, ok_c14 hb0xR hX, ok_c14 hb0yR hY, ok_c14 hb0zR hc⟩
                    clear hW hX hY hc hb0xR hb0yR hb0zR hb0wR
                    apply wp_load64_eq_bz lb1x (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz lb1y (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz lb1z (by rfl); sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_eq_bz lb1w (by rfl)
                    clear lb1x lb1y lb1z lb1w
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0 fun hOk => fail_w14 hb1wR hc hOk.2.2.2.1.1
                      · ftactic => exact hRet0 fun hOk => fail_c14 hb1xR hc hOk.2.2.2.1.2.1
                      · ftactic => exact hRet0 fun hOk => fail_c14 hb1yR hc hOk.2.2.2.1.2.2.1
                      · ftactic => exact hRet0 fun hOk => fail_c14 hb1zR hc hOk.2.2.2.1.2.2.2
                      · ftactic =>
                          exact hRet0 fun h =>
                            join_c0_fail hBa3.2.1 hBa3.1 hBb0.2.1 hBb0.1 hc h.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          exact hRet0 fun h =>
                            join_c0_fail hBa3.2.2.1 hBa3.1 hBb0.2.2.1 hBb0.1 hc
                              h.2.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          exact hRet0 fun h =>
                            join_c0_fail hBa3.2.2.2 hBa3.1 hBb0.2.2.2 hBb0.1 hc
                              h.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          rename_i hW hX hY hZ _h0 _h1 _h2
                          have hBb1 : ratCtrlPtInJoinBound b1 :=
                            ⟨ok_w14 hb1wR hW, ok_c14 hb1xR hX, ok_c14 hb1yR hY, ok_c14 hb1zR hZ⟩
                          exact hRet0 fun h =>
                            join_cross_fail hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.2.1 hBa3.2.2.1 hBa2.2.2.2 hBa3.2.2.2
                              hBb0.2.2.1 hBb1.2.2.1 hBb0.2.2.2 hBb1.2.2.2
                              hc h.2.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          rename_i hW hX hY hZ _h0 _h1 _h2 _h3
                          have hBb1 : ratCtrlPtInJoinBound b1 :=
                            ⟨ok_w14 hb1wR hW, ok_c14 hb1xR hX, ok_c14 hb1yR hY, ok_c14 hb1zR hZ⟩
                          exact hRet0 fun h =>
                            join_cross_fail hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.2.2 hBa3.2.2.2 hBa2.2.1 hBa3.2.1
                              hBb0.2.2.2 hBb1.2.2.2 hBb0.2.1 hBb1.2.1
                              hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          rename_i hW hX hY hZ _h0 _h1 _h2 _h3 _h4
                          have hBb1 : ratCtrlPtInJoinBound b1 :=
                            ⟨ok_w14 hb1wR hW, ok_c14 hb1xR hX, ok_c14 hb1yR hY, ok_c14 hb1zR hZ⟩
                          exact hRet0 fun h =>
                            join_cross_fail hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.1 hBa3.2.1 hBa2.2.2.1 hBa3.2.2.1
                              hBb0.2.1 hBb1.2.1 hBb0.2.2.1 hBb1.2.2.1
                              hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic =>
                          rename_i hW hX hY hZ _h0 _h1 _h2 _h3 _h4 _h5
                          have hBb1 : ratCtrlPtInJoinBound b1 :=
                            ⟨ok_w14 hb1wR hW, ok_c14 hb1xR hX, ok_c14 hb1yR hY, ok_c14 hb1zR hZ⟩
                          exact hRet0 fun h =>
                            join_dot_fail hBa2 hBa3 hBb0 hBb1 hc
                              h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                      · ftactic =>
                          rename_i hW hX hY hZ hC0x hC0y hC0z hCrX hCrY hCrZ
                          have hBb1 : ratCtrlPtInJoinBound b1 :=
                            ⟨ok_w14 hb1wR hW, ok_c14 hb1xR hX, ok_c14 hb1yR hY, ok_c14 hb1zR hZ⟩
                          exact hRet1 ⟨hBa2, hBa3, hBb0, hBb1,
                            by rcases hBa2.1 with ⟨_, _⟩; omega,
                            by rcases hBa3.1 with ⟨_, _⟩; omega,
                            by rcases hBb0.1 with ⟨_, _⟩; omega,
                            by rcases hBb1.1 with ⟨_, _⟩; omega,
                            join_c0_ok hBa3.2.1 hBa3.1 hBb0.2.1 hBb0.1 hC0x,
                            join_c0_ok hBa3.2.2.1 hBa3.1 hBb0.2.2.1 hBb0.1 hC0y,
                            join_c0_ok hBa3.2.2.2 hBa3.1 hBb0.2.2.2 hBb0.1 hC0z,
                            join_cross_ok hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.2.1 hBa3.2.2.1 hBa2.2.2.2 hBa3.2.2.2
                              hBb0.2.2.1 hBb1.2.2.1 hBb0.2.2.2 hBb1.2.2.2 hCrX,
                            join_cross_ok hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.2.2 hBa3.2.2.2 hBa2.2.1 hBa3.2.1
                              hBb0.2.2.2 hBb1.2.2.2 hBb0.2.1 hBb1.2.1 hCrY,
                            join_cross_ok hBa2.1 hBa3.1 hBb0.1 hBb1.1
                              hBa2.2.1 hBa3.2.1 hBa2.2.2.1 hBa3.2.2.1
                              hBb0.2.1 hBb1.2.1 hBb0.2.2.1 hBb1.2.2.1 hCrZ,
                            join_dot_ok hBa2 hBa3 hBb0 hBb1 hc⟩

#assert_std3 brep_bezier_check_c1_join_wp

/-! ## 5. `brep_lathe_check_pinch_guard_wp` (`4`) -/

private theorem lathe_ret0 {Q : Cont [i64]} {m : Mem 64} {pts : List RatCtrlPtModel}
    (hQ : ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 ↔ LatheProfileRegular pts) →
      (rc = 2#64 ↔ LatheProfilePinch pts) →
      (rc = 0#64 ↔ ¬ LatheProfileValid pts) → Q (rc, ()) m)
    (hInv : ¬ LatheProfileValid pts) : Q (0#64, ()) m :=
  hQ 0#64 (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h.1 hInv⟩
    ⟨fun h => absurd h (by decide), fun h => absurd h.1 hInv⟩
    ⟨fun _ => hInv, fun _ => rfl⟩

private theorem lathe_ret1 {Q : Cont [i64]} {m : Mem 64} {pts : List RatCtrlPtModel}
    (hQ : ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 ↔ LatheProfileRegular pts) →
      (rc = 2#64 ↔ LatheProfilePinch pts) →
      (rc = 0#64 ↔ ¬ LatheProfileValid pts) → Q (rc, ()) m)
    (hReg : LatheProfileRegular pts) : Q (1#64, ()) m :=
  hQ 1#64 (Or.inr (Or.inl rfl))
    ⟨fun _ => hReg, fun _ => rfl⟩
    ⟨fun h => absurd h (by decide), fun ⟨_, i, hi, h0, h1, hz⟩ => by
      have := hReg.2 i hi h0 h1; omega⟩
    ⟨fun h => absurd h (by decide), fun h => absurd hReg.1 h⟩

private theorem lathe_ret2 {Q : Cont [i64]} {m : Mem 64} {pts : List RatCtrlPtModel}
    (hQ : ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 ↔ LatheProfileRegular pts) →
      (rc = 2#64 ↔ LatheProfilePinch pts) →
      (rc = 0#64 ↔ ¬ LatheProfileValid pts) → Q (rc, ()) m)
    (hPinch : LatheProfilePinch pts) : Q (2#64, ()) m :=
  hQ 2#64 (Or.inr (Or.inr rfl))
    ⟨fun h => absurd h (by decide), fun hReg => by
      rcases hPinch.2 with ⟨i, hi, h0, h1, hz⟩
      have := hReg.2 i hi h0 h1; omega⟩
    ⟨fun _ => hPinch, fun _ => rfl⟩
    ⟨fun h => absurd h (by decide), fun h => absurd hPinch.1 h⟩

public theorem brep_lathe_check_pinch_guard_wp (Γ : Env) :
    ∀ xs m Q X, brepLatheCheckPinchGuardSpec xs m Q X →
      Func.wp Γ brep_lathe_check_pinch_guard.body xs m Q X := by
  dsimp [brep_lathe_check_pinch_guard]
  rintro ⟨profPtr, nBv, ⟨⟩⟩ m Q X ⟨pts, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 := bv64_ofNat_toNat_bz (n := pts.length) (by omega)
  have hRet0 := lathe_ret0 hQ
  have hRet1 := lathe_ret1 hQ
  have hRet2 := lathe_ret2 hQ
  clear hQ
  unfold Func.wp brep_lathe_check_pinch_guard_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hRet0; intro hV
        have hlt : (BitVec.ofNat 64 pts.length).toNat < (2 : BitVec 64).toNat := by assumption
        have h2 : (2 : BitVec 64).toNat = 2 := rfl
        have := hV.1; omega
    · ftactic =>
        have hGe2 : 2 ≤ pts.length := by
          have hge : ¬ (BitVec.ofNat 64 pts.length).toNat < (2 : BitVec 64).toNat := by assumption
          have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
        have h0Lt : 0 < pts.length := by omega
        have hLastLt : pts.length - 1 < pts.length := by omega
        have hPt0 : RatCtrlPtAt profPtr (pts[0]'h0Lt) m := by simpa using hArr 0 h0Lt
        rcases hPt0 with ⟨hr0R, _, _, hw0R, lr0, _, _, lw0⟩
        apply wp_load64_eq_bz lr0 (by simp); sym => fsteps_nogrp; ftactic =>
        apply wp_load64_eq_bz lw0 (by simp)
        clear lr0 lw0
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0 fun hV => fail_w20 hw0R hc (hV.2.1 0 h0Lt).1
          · ftactic => exact hRet0 fun hV => fail_r30 hr0R hc (hV.2.1 0 h0Lt).2
          · ftactic =>
              rename_i hW0
              have hOk0 : inBezierWeight (pts[0]'h0Lt).w ∧ inLatheRadius (pts[0]'h0Lt).wx :=
                ⟨ok_w20 hw0R hW0, ok_r30 hr0R hc⟩
              clear hW0 hc hw0R
              have hLastBv : BitVec.ofNat 64 pts.length - 1#64 =
                  BitVec.ofNat 64 (pts.length - 1) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub, hLen64, bv64_ofNat_toNat_bz (n := pts.length - 1) (by omega)]
                change (2 ^ 64 - 1 + pts.length) % 2 ^ 64 = pts.length - 1
                omega
              have hPtL : RatCtrlPtAt
                  (profPtr + (BitVec.ofNat 64 pts.length - 1#64) * (32 : BitVec 64))
                  (pts[pts.length - 1]'hLastLt) m := by
                rw [hLastBv, bv64_mul32_bz, bv64_ofNat_toNat_bz (by omega)]
                exact hArr (pts.length - 1) hLastLt
              rcases hPtL with ⟨hrLR, _, _, hwLR, lrL, _, _, lwL⟩
              apply wp_load64_bz lrL; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lwL
              clear lrL lwL
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hRet0 fun hV => fail_w20 hwLR hc (hV.2.1 (pts.length - 1) hLastLt).1
                · ftactic =>
                    exact hRet0 fun hV => fail_r30 hrLR hc (hV.2.1 (pts.length - 1) hLastLt).2
                · ftactic =>
                    rename_i hWL hRL hEq2
                    have hOkL : inBezierWeight (pts[pts.length - 1]'hLastLt).w ∧
                        inLatheRadius (pts[pts.length - 1]'hLastLt).wx :=
                      ⟨ok_w20 hwLR hWL, ok_r30 hrLR hRL⟩
                    have hLen2 : pts.length = 2 := by
                      have hn := congrArg BitVec.toNat hEq2
                      have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                      rw [hLen64, h2] at hn; exact hn
                    have hr0Nz : (pts[0]'h0Lt).wx ≠ 0 := fun h0 =>
                      hc ((bv64_ofInt_eq_iff_bz hr0R (b := 0)
                        (by unfold bezierInI64Range; omega)).mpr h0)
                    have hr0Pos : 0 < (pts[0]'h0Lt).wx := by
                      have := hOk0.2.1; omega
                    refine hRet1 ⟨⟨hGe2, fun k hk => ?_, fun _ => ⟨0, h0Lt, hr0Pos⟩⟩,
                      fun k hk hk0 hk1 => by omega⟩
                    by_cases hk0 : k = 0
                    · subst hk0; exact hOk0
                    · have hkL : k = pts.length - 1 := by omega
                      subst hkL; exact hOkL
                · ftactic =>
                    rename_i hWL hRL hEq2 _hR0Eq
                    have hOkL : inBezierWeight (pts[pts.length - 1]'hLastLt).w ∧
                        inLatheRadius (pts[pts.length - 1]'hLastLt).wx :=
                      ⟨ok_w20 hwLR hWL, ok_r30 hrLR hRL⟩
                    have hLen2 : pts.length = 2 := by
                      have hn := congrArg BitVec.toNat hEq2
                      have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                      rw [hLen64, h2] at hn; exact hn
                    have hrLNz : (pts[pts.length - 1]'hLastLt).wx ≠ 0 := fun h0 =>
                      hc ((bv64_ofInt_eq_iff_bz hrLR (b := 0)
                        (by unfold bezierInI64Range; omega)).mpr h0)
                    have hrLPos : 0 < (pts[pts.length - 1]'hLastLt).wx := by
                      have := hOkL.2.1; omega
                    refine hRet1
                      ⟨⟨hGe2, fun k hk => ?_, fun _ => ⟨pts.length - 1, hLastLt, hrLPos⟩⟩,
                       fun k hk hk0 hk1 => by omega⟩
                    by_cases hk0 : k = 0
                    · subst hk0; exact hOk0
                    · have hkL : k = pts.length - 1 := by omega
                      subst hkL; exact hOkL
                · ftactic =>
                    rename_i _hWL _hRL hEq2 hR0Eq
                    have hLen2 : pts.length = 2 := by
                      have hn := congrArg BitVec.toNat hEq2
                      have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                      rw [hLen64, h2] at hn; exact hn
                    have hr0Zero : (pts[0]'h0Lt).wx = 0 :=
                      (bv64_ofInt_eq_iff_bz hr0R (b := 0)
                        (by unfold bezierInI64Range; omega)).mp (by simpa using hR0Eq)
                    have hrLZero : (pts[pts.length - 1]'hLastLt).wx = 0 :=
                      (bv64_ofInt_eq_iff_bz hrLR (b := 0)
                        (by unfold bezierInI64Range; omega)).mp (by simpa using hc)
                    apply hRet0; intro hV
                    rcases hV.2.2 hLen2 with ⟨k, hk, hkPos⟩
                    by_cases hk0 : k = 0
                    · subst hk0; omega
                    · have hkL : k = pts.length - 1 := by omega
                      subst hkL; omega
                · ftactic =>
                    rename_i hWL hRL
                    have hOkL : inBezierWeight (pts[pts.length - 1]'hLastLt).w ∧
                        inLatheRadius (pts[pts.length - 1]'hLastLt).wx :=
                      ⟨ok_w20 hwLR hWL, ok_r30 hrLR hRL⟩
                    have hNe2 : pts.length ≠ 2 := fun h2 =>
                      hc (by rw [h2]; rfl)
                    clear hWL hRL hc hr0R hrLR hwLR
                    floop_inv
                      (inv := fun (hasPinch, i, ()) ml =>
                        ml = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ pts.length - 1 ∧
                        (∀ k, 1 ≤ k → k < i.toNat → ∀ hk : k < pts.length,
                          inBezierWeight (pts[k]'hk).w ∧ inLatheRadius (pts[k]'hk).wx) ∧
                        (hasPinch = 0#64 ∨ hasPinch = 1#64) ∧
                        (hasPinch = 1#64 ↔
                          ∃ (k : Nat) (hk : k < pts.length),
                            1 ≤ k ∧ k < i.toNat ∧ (pts[k]'hk).wx = 0))
                      (μ := fun (_, i, ()) => (pts.length - 1) - i.toNat)
                    · fjump
                      have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
                      exact ⟨rfl, by omega, by omega,
                        fun k hk1 hk2 _ => by omega,
                        Or.inl rfl,
                        ⟨fun h => absurd h (by decide), fun ⟨k, _, hk1, hk2, _⟩ => by omega⟩⟩
                    · rename_i ih hiGe1 hiLe hIntPrev hHpBits hHpIff
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiLtLast : i.toNat < pts.length - 1 := by
                              have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
                              omega
                            have hiLt : i.toNat < pts.length := by omega
                            have hi1Nat := bv64_add1_toNat_bz (x := i) (by omega)
                            let pt := pts[i.toNat]'hiLt
                            have hPtI : RatCtrlPtAt (profPtr + i * (32 : BitVec 64)) pt m := by
                              rw [bv64_mul32_bz]; exact hArr i.toNat hiLt
                            rcases hPtI with ⟨hrR, _, _, hwR, lr, _, _, lw⟩
                            apply wp_load64_bz lr; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_bz lw
                            clear lr lw
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hRet0 fun hV => fail_w20 hwR hc (hV.2.1 i.toNat hiLt).1
                              · ftactic =>
                                  exact hRet0 fun hV => fail_r30 hrR hc (hV.2.1 i.toNat hiLt).2
                              · ftactic =>
                                  rename_i hW
                                  have hOkI : inBezierWeight pt.w ∧ inLatheRadius pt.wx :=
                                    ⟨ok_w20 hwR hW, ok_r30 hrR hc⟩
                                  clear hW hc
                                  have hIntStep :
                                      ∀ k, 1 ≤ k → k < (i + 1#64).toNat → ∀ hk : k < pts.length,
                                        inBezierWeight (pts[k]'hk).w ∧
                                        inLatheRadius (pts[k]'hk).wx := by
                                    intro k hk1 hk2 hkL
                                    by_cases hkeq : k = i.toNat
                                    · subst hkeq; exact hOkI
                                    · exact hIntPrev k hk1 (by omega) hkL
                                  have hDec : (pts.length - 1) - (i + 1#64).toNat <
                                      (pts.length - 1) - i.toNat := by omega
                                  apply wp_join_group (ts := [i64])
                                    (P := fun (hpNxt, ()) ml =>
                                      ml = m ∧
                                      (hpNxt = 0#64 ∨ hpNxt = 1#64) ∧
                                      (hpNxt = 1#64 ↔
                                        ∃ (k : Nat) (hk : k < pts.length),
                                          1 ≤ k ∧ k < i.toNat + 1 ∧ (pts[k]'hk).wx = 0))
                                  · rintro _J0 ⟨hpNxt, ⟨⟩⟩ ml ⟨rfl, hBits, hIff⟩
                                    dsimp only [Blocks.get]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hDec
                                      · ftactic =>
                                          refine ⟨rfl, by change 1 ≤ (i + 1#64).toNat; omega,
                                            by change (i + 1#64).toNat ≤ _; omega,
                                            hIntStep, hBits, ?_⟩
                                          change hpNxt = 1#64 ↔
                                            ∃ (k : Nat) (hk : k < pts.length),
                                              1 ≤ k ∧ k < (i + 1#64).toNat ∧ (pts[k]'hk).wx = 0
                                          rw [hi1Nat]; exact hIff
                                  · intro J0 hJ0
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hZero : pt.wx = 0 :=
                                            (bv64_ofInt_eq_iff_bz hrR (b := 0)
                                              (by unfold bezierInI64Range; omega)).mp
                                              (by simpa using hc)
                                          exact ⟨rfl, Or.inr rfl,
                                            ⟨fun _ => ⟨i.toNat, hiLt, hiGe1, by omega, hZero⟩,
                                             fun _ => rfl⟩⟩
                                      · ftactic =>
                                          have hNz : pt.wx ≠ 0 := fun h0 =>
                                            hc ((bv64_ofInt_eq_iff_bz hrR (b := 0)
                                              (by unfold bezierInI64Range; omega)).mpr h0)
                                          refine ⟨rfl, hHpBits,
                                            ⟨fun h1 => ?_, fun ⟨k, hk, hk1, hk2, hkz⟩ => ?_⟩⟩
                                          · rcases hHpIff.mp h1 with ⟨k, hk, hk1, hk2, hkz⟩
                                            exact ⟨k, hk, hk1, by omega, hkz⟩
                                          · by_cases hkeq : k = i.toNat
                                            · subst hkeq; exact absurd hkz hNz
                                            · exact hHpIff.mpr ⟨k, hk, hk1, by omega, hkz⟩
                        · ftactic =>
                            rename_i hcGe
                            have hEnd : i.toNat = pts.length - 1 := by
                              have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl; omega
                            have hValid : LatheProfileValid pts := by
                              refine ⟨hGe2, fun k hk => ?_, fun h2 => absurd h2 hNe2⟩
                              by_cases hk0 : k = 0
                              · subst hk0; exact hOk0
                              · by_cases hkL : k = pts.length - 1
                                · subst hkL; exact hOkL
                                · exact hIntPrev k (by omega) (by omega) hk
                            have hHp1 : hasPinch = 1#64 := by
                              rcases hHpBits with h0 | h1
                              · exact absurd h0 hc
                              · exact h1
                            rcases hHpIff.mp hHp1 with ⟨k, hk, hk1, hk2, hkz⟩
                            exact hRet2 ⟨hValid, k, hk, by omega, by omega, hkz⟩
                        · ftactic =>
                            rename_i hcGe
                            have hEnd : i.toNat = pts.length - 1 := by
                              have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl; omega
                            have hValid : LatheProfileValid pts := by
                              refine ⟨hGe2, fun k hk => ?_, fun h2 => absurd h2 hNe2⟩
                              by_cases hk0 : k = 0
                              · subst hk0; exact hOk0
                              · by_cases hkL : k = pts.length - 1
                                · subst hkL; exact hOkL
                                · exact hIntPrev k (by omega) (by omega) hk
                            have hHp0 : hasPinch = 0#64 := hc
                            have hNoPinch : ∀ k (hk : k < pts.length),
                                0 < k → k + 1 < pts.length → 0 < (pts[k]'hk).wx := by
                              intro k hk hk0 hk1
                              have hrNn : 0 ≤ (pts[k]'hk).wx := (hValid.2.1 k hk).2.1
                              by_cases hkz : (pts[k]'hk).wx = 0
                              · have h1 := hHpIff.mpr ⟨k, hk, by omega, by omega, hkz⟩
                                rw [hHp0] at h1; exact absurd h1 (by decide)
                              · omega
                            exact hRet1 ⟨hValid, hNoPinch⟩

#assert_std3 brep_lathe_check_pinch_guard_wp

/-! ## 6. `brep_helix_check_rational_guard_wp` (`5`) -/

private theorem bv64_eq_zero_iff_toInt_bz (x : BitVec 64) :
    x = 0#64 ↔ x.toInt = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h
    have := BitVec.ofInt_toInt (x := x)
    rw [h] at this
    exact this.symm

public theorem brep_helix_check_rational_guard_wp (Γ : Env) :
    ∀ xs m Q X, brepHelixCheckRationalGuardSpec xs m Q X →
      Func.wp Γ brep_helix_check_rational_guard.body xs m Q X := by
  dsimp [brep_helix_check_rational_guard]
  rintro ⟨sw, pi, ra, cp, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_helix_check_rational_guard_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : sw.toInt = 0 := (bv64_eq_zero_iff_toInt_bz sw).mp (by assumption)
        exact ⟨fun h => absurd h (by decide), fun ht => absurd h0 ht.1⟩
    · ftactic =>
        have h0 : sw.toInt = 0 := (bv64_eq_zero_iff_toInt_bz sw).mp (by assumption)
        exact ⟨fun _ => Or.inl h0, fun _ => rfl⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pi.toInt = 0 := (bv64_eq_zero_iff_toInt_bz pi).mp (by assumption)
        exact ⟨fun h => absurd h (by decide), fun ht => absurd h0 ht.2.1⟩
    · ftactic =>
        have h0 : pi.toInt = 0 := (bv64_eq_zero_iff_toInt_bz pi).mp (by assumption)
        exact ⟨fun _ => Or.inr (Or.inl h0), fun _ => rfl⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : ra.toInt = 0 := (bv64_eq_zero_iff_toInt_bz ra).mp (by assumption)
        exact ⟨fun h => absurd h (by decide), fun ht => absurd h0 ht.2.2.1⟩
    · ftactic =>
        have h0 : ra.toInt = 0 := (bv64_eq_zero_iff_toInt_bz ra).mp (by assumption)
        exact ⟨fun _ => Or.inr (Or.inr (Or.inl h0)), fun _ => rfl⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : cp.toInt = 0 := (bv64_eq_zero_iff_toInt_bz cp).mp (by assumption)
        exact ⟨fun h => absurd h (by decide), fun ht => absurd h0 ht.2.2.2⟩
    · ftactic =>
        have h0 : cp.toInt = 0 := (bv64_eq_zero_iff_toInt_bz cp).mp (by assumption)
        exact ⟨fun _ => Or.inr (Or.inr (Or.inr h0)), fun _ => rfl⟩
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h1 : sw.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz sw).mpr (by assumption)
        have h2 : pi.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz pi).mpr (by assumption)
        have h3 : ra.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz ra).mpr (by assumption)
        have h4 : cp.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz cp).mpr (by assumption)
        exact ⟨fun _ => ⟨h1, h2, h3, h4⟩, fun _ => rfl⟩
    · ftactic =>
        have h1 : sw.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz sw).mpr (by assumption)
        have h2 : pi.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz pi).mpr (by assumption)
        have h3 : ra.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz ra).mpr (by assumption)
        have h4 : cp.toInt ≠ 0 := mt (bv64_eq_zero_iff_toInt_bz cp).mpr (by assumption)
        exact ⟨fun h => absurd h (by decide),
          fun ha => False.elim (((helix_rational_guard_fail_closed _).1.mp ⟨h1, h2, h3, h4⟩) ha)⟩

#assert_std3 brep_helix_check_rational_guard_wp

/-! ## 7. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepBezierCertUnit`) -/

@[expose] public def brepBezierCertEnv : Env :=
  Env.ofTable brepBezierCertSpecs

public theorem brepBezierCertSegCert :
    SegCert [] brepBezierCert_fns brepBezierCertSpecs := by
  intro Γ _ _
  simp only [TableImpl, brepBezierCert_fns, brepBezierCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_bezier_check_ctrl_net_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bezier_check_de_casteljau_mid_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bezier_check_c1_join_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_lathe_check_pinch_guard_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_helix_check_rational_guard_wp Γ⟩,
    trivial⟩

public theorem brepBezierCertMod_checkAcyclic : brepBezierCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepBezierCert_allFns_wf : AllFns Fn.Wf brepBezierCertMod.fns := by
  simp only [AllFns, brepBezierCertMod, brepBezierCert_fns]
  exact ⟨brep_bezier_check_ctrl_net_box_wf, brep_bezier_check_de_casteljau_mid_wf,
    brep_bezier_check_c1_join_wf, brep_lathe_check_pinch_guard_wf,
    brep_helix_check_rational_guard_wf, trivial⟩

public theorem brepBezierCertSpecs_sigs :
    brepBezierCertSpecs.map SpecEntry.sig = brepBezierCertMod.fns.map Fn.sig := by
  rfl

public theorem brepBezierCertMod_ok :
    ModuleOk brepBezierCertEnv brepBezierCertMod :=
  ModuleOk.ofCanonicalSigs brepBezierCertMod_checkAcyclic brepBezierCert_allFns_wf
    brepBezierCertSpecs_sigs fun Γ hSat => brepBezierCertSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepBezierCertUnit : QbeUnit :=
  ⟨brepBezierCertMod, brepBezierCertEnv, brepBezierCertMod_ok⟩

#assert_std3 brepBezierCertEnv
#assert_std3 brepBezierCertSegCert
#assert_std3 brepBezierCertMod_checkAcyclic
#assert_std3 brepBezierCert_allFns_wf
#assert_std3 brepBezierCertSpecs_sigs
#assert_std3 brepBezierCertMod_ok
#assert_std3 brepBezierCertUnit

end LeanQbe.T.Examples.BRep.Proofs
