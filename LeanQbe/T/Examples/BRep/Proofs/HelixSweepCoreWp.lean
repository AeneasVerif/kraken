/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.HelixSweep
public import LeanQbe.T.Examples.BRep.Spec.HelixSweep
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepMath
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
# FrameCalc V2.10 Core Total-Correctness WP Proofs (`1`–`9`) for `NativeBRepHelixSweep`
  (`BRep/Proofs/HelixSweepCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) Tier-1 total-correctness
WP proofs for Functions `1`–`9`:
1. `hxs_check_frame_wp`
2. `hxs_spec_valid_wp`
3. `hxs_check_helix_params_wp` (**[EXPORT 1]**)
4. `hxs_helix_pt_wp`
5. `hxs_aabb_update_wp`
6. `hxs_basis_mul12_wp`
7. `hxs_gen_helix_quarter_arc_wp` (**[EXPORT 2]**)
8. `hxs_check_prof_pt_wp`
9. `hxs_wp_mul12_wp`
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
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Helpers (`hxs_*`) -/

/-- Opaque wrapper preventing `fsteps_nogrp` from eagerly applying postconditions. -/
public structure HxsHoldPost (P : Prop) : Prop where
  val : P

public theorem hxs_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
  {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
  {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
  (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
  wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem hxs_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
  {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
  {v a : BitVec 64} {k : Expr Val Cont rs}
  (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
  wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem hxs_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
  {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
  {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
  (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
  wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem hxs_bv64_ofInt_toInt {v : Int} (hv : hxsInI64 v) :
  (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem hxs_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
  (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem hxs_bv64_ofInt_mul (a b : Int) :
  BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem hxs_bv64_ofInt_add (a b : Int) :
  BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem hxs_bv64_ofInt_sub (a b : Int) :
  BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem hxs_bv64_ofInt_neg (a : Int) :
  0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, hxs_bv64_ofInt_sub, Int.zero_sub]

public theorem hxs_bv64_ofInt_ofNat (n : Nat) :
  BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem hxs_bv64_ofInt_eq_iff {a b : Int} (ha : hxsInI64 a) (hb : hxsInI64 b) :
  BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by
    have hi := congrArg BitVec.toInt h
    rwa [hxs_bv64_ofInt_toInt ha, hxs_bv64_ofInt_toInt hb] at hi,
    fun h => by subst h; rfl⟩

public theorem hxs_bv64_slt_iff {a b : Int} (ha : hxsInI64 a) (hb : hxsInI64 b) :
  BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_eq_decide, hxs_bv64_ofInt_toInt ha, hxs_bv64_ofInt_toInt hb]; simp

public theorem hxs_bv64_slt_false_iff {a b : Int} (ha : hxsInI64 a) (hb : hxsInI64 b) :
  BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [BitVec.slt_eq_decide, hxs_bv64_ofInt_toInt ha, hxs_bv64_ofInt_toInt hb]
  simp only [decide_eq_false_iff_not]; omega

public theorem hxs_bv64_sle_iff {a b : Int} (ha : hxsInI64 a) (hb : hxsInI64 b) :
  BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_eq_decide, hxs_bv64_ofInt_toInt ha, hxs_bv64_ofInt_toInt hb]; simp

public theorem hxs_bv64_sle_false_iff {a b : Int} (ha : hxsInI64 a) (hb : hxsInI64 b) :
  BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false ↔ b < a := by
  rw [BitVec.sle_eq_decide, hxs_bv64_ofInt_toInt ha, hxs_bv64_ofInt_toInt hb]
  simp only [decide_eq_false_iff_not]; omega

public theorem hxs_bv64_slt_imm_iff {a : Int} (ha : hxsInI64 a) (k : Nat) (hk : k < 2 ^ 62) :
  BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofNat 64 k) = true ↔ a < (k : Int) := by
  rw [← hxs_bv64_ofInt_ofNat k]
  exact hxs_bv64_slt_iff ha (by unfold hxsInI64; omega)

public theorem hxs_bv64_slt_imm_false {a : Int} (ha : hxsInI64 a) (k : Nat) (hk : k < 2 ^ 62)
  (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofNat 64 k) = false) : (k : Int) ≤ a := by
  rw [← hxs_bv64_ofInt_ofNat k] at h
  exact (hxs_bv64_slt_false_iff ha (by unfold hxsInI64; omega)).mp h

public theorem hxs_bv64_imm_slt_iff {a : Int} (ha : hxsInI64 a) (k : Nat) (hk : k < 2 ^ 62) :
  BitVec.slt (BitVec.ofNat 64 k) (BitVec.ofInt 64 a) = true ↔ (k : Int) < a := by
  rw [← hxs_bv64_ofInt_ofNat k]
  exact hxs_bv64_slt_iff (by unfold hxsInI64; omega) ha

public theorem hxs_bv64_imm_slt_false {a : Int} (ha : hxsInI64 a) (k : Nat) (hk : k < 2 ^ 62)
  (h : BitVec.slt (BitVec.ofNat 64 k) (BitVec.ofInt 64 a) = false) : a ≤ (k : Int) := by
  rw [← hxs_bv64_ofInt_ofNat k] at h
  exact (hxs_bv64_slt_false_iff (by unfold hxsInI64; omega) ha).mp h

public theorem hxs_bv64_shift_le_iff {v : Int} (hv : hxsInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
  ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := hxs_bv64_ofInt_toInt hv
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  generalize hn : (BitVec.ofInt 64 v).toNat = n at htoInt ⊢
  have hlt64 : n < 2 ^ 64 := hn ▸ (BitVec.ofInt 64 v).isLt
  split at htoInt
  case isTrue h2 =>
    subst htoInt
    have hn63 : n < 2 ^ 63 :=
      Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact h2)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hn63 hB) (by decide)),
      Nat.two_mul, Nat.add_le_add_iff_right]
    exact ⟨fun h => ⟨by omega, Int.ofNat_le.mpr h⟩, fun h => Int.ofNat_le.mp h.2⟩
  case isFalse h2 =>
    subst htoInt
    have hn63 : 2 ^ 63 ≤ n :=
      Nat.le_of_mul_le_mul_left (c := 2)
        (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact Nat.le_of_not_lt h2) (by decide)
    by_cases hwrap : n + B < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hwrap]; refine ⟨fun _ => by omega, fun _ => by omega⟩
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B := by omega
      rw [Nat.mod_eq_sub_mod hwle,
        Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

public theorem hxs_bv64_shift_ok {v : Int} (hv : hxsInI64 v) {B : Nat} (hB : B < 2 ^ 60)
  (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
    ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
  -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [hxs_bv64_ofNat_toNat (by omega), hxs_bv64_ofNat_toNat (by omega)] at h
  exact (hxs_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem hxs_bv64_shift_fail {v : Int} (hv : hxsInI64 v) {B : Nat} (hB : B < 2 ^ 60)
  (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
    ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
  ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [hxs_bv64_ofNat_toNat (by omega), hxs_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((hxs_bv64_shift_le_iff hv hB).mpr hb) h

public theorem hxs_in64_of_bound {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
  hxsInI64 v := by unfold hxsInI64; omega

public theorem hxs_in_range_prod {a b A B : Int}
  (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
  -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

public theorem hxs_bv64_dot3_eq_iff {a1 a2 a3 b1 b2 b3 rhs : Int} {A B R : Int}
  (ha1 : -A ≤ a1 ∧ a1 ≤ A) (ha2 : -A ≤ a2 ∧ a2 ≤ A) (ha3 : -A ≤ a3 ∧ a3 ≤ A)
  (hb1 : -B ≤ b1 ∧ b1 ≤ B) (hb2 : -B ≤ b2 ∧ b2 ≤ B) (hb3 : -B ≤ b3 ∧ b3 ≤ B)
  (hr : -R ≤ rhs ∧ rhs ≤ R) (hAB : 3 * (A * B) ≤ 2 ^ 62) (hR : R ≤ 2 ^ 62) :
  BitVec.ofInt 64 a1 * BitVec.ofInt 64 b1 + BitVec.ofInt 64 a2 * BitVec.ofInt 64 b2 +
    BitVec.ofInt 64 a3 * BitVec.ofInt 64 b3 = BitVec.ofInt 64 rhs ↔
  a1 * b1 + a2 * b2 + a3 * b3 = rhs := by
  have p1 := hxs_in_range_prod ha1 hb1
  have p2 := hxs_in_range_prod ha2 hb2
  have p3 := hxs_in_range_prod ha3 hb3
  simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add]
  exact hxs_bv64_ofInt_eq_iff
    (hxs_in64_of_bound (B := 3 * (A * B)) (by omega) hAB)
    (hxs_in64_of_bound hr hR)

public theorem hxs_fail3_iff {P : Prop} (hN : ¬ P) : 3#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem hxs_fail6_iff {P : Prop} (hN : ¬ P) : 6#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem hxs_sep_ex_l {α : Type} {F : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
  (h : ((fun mx => ∃ a, F a mx) ⋆ Q) m) : ∃ a, (F a ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, ⟨a, h1⟩, h2⟩ := sep_iff.mp h
  exact ⟨a, sep_iff.mpr ⟨m1, m2, u, d, h1, h2⟩⟩

public theorem hxs_sep_weaken_l {P P' Q : Mem 64 → Prop} {m : Mem 64}
  (h : (P ⋆ Q) m) (hw : ∀ m0, P m0 → P' m0) : (P' ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, hw m1 h1, h2⟩

public theorem hxs_word64Slots_split (p : BitVec 64) (a b : Nat) :
  HxsWord64Slots p (a + b) =
    (HxsWord64Slots p a ⋆ HxsWord64Slots (p + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing p with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, HxsWord64Slots, BitVec.add_zero]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    simp only [HxsWord64Slots]
    rw [ih (p + 8#64)]
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [haddr]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem hxs_word64Slots_unpack4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
  (h : (HxsWord64Slots p 4 ⋆ R) m) :
  ∃ w0 w1 w2 w3 : BitVec 64,
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ R) m := by
  simp only [HxsWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, by fperm h⟩

public theorem hxs_word64Slots_unpack6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
  (h : (HxsWord64Slots p 6 ⋆ R) m) :
  ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ R) m := by
  simp only [HxsWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := hxs_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, by fperm h⟩

public theorem hxs_frame_spec {P R : Mem 64 → Prop} {p : BitVec 64} {s : HxsSpecModel}
  {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → HxsSpecRoAt p s mR) :
  HxsSpecRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩,
    b1, b2, b3, b4, b5, b6, b7, m0, m1', m2', m3, m4, m5, m6⟩
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12⟩,
    b1, b2, b3, b4, b5, b6, b7,
    loadVal_frame hEq m0, loadVal_frame hEq m1', loadVal_frame hEq m2', loadVal_frame hEq m3,
    loadVal_frame hEq m4, loadVal_frame hEq m5, loadVal_frame hEq m6⟩

public theorem hxs_frame_ctrlPt {P R : Mem 64 → Prop} {p : BitVec 64} {pt : HxsCtrlPtModel}
  {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → HxsCtrlPtRoAt p pt mR) :
  HxsCtrlPtRoAt p pt m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a1, a2, a3, a4, l0, l1, l2, l3⟩
  exact ⟨a1, a2, a3, a4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem hxs_ctrlPtAt_to_ro {p : BitVec 64} {pt : HxsCtrlPtModel} {m : Mem 64}
  (h : HxsCtrlPtAt p pt m) : HxsCtrlPtRoAt p pt m := by
  rcases h with ⟨h1, h2, h3, h4, hC⟩
  exact ⟨h1, h2, h3, h4,
    loadVal_cell64 (fperm% hC : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hC : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hC : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hC : (cell64 (p + 24#64) _ ⋆ _) m)⟩

public theorem hxs_helixPt_inI64 {s : HxsSpecModel} (hs : HxsSpecValid s) {q k : Nat}
  (hq : (q : Int) < s.nQuarters) (hk : k < 4) {wr wz wp : Int} (hp : HxsProfPtValid s wr wz wp) :
  let pt := hxsHelixPt s q k wr wz wp
  hxsInI64 pt.wx ∧ hxsInI64 pt.wy ∧ hxsInI64 pt.wz ∧ hxsInI64 pt.w ∧
  hxsInPtBound pt.wx ∧ hxsInPtBound pt.wy ∧ hxsInPtBound pt.wz := by
  rcases hs with ⟨⟨hs1, hs2, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, _⟩,
    hr1, hr2, hp1, hp2, hnq1, hnq2, hh, hrmin1, hrmin2, hrmax1, hrmax2, hrmLt, hzh1, hzh2, hzhLt⟩
  rcases hp with ⟨hwp, hwrlo, hwrhi, hwzlo, hwzhi⟩
  have hwpBd : (1 : Int) ≤ wp ∧ wp ≤ 6 := by
    rcases hwp with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcb : (3 : Int) ≤ (hxsCubicBasis q k).1 ∧ (hxsCubicBasis q k).1 ≤ 6 ∧
    (0 : Int) ≤ (hxsCubicBasis q k).2.1 ∧ (hxsCubicBasis q k).2.1 ≤ 6 ∧
    (0 : Int) ≤ (hxsCubicBasis q k).2.2.1 ∧ (hxsCubicBasis q k).2.2.1 ≤ 6 ∧
    (0 : Int) ≤ (hxsCubicBasis q k).2.2.2 ∧ (hxsCubicBasis q k).2.2.2 ≤ 6 := by
    by_cases hev : (q % 2 == 0) = true
    · dsimp only [hxsCubicBasis]; simp only [hev, ↓reduceIte]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      dsimp only [hxsCubicBasis]; simp only [hodd, ↓reduceIte, Bool.false_eq_true]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  have hwOut := hxs_in_range_prod (a := (hxsCubicBasis q k).1 * wp * 4) (b := s.frame.frameScale)
    (A := 144) (B := 1024)
    (by
      have := hxs_in_range_prod (a := (hxsCubicBasis q k).1) (b := wp) (A := 6) (B := 6)
        (by omega) (by omega)
      omega) (by omega)
  have hwrBd : -196608 ≤ wr ∧ wr ≤ 196608 := by
    have := hxs_in_range_prod (a := s.radius - s.profileRMin) (b := wp) (A := 32768) (B := 6)
      (by omega) (by omega)
    have := hxs_in_range_prod (a := s.radius + s.profileRMax) (b := wp) (A := 32768) (B := 6)
      (by omega) (by omega)
    omega
  have hwzBd : -98304 ≤ wz ∧ wz ≤ 98304 := by
    have := hxs_in_range_prod (a := s.profileZHeight) (b := wp) (A := 16384) (B := 6)
      (by omega) (by omega)
    omega
  have hzcBd : -79000000 ≤ (hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
    (hxsCubicBasis q k).2.2.2 * wp * s.pitch ∧
    (hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
      (hxsCubicBasis q k).2.2.2 * wp * s.pitch ≤ 79000000 := by
    have hqp := hxs_in_range_prod (a := wp * (q : Int)) (b := s.pitch) (A := 768) (B := 16384)
      (by
        have := hxs_in_range_prod (a := wp) (b := (q : Int)) (A := 6) (B := 128)
          (by omega) (by omega)
        omega) (by omega)
    have h1 := hxs_in_range_prod (a := (hxsCubicBasis q k).1)
      (b := 4 * wz + wp * (q : Int) * s.pitch) (A := 6) (B := 12980000) (by omega) (by omega)
    have h2 := hxs_in_range_prod (a := (hxsCubicBasis q k).2.2.2 * wp) (b := s.pitch)
      (A := 36) (B := 16384)
      (by
        have := hxs_in_range_prod (a := (hxsCubicBasis q k).2.2.2) (b := wp) (A := 6) (B := 6)
          (by omega) (by omega)
        omega) (by omega)
    omega
  have hax : ∀ a b o wv : Int, hxsInAxisBound a → hxsInAxisBound b →
    hxsInCoordBound o → hxsInAxisBound wv →
    hxsInPtBound ((hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale * o +
      4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b) * wr +
      ((hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
        (hxsCubicBasis q k).2.2.2 * wp * s.pitch) * wv) := by
    intro a b o wv ha hb ho hwv
    have t1 := hxs_in_range_prod hwOut ho
    have xa := hxs_in_range_prod (a := (hxsCubicBasis q k).2.1) (b := a) (A := 6) (B := 1024)
      (by omega) ha
    have yb := hxs_in_range_prod (a := (hxsCubicBasis q k).2.2.1) (b := b) (A := 6) (B := 1024)
      (by omega) hb
    have t2 := hxs_in_range_prod
      (a := 4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b))
      (b := wr) (A := 49152) (B := 196608) (by omega) hwrBd
    have t3 := hxs_in_range_prod hzcBd hwv
    unfold hxsInPtBound; omega
  have hvhx : hxsInAxisBound (s.handedness * s.frame.vx) := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvx ⊢ <;> omega
  have hvhy : hxsInAxisBound (s.handedness * s.frame.vy) := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvy ⊢ <;> omega
  have hvhz : hxsInAxisBound (s.handedness * s.frame.vz) := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvz ⊢ <;> omega
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  have hbx : hxsInPtBound (hxsHelixPt s q k wr wz wp).wx := by
    dsimp only [hxsHelixPt, hxsQuarterAxes]
    rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact hax _ _ _ _ (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) hox hwx
  have hby : hxsInPtBound (hxsHelixPt s q k wr wz wp).wy := by
    dsimp only [hxsHelixPt, hxsQuarterAxes]
    rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact hax _ _ _ _ (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) hoy hwy
  have hbz : hxsInPtBound (hxsHelixPt s q k wr wz wp).wz := by
    dsimp only [hxsHelixPt, hxsQuarterAxes]
    rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact hax _ _ _ _ (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) hoz hwz
  exact ⟨hxs_in64_of_bound hbx (by decide), hxs_in64_of_bound hby (by decide),
    hxs_in64_of_bound hbz (by decide), hxs_in64_of_bound hwOut (by decide),
    hbx, hby, hbz⟩

/-! ## 2. Frame & Spec Validators (`1`–`3`) -/

private theorem hxs_frame_det_in62 {f : HxsFrameModel}
  (hux : hxsInAxisBound f.ux) (huy : hxsInAxisBound f.uy) (huz : hxsInAxisBound f.uz)
  (hvx : hxsInAxisBound f.vx) (hvy : hxsInAxisBound f.vy) (hvz : hxsInAxisBound f.vz)
  (hwx : hxsInAxisBound f.wx) (hwy : hxsInAxisBound f.wy) (hwz : hxsInAxisBound f.wz) :
  hxsInI64 ((f.uy * f.vz - f.uz * f.vy) * f.wx + (f.uz * f.vx - f.ux * f.vz) * f.wy +
    (f.ux * f.vy - f.uy * f.vx) * f.wz) := by
  unfold hxsInAxisBound at *
  have p0 := hxs_in_range_prod (a := f.uy * f.vz - f.uz * f.vy) (A := 2 * 1048576)
    (by have := hxs_in_range_prod huy hvz; have := hxs_in_range_prod huz hvy; omega) hwx
  have p1 := hxs_in_range_prod (a := f.uz * f.vx - f.ux * f.vz) (A := 2 * 1048576)
    (by have := hxs_in_range_prod huz hvx; have := hxs_in_range_prod hux hvz; omega) hwy
  have p2 := hxs_in_range_prod (a := f.ux * f.vy - f.uy * f.vx) (A := 2 * 1048576)
    (by have := hxs_in_range_prod hux hvy; have := hxs_in_range_prod huy hvx; omega) hwz
  unfold hxsInI64; omega

/-- 1. `brep_hxs_check_frame`: exact right-handed scaled orthonormal frame validator. -/
public theorem hxs_check_frame_wp (Γ : Env) :
  ∀ xs m Q X, hxsCheckFrameSpec xs m Q X → Func.wp Γ brep_hxs_check_frame.body xs m Q X := by
  dsimp only [brep_hxs_check_frame, hxsCheckFrameSpec]
  rintro ⟨fPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ3⟩ | ⟨f, hNe0, hF, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_check_frame_body]; sym => fsteps_nogrp
  · dsimp only at hNe0 hF hQ
    have hHold : HxsHoldPost (∀ rc, (rc = 1#64 ↔ HxsFrameValid f) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : HxsHoldPost (¬ HxsFrameValid f → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (hxs_fail3_iff hN)⟩
    rcases hF with ⟨hoxR, hoyR, hozR, huxR, huyR, huzR, hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hsR,
      lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, ls⟩
    dsimp only [Func.wp, brep_hxs_check_frame_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 ls
          fsteps_nogrp
          · ftactic =>
            have hlt : f.frameScale < 1 :=
              (hxs_bv64_slt_imm_iff hsR 1 (by decide)).mp hc
            exact hF3.val fun h => by have := h.1; omega
          · ftactic =>
            have hgt : 1024 < f.frameScale :=
              (hxs_bv64_imm_slt_iff hsR 1024 (by decide)).mp hc
            exact hF3.val fun h => by have := h.2.1; omega
          · ftactic =>
            rename_i _ hs1
            have hsLo : 1 ≤ f.frameScale := hxs_bv64_slt_imm_false hsR 1 (by decide) hs1
            have hsHi : f.frameScale ≤ 1024 := hxs_bv64_imm_slt_false hsR 1024 (by decide) hc
            clear ls hs1 hc
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lox
              fsteps_nogrp; ftactic => apply hxs_wp_load64 loy
              fsteps_nogrp; ftactic => apply hxs_wp_load64 loz
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lux
              fsteps_nogrp; ftactic => apply hxs_wp_load64 luy
              fsteps_nogrp; ftactic => apply hxs_wp_load64 luz
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lvx
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lvy
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lvz
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lwx
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lwy
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz
              fsteps_nogrp
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hoxR (B := 16384) (by decide) hc h.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hoyR (B := 16384) (by decide) hc h.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hozR (B := 16384) (by decide) hc h.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hvyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hvzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hwxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hwyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hwzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              · ftactic =>
                simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add, hxs_bv64_ofInt_sub] at hc
                exact hF3.val fun h =>
                 hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              · ftactic =>
                rename_i hcOx hcOy hcOz hcUx hcUy hcUz hcVx hcVy hcVz hcWx hcWy hcWz
                 hcUu hcVv hcWw hcUv hcVw hcWu
                have hox := hxs_bv64_shift_ok hoxR (B := 16384) (by decide) hcOx
                have hoy := hxs_bv64_shift_ok hoyR (B := 16384) (by decide) hcOy
                have hoz := hxs_bv64_shift_ok hozR (B := 16384) (by decide) hcOz
                have hux := hxs_bv64_shift_ok huxR (B := 1024) (by decide) hcUx
                have huy := hxs_bv64_shift_ok huyR (B := 1024) (by decide) hcUy
                have huz := hxs_bv64_shift_ok huzR (B := 1024) (by decide) hcUz
                have hvx := hxs_bv64_shift_ok hvxR (B := 1024) (by decide) hcVx
                have hvy := hxs_bv64_shift_ok hvyR (B := 1024) (by decide) hcVy
                have hvz := hxs_bv64_shift_ok hvzR (B := 1024) (by decide) hcVz
                have hwx := hxs_bv64_shift_ok hwxR (B := 1024) (by decide) hcWx
                have hwy := hxs_bv64_shift_ok hwyR (B := 1024) (by decide) hcWy
                have hwz := hxs_bv64_shift_ok hwzR (B := 1024) (by decide) hcWz
                have hs2B := hxs_in_range_prod (a := f.frameScale) (b := f.frameScale)
                 (A := 1024) (B := 1024) (by omega) (by omega)
                have hs3B := hxs_in_range_prod hs2B (b := f.frameScale)
                 (A := 1024 * 1024) (B := 1024) (by omega)
                have hUu : f.ux * f.ux + f.uy * f.uy + f.uz * f.uz =
                 f.frameScale * f.frameScale := by
                 rw [← hxs_bv64_dot3_eq_iff hux huy huz hux huy huz hs2B (by decide) (by decide)]
                 simpa only [hxs_bv64_ofInt_mul] using hcUu
                have hVv : f.vx * f.vx + f.vy * f.vy + f.vz * f.vz =
                 f.frameScale * f.frameScale := by
                 rw [← hxs_bv64_dot3_eq_iff hvx hvy hvz hvx hvy hvz hs2B (by decide) (by decide)]
                 simpa only [hxs_bv64_ofInt_mul] using hcVv
                have hWw : f.wx * f.wx + f.wy * f.wy + f.wz * f.wz =
                 f.frameScale * f.frameScale := by
                 rw [← hxs_bv64_dot3_eq_iff hwx hwy hwz hwx hwy hwz hs2B (by decide) (by decide)]
                 simpa only [hxs_bv64_ofInt_mul] using hcWw
                have hUv : f.ux * f.vx + f.uy * f.vy + f.uz * f.vz = 0 := by
                 rw [← hxs_bv64_dot3_eq_iff hux huy huz hvx hvy hvz (R := 0) (by omega)
                  (by decide) (by decide)]
                 exact hcUv
                have hVw : f.vx * f.wx + f.vy * f.wy + f.vz * f.wz = 0 := by
                 rw [← hxs_bv64_dot3_eq_iff hvx hvy hvz hwx hwy hwz (R := 0) (by omega)
                  (by decide) (by decide)]
                 exact hcVw
                have hWu : f.wx * f.ux + f.wy * f.uy + f.wz * f.uz = 0 := by
                 rw [← hxs_bv64_dot3_eq_iff hwx hwy hwz hux huy huz (R := 0) (by omega)
                  (by decide) (by decide)]
                 exact hcWu
                have hDet : (f.uy * f.vz - f.uz * f.vy) * f.wx +
                 (f.uz * f.vx - f.ux * f.vz) * f.wy +
                 (f.ux * f.vy - f.uy * f.vx) * f.wz =
                 f.frameScale * f.frameScale * f.frameScale := by
                 have hDet64 := hxs_frame_det_in62 hux huy huz hvx hvy hvz hwx hwy hwz
                 have hS364 : hxsInI64 (f.frameScale * f.frameScale * f.frameScale) :=
                  hxs_in64_of_bound hs3B (by decide)
                 simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add, hxs_bv64_ofInt_sub] at hc
                 exact (hxs_bv64_ofInt_eq_iff hDet64 hS364).mp
                  (by simpa only [Int.mul_assoc] using hc)
                exact hHold.val 1#64 ⟨fun _ => ⟨hsLo, hsHi, hox, hoy, hoz, hux, huy, huz,
                 hvx, hvy, hvz, hwx, hwy, hwz, hUu, hVv, hWw, hUv, hVw, hWu, hDet⟩,
                 fun _ => rfl⟩

/-- 2. `brep_hxs_spec_valid`: exact helical sweep specification validator. -/
public theorem hxs_spec_valid_wp (Γ : Env)
  (hFrame : Γ.Has "brep_hxs_check_frame" hxsCheckFrameSpec) :
  ∀ xs m Q X, hxsSpecValidSpec xs m Q X → Func.wp Γ brep_hxs_spec_valid.body xs m Q X := by
  dsimp only [brep_hxs_spec_valid, hxsSpecValidSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ3⟩ | ⟨s, hNe0, hS, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_spec_valid_body]; sym => fsteps_nogrp
  · dsimp only at hNe0 hS hQ
    have hHold : HxsHoldPost (∀ rc, (rc = 1#64 ↔ HxsSpecValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : HxsHoldPost (¬ HxsSpecValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (hxs_fail3_iff hN)⟩
    rcases hS with ⟨hFr, hrR, hpR, hnqR, hhR, hrminR, hrmaxR, hzhR,
      lr, lp, lnq, lh, lrmin, lrmax, lzh⟩
    dsimp only [Func.wp, brep_hxs_spec_valid_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFrame
        dsimp only [vals, Arg.val, hxsCheckFrameSpec]
        right; refine ⟨s.frame, hNe0, hFr, fun rc hIff => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => hc (hIff.mpr h.1)
          · ftactic =>
            have hFrOk : HxsFrameValid s.frame := hIff.mp hc
            clear hc hIff
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lr
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lp
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lnq
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lh
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lrmin
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lrmax
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lzh
              fsteps_nogrp
              · ftactic =>
                have h := (hxs_bv64_slt_imm_iff hrR 1 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.1; omega
              · ftactic =>
                have h := (hxs_bv64_imm_slt_iff hrR 16384 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.2.1; omega
              · ftactic =>
                have h := (hxs_bv64_slt_imm_iff hpR 1 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.2.2.1; omega
              · ftactic =>
                have h := (hxs_bv64_imm_slt_iff hpR 16384 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.2.2.2.1; omega
              · ftactic =>
                have h := (hxs_bv64_slt_imm_iff hnqR 1 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.2.2.2.2.1; omega
              · ftactic =>
                have h := (hxs_bv64_imm_slt_iff hnqR 128 (by decide)).mp hc
                exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.1; omega
              · ftactic =>
                have hR1 : 1 ≤ s.radius := hxs_bv64_slt_imm_false hrR 1 (by decide) (by assumption)
                have hR2 : s.radius ≤ 16384 :=
                 hxs_bv64_imm_slt_false hrR 16384 (by decide) (by assumption)
                have hP1 : 1 ≤ s.pitch := hxs_bv64_slt_imm_false hpR 1 (by decide) (by assumption)
                have hP2 : s.pitch ≤ 16384 :=
                 hxs_bv64_imm_slt_false hpR 16384 (by decide) (by assumption)
                have hN1 : 1 ≤ s.nQuarters :=
                 hxs_bv64_slt_imm_false hnqR 1 (by decide) (by assumption)
                have hN2 : s.nQuarters ≤ 128 := hxs_bv64_imm_slt_false hnqR 128 (by decide) hc
                apply wp_join_group (fun _ ml => ml = m ∧ (s.handedness = 1 ∨ s.handedness = -1))
                · rintro _ _ _ ⟨rfl, hH⟩
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                     have h := (hxs_bv64_slt_imm_iff hrminR 0 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_imm_slt_iff hrminR 16384 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_slt_imm_iff hrmaxR 0 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_imm_slt_iff hrmaxR 16384 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_sle_iff hrR hrminR).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_slt_imm_iff hzhR 0 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_imm_slt_iff hzhR 16384 (by decide)).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                   · ftactic =>
                     have h := (hxs_bv64_sle_iff hpR hzhR).mp hc
                     exact hF3.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
                   · ftactic =>
                     have hRm1 : 0 ≤ s.profileRMin :=
                      hxs_bv64_slt_imm_false hrminR 0 (by decide) (by assumption)
                     have hRm2 : s.profileRMin ≤ 16384 :=
                      hxs_bv64_imm_slt_false hrminR 16384 (by decide) (by assumption)
                     have hRx1 : 0 ≤ s.profileRMax :=
                      hxs_bv64_slt_imm_false hrmaxR 0 (by decide) (by assumption)
                     have hRx2 : s.profileRMax ≤ 16384 :=
                      hxs_bv64_imm_slt_false hrmaxR 16384 (by decide) (by assumption)
                     have hRmLt : s.profileRMin < s.radius :=
                      (hxs_bv64_sle_false_iff hrR hrminR).mp (by assumption)
                     have hZ1 : 0 ≤ s.profileZHeight :=
                      hxs_bv64_slt_imm_false hzhR 0 (by decide) (by assumption)
                     have hZ2 : s.profileZHeight ≤ 16384 :=
                      hxs_bv64_imm_slt_false hzhR 16384 (by decide) (by assumption)
                     have hZLt : s.profileZHeight < s.pitch :=
                      (hxs_bv64_sle_false_iff hpR hzhR).mp hc
                     exact hHold.val 1#64 ⟨fun _ => ⟨hFrOk, hR1, hR2, hP1, hP2, hN1, hN2, hH,
                      hRm1, hRm2, hRx1, hRx2, hRmLt, hZ1, hZ2, hZLt⟩, fun _ => rfl⟩
                · intro J hJ
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                     rename_i hne1
                     exact hF3.val fun hv => by
                      rcases hv.2.2.2.2.2.2.2.1 with h1 | hm1
                      · exact hne1 (by rw [h1]; rfl)
                      · exact hc (by rw [hm1]; rfl)
                   · ftactic =>
                     exact ⟨rfl, Or.inr ((hxs_bv64_ofInt_eq_iff hhR
                      (by unfold hxsInI64; omega)).mp hc)⟩
                   · ftactic =>
                     exact ⟨rfl, Or.inl ((hxs_bv64_ofInt_eq_iff hhR
                      (by unfold hxsInI64; omega)).mp hc)⟩

/-- 3. **[EXPORT 1]** `brep_hxs_check_helix_params`: validate helix spec & emit clearance cert. -/
public theorem hxs_check_helix_params_wp (Γ : Env)
  (hSpecV : Γ.Has "brep_hxs_spec_valid" hxsSpecValidSpec) :
  ∀ xs m Q X, hxsCheckHelixParamsSpec xs m Q X →
    Func.wp Γ brep_hxs_check_helix_params.body xs m Q X := by
  dsimp only [brep_hxs_check_helix_params, hxsCheckHelixParamsSpec]
  rintro ⟨sPtr, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ3⟩ | ⟨s, R, hSNe, hONe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_check_helix_params_body]
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · dsimp only at hSNe hONe hMem hRo hQ
    have hHold : HxsHoldPost (∀ rc m',
      (rc = 1#64 ↔ HxsSpecValid s) →
      (rc = 1#64 → (HxsCertAt outPtr (hxsCertOfSpec s) ⋆ R) m') →
      (rc ≠ 1#64 → (HxsWord64Slots outPtr 4 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hSpecM := hxs_frame_spec hMem hRo
    dsimp only [Func.wp, brep_hxs_check_helix_params_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSpecV
        dsimp only [vals, Arg.val, hxsSpecValidSpec]
        right; refine ⟨s, hSNe, hSpecM, fun rc hIff => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNot : ¬ HxsSpecValid s := fun h => hc (hIff.mpr h)
            exact hHold.val 3#64 m (hxs_fail3_iff hNot)
              (fun h => absurd h (by decide)) (fun _ => hMem)
          · ftactic =>
            have hOk : HxsSpecValid s := hIff.mp hc
            clear hc hIff
            rcases hSpecM with ⟨_, _, _, _, _, _, _, _, lr, lp, lnq, _, lrmin, lrmax, lzh⟩
            obtain ⟨w0, w1, w2, w3, hCells⟩ := hxs_word64Slots_unpack4 hMem
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lr
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lrmin
              fsteps_nogrp
              ftactic =>
               rename_i hm0
               have hRo0 := hxs_frame_spec (fperm% hm0 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo0.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              ftactic =>
               rename_i hm0
               have hRo0 := hxs_frame_spec (fperm% hm0 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              ftactic =>
               rename_i hm1
               have hRo1 := hxs_frame_spec (fperm% hm1 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo1.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              ftactic =>
               rename_i hm1
               have hRo1 := hxs_frame_spec (fperm% hm1 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              fsteps_nogrp
              ftactic =>
               rename_i hm2
               have hRo2 := hxs_frame_spec (fperm% hm2 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo2.2.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              ftactic =>
               rename_i hm2
               have hRo2 := hxs_frame_spec (fperm% hm2 : (_ ⋆ R) _) hRo
               apply hxs_wp_load64 hRo2.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              ftactic =>
               rename_i m3 hm3
               have hTot := hxs_in_range_prod (a := s.nQuarters) (b := s.pitch)
                (A := 128) (B := 16384)
                (by rcases hOk with ⟨_, _, _, _, _, h1, h2, _⟩; omega)
                (by rcases hOk with ⟨_, _, _, h1, h2, _⟩; omega)
               have hOut : (HxsCertAt outPtr (hxsCertOfSpec s) ⋆ R) m3 := by
                have hC3 : ((cell64 outPtr
                 (BitVec.ofInt 64 s.radius - BitVec.ofInt 64 s.profileRMin) ⋆
                 cell64 (outPtr + 8#64)
                  (BitVec.ofInt 64 s.radius + BitVec.ofInt 64 s.profileRMax) ⋆
                 cell64 (outPtr + 16#64)
                  (BitVec.ofInt 64 s.pitch - BitVec.ofInt 64 s.profileZHeight) ⋆
                 cell64 (outPtr + 24#64)
                  (BitVec.ofInt 64 s.nQuarters * BitVec.ofInt 64 s.pitch)) ⋆ R) m3 := by
                 fperm hm3
                refine hxs_sep_weaken_l hC3 fun m0 hm0 => ?_
                simp only [HxsCertAt, hxsCertOfSpec]
                rcases hOk with ⟨_, hr1, hr2, hp1, hp2, _, _, _, hrm1, hrm2,
                 hrx1, hrx2, _, hzh1, hzh2, _⟩
                refine ⟨by unfold hxsInI64; omega, by unfold hxsInI64; omega,
                 by unfold hxsInI64; omega,
                 hxs_in64_of_bound hTot (by decide), ?_⟩
                simpa only [hxs_bv64_ofInt_sub, hxs_bv64_ofInt_add,
                 hxs_bv64_ofInt_mul] using hm0
               exact hHold.val 1#64 m3 ⟨fun _ => hOk, fun _ => rfl⟩
                (fun _ => hOut) (fun h => absurd rfl h)

/-! ## 3. Helical Control-Point, AABB, & Quarter-Arc Builders (`4`–`9`) -/

private theorem hxs_bv64_and3 (q : Nat) :
  BitVec.ofNat 64 q &&& 3#64 = BitVec.ofNat 64 (q % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h4 : (2 ^ 2 : Nat) = 4 := rfl
  have hlt : q % 4 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt q (by decide : 0 < 4)) (by decide)
  rw [h4, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem hxs_bv64_and1 (q : Nat) :
  BitVec.ofNat 64 q &&& 1#64 = BitVec.ofNat 64 (q % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (2 ^ 1 : Nat) = 2 := rfl
  have hlt : q % 2 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt q (by decide : 0 < 2)) (by decide)
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.mod_eq_of_lt hlt]

/-- 4. `brep_hxs_helix_pt`: exact in-place rational cubic helical control-point emitter. -/
public theorem hxs_helix_pt_wp (Γ : Env) :
  ∀ xs m Q X, hxsHelixPtSpec xs m Q X → Func.wp Γ brep_hxs_helix_pt.body xs m Q X := by
  dsimp only [brep_hxs_helix_pt, hxsHelixPtSpec]
  rintro ⟨sPtr, qBv, kBv, ptPtr, ⟨⟩⟩ m Q X
    ⟨s, q, k, wr, wz, wp, R, rfl, rfl, hSpec, hqLt, hkLt, hProf, hMem, hRo, hQ⟩
  have hHold : HxsHoldPost (∀ m',
    (HxsCtrlPtAt ptPtr (hxsHelixPt s q k wr wz wp) ⋆ R) m' → Q (1#64, ()) m') := ⟨hQ⟩
  clear hQ
  have hSpecM := hxs_frame_spec hMem hRo
  have hPtOutBd := hxs_helixPt_inI64 hSpec hqLt hkLt hProf
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hCells0⟩, hm2⟩ := sep_iff.mp hMem
  have hCells : (cell64 ptPtr (BitVec.ofInt 64 wr) ⋆ cell64 (ptPtr + 8#64) (BitVec.ofInt 64 wz) ⋆
    cell64 (ptPtr + 16#64) (BitVec.ofInt 64 0) ⋆ cell64 (ptPtr + 24#64) (BitVec.ofInt 64 wp) ⋆
    R) m := by
    have h1 : ((cell64 ptPtr _ ⋆ cell64 (ptPtr + 8#64) _ ⋆ cell64 (ptPtr + 16#64) _ ⋆
      cell64 (ptPtr + 24#64) _) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hCells0, hm2⟩
    fperm h1
  clear m1 m2 hu hdj hCells0 hm2 hMem
  have hq4 : BitVec.ofNat 64 q &&& 3#64 = BitVec.ofNat 64 (q % 4) := hxs_bv64_and3 q
  have hq1 : BitVec.ofNat 64 q &&& 1#64 = BitVec.ofNat 64 (q % 2) := hxs_bv64_and1 q
  rcases hSpecM with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, ls⟩,
    _, _, _, _, _, _, _, _, lp, _, lh, _, _, _⟩
  dsimp only [Func.wp, brep_hxs_helix_pt_body]
  sym =>
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lh
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lux
    fsteps_nogrp; ftactic => apply hxs_wp_load64 luy
    fsteps_nogrp; ftactic => apply hxs_wp_load64 luz
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lvx
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lvy
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lvz
    fsteps_nogrp
    ftactic =>
      -- Join 1: local quarter axes `(ax, ay, az, bx, by, bz)` = `hxsQuarterAxes s q`
      generalize hab : hxsQuarterAxes s q = ab
      generalize hcb : hxsCubicBasis q k = cb
      rcases ab with ⟨⟨ax, ay, az⟩, ⟨bx, by_, bz⟩⟩
      rcases cb with ⟨wk, xk, yk, tk⟩
      apply wp_join_state (α := Unit)
        (proj := fun _ => (BitVec.ofInt 64 ax, BitVec.ofInt 64 ay,
          BitVec.ofInt 64 az, BitVec.ofInt 64 bx, BitVec.ofInt 64 by_,
          BitVec.ofInt 64 bz, ()))
        (Inv := fun _ ml => m = ml)
      · rintro _ _ _ rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Join 2: cubic basis `(wk, xk, yk, tk)` = `hxsCubicBasis q k`
            apply wp_join_state (α := Unit)
              (proj := fun _ => (BitVec.ofInt 64 wk, BitVec.ofInt 64 xk,
               BitVec.ofInt 64 yk, BitVec.ofInt 64 tk, ()))
              (Inv := fun _ ml => m = ml)
            · rintro _ _ _ rfl
              clear hSpec hProf hqLt hkLt hq4 hq1
              sym =>
               fsteps_nogrp; ftactic => apply hxs_wp_load64 ls
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lp
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lox
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lwx
               fsteps_nogrp
               ftactic =>
                rename_i hm0
                have hSp0 := hxs_frame_spec (fperm% hm0 : (_ ⋆ R) _) hRo
                apply hxs_wp_load64 hSp0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               fsteps_nogrp
               ftactic =>
                rename_i hm0
                have hSp0 := hxs_frame_spec (fperm% hm0 : (_ ⋆ R) _) hRo
                apply hxs_wp_load64 hSp0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               fsteps_nogrp
               ftactic =>
                rename_i hm1
                have hSp1 := hxs_frame_spec (fperm% hm1 : (_ ⋆ R) _) hRo
                apply hxs_wp_load64 hSp1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               fsteps_nogrp
               ftactic =>
                rename_i hm1
                have hSp1 := hxs_frame_spec (fperm% hm1 : (_ ⋆ R) _) hRo
                apply hxs_wp_load64 hSp1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               fsteps_nogrp
               ftactic =>
                rename_i m3 hm3
                have hEqPt : hxsHelixPt s q k wr wz wp =
                 { wx := wk * wp * 4 * s.frame.frameScale * s.frame.ox +
                     4 * (xk * ax + yk * bx) * wr +
                     (wk * (4 * wz + wp * (q : Int) * s.pitch) + tk * wp * s.pitch) *
                       s.frame.wx
                   wy := wk * wp * 4 * s.frame.frameScale * s.frame.oy +
                     4 * (xk * ay + yk * by_) * wr +
                     (wk * (4 * wz + wp * (q : Int) * s.pitch) + tk * wp * s.pitch) *
                       s.frame.wy
                   wz := wk * wp * 4 * s.frame.frameScale * s.frame.oz +
                     4 * (xk * az + yk * bz) * wr +
                     (wk * (4 * wz + wp * (q : Int) * s.pitch) + tk * wp * s.pitch) *
                       s.frame.wz
                   w := wk * wp * 4 * s.frame.frameScale } := by
                 unfold hxsHelixPt; rw [hab, hcb]
                have hOut : (HxsCtrlPtAt ptPtr (hxsHelixPt s q k wr wz wp) ⋆ R) m3 := by
                 rw [show (4#64 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
                  ← hxs_bv64_ofInt_ofNat q] at hm3
                 simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hm3
                 have hC3 : ((cell64 ptPtr (BitVec.ofInt 64 (hxsHelixPt s q k wr wz wp).wx) ⋆
                  cell64 (ptPtr + 8#64) (BitVec.ofInt 64 (hxsHelixPt s q k wr wz wp).wy) ⋆
                  cell64 (ptPtr + 16#64) (BitVec.ofInt 64 (hxsHelixPt s q k wr wz wp).wz) ⋆
                  cell64 (ptPtr + 24#64) (BitVec.ofInt 64 (hxsHelixPt s q k wr wz wp).w)) ⋆
                  R) m3 := by
                  rw [hEqPt]; fperm hm3
                 exact hxs_sep_weaken_l hC3 fun m0 hm0 =>
                  ⟨hPtOutBd.1, hPtOutBd.2.1, hPtOutBd.2.2.1, hPtOutBd.2.2.2.1, hm0⟩
                exact hHold.val m3 hOut
            · intro J hJ
              have hJ' : J (BitVec.ofInt 64 wk, BitVec.ofInt 64 xk,
               BitVec.ofInt 64 yk, BitVec.ofInt 64 tk, ()) m := hJ () m rfl
              have hq1' : BitVec.ofNat 64 q &&& 1 = BitVec.ofNat 64 (q % 2) := hq1
              have hMod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
              have hK4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hMod2 with hm2 | hm2 <;> rcases hK4 with rfl | rfl | rfl | rfl <;>
               (simp only [hxsCubicBasis, hm2, beq_self_eq_true, ↓reduceIte,
                show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, Prod.mk.injEq] at hcb;
                rcases hcb with ⟨rfl, rfl, rfl, rfl⟩;
                rw [hq1', hm2];
                sym => fsteps; ftactic => exact hJ')
      · intro J hJ
        have hJ' : J (BitVec.ofInt 64 ax, BitVec.ofInt 64 ay,
          BitVec.ofInt 64 az, BitVec.ofInt 64 bx, BitVec.ofInt 64 by_,
          BitVec.ofInt 64 bz, ()) m := hJ () m rfl
        have hq4' : BitVec.ofNat 64 q &&& 3 = BitVec.ofNat 64 (q % 4) := hq4
        have hMod4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        rcases hMod4 with hm4 | hm4 | hm4 | hm4 <;>
          (simp only [hxsQuarterAxes, hm4, Prod.mk.injEq] at hab;
            rcases hab with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩;
            rw [hq4', hm4];
            sym => fsteps; ftactic =>
              simpa only [show (0 : BitVec 64) = 0#64 from rfl,
               hxs_bv64_ofInt_mul, hxs_bv64_ofInt_neg] using hJ')

/-- 5. `brep_hxs_aabb_update`: exact scaled convex-hull 3D AABB step. -/
public theorem hxs_aabb_update_wp (Γ : Env) :
  ∀ xs m Q X, hxsAabbUpdateSpec xs m Q X → Func.wp Γ brep_hxs_aabb_update.body xs m Q X := by
  dsimp only [brep_hxs_aabb_update, hxsAabbUpdateSpec]
  rintro ⟨boxPtr, ptPtr, mulBv, firstBv, ⟨⟩⟩ m Q X
    ⟨pt, mul, R, rfl, hsxR, hsyR, hszR, hRo, hCase⟩
  rcases hCase with ⟨hFirstNe, hMem, hQ⟩ | ⟨b, rfl, hMem, hQ⟩
  · have hHold : HxsHoldPost (∀ m',
    (HxsBox3BoundsAt boxPtr (hxsBoxInit pt mul 1) ⋆ R) m' → Q (1#64, ()) m') := ⟨hQ⟩
    clear hQ
    have hPtRo := hxs_frame_ctrlPt hMem hRo
    obtain ⟨w0, w1, w2, w3, w4, w5, hCells⟩ := hxs_word64Slots_unpack6 hMem
    dsimp only [Func.wp, brep_hxs_aabb_update_body]
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.1
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.2.1
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.2.2.1
      fsteps_nogrp
      ftactic =>
        apply wp_join_group (fun _ m' =>
          (HxsBox3BoundsAt boxPtr (hxsBoxInit pt mul 1) ⋆ R) m')
        · intro _ _ m' hInv
          sym => fsteps_nogrp; ftactic => exact hHold.val m' hInv
        · intro J hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i hmFin
              refine hxs_sep_weaken_l
               (by simp only [hxs_bv64_ofInt_mul] at hmFin; fperm hmFin :
                ((cell64 boxPtr (BitVec.ofInt 64 (pt.wx * mul)) ⋆
                 cell64 (boxPtr + 8#64) (BitVec.ofInt 64 (pt.wx * mul)) ⋆
                 cell64 (boxPtr + 16#64) (BitVec.ofInt 64 (pt.wy * mul)) ⋆
                 cell64 (boxPtr + 24#64) (BitVec.ofInt 64 (pt.wy * mul)) ⋆
                 cell64 (boxPtr + 32#64) (BitVec.ofInt 64 (pt.wz * mul)) ⋆
                 cell64 (boxPtr + 40#64) (BitVec.ofInt 64 (pt.wz * mul))) ⋆ R) _)
               fun m0 hm0 => ⟨hsxR, hsxR, hsyR, hsyR, hszR, hszR, hm0⟩
  · have hHold : HxsHoldPost (∀ m',
    (HxsBox3BoundsAt boxPtr (hxsBoxStep b pt mul) ⋆ R) m' → Q (1#64, ()) m') := ⟨hQ⟩
    clear hQ
    have hPtRo := hxs_frame_ctrlPt hMem hRo
    obtain ⟨m1, m2, hu, hdj, ⟨hxloR, hxhiR, hyloR, hyhiR, hzloR, hzhiR, hBoxCells⟩, hm2⟩ :=
      sep_iff.mp hMem
    have hCells : (cell64 boxPtr (BitVec.ofInt 64 b.xmin) ⋆
      cell64 (boxPtr + 8#64) (BitVec.ofInt 64 b.xmax) ⋆
      cell64 (boxPtr + 16#64) (BitVec.ofInt 64 b.ymin) ⋆
      cell64 (boxPtr + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
      cell64 (boxPtr + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
      cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m := by
      have h1 : ((cell64 boxPtr _ ⋆ cell64 (boxPtr + 8#64) _ ⋆ cell64 (boxPtr + 16#64) _ ⋆
        cell64 (boxPtr + 24#64) _ ⋆ cell64 (boxPtr + 32#64) _ ⋆ cell64 (boxPtr + 40#64) _) ⋆ R)
        m := sep_iff.mpr ⟨m1, m2, hu, hdj, hBoxCells, hm2⟩
      fperm h1
    clear m1 m2 hu hdj hBoxCells hm2 hMem
    let sx := pt.wx * mul; let sy := pt.wy * mul; let sz := pt.wz * mul
    let xn := if sx < b.xmin then sx else b.xmin
    let xx := if sx > b.xmax then sx else b.xmax
    let yn := if sy < b.ymin then sy else b.ymin
    let yx := if sy > b.ymax then sy else b.ymax
    let zn := if sz < b.zmin then sz else b.zmin
    let zx := if sz > b.zmax then sz else b.zmax
    have hxnR : hxsInI64 xn := by dsimp [xn]; split <;> assumption
    have hxxR : hxsInI64 xx := by dsimp [xx]; split <;> assumption
    have hynR : hxsInI64 yn := by dsimp [yn]; split <;> assumption
    have hyxR : hxsInI64 yx := by dsimp [yx]; split <;> assumption
    have hznR : hxsInI64 zn := by dsimp [zn]; split <;> assumption
    have hzxR : hxsInI64 zx := by dsimp [zx]; split <;> assumption
    dsimp only [Func.wp, brep_hxs_aabb_update_body]
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.1
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.2.1
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hPtRo.2.2.2.2.2.2.1
      fsteps_nogrp
      ftactic =>
        apply wp_join_group (fun _ m' =>
          (HxsBox3BoundsAt boxPtr (hxsBoxStep b pt mul) ⋆ R) m')
        · intro _ _ m' hInv
          sym => fsteps_nogrp; ftactic => exact hHold.val m' hInv
        · intro Jret hJret
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_join_group (fun _ m1 =>
               (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                cell64 (boxPtr + 8#64) (BitVec.ofInt 64 b.xmax) ⋆
                cell64 (boxPtr + 16#64) (BitVec.ofInt 64 b.ymin) ⋆
                cell64 (boxPtr + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
                cell64 (boxPtr + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
                cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m1)
              · intro _ _ m1 hC1
                apply wp_join_group (fun _ m2 =>
                 (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                  cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                  cell64 (boxPtr + 16#64) (BitVec.ofInt 64 b.ymin) ⋆
                  cell64 (boxPtr + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
                  cell64 (boxPtr + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
                  cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m2)
                · intro _ _ m2 hC2
                  apply wp_join_group (fun _ m3 =>
                   (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                    cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                    cell64 (boxPtr + 16#64) (BitVec.ofInt 64 yn) ⋆
                    cell64 (boxPtr + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
                    cell64 (boxPtr + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
                    cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m3)
                  · intro _ _ m3 hC3
                    apply wp_join_group (fun _ m4 =>
                     (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                      cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                      cell64 (boxPtr + 16#64) (BitVec.ofInt 64 yn) ⋆
                      cell64 (boxPtr + 24#64) (BitVec.ofInt 64 yx) ⋆
                      cell64 (boxPtr + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
                      cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m4)
                    · intro _ _ m4 hC4
                      apply wp_join_group (fun _ m5 =>
                       (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                        cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                        cell64 (boxPtr + 16#64) (BitVec.ofInt 64 yn) ⋆
                        cell64 (boxPtr + 24#64) (BitVec.ofInt 64 yx) ⋆
                        cell64 (boxPtr + 32#64) (BitVec.ofInt 64 zn) ⋆
                        cell64 (boxPtr + 40#64) (BitVec.ofInt 64 b.zmax) ⋆ R) m5)
                      · intro _ _ m5 hC5
                        apply wp_join_group (fun _ m6 =>
                         (cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                          cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                          cell64 (boxPtr + 16#64) (BitVec.ofInt 64 yn) ⋆
                          cell64 (boxPtr + 24#64) (BitVec.ofInt 64 yx) ⋆
                          cell64 (boxPtr + 32#64) (BitVec.ofInt 64 zn) ⋆
                          cell64 (boxPtr + 40#64) (BitVec.ofInt 64 zx) ⋆ R) m6)
                        · intro _ _ m6 hC6
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            have hC6' : ((cell64 boxPtr (BitVec.ofInt 64 xn) ⋆
                             cell64 (boxPtr + 8#64) (BitVec.ofInt 64 xx) ⋆
                             cell64 (boxPtr + 16#64) (BitVec.ofInt 64 yn) ⋆
                             cell64 (boxPtr + 24#64) (BitVec.ofInt 64 yx) ⋆
                             cell64 (boxPtr + 32#64) (BitVec.ofInt 64 zn) ⋆
                             cell64 (boxPtr + 40#64) (BitVec.ofInt 64 zx)) ⋆ R) m6 := by
                             fperm hC6
                            exact hxs_sep_weaken_l hC6' fun m0 hm0 =>
                             ⟨hxnR, hxxR, hynR, hyxR, hznR, hzxR, hm0⟩
                        · intro J6 hJ6
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                             rename_i hm6
                             rw [hxs_bv64_ofInt_mul] at hc
                             have hgt := (hxs_bv64_slt_iff hzhiR hszR).mp hc
                             dsimp only [zx]; rw [ite_eq_left hgt]
                             rw [hxs_bv64_ofInt_mul] at hm6; fperm hm6
                           · ftactic =>
                             rw [hxs_bv64_ofInt_mul] at hc
                             have hngt := (hxs_bv64_slt_false_iff hzhiR hszR).mp hc
                             dsimp only [zx]
                             rw [ite_eq_right (show ¬ b.zmax < sz by omega)]
                             fperm hC5
                      · intro J5 hJ5
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                           rename_i hm5
                           rw [hxs_bv64_ofInt_mul] at hc
                           have hlt := (hxs_bv64_slt_iff hszR hzloR).mp hc
                           dsimp only [zn]; rw [ite_eq_left hlt]
                           rw [hxs_bv64_ofInt_mul] at hm5; fperm hm5
                         · ftactic =>
                           rw [hxs_bv64_ofInt_mul] at hc
                           have hnlt := (hxs_bv64_slt_false_iff hszR hzloR).mp hc
                           dsimp only [zn]; rw [ite_eq_right (show ¬ sz < b.zmin by omega)]
                           fperm hC4
                    · intro J4 hJ4
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                         rename_i hm4
                         rw [hxs_bv64_ofInt_mul] at hc
                         have hgt := (hxs_bv64_slt_iff hyhiR hsyR).mp hc
                         dsimp only [yx]; rw [ite_eq_left hgt]
                         rw [hxs_bv64_ofInt_mul] at hm4; fperm hm4
                       · ftactic =>
                         rw [hxs_bv64_ofInt_mul] at hc
                         have hngt := (hxs_bv64_slt_false_iff hyhiR hsyR).mp hc
                         dsimp only [yx]
                         rw [ite_eq_right (show ¬ b.ymax < sy by omega)]
                         fperm hC3
                  · intro J3 hJ3
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                       rename_i hm3
                       rw [hxs_bv64_ofInt_mul] at hc
                       have hlt := (hxs_bv64_slt_iff hsyR hyloR).mp hc
                       dsimp only [yn]; rw [ite_eq_left hlt]
                       rw [hxs_bv64_ofInt_mul] at hm3; fperm hm3
                     · ftactic =>
                       rw [hxs_bv64_ofInt_mul] at hc
                       have hnlt := (hxs_bv64_slt_false_iff hsyR hyloR).mp hc
                       dsimp only [yn]; rw [ite_eq_right (show ¬ sy < b.ymin by omega)]
                       fperm hC2
                · intro J2 hJ2
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                     rename_i hm2
                     rw [hxs_bv64_ofInt_mul] at hc
                     have hgt := (hxs_bv64_slt_iff hxhiR hsxR).mp hc
                     dsimp only [xx]; rw [ite_eq_left hgt]
                     rw [hxs_bv64_ofInt_mul] at hm2; fperm hm2
                   · ftactic =>
                     rw [hxs_bv64_ofInt_mul] at hc
                     have hngt := (hxs_bv64_slt_false_iff hxhiR hsxR).mp hc
                     dsimp only [xx]
                     rw [ite_eq_right (show ¬ b.xmax < sx by omega)]
                     fperm hC1
              · intro J1 hJ1
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                   rename_i hm1
                   rw [hxs_bv64_ofInt_mul] at hc
                   have hlt := (hxs_bv64_slt_iff hsxR hxloR).mp hc
                   dsimp only [xn]; rw [ite_eq_left hlt]
                   rw [hxs_bv64_ofInt_mul] at hm1; fperm hm1
                 · ftactic =>
                   rw [hxs_bv64_ofInt_mul] at hc
                   have hnlt := (hxs_bv64_slt_false_iff hsxR hxloR).mp hc
                   dsimp only [xn]; rw [ite_eq_right (show ¬ sx < b.xmin by omega)]
                   fperm hCells

/-- 6. `brep_hxs_basis_mul12`: exact integer multiplier `12 / wk`. -/
public theorem hxs_basis_mul12_wp (Γ : Env) :
  ∀ xs m Q X, hxsBasisMul12Spec xs m Q X → Func.wp Γ brep_hxs_basis_mul12.body xs m Q X := by
  dsimp only [brep_hxs_basis_mul12, hxsBasisMul12Spec]
  rintro ⟨oddBv, kBv, ⟨⟩⟩ m Q X ⟨q, k, rfl, rfl, hkLt, hQ⟩
  dsimp only [Func.wp, brep_hxs_basis_mul12_body]
  have hMod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hMod with hm | hm <;> rcases hK with rfl | rfl | rfl | rfl <;>
    (simp only [hxsBasisMul12, hm] at hQ ⊢; sym => fsteps_nogrp)

/-- 8. `brep_hxs_check_prof_pt`: validate one rational 2D profile control point `(wr, wz, wp)`. -/
public theorem hxs_check_prof_pt_wp (Γ : Env) :
  ∀ xs m Q X, hxsCheckProfPtSpec xs m Q X → Func.wp Γ brep_hxs_check_prof_pt.body xs m Q X := by
  dsimp only [brep_hxs_check_prof_pt, hxsCheckProfPtSpec]
  rintro ⟨sPtr, wrBv, wzBv, wpBv, ⟨⟩⟩ m Q X
    ⟨s, wr, wz, wp, hSpec, hRo, hwrR, hwzR, hwpR, rfl, rfl, rfl, hQ⟩
  have hHold : HxsHoldPost (∀ rc, (rc = 1#64 ↔ HxsProfPtValid s wr wz wp) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF3 : HxsHoldPost (¬ HxsProfPtValid s wr wz wp → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 (hxs_fail3_iff hN)⟩
  rcases hRo with ⟨_, _, _, _, _, _, _, _, lr, _, _, _, lrmin, lrmax, lzh⟩
  dsimp only [Func.wp, brep_hxs_check_prof_pt_body]
  apply wp_join_group (fun _ ml => ml = m ∧ HxsWpValid wp)
  · rintro _ _ _ ⟨rfl, hWp⟩
    have hwpBd : (1 : Int) ≤ wp ∧ wp ≤ 6 := by
      rcases hWp with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hSpec with ⟨_, hr1, hr2, _, _, _, _, _, hrm1, hrm2, hrx1, hrx2, _, hzh1, hzh2, _⟩
    have hrloW := hxs_in_range_prod (a := s.radius - s.profileRMin) (b := wp)
      (A := 32768) (B := 6) (by omega) (by omega)
    have hrhiW := hxs_in_range_prod (a := s.radius + s.profileRMax) (b := wp)
      (A := 32768) (B := 6) (by omega) (by omega)
    have hzhW := hxs_in_range_prod (a := s.profileZHeight) (b := wp)
      (A := 16384) (B := 6) (by omega) (by omega)
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lr
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lrmin
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lr
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lrmax
      fsteps_nogrp
      · ftactic =>
        rw [hxs_bv64_ofInt_sub, hxs_bv64_ofInt_mul] at hc
        have hlt := (hxs_bv64_slt_iff hwrR (hxs_in64_of_bound hrloW (by decide))).mp hc
        exact hF3.val fun hv => by have := hv.2.1; omega
      · ftactic =>
        rw [hxs_bv64_ofInt_add, hxs_bv64_ofInt_mul] at hc
        have hgt := (hxs_bv64_slt_iff (hxs_in64_of_bound hrhiW (by decide)) hwrR).mp hc
        exact hF3.val fun hv => by have := hv.2.2.1; omega
      · ftactic =>
        have hlt := (hxs_bv64_slt_imm_iff hwzR 0 (by decide)).mp hc
        exact hF3.val fun hv => by have := hv.2.2.2.1; omega
      · ftactic =>
        have hcLo : BitVec.slt (BitVec.ofInt 64 wr)
          ((BitVec.ofInt 64 s.radius - BitVec.ofInt 64 s.profileRMin) *
            BitVec.ofInt 64 wp) = false := by assumption
        have hcHi : BitVec.slt
          ((BitVec.ofInt 64 s.radius + BitVec.ofInt 64 s.profileRMax) *
            BitVec.ofInt 64 wp) (BitVec.ofInt 64 wr) = false := by assumption
        rw [hxs_bv64_ofInt_sub, hxs_bv64_ofInt_mul] at hcLo
        rw [hxs_bv64_ofInt_add, hxs_bv64_ofInt_mul] at hcHi
        have hWrLo : (s.radius - s.profileRMin) * wp ≤ wr :=
          (hxs_bv64_slt_false_iff hwrR (hxs_in64_of_bound hrloW (by decide))).mp hcLo
        have hWrHi : wr ≤ (s.radius + s.profileRMax) * wp :=
          (hxs_bv64_slt_false_iff (hxs_in64_of_bound hrhiW (by decide)) hwrR).mp hcHi
        have hWzLo : 0 ≤ wz := hxs_bv64_slt_imm_false hwzR 0 (by decide) hc
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lzh
          fsteps_nogrp
          · ftactic =>
            rw [hxs_bv64_ofInt_mul] at hc
            have hgt := (hxs_bv64_slt_iff (hxs_in64_of_bound hzhW (by decide)) hwzR).mp hc
            exact hF3.val fun hv => by have := hv.2.2.2.2; omega
          · ftactic =>
            rw [hxs_bv64_ofInt_mul] at hc
            have hWzHi : wz ≤ s.profileZHeight * wp :=
              (hxs_bv64_slt_false_iff (hxs_in64_of_bound hzhW (by decide)) hwzR).mp hc
            exact hHold.val 1#64
              ⟨fun _ => ⟨hWp, hWrLo, hWrHi, hWzLo, hWzHi⟩, fun _ => rfl⟩
  · intro J hJ
    have hEq : ∀ k : Nat, k < 10 →
      (BitVec.ofInt 64 wp = BitVec.ofNat 64 k → wp = (k : Int)) := fun k hk h => by
      rw [← hxs_bv64_ofInt_ofNat k] at h
      exact (hxs_bv64_ofInt_eq_iff hwpR (by unfold hxsInI64; omega)).mp h
    sym =>
      fsteps_nogrp
      · ftactic =>
        rename_i h1 h2 h3 h4
        exact hF3.val fun hv => by
          rcases hv.1 with rfl | rfl | rfl | rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
          · exact h3 rfl
          · exact h4 rfl
          · exact hc rfl
      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (hEq 6 (by omega) hc))))⟩
      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl (hEq 4 (by omega) hc))))⟩
      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inl (hEq 3 (by omega) hc)))⟩
      · ftactic => exact ⟨rfl, Or.inr (Or.inl (hEq 2 (by omega) hc))⟩
      · ftactic => exact ⟨rfl, Or.inl (hEq 1 (by omega) hc)⟩

/-- 9. `brep_hxs_wp_mul12`: exact integer multiplier `12 / wp`. -/
public theorem hxs_wp_mul12_wp (Γ : Env) :
  ∀ xs m Q X, hxsWpMul12Spec xs m Q X → Func.wp Γ brep_hxs_wp_mul12.body xs m Q X := by
  dsimp only [brep_hxs_wp_mul12, hxsWpMul12Spec]
  rintro ⟨wpBv, ⟨⟩⟩ m Q X ⟨wp, hwpR, rfl, hQ⟩
  dsimp only [Func.wp, brep_hxs_wp_mul12_body]
  have hEq : ∀ k : Nat, k < 10 →
    (BitVec.ofInt 64 wp = BitVec.ofNat 64 k ↔ wp = (k : Int)) := fun k hk => by
    rw [← hxs_bv64_ofInt_ofNat k]; exact hxs_bv64_ofInt_eq_iff hwpR (by unfold hxsInI64; omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h1 : wp = 1 := (hEq 1 (by omega)).mp hc
      subst h1; simpa [hxsWpMul12] using hQ
    · ftactic =>
      have h2 : wp = 2 := (hEq 2 (by omega)).mp hc
      subst h2; simpa [hxsWpMul12] using hQ
    · ftactic =>
      have h3 : wp = 3 := (hEq 3 (by omega)).mp hc
      subst h3; simpa [hxsWpMul12] using hQ
    · ftactic =>
      have h4 : wp = 4 := (hEq 4 (by omega)).mp hc
      subst h4; simpa [hxsWpMul12] using hQ
    · ftactic =>
      have h6 : wp = 6 := (hEq 6 (by omega)).mp hc
      subst h6; simpa [hxsWpMul12] using hQ
    · ftactic =>
      rename_i h1 h2 h3 h4
      have hn1 : wp ≠ 1 := mt (hEq 1 (by omega)).mpr h1
      have hn2 : wp ≠ 2 := mt (hEq 2 (by omega)).mpr h2
      have hn3 : wp ≠ 3 := mt (hEq 3 (by omega)).mpr h3
      have hn4 : wp ≠ 4 := mt (hEq 4 (by omega)).mpr h4
      have hn6 : wp ≠ 6 := mt (hEq 6 (by omega)).mpr hc
      have h0 : hxsWpMul12 wp = 0 := by unfold hxsWpMul12; simp [hn1, hn2, hn3, hn4, hn6]
      rw [h0] at hQ; exact hQ

private def hxsArcBox (s : HxsSpecModel) (q : Nat) : Nat → HxsBox3Model
  | 0 => { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1 }
  | 1 => hxsBoxInit (hxsHelixPt s q 0 s.radius 0 1) (hxsBasisMul12 q 0) 1
  | 2 => hxsBoxStep (hxsBoxInit (hxsHelixPt s q 0 s.radius 0 1) (hxsBasisMul12 q 0) 1)
    (hxsHelixPt s q 1 s.radius 0 1) (hxsBasisMul12 q 1)
  | 3 => hxsBoxStep (hxsBoxStep (hxsBoxInit (hxsHelixPt s q 0 s.radius 0 1) (hxsBasisMul12 q 0) 1)
    (hxsHelixPt s q 1 s.radius 0 1) (hxsBasisMul12 q 1))
    (hxsHelixPt s q 2 s.radius 0 1) (hxsBasisMul12 q 2)
  | _ => hxsBoxStep (hxsBoxStep (hxsBoxStep (hxsBoxInit (hxsHelixPt s q 0 s.radius 0 1)
    (hxsBasisMul12 q 0) 1)
    (hxsHelixPt s q 1 s.radius 0 1) (hxsBasisMul12 q 1))
    (hxsHelixPt s q 2 s.radius 0 1) (hxsBasisMul12 q 2))
    (hxsHelixPt s q 3 s.radius 0 1) (hxsBasisMul12 q 3)

private def hxsArcBoxMem (outPtr : BitVec 64) (s : HxsSpecModel) (q : Nat) :
  Nat → Mem 64 → Prop
  | 0 => HxsWord64Slots (outPtr + 128#64) 6
  | k => HxsBox3BoundsAt (outPtr + 128#64) (hxsArcBox s q k)

private def hxsArcLoopMem (outPtr : BitVec 64) (s : HxsSpecModel) (q : Nat)
  (R : Mem 64 → Prop) : Nat → Mem 64 → Prop
  | 0 =>
    HxsWord64Slots outPtr 4 ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
    HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
    hxsArcBoxMem outPtr s q 0 ⋆ R
  | 1 =>
    HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
    HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
    hxsArcBoxMem outPtr s q 1 ⋆ R
  | 2 =>
    HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
    HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
    hxsArcBoxMem outPtr s q 2 ⋆ R
  | 3 =>
    HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 64#64) (hxsHelixPt s q 2 s.radius 0 1) ⋆
    HxsWord64Slots (outPtr + 96#64) 4 ⋆
    hxsArcBoxMem outPtr s q 3 ⋆ R
  | _ =>
    HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 64#64) (hxsHelixPt s q 2 s.radius 0 1) ⋆
    HxsCtrlPtAt (outPtr + 96#64) (hxsHelixPt s q 3 s.radius 0 1) ⋆
    hxsArcBoxMem outPtr s q 4 ⋆ R

private theorem hxs_arc_profPt_valid {s : HxsSpecModel} (hs : HxsSpecValid s) :
  HxsProfPtValid s s.radius 0 1 := by
  rcases hs with ⟨_, hr1, hr2, _, _, _, _, _, hrm1, _, hrx1, _, _, hzh1, _, _⟩
  exact ⟨Or.inl rfl, by omega, by omega, by omega, by omega⟩

private theorem hxs_arc_pt_mul_in64 {s : HxsSpecModel} (hs : HxsSpecValid s) {q k : Nat}
  (hq : (q : Int) < s.nQuarters) (hk : k < 4) :
  let pt := hxsHelixPt s q k s.radius 0 1
  let m := hxsBasisMul12 q k
  hxsInI64 (pt.wx * m) ∧ hxsInI64 (pt.wy * m) ∧ hxsInI64 (pt.wz * m) := by
  have hpb := hxs_helixPt_inI64 hs hq hk (hxs_arc_profPt_valid hs)
  have hm : -4 ≤ hxsBasisMul12 q k ∧ hxsBasisMul12 q k ≤ 4 := by
    by_cases hev : (q % 2 == 0) = true
    · dsimp only [hxsBasisMul12]; simp only [hev, ↓reduceIte]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      dsimp only [hxsBasisMul12]; simp only [hodd, ↓reduceIte, Bool.false_eq_true]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  exact ⟨hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.1 hm) (by decide),
    hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.2.1 hm) (by decide),
    hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.2.2 hm) (by decide)⟩

/-- 7. **[EXPORT 2]** `brep_hxs_gen_helix_quarter_arc`: exact degree-3 rational helical
quarter-arc. -/
public theorem hxs_gen_helix_quarter_arc_wp (Γ : Env)
  (hSpecV : Γ.Has "brep_hxs_spec_valid" hxsSpecValidSpec)
  (hHelixPt : Γ.Has "brep_hxs_helix_pt" hxsHelixPtSpec)
  (hMul12 : Γ.Has "brep_hxs_basis_mul12" hxsBasisMul12Spec)
  (hAabb : Γ.Has "brep_hxs_aabb_update" hxsAabbUpdateSpec) :
  ∀ xs m Q X, hxsGenHelixQuarterArcSpec xs m Q X →
    Func.wp Γ brep_hxs_gen_helix_quarter_arc.body xs m Q X := by
  dsimp only [brep_hxs_gen_helix_quarter_arc, hxsGenHelixQuarterArcSpec]
  rintro ⟨sPtr, qBv, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ3⟩ | ⟨s, R, hSNe, hONe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_gen_helix_quarter_arc_body]
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · dsimp only at hSNe hONe hMem hRo hQ
    have hHold : HxsHoldPost (∀ rc m',
      (rc = 1#64 ↔ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters)) →
      (rc = 1#64 → (HxsQuarterArcAt outPtr (hxsGenQuarterArc s qBv.toNat) ⋆ R) m') →
      (rc ≠ 1#64 → (HxsWord64Slots outPtr 26 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hSpecM := hxs_frame_spec hMem hRo
    dsimp only [Func.wp, brep_hxs_gen_helix_quarter_arc_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSpecV
        dsimp only [vals, Arg.val, hxsSpecValidSpec]
        right; refine ⟨s, hSNe, hSpecM, fun rc hIff => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNot : ¬ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters) :=
              fun h => hc (hIff.mpr h.1)
            exact hHold.val 3#64 m (hxs_fail3_iff hNot)
              (fun h => absurd h (by decide)) (fun _ => hMem)
          · ftactic =>
            have hOk : HxsSpecValid s := hIff.mp hc
            clear hc hIff
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 hSpecM.2.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              · ftactic =>
                have hnqPos : 0 ≤ s.nQuarters ∧ s.nQuarters ≤ 128 := by
                 rcases hOk with ⟨_, _, _, _, _, h1, h2, _⟩; omega
                have heq : (s.nQuarters.toNat : Int) = s.nQuarters :=
                 Int.toNat_of_nonneg hnqPos.1
                have hnqToNat : (BitVec.ofInt 64 s.nQuarters).toNat = s.nQuarters.toNat := by
                 conv => lhs; arg 1; rw [← heq]
                 rw [hxs_bv64_ofInt_ofNat, hxs_bv64_ofNat_toNat (by omega)]
                rw [hnqToNat] at hc
                exact hHold.val 3#64 m
                 (hxs_fail3_iff fun h => by
                  have hlt : (qBv.toNat : Int) < s.nQuarters := h.2
                  have hge : s.nQuarters.toNat ≤ qBv.toNat := by omega
                  omega)
                 (fun h => absurd h (by decide)) (fun _ => hMem)
              · ftactic =>
                have hnqPos : 0 ≤ s.nQuarters ∧ s.nQuarters ≤ 128 := by
                 rcases hOk with ⟨_, _, _, _, _, h1, h2, _⟩; omega
                have heq : (s.nQuarters.toNat : Int) = s.nQuarters :=
                 Int.toNat_of_nonneg hnqPos.1
                have hnqToNat : (BitVec.ofInt 64 s.nQuarters).toNat = s.nQuarters.toNat := by
                 conv => lhs; arg 1; rw [← heq]
                 rw [hxs_bv64_ofInt_ofNat, hxs_bv64_ofNat_toNat (by omega)]
                rw [hnqToNat] at hc
                have hqLt : (qBv.toNat : Int) < s.nQuarters := by omega
                let q := qBv.toNat
                have hqEq : qBv = BitVec.ofNat 64 q :=
                 BitVec.eq_of_toNat_eq (by rw [hxs_bv64_ofNat_toNat qBv.isLt])
                have hSplit : ((HxsWord64Slots outPtr 4 ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
                 HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
                 HxsWord64Slots (outPtr + 128#64) 6 ⋆
                 HxsWord64Slots (outPtr + 176#64) 4) ⋆ R) m := by
                 rw [show (26 : Nat) = 4 + (4 + (4 + (4 + (6 + 4)))) from rfl] at hMem
                 simp only [hxs_word64Slots_split,
                  show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
                  show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl,
                  BitVec.add_assoc] at hMem
                 have h1 : (32#64 : BitVec 64) + 32#64 = 64#64 := rfl
                 have h2 : (32#64 : BitVec 64) + 64#64 = 96#64 := rfl
                 have h3 : (32#64 : BitVec 64) + 96#64 = 128#64 := rfl
                 have h5 : (32#64 : BitVec 64) + (32#64 + (32#64 + (32#64 + 48#64))) =
                  176#64 := rfl
                 rw [h1, h2, h3, h5] at hMem; fperm hMem
                let RTail : Mem 64 → Prop := HxsWord64Slots (outPtr + 176#64) 4 ⋆ R
                have hRoTail : ∀ mT, RTail mT → HxsSpecRoAt sPtr s mT := fun mT hmT =>
                 hxs_frame_spec hmT hRo
                have hInitMem : hxsArcLoopMem outPtr s q RTail 0 m := by
                 change (HxsWord64Slots outPtr 4 ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
                  HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
                  hxsArcBoxMem outPtr s q 0 ⋆ RTail) m
                 simp only [hxsArcBoxMem, RTail]; fperm hSplit
                clear hSplit hMem
                floop_inv
                 (inv := fun (kBv, ()) ml =>
                  kBv.toNat ≤ 4 ∧ hxsArcLoopMem outPtr s q RTail kBv.toNat ml)
                 (μ := fun (kBv, ()) => 4 - kBv.toNat)
                · fjump; exact ⟨by decide, hInitMem⟩
                rename_i ml hIH hKLe hLoopM
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                   have hkLt : kBv.toNat < 4 := by
                    change kBv.toNat < (4#64 : BitVec 64).toNat at hc
                    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl; omega
                   have hPrep : ∃ (kn : Nat) (hk : kn < 4) (slotPtr : BitVec 64)
                    (Rrest : Mem 64 → Prop),
                    kBv = BitVec.ofNat 64 kn ∧
                    outPtr + kBv * 32#64 = slotPtr ∧
                    (HxsWord64Slots slotPtr 4 ⋆
                     (hxsArcBoxMem outPtr s q kn ⋆ Rrest)) ml ∧
                    (∀ mR, Rrest mR → HxsSpecRoAt sPtr s mR) ∧
                    (∀ m3,
                     (HxsCtrlPtAt slotPtr (hxsHelixPt s q kn s.radius 0 1) ⋆
                      hxsArcBoxMem outPtr s q (kn + 1) ⋆ Rrest) m3 →
                     hxsArcLoopMem outPtr s q RTail (kn + 1) m3) := by
                    have hKCases : kBv.toNat = 0 ∨ kBv.toNat = 1 ∨ kBv.toNat = 2 ∨
                     kBv.toNat = 3 := by omega
                    rcases hKCases with hk0 | hk1 | hk2 | hk3
                    · rw [hk0] at hLoopM; simp only [hxsArcLoopMem] at hLoopM
                      exact ⟨0, by omega, outPtr,
                       HxsWord64Slots (outPtr + 32#64) 4 ⋆ HxsWord64Slots (outPtr + 64#64) 4 ⋆
                       HxsWord64Slots (outPtr + 96#64) 4 ⋆ RTail,
                       BitVec.eq_of_toNat_eq hk0,
                       by rw [BitVec.eq_of_toNat_eq (x := kBv) (y := 0#64) hk0]; simp,
                       by fperm hLoopM,
                       fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                       fun m3 h3 => by simp only [hxsArcLoopMem]; fperm h3⟩
                    · rw [hk1] at hLoopM; simp only [hxsArcLoopMem] at hLoopM
                      exact ⟨1, by omega, outPtr + 32#64,
                       HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
                       HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
                         RTail,
                       BitVec.eq_of_toNat_eq hk1,
                       by rw [BitVec.eq_of_toNat_eq (x := kBv) (y := 1#64) hk1]; simp,
                       by fperm hLoopM,
                       fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                       fun m3 h3 => by simp only [hxsArcLoopMem]; fperm h3⟩
                    · rw [hk2] at hLoopM; simp only [hxsArcLoopMem] at hLoopM
                      exact ⟨2, by omega, outPtr + 64#64,
                       HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
                       HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
                       HxsWord64Slots (outPtr + 96#64) 4 ⋆ RTail,
                       BitVec.eq_of_toNat_eq hk2,
                       by rw [BitVec.eq_of_toNat_eq (x := kBv) (y := 2#64) hk2]; simp,
                       by fperm hLoopM,
                       fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                       fun m3 h3 => by simp only [hxsArcLoopMem]; fperm h3⟩
                    · rw [hk3] at hLoopM; simp only [hxsArcLoopMem] at hLoopM
                      exact ⟨3, by omega, outPtr + 96#64,
                       HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
                       HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
                       HxsCtrlPtAt (outPtr + 64#64) (hxsHelixPt s q 2 s.radius 0 1) ⋆ RTail,
                       BitVec.eq_of_toNat_eq hk3,
                       by rw [BitVec.eq_of_toNat_eq (x := kBv) (y := 3#64) hk3]; simp,
                       by fperm hLoopM,
                       fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                       fun m3 h3 => by simp only [hxsArcLoopMem]; fperm h3⟩
                   obtain ⟨kn, hk, slotPtr, Rrest, hEqK, hAddr, hSl, hRoR, hClose⟩ := hPrep
                   subst hEqK; subst hAddr
                   have hSpMl := hxs_frame_spec (fperm% hSl : (_ ⋆ Rrest) _) hRoR
                   obtain ⟨w0, w1, w2, w3, hCs⟩ := hxs_word64Slots_unpack4 hSl
                   sym =>
                    fsteps_nogrp; ftactic => apply hxs_wp_load64 hSpMl.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic =>
                     rename_i mSeed hmSeed
                     apply wp_call_of_spec; apply hHelixPt
                     dsimp only [vals, Arg.val, hxsHelixPtSpec]
                     refine ⟨s, q, kn, s.radius, 0, 1,
                      hxsArcBoxMem outPtr s q kn ⋆ Rrest,
                      hqEq, rfl, hOk, hqLt, hk, hxs_arc_profPt_valid hOk, ?_,
                      fun mR hmR => hxs_frame_spec hmR hRoR,
                      fun m2 hAfterPt => ?_⟩
                     · have hC4 : ((cell64 (outPtr + BitVec.ofNat 64 kn * 32#64)
                       (BitVec.ofInt 64 s.radius) ⋆
                       cell64 (outPtr + BitVec.ofNat 64 kn * 32#64 + 8#64)
                        (BitVec.ofInt 64 0) ⋆
                       cell64 (outPtr + BitVec.ofNat 64 kn * 32#64 + 16#64)
                        (BitVec.ofInt 64 0) ⋆
                       cell64 (outPtr + BitVec.ofNat 64 kn * 32#64 + 24#64)
                        (BitVec.ofInt 64 1)) ⋆
                       (hxsArcBoxMem outPtr s q kn ⋆ Rrest)) mSeed := by
                         fperm hmSeed
                       exact hxs_sep_weaken_l hC4 fun m0 hm0 =>
                        ⟨hSpMl.2.1, by dsimp only; unfold hxsInI64; omega,
                         by dsimp only; unfold hxsInI64; omega,
                         by dsimp only; unfold hxsInI64; omega, hm0⟩
                     · sym =>
                       fsteps_nogrp
                       ftactic =>
                        apply wp_call_of_spec; apply hMul12
                        dsimp only [vals, Arg.val, hxsBasisMul12Spec]
                        refine ⟨q, kn, by rw [hqEq]; exact hxs_bv64_and1 q, rfl, hk, ?_⟩
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          apply wp_join_state (α := Unit)
                           (proj := fun _ => (if kn = 0 then 1#64 else 0#64, ()))
                           (Inv := fun _ m' => m2 = m')
                          · rintro _ _ _ rfl
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              apply wp_call_of_spec; apply hAabb
                              dsimp only [vals, Arg.val, hxsAabbUpdateSpec]
                              have hMbd := hxs_arc_pt_mul_in64 hOk hqLt hk
                              refine ⟨hxsHelixPt s q kn s.radius 0 1,
                               hxsBasisMul12 q kn,
                               HxsCtrlPtAt (outPtr + BitVec.ofNat 64 kn * 32#64)
                                (hxsHelixPt s q kn s.radius 0 1) ⋆ Rrest,
                               rfl, hMbd.1, hMbd.2.1, hMbd.2.2,
                               fun mR hmR => hxs_frame_ctrlPt
                                (fperm% hmR : (Rrest ⋆ HxsCtrlPtAt _ _) mR)
                                (fun _ hpt => hxs_ctrlPtAt_to_ro hpt), ?_⟩
                              match kn, hk with
                              | 0, _ =>
                               left
                               refine ⟨by decide, by
                                 simp only [hxsArcBoxMem] at hAfterPt; fperm hAfterPt,
                                 fun m3 hBox3 => ?_⟩
                               sym =>
                                fsteps_nogrp
                                · ftactic => decide
                                · ftactic =>
                                  exact hClose m3 (by
                                    simp only [hxsArcBoxMem, hxsArcBox]; fperm hBox3)
                              | 1, _ =>
                               right
                               refine ⟨hxsArcBox s q 1, rfl, by
                                 simp only [hxsArcBoxMem] at hAfterPt; fperm hAfterPt,
                                 fun m3 hBox3 => ?_⟩
                               sym =>
                                fsteps_nogrp
                                · ftactic => decide
                                · ftactic =>
                                  exact hClose m3 (by
                                    simp only [hxsArcBoxMem, hxsArcBox]; fperm hBox3)
                              | 2, _ =>
                               right
                               refine ⟨hxsArcBox s q 2, rfl, by
                                 simp only [hxsArcBoxMem] at hAfterPt; fperm hAfterPt,
                                 fun m3 hBox3 => ?_⟩
                               sym =>
                                fsteps_nogrp
                                · ftactic => decide
                                · ftactic =>
                                  exact hClose m3 (by
                                    simp only [hxsArcBoxMem, hxsArcBox]; fperm hBox3)
                              | 3, _ =>
                               right
                               refine ⟨hxsArcBox s q 3, rfl, by
                                 simp only [hxsArcBoxMem] at hAfterPt; fperm hAfterPt,
                                 fun m3 hBox3 => ?_⟩
                               sym =>
                                fsteps_nogrp
                                · ftactic => decide
                                · ftactic =>
                                  exact hClose m3 (by
                                    simp only [hxsArcBoxMem, hxsArcBox]; fperm hBox3)
                          · intro Jf hJf
                            have hJf' := hJf () m2 rfl
                            clear hOk hSpMl hCs hAfterPt hRo hRoTail hRoR hClose hIH hLoopM hSpecM
                              hHold
                            have hK0 : kn = 0 ∨ kn = 1 ∨ kn = 2 ∨ kn = 3 := by omega
                            rcases hK0 with rfl | rfl | rfl | rfl <;>
                             (sym => fsteps_nogrp; ftactic => simpa using hJf')
                 · ftactic =>
                   have hk4 : kBv.toNat = 4 := by
                    change ¬ kBv.toNat < (4#64 : BitVec 64).toNat at hc
                    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl; omega
                   rw [hk4] at hLoopM;
                    simp only [hxsArcLoopMem, hxsArcBoxMem, hxsArcBox, RTail] at hLoopM
                   obtain ⟨w0, w1, w2, w3, hTail⟩ := hxs_word64Slots_unpack4
                    (fperm% hLoopM : (HxsWord64Slots (outPtr + 176#64) 4 ⋆ _) _)
                   have hSpEnd := hxs_frame_spec (fperm% hTail : (_ ⋆ R) _) hRo
                   sym =>
                    fsteps_nogrp;
                     ftactic =>
                     apply hxs_wp_load64 hSpEnd.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    fsteps_nogrp
                    ftactic =>
                     rename_i hm1
                     have hSp1 := hxs_frame_spec (fperm% hm1 : (_ ⋆ R) _) hRo
                     apply hxs_wp_load64 hSp1.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic =>
                     rename_i hm2
                     have hSp2 := hxs_frame_spec (fperm% hm2 : (_ ⋆ R) _) hRo
                     apply hxs_wp_load64 hSp2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic =>
                     rename_i m3 hm3
                     have hOut : (HxsQuarterArcAt outPtr
                      (hxsGenQuarterArc s q) ⋆ R) m3 := by
                      have hBoxEq : (hxsGenQuarterArc s q).aabb =
                       { (hxsBoxStep (hxsBoxStep (hxsBoxStep
                        (hxsBoxInit (hxsHelixPt s q 0 s.radius 0 1)
                         (hxsBasisMul12 q 0) 1)
                        (hxsHelixPt s q 1 s.radius 0 1)
                         (hxsBasisMul12 q 1))
                        (hxsHelixPt s q 2 s.radius 0 1)
                         (hxsBasisMul12 q 2))
                        (hxsHelixPt s q 3 s.radius 0 1)
                         (hxsBasisMul12 q 3)) with
                        scaleDen := 48 * s.frame.frameScale } := rfl
                      have hC3' : ((HxsArrayAt 32 HxsCtrlPtAt outPtr
                       (hxsGenQuarterArc s q).pts ⋆
                       HxsBox3At (outPtr + 128#64)
                        (hxsGenQuarterArc s q).aabb ⋆
                       cell64 (outPtr + 184#64) (BitVec.ofInt 64 (q : Int)) ⋆
                       cell64 (outPtr + 192#64)
                        (BitVec.ofInt 64 ((q : Int) * s.pitch)) ⋆
                       cell64 (outPtr + 200#64)
                        (BitVec.ofInt 64 (((q : Int) + 1) * s.pitch))) ⋆ R) m3 := by
                       have hSdIn : hxsInI64 (48 * s.frame.frameScale) := by
                        have := hOk.1.1; have := hOk.1.2.1; unfold hxsInI64; omega
                       rw [show outPtr + 176#64 + 8#64 = outPtr + 184#64 by
                        rw [BitVec.add_assoc]; rfl,
                        show outPtr + 176#64 + 16#64 = outPtr + 192#64 by
                         rw [BitVec.add_assoc]; rfl,
                        show outPtr + 176#64 + 24#64 = outPtr + 200#64 by
                         rw [BitVec.add_assoc]; rfl,
                        show (48#64 : BitVec 64) * BitVec.ofInt 64 s.frame.frameScale =
                         BitVec.ofInt 64 (48 * s.frame.frameScale) by
                         rw [show (48#64 : BitVec 64) = BitVec.ofInt 64 48 from rfl,
                          hxs_bv64_ofInt_mul],
                        hqEq, ← hxs_bv64_ofInt_ofNat q,
                        show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
                        hxs_bv64_ofInt_add, hxs_bv64_ofInt_mul,
                        hxs_bv64_ofInt_mul] at hm3
                       have hB0 : ((HxsBox3BoundsAt (outPtr + 128#64)
                        (hxsGenQuarterArc s q).aabb ⋆
                        cell64 (outPtr + 128#64 + 48#64)
                         (BitVec.ofInt 64 (48 * s.frame.frameScale))) ⋆
                        (HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 64#64) (hxsHelixPt s q 2 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 96#64) (hxsHelixPt s q 3 s.radius 0 1) ⋆
                         cell64 (outPtr + 184#64) (BitVec.ofInt 64 (q : Int)) ⋆
                         cell64 (outPtr + 192#64)
                          (BitVec.ofInt 64 ((q : Int) * s.pitch)) ⋆
                         cell64 (outPtr + 200#64)
                          (BitVec.ofInt 64 (((q : Int) + 1) * s.pitch)) ⋆ R))
                        m3 := by
                        rw [show outPtr + 128#64 + 48#64 = outPtr + 176#64 by
                         rw [BitVec.add_assoc]; rfl, hBoxEq]
                        fperm [HxsBox3BoundsAt] hm3
                       have hBoxAt : (HxsBox3At (outPtr + 128#64)
                        (hxsGenQuarterArc s q).aabb ⋆
                        (HxsCtrlPtAt outPtr (hxsHelixPt s q 0 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 32#64) (hxsHelixPt s q 1 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 64#64) (hxsHelixPt s q 2 s.radius 0 1) ⋆
                         HxsCtrlPtAt (outPtr + 96#64) (hxsHelixPt s q 3 s.radius 0 1) ⋆
                         cell64 (outPtr + 184#64) (BitVec.ofInt 64 (q : Int)) ⋆
                         cell64 (outPtr + 192#64)
                          (BitVec.ofInt 64 ((q : Int) * s.pitch)) ⋆
                         cell64 (outPtr + 200#64)
                          (BitVec.ofInt 64 (((q : Int) + 1) * s.pitch)) ⋆ R))
                        m3 :=
                        hxs_sep_weaken_l hB0 fun m0 hm0 => ⟨hSdIn, hm0⟩
                       simp only [hxsGenQuarterArc, HxsArrayAt, BitVec.add_assoc,
                        show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
                        show (64#64 : BitVec 64) + 32#64 = 96#64 from rfl]
                       fperm hBoxAt
                      refine hxs_sep_weaken_l hC3' fun m0 hm0 => ?_
                      rcases hOk with ⟨_, _, _, hp1, hp2, hnq1, hnq2, _⟩
                      have hzs := hxs_in_range_prod (a := (q : Int)) (b := s.pitch)
                       (A := 128) (B := 16384) (by omega) (by omega)
                      have hze := hxs_in_range_prod (a := (q : Int) + 1) (b := s.pitch)
                       (A := 129) (B := 16384) (by omega) (by omega)
                      exact ⟨rfl, by change hxsInI64 (q : Int); unfold hxsInI64; omega,
                       hxs_in64_of_bound hzs (by decide),
                       hxs_in64_of_bound hze (by decide), hm0⟩
                     exact hHold.val 1#64 m3 ⟨fun _ => ⟨hOk, hqLt⟩, fun _ => rfl⟩
                      (fun _ => hOut) (fun h => absurd rfl h)

#assert_std3 hxs_wp_load64
#assert_std3 hxs_wp_store64
#assert_std3 hxs_wp_store64_arg
#assert_std3 hxs_bv64_ofInt_toInt
#assert_std3 hxs_bv64_ofNat_toNat
#assert_std3 hxs_bv64_ofInt_mul
#assert_std3 hxs_bv64_ofInt_add
#assert_std3 hxs_bv64_ofInt_sub
#assert_std3 hxs_bv64_ofInt_neg
#assert_std3 hxs_bv64_ofInt_ofNat
#assert_std3 hxs_bv64_ofInt_eq_iff
#assert_std3 hxs_bv64_slt_iff
#assert_std3 hxs_bv64_slt_false_iff
#assert_std3 hxs_bv64_sle_iff
#assert_std3 hxs_bv64_sle_false_iff
#assert_std3 hxs_bv64_slt_imm_iff
#assert_std3 hxs_bv64_slt_imm_false
#assert_std3 hxs_bv64_imm_slt_iff
#assert_std3 hxs_bv64_imm_slt_false
#assert_std3 hxs_bv64_shift_le_iff
#assert_std3 hxs_bv64_shift_ok
#assert_std3 hxs_bv64_shift_fail
#assert_std3 hxs_in64_of_bound
#assert_std3 hxs_in_range_prod
#assert_std3 hxs_bv64_dot3_eq_iff
#assert_std3 hxs_fail3_iff
#assert_std3 hxs_fail6_iff
#assert_std3 hxs_sep_ex_l
#assert_std3 hxs_sep_weaken_l
#assert_std3 hxs_word64Slots_split
#assert_std3 hxs_word64Slots_unpack4
#assert_std3 hxs_word64Slots_unpack6
#assert_std3 hxs_frame_spec
#assert_std3 hxs_frame_ctrlPt
#assert_std3 hxs_ctrlPtAt_to_ro
#assert_std3 hxs_helixPt_inI64
#assert_std3 hxs_check_frame_wp
#assert_std3 hxs_spec_valid_wp
#assert_std3 hxs_check_helix_params_wp
#assert_std3 hxs_helix_pt_wp
#assert_std3 hxs_aabb_update_wp
#assert_std3 hxs_basis_mul12_wp
#assert_std3 hxs_gen_helix_quarter_arc_wp
#assert_std3 hxs_check_prof_pt_wp
#assert_std3 hxs_wp_mul12_wp

end LeanQbe.T.Examples.BRep.Proofs
