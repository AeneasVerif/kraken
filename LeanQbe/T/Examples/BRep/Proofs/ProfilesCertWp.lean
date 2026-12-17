/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ProfilesCert
public import LeanQbe.T.Examples.BRep.Spec.ProfilesCert
public import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertMath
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
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.8 WP Proofs & Closed `QbeUnit` for Phase-2 `ProfilesCert`
  (`BRep/Proofs/ProfilesCertWp.lean`)

Complete `<= std3`, `0 sorry`, `0` externs, `0` `maxHeartbeats` overrides verification of all `9`
pure-GPR C0 functions in `BRep/Src/ProfilesCert.lean`:
* `brep_prof_basis3_bounded_wp` & `brep_prof_basis3_det_wp`
* `brep_prof_basis3_householder_ok_wp` & `brep_prof_basis3_restore_ok_wp`
* `brep_prof_check_arc2d_exact_wp`
* `brep_prof_check_revolve_bounds_wp`
* `brep_prof_check_mirror_det_flip_wp`
* `brep_toponame_edge_key_cmp_wp`
* `brep_toponame_check_edge_lineage_wp`
* Closed `brepProfilesCertEnv`, `brepProfilesCertSegCert`, `brepProfilesCertMod_ok`, and
  `brepProfilesCertUnit : QbeUnit` (dual-arch `Amd64` + `Arm64` `Realization byteSem`-ready!).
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
open LeanQbe.T.Examples.BRep.Src.ProfilesCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (bv32_zext64_toNat_m bv64_mul16_eq_prof
  bv64_mul32_bz bv64_mul8_eq_prof bv64_ofInt_add_bz bv64_ofInt_mul_bz bv64_ofInt_sub_bz
  bv64_or_eq_zero_iff_b3 bv_add1_toNat bv_ofNat_toNat_lt fail6_iff_prof filter_take_succ_len
  int_sq_nonneg wp_load32_m wp_load64_bz zext32_eq_iff_prof)

/-! ## 1. Private Load, BitVec & Range-Check Bridge Lemmas -/

private theorem nat_not_add_lt {a b : Nat} (h : a + b < b) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left b a) h

private theorem nat_lt_succ_of_le_ne {k i : Nat} (hlt : k < i + 1) (hne : k ≠ i) : k < i :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne

private theorem nat_sub_succ_lt {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)

private theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnl : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)

private theorem nat_eq_zero_or_one {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 :=
  match n with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | _ + 2 => absurd h (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

private theorem bv_add1_of_lt {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 :=
  bv_add1_toNat (Nat.lt_of_le_of_lt hi hn)

private theorem forall_lt_succ_iff {P : Nat → Prop} {n : Nat} :
    ((∀ k, k < n → P k) ∧ P n) ↔ ∀ k, k < n + 1 → P k := by
  constructor
  · rintro ⟨hp, hn⟩ k hk
    by_cases hkeq : k = n
    · subst hkeq; exact hn
    · exact hp k (nat_lt_succ_of_le_ne hk hkeq)
  · intro hall
    exact ⟨fun k hk => hall k (Nat.lt_succ_of_lt hk), hall n (Nat.lt_succ_self n)⟩

private theorem profInI64Range_of_bounds {v lo hi : Int}
    (h1 : lo ≤ v) (h2 : v ≤ hi) (hlo : -2 ^ 63 ≤ lo) (hhi : hi < 2 ^ 63) :
    profInI64Range v :=
  ⟨Int.le_trans hlo h1, Int.lt_of_le_of_lt h2 hhi⟩

private theorem bv64_ofInt_toInt_prof {v : Int} (hv : profInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (Int.le_trans (by decide) hv.1) (Int.lt_of_lt_of_le hv.2 (by decide))

private theorem bv64_ofInt_eq_iff_prof {a b : Int}
    (ha : profInI64Range a) (hb : profInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_prof ha, bv64_ofInt_toInt_prof hb] at hi
    exact hi
  · intro h; subst h; rfl

private theorem bv64_sle0_true_prof {v : Int} (hv : profInI64Range v)
    (h : (BitVec.ofInt 64 v).sle 0#64 = true) : v ≤ 0 := by
  rw [BitVec.sle_eq_decide] at h
  have hle : (BitVec.ofInt 64 v).toInt ≤ (0#64 : BitVec 64).toInt := of_decide_eq_true h
  rwa [bv64_ofInt_toInt_prof hv, show (0#64 : BitVec 64).toInt = 0 from rfl] at hle

private theorem bv64_sle0_false_prof {v : Int} (hv : profInI64Range v)
    (h : (BitVec.ofInt 64 v).sle 0#64 = false) : 0 < v := by
  rw [BitVec.sle_eq_decide] at h
  have hgt : ¬ (BitVec.ofInt 64 v).toInt ≤ (0#64 : BitVec 64).toInt := of_decide_eq_false h
  rw [bv64_ofInt_toInt_prof hv, show (0#64 : BitVec 64).toInt = 0 from rfl] at hgt
  exact Int.not_le.mp hgt

private theorem bv64_ofInt_toNat_int_prof {v : Int} (hv : profInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 : (BitVec.ofInt 64 v).toInt = v := bv64_ofInt_toInt_prof hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  have h264 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  split at h1
  · have h0 : 0 ≤ v := h1 ▸ Int.natCast_nonneg _
    simp only [h0, ↓reduceIte]; exact h1
  · rw [h264] at h1
    have hltI : ((BitVec.ofInt 64 v).toNat : Int) < 2 ^ 64 := h264 ▸ Int.ofNat_lt.mpr hlt
    have hneg : v < 0 := by
      rw [← h1]
      have := Int.sub_lt_sub_right hltI (2 ^ 64 : Int)
      rwa [Int.sub_self] at this
    simp only [Int.not_le.mpr hneg, ↓reduceIte]
    calc ((BitVec.ofInt 64 v).toNat : Int)
        = ((BitVec.ofInt 64 v).toNat : Int) - 2 ^ 64 + 2 ^ 64 := (Int.sub_add_cancel _ _).symm
      _ = v + 2 ^ 64 := by rw [h1]

private theorem bv64_toNat_le_iff_prof {v : Int} (hv : profInI64Range v)
    {B : Nat} (hB : B < 2 ^ 62) :
    (BitVec.ofInt 64 v).toNat ≤ B ↔ (0 ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_prof hv
  unfold profInI64Range at hv
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte] at h
    rw [← Int.ofNat_le, h]
    exact ⟨fun hle => ⟨h0, hle⟩, fun h' => h'.2⟩
  · simp only [h0, ↓reduceIte] at h
    constructor
    · intro hle
      have hleI : ((BitVec.ofInt 64 v).toNat : Int) ≤ (B : Int) := Int.ofNat_le.mpr hle
      rw [h] at hleI
      have hge : (2 ^ 63 : Int) ≤ v + 2 ^ 64 :=
        Int.le_trans (by decide) (Int.add_le_add_right hv.1 (2 ^ 64 : Int))
      have h263 : ((2 ^ 63 : Nat) : Int) = 2 ^ 63 := by decide
      have hlt : (B : Int) < 2 ^ 63 := h263 ▸ Int.ofNat_lt.mpr (Nat.lt_trans hB (by decide))
      exact absurd (Int.le_trans hge hleI) (Int.not_le.mpr hlt)
    · intro h'; exact absurd h'.1 h0

private theorem bv64_shift_le_iff_prof {v : Int} (hv : profInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_prof hv
  unfold profInI64Range at hv
  have h263 : ((2 ^ 63 : Nat) : Int) = 2 ^ 63 := by decide
  have h264 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte] at h
    have hn63 : (BitVec.ofInt 64 v).toNat < 2 ^ 63 := by
      have : ((BitVec.ofInt 64 v).toNat : Int) < (2 ^ 63 : Nat) := by
        rw [h, h263]; exact hv.2
      exact Int.ofNat_lt.mp this
    have hlt : (BitVec.ofInt 64 v).toNat + B < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add hn63 hB) (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.two_mul, Nat.add_le_add_iff_right, ← Int.ofNat_le, h]
    exact ⟨fun hle => ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) h0, hle⟩,
      fun hb => hb.2⟩
  · simp only [h0, ↓reduceIte] at h
    have hneg : v < 0 := Int.not_le.mp h0
    have hvleB : v ≤ (B : Int) := Int.le_trans (Int.le_of_lt hneg) (Int.natCast_nonneg B)
    have hsumI : (((BitVec.ofInt 64 v).toNat + B : Nat) : Int) = v + 2 ^ 64 + (B : Int) := by
      rw [Int.natCast_add, h]
    by_cases hb : -(B : Int) ≤ v
    · have hge264 : 2 ^ 64 ≤ (BitVec.ofInt 64 v).toNat + B := by
        apply Int.ofNat_le.mp
        rw [h264, hsumI]
        have hvb : 0 ≤ v + (B : Int) := by
          have := Int.add_le_add_right hb (B : Int)
          rwa [Int.add_left_neg] at this
        have := Int.add_le_add_left hvb (2 ^ 64 : Int)
        rw [Int.add_zero, Int.add_comm] at this
        rwa [Int.add_right_comm]
      have hsubLtB : (BitVec.ofInt 64 v).toNat + B - 2 ^ 64 < B := by
        have hltB264 : (BitVec.ofInt 64 v).toNat + B < 2 ^ 64 + B := by
          apply Int.ofNat_lt.mp
          rw [hsumI, Int.natCast_add, h264]
          have := Int.add_lt_add_right hneg ((2 ^ 64 : Int) + (B : Int))
          rw [Int.zero_add] at this
          rwa [Int.add_assoc]
        exact Nat.sub_lt_left_of_lt_add hge264 hltB264
      have hsubLt64 : (BitVec.ofInt 64 v).toNat + B - 2 ^ 64 < 2 ^ 64 :=
        Nat.lt_trans hsubLtB (Nat.lt_trans hB (by decide))
      rw [Nat.mod_eq_sub_mod hge264, Nat.mod_eq_of_lt hsubLt64]
      have hle2B : (BitVec.ofInt 64 v).toNat + B - 2 ^ 64 ≤ 2 * B :=
        Nat.le_trans (Nat.le_of_lt hsubLtB) (by rw [Nat.two_mul]; exact Nat.le_add_right B B)
      exact ⟨fun _ => ⟨hb, hvleB⟩, fun _ => hle2B⟩
    · have hvltB : v < -(B : Int) := Int.not_le.mp hb
      have hlt264 : (BitVec.ofInt 64 v).toNat + B < 2 ^ 64 := by
        apply Int.ofNat_lt.mp
        rw [h264, hsumI]
        have hvb : v + (B : Int) < 0 := by
          have := Int.add_lt_add_right hvltB (B : Int)
          rwa [Int.add_left_neg] at this
        have := Int.add_lt_add_left hvb (2 ^ 64 : Int)
        rw [Int.add_zero, Int.add_comm] at this
        rwa [Int.add_right_comm]
      have hge63 : 2 ^ 63 ≤ (BitVec.ofInt 64 v).toNat := by
        apply Int.ofNat_le.mp
        rw [h263, h]
        exact Int.le_trans (by decide) (Int.add_le_add_right hv.1 (2 ^ 64 : Int))
      have h2Blt : 2 * B < 2 ^ 63 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hB (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hlt264]
      exact ⟨fun hle => absurd (Nat.le_trans hge63 (Nat.le_trans (Nat.le_add_right _ _) hle))
        (Nat.not_le_of_gt h2Blt), fun h' => absurd h'.1 hb⟩

private theorem bv64_shift_not_gt_4096 {v : Int} (hv : profInI64Range v)
    (h : ¬ BitVec.toNat (8192 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (4096 : BitVec 64)) % 2 ^ 64) :
    -profMirrorCoordBound ≤ v ∧ v ≤ profMirrorCoordBound := by
  have h4 : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have h8 : BitVec.toNat (8192 : BitVec 64) = 8192 := rfl
  rw [h4, h8] at h
  exact (bv64_shift_le_iff_prof hv (B := 4096) (by decide)).mp (Nat.le_of_not_lt h)

private theorem bv64_shift_gt_4096 {v : Int} (hv : profInI64Range v)
    (h : BitVec.toNat (8192 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (4096 : BitVec 64)) % 2 ^ 64) :
    ¬ (-profMirrorCoordBound ≤ v ∧ v ≤ profMirrorCoordBound) := by
  have h4 : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have h8 : BitVec.toNat (8192 : BitVec 64) = 8192 := rfl
  rw [h4, h8] at h
  intro hb
  exact Nat.not_lt_of_ge ((bv64_shift_le_iff_prof hv (B := 4096) (by decide)).mpr hb) h

private theorem bv64_shift_not_gt_1m {v : Int} (hv : profInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    -1048576 ≤ v ∧ v ≤ 1048576 := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_prof hv (B := 1048576) (by decide)).mp (Nat.le_of_not_lt h)

private theorem bv64_shift_gt_1m {v : Int} (hv : profInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ (-1048576 ≤ v ∧ v ≤ 1048576) := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  intro hb
  exact Nat.not_lt_of_ge ((bv64_shift_le_iff_prof hv (B := 1048576) (by decide)).mpr hb) h

private theorem bv64_sub_eq_zero_iff_prof (a b : BitVec 64) :
    a - b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

private theorem bv64_ofInt_eq_zero_iff_prof {v : Int} (hv : profInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]
  exact bv64_ofInt_eq_iff_prof hv ⟨by decide, by decide⟩

private theorem bv64_ofInt_sub_or_zero_iff_prof {r0 r1 z0 z1 : Int}
    (hr0 : profInI64Range r0) (hr1 : profInI64Range r1)
    (hz0 : profInI64Range z0) (hz1 : profInI64Range z1) :
    ((BitVec.ofInt 64 r0 - BitVec.ofInt 64 r1) |||
      (BitVec.ofInt 64 z0 - BitVec.ofInt 64 z1)) = 0#64 ↔ (r0 = r1 ∧ z0 = z1) := by
  rw [bv64_or_eq_zero_iff_b3, bv64_sub_eq_zero_iff_prof, bv64_sub_eq_zero_iff_prof,
    bv64_ofInt_eq_iff_prof hr0 hr1, bv64_ofInt_eq_iff_prof hz0 hz1]

private theorem profBasis3Bounded_iff_coords (b : ProfBasis3) :
    profBasis3Bounded b ↔
      ∀ (i : Nat), i < 9 →
        -profMirrorCoordBound ≤ profBasis3Coord b i ∧
        profBasis3Coord b i ≤ profMirrorCoordBound := by
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10, h11⟩,
      ⟨h12, h13, h14, h15, h16, h17⟩⟩ i hi
    match i with
    | 0 => exact ⟨h0, h1⟩
    | 1 => exact ⟨h2, h3⟩
    | 2 => exact ⟨h4, h5⟩
    | 3 => exact ⟨h6, h7⟩
    | 4 => exact ⟨h8, h9⟩
    | 5 => exact ⟨h10, h11⟩
    | 6 => exact ⟨h12, h13⟩
    | 7 => exact ⟨h14, h15⟩
    | 8 => exact ⟨h16, h17⟩
    | _ + 9 => exact False.elim (nat_not_add_lt hi)
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
    exact ⟨⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩,
      ⟨h3.1, h3.2, h4.1, h4.2, h5.1, h5.2⟩,
      ⟨h6.1, h6.2, h7.1, h7.2, h8.1, h8.2⟩⟩

/-! ## 2. Helper WPs: `brep_prof_basis3_bounded_wp` & `brep_prof_basis3_det_wp` -/

public theorem brep_prof_basis3_bounded_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3BoundedSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_bounded.body xs m Q X := by
  dsimp [brep_prof_basis3_bounded]
  rintro ⟨bPtr, ⟨⟩⟩ m Q X ⟨b, hB, hQ⟩
  dsimp only [Func.wp, brep_prof_basis3_bounded_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ 9 ∧
          ∀ (k : Nat), k < i.toNat →
            -profMirrorCoordBound ≤ profBasis3Coord b k ∧
            profBasis3Coord b k ≤ profMirrorCoordBound)
        (μ := fun (i, ()) => 9 - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < 9 := by
                have hlt : i.toNat < (9 : BitVec 64).toNat := by assumption
                exact hlt
              have hi1Nat := bv_add1_of_lt hiLt (by decide)
              have ⟨hRng, hLd⟩ := hB i.toNat hiLt
              have hLd' : loadVal m i64 (bPtr + i * (8 : BitVec 64)) =
                  some (BitVec.ofInt 64 (profBasis3Coord b i.toNat)) := by
                rw [bv64_mul8_eq_prof]; exact hLd
              apply wp_load64_bz hLd'
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hNotBnd := bv64_shift_gt_4096 hRng (by assumption)
                    exact ⟨fun h01 => absurd h01 (by decide),
                      fun hAll => False.elim (hNotBnd
                        ((profBasis3Bounded_iff_coords b).mp hAll i.toNat hiLt))⟩
                · ftactic =>
                    change 9 - (i + 1#64).toNat < 9 - i.toNat
                    rw [hi1Nat]; exact nat_sub_succ_lt hiLt
                · ftactic =>
                    have hCur := bv64_shift_not_gt_4096 hRng (by assumption)
                    refine ⟨rfl, by change (i + 1#64).toNat ≤ 9; rw [hi1Nat]; exact hiLt,
                      fun k hk => ?_⟩
                    change k < (i + 1#64).toNat at hk
                    by_cases hkeq : k = i.toNat
                    · subst hkeq; exact hCur
                    · exact hPrev k (nat_lt_succ_of_le_ne (hi1Nat ▸ hk) hkeq)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi9 : i.toNat = 9 :=
                nat_eq_of_le_not_lt hiLe (by assumption : ¬ i.toNat < (9 : BitVec 64).toNat)
              exact ⟨fun _ => (profBasis3Bounded_iff_coords b).mpr fun k hk => hPrev k (hi9 ▸ hk),
                fun _ => rfl⟩

#assert_std3 brep_prof_basis3_bounded_wp

private theorem profBasis3_load_at {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (k : Nat) (hk : k < 9) :
    loadVal m i64 (p + BitVec.ofNat 64 k * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Coord b k)) := by
  have hk64 := bv_ofNat_toNat_lt (n := k) (Nat.lt_trans hk (by decide))
  rw [bv64_mul8_eq_prof, hk64]
  exact (hB k hk).2

public theorem brep_prof_basis3_det_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3DetSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_det.body xs m Q X := by
  dsimp [brep_prof_basis3_det]
  rintro ⟨bPtr, ⟨⟩⟩ m Q X ⟨b, hB, _, hQ⟩
  have l0 := profBasis3_load_at hB 0 (by decide)
  have l1 := profBasis3_load_at hB 1 (by decide)
  have l2 := profBasis3_load_at hB 2 (by decide)
  have l3 := profBasis3_load_at hB 3 (by decide)
  have l4 := profBasis3_load_at hB 4 (by decide)
  have l5 := profBasis3_load_at hB 5 (by decide)
  have l6 := profBasis3_load_at hB 6 (by decide)
  have l7 := profBasis3_load_at hB 7 (by decide)
  have l8 := profBasis3_load_at hB 8 (by decide)
  dsimp only [profBasis3Coord] at l0 l1 l2 l3 l4 l5 l6 l7 l8
  dsimp only [Func.wp, brep_prof_basis3_det_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l3; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l4; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l5; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l6; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l7; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz l8; sym => fsteps_nogrp; ftactic =>
  have hDet :
      BitVec.ofInt 64 b.u.x *
          (BitVec.ofInt 64 b.v.y * BitVec.ofInt 64 b.w.z -
            BitVec.ofInt 64 b.v.z * BitVec.ofInt 64 b.w.y) -
        BitVec.ofInt 64 b.u.y *
          (BitVec.ofInt 64 b.v.x * BitVec.ofInt 64 b.w.z -
            BitVec.ofInt 64 b.v.z * BitVec.ofInt 64 b.w.x) +
        BitVec.ofInt 64 b.u.z *
          (BitVec.ofInt 64 b.v.x * BitVec.ofInt 64 b.w.y -
            BitVec.ofInt 64 b.v.y * BitVec.ofInt 64 b.w.x) =
      BitVec.ofInt 64 (profBasis3Det b) := by
    unfold profBasis3Det
    simp only [bv64_ofInt_mul_bz, bv64_ofInt_sub_bz, bv64_ofInt_add_bz]
  simpa [hDet] using hQ

#assert_std3 brep_prof_basis3_det_wp

/-! ## 2b. Householder Reflection & Signed-Permutation Restoration Helper WPs -/

private theorem profBasis3_vec_bounded {b : ProfBasis3} (hb : profBasis3Bounded b)
    (k : Nat) (hk : k < 3) : profVec3Bounded (profBasis3Vec b k) := by
  match k with
  | 0 => exact hb.1
  | 1 => exact hb.2.1
  | 2 => exact hb.2.2
  | _ + 3 => exact False.elim (nat_not_add_lt hk)

private theorem profBasis3_vec_loads {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (k : BitVec 64) (hk : k.toNat < 3) :
    let off := k * (3 : BitVec 64)
    loadVal m i64 (p + off * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).x) ∧
    loadVal m i64 (p + (off + 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).y) ∧
    loadVal m i64 (p + (off + 2#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).z) := by
  dsimp only
  have h3k2 : 3 * k.toNat + 2 < 9 := by
    match hkv : k.toNat with
    | 0 | 1 | 2 => decide
    | _ + 3 => exact False.elim (nat_not_add_lt (hkv ▸ hk))
  have hoff : (k * (3 : BitVec 64)).toNat = 3 * k.toNat := by
    rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h3k2) (by decide))]
  have hoff1 : (k * (3 : BitVec 64) + 1#64).toNat = 3 * k.toNat + 1 := by
    rw [BitVec.toNat_add, hoff, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt h3k2) (by decide))]
  have hoff2 : (k * (3 : BitVec 64) + 2#64).toNat = 3 * k.toNat + 2 := by
    rw [BitVec.toNat_add, hoff, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h3k2 (by decide))]
  rw [bv64_mul8_eq_prof, bv64_mul8_eq_prof, bv64_mul8_eq_prof, hoff, hoff1, hoff2]
  have h0 := (hB (3 * k.toNat) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h3k2)).2
  have h1 := (hB (3 * k.toNat + 1) (Nat.lt_of_succ_lt h3k2)).2
  have h2 := (hB (3 * k.toNat + 2) h3k2).2
  match hkv : k.toNat with
  | 0 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | 1 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | 2 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | _ + 3 => exact False.elim (nat_not_add_lt (hkv ▸ hk))

private theorem bv64_householder_eq_iff (n2 nv ni vi ri : Int)
    (hlhs : profInI64Range (n2 * ri)) (hrhs : profInI64Range (n2 * vi - 2 * nv * ni)) :
    (BitVec.ofInt 64 n2 * BitVec.ofInt 64 ri =
      BitVec.ofInt 64 n2 * BitVec.ofInt 64 vi -
        (2#64 * BitVec.ofInt 64 nv) * BitVec.ofInt 64 ni) ↔
      n2 * ri = n2 * vi - 2 * nv * ni := by
  have h2 : (2#64 : BitVec 64) = BitVec.ofInt 64 2 := rfl
  rw [h2, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz, bv64_ofInt_mul_bz,
    bv64_ofInt_sub_bz, bv64_ofInt_eq_iff_prof hlhs hrhs]

private theorem profBasis3HouseholderEq_iff_vecs (n : ProfVec3) (inB rawB : ProfBasis3) :
    profBasis3HouseholderEq n inB rawB ↔
      ∀ (j : Nat), j < 3 →
        profVec3HouseholderEq n (profBasis3Vec inB j) (profBasis3Vec rawB j) := by
  constructor
  · rintro ⟨hu, hv, hw⟩ j hj
    match j with
    | 0 => exact hu
    | 1 => exact hv
    | 2 => exact hw
    | _ + 3 => exact False.elim (nat_not_add_lt hj)
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

public theorem brep_prof_basis3_householder_ok_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3HouseholderOkSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_householder_ok.body xs m Q X := by
  dsimp [brep_prof_basis3_householder_ok]
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨mc, hM, hnBnd, hInOk, hRawOk, hQ⟩
  rcases hM with ⟨_, _, _, _, _, lnx, lny, lnz, _, hInB, hRawB, _, _⟩
  dsimp only [Func.wp, brep_prof_basis3_householder_ok_body]
  apply wp_load64_bz lnx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lny; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lnz
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ 3 ∧
          ∀ (j : Nat), j < k.toNat →
            profVec3HouseholderEq mc.normal
              (profBasis3Vec mc.inBasis j) (profBasis3Vec mc.rawBasis j))
        (μ := fun (k, ()) => 3 - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rename_i ih hkLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < 3 := by
                have hlt : k.toNat < (3 : BitVec 64).toNat := by assumption
                exact hlt
              have hk1Nat := bv_add1_of_lt hkLt (by decide)
              have ⟨lvx, lvy, lvz⟩ := profBasis3_vec_loads hInB k hkLt
              have ⟨lrx, lry, lrz⟩ := profBasis3_vec_loads hRawB k hkLt
              let v := profBasis3Vec mc.inBasis k.toNat
              let r := profBasis3Vec mc.rawBasis k.toNat
              have hvBnd : profVec3Bounded v := profBasis3_vec_bounded hInOk k.toNat hkLt
              have hrBnd : profVec3Bounded r := profBasis3_vec_bounded hRawOk k.toNat hkLt
              have hTb := profHouseholder_terms_bounds hnBnd hvBnd hrBnd
              rcases hTb with ⟨_, hsrx, hsry, hsrz, hhsx, hhsy, hhsz⟩
              unfold profVec3Scale at hsrx hsry hsrz
              unfold profHouseholderScaled at hhsx hhsy hhsz
              dsimp only at hsrx hsry hsrz hhsx hhsy hhsz
              have hn2Eq :
                  BitVec.ofInt 64 mc.normal.x * BitVec.ofInt 64 mc.normal.x +
                    BitVec.ofInt 64 mc.normal.y * BitVec.ofInt 64 mc.normal.y +
                    BitVec.ofInt 64 mc.normal.z * BitVec.ofInt 64 mc.normal.z =
                    BitVec.ofInt 64 (profVec3NormSq mc.normal) := by
                unfold profVec3NormSq profVec3Dot
                simp only [bv64_ofInt_mul_bz, bv64_ofInt_add_bz]
              have hnvEq :
                  BitVec.ofInt 64 mc.normal.x * BitVec.ofInt 64 v.x +
                    BitVec.ofInt 64 mc.normal.y * BitVec.ofInt 64 v.y +
                    BitVec.ofInt 64 mc.normal.z * BitVec.ofInt 64 v.z =
                    BitVec.ofInt 64 (profVec3Dot mc.normal v) := by
                unfold profVec3Dot
                simp only [bv64_ofInt_mul_bz, bv64_ofInt_add_bz]
              apply wp_load64_bz lvx; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lvy; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lvz; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lrx; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lry; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lrz
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.x ≠
                        profVec3NormSq mc.normal * v.x -
                          2 * profVec3Dot mc.normal v * mc.normal.x := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.x v.x r.x
                        (profInI64Range_of_bounds hsrx.1 hsrx.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsx.1 hhsx.2 (by decide) (by decide))).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.x hvec))⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.y ≠
                        profVec3NormSq mc.normal * v.y -
                          2 * profVec3Dot mc.normal v * mc.normal.y := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.y v.y r.y
                        (profInI64Range_of_bounds hsry.1 hsry.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsy.1 hhsy.2 (by decide) (by decide))).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.y hvec))⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.z ≠
                        profVec3NormSq mc.normal * v.z -
                          2 * profVec3Dot mc.normal v * mc.normal.z := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.z v.z r.z
                        (profInI64Range_of_bounds hsrz.1 hsrz.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsz.1 hhsz.2 (by decide) (by decide))).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.z hvec))⟩
                · ftactic =>
                    change 3 - (k + 1#64).toNat < 3 - k.toNat
                    rw [hk1Nat]; exact nat_sub_succ_lt hkLt
                · ftactic =>
                    rename_i hEqX hEqY
                    have hx : profVec3NormSq mc.normal * r.x =
                        profVec3NormSq mc.normal * v.x -
                          2 * profVec3Dot mc.normal v * mc.normal.x := by
                      rw [hn2Eq, hnvEq] at hEqX
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.x v.x r.x
                        (profInI64Range_of_bounds hsrx.1 hsrx.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsx.1 hhsx.2 (by decide) (by decide))).mp hEqX
                    have hy : profVec3NormSq mc.normal * r.y =
                        profVec3NormSq mc.normal * v.y -
                          2 * profVec3Dot mc.normal v * mc.normal.y := by
                      rw [hn2Eq, hnvEq] at hEqY
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.y v.y r.y
                        (profInI64Range_of_bounds hsry.1 hsry.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsy.1 hhsy.2 (by decide) (by decide))).mp hEqY
                    have hz : profVec3NormSq mc.normal * r.z =
                        profVec3NormSq mc.normal * v.z -
                          2 * profVec3Dot mc.normal v * mc.normal.z := by
                      have hEqZ :
                          BitVec.ofInt 64 (profVec3NormSq mc.normal) * BitVec.ofInt 64 r.z =
                            BitVec.ofInt 64 (profVec3NormSq mc.normal) * BitVec.ofInt 64 v.z -
                              (2#64 * BitVec.ofInt 64 (profVec3Dot mc.normal v)) *
                                BitVec.ofInt 64 mc.normal.z := by
                        rw [← hn2Eq, ← hnvEq]; assumption
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.z v.z r.z
                        (profInI64Range_of_bounds hsrz.1 hsrz.2 (by decide) (by decide))
                        (profInI64Range_of_bounds hhsz.1 hhsz.2 (by decide) (by decide))).mp hEqZ
                    have hCur : profVec3HouseholderEq mc.normal v r := by
                      unfold profVec3HouseholderEq profVec3Scale profHouseholderScaled
                      simp only [ProfVec3.mk.injEq]
                      exact ⟨hx, hy, hz⟩
                    refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; rw [hk1Nat]; exact hkLt,
                      fun j hj => ?_⟩
                    change j < (k + 1#64).toNat at hj
                    by_cases hjeq : j = k.toNat
                    · subst hjeq; exact hCur
                    · exact hPrev j (nat_lt_succ_of_le_ne (hk1Nat ▸ hj) hjeq)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hk3 : k.toNat = 3 :=
                nat_eq_of_le_not_lt hkLe (by assumption : ¬ k.toNat < (3 : BitVec 64).toNat)
              exact ⟨fun _ => (profBasis3HouseholderEq_iff_vecs mc.normal
                mc.inBasis mc.rawBasis).mpr fun j hj => hPrev j (hk3 ▸ hj), fun _ => rfl⟩

#assert_std3 brep_prof_basis3_householder_ok_wp

private def profVec3Coord (v : ProfVec3) (i : Nat) : Int :=
  match i with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z
  | _ => 0

private theorem profVec3_coord_bounded {v : ProfVec3} (hv : profVec3Bounded v)
    (i : Nat) (hi : i < 3) : -4096 ≤ profVec3Coord v i ∧ profVec3Coord v i ≤ 4096 := by
  unfold profVec3Bounded profMirrorCoordBound at hv
  match i with
  | 0 => exact ⟨hv.1, hv.2.1⟩
  | 1 => exact ⟨hv.2.2.1, hv.2.2.2.1⟩
  | 2 => exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | _ + 3 => exact False.elim (nat_not_add_lt hi)

private theorem profBasis3_restore_loads {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (i : BitVec 64) (hi : i.toNat < 3) :
    loadVal m i64 (p + i * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.u i.toNat)) ∧
    loadVal m i64 (p + (i + 3#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.v i.toNat)) ∧
    loadVal m i64 (p + (i + 6#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.w i.toNat)) := by
  have hi3lt : i.toNat + 3 < 9 := Nat.lt_trans (Nat.add_lt_add_right hi 3) (by decide)
  have hi6lt : i.toNat + 6 < 9 := Nat.add_lt_add_right hi 6
  have hi3 : (i + 3#64).toNat = i.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hi3lt (by decide))]
  have hi6 : (i + 6#64).toNat = i.toNat + 6 := by
    rw [BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hi6lt (by decide))]
  rw [bv64_mul8_eq_prof, bv64_mul8_eq_prof, bv64_mul8_eq_prof, hi3, hi6]
  have h0 := (hB i.toNat (Nat.lt_trans hi (by decide))).2
  have h1 := (hB (i.toNat + 3) hi3lt).2
  have h2 := (hB (i.toNat + 6) hi6lt).2
  match hiv : i.toNat with
  | 0 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | 1 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | 2 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | _ + 3 => exact False.elim (nat_not_add_lt (hiv ▸ hi))

private theorem bv64_or4_eq_zero_iff (d a b c : BitVec 64) :
    (((d ||| a) ||| b) ||| c) = 0#64 ↔ d = 0#64 ∧ a = 0#64 ∧ b = 0#64 ∧ c = 0#64 := by
  simp only [bv64_or_eq_zero_iff_b3, and_assoc]

private theorem bv64_ofInt_add_zero_iff {a b : Int}
    (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = 0#64 ↔ a = -b := by
  have hab := profInI64Range_of_bounds (Int.add_le_add ha.1 hb.1) (Int.add_le_add ha.2 hb.2)
    (by decide) (by decide)
  rw [bv64_ofInt_add_bz, bv64_ofInt_eq_zero_iff_prof hab]
  exact ⟨fun h => by rw [← Int.add_sub_cancel a b, h, Int.zero_sub],
    fun h => by rw [h, Int.add_left_neg]⟩

private theorem bv64_ofInt_sub_zero_iff {a b : Int}
    (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = 0#64 ↔ a = b := by
  rw [bv64_sub_eq_zero_iff_prof,
    bv64_ofInt_eq_iff_prof (profInI64Range_of_bounds ha.1 ha.2 (by decide) (by decide))
      (profInI64Range_of_bounds hb.1 hb.2 (by decide) (by decide))]

private theorem profBasis3_negV_iff (raw out : ProfBasis3) :
    out = profBasis3NegV raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.u k ∧
        profVec3Coord out.v k = -profVec3Coord raw.v k ∧
        profVec3Coord out.w k = profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3NegV profVec3Neg at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => exact False.elim (nat_not_add_lt hk)
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3NegV profVec3Neg
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

private theorem profBasis3_negW_iff (raw out : ProfBasis3) :
    out = profBasis3NegW raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.u k ∧
        profVec3Coord out.v k = profVec3Coord raw.v k ∧
        profVec3Coord out.w k = -profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3NegW profVec3Neg at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => exact False.elim (nat_not_add_lt hk)
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3NegW profVec3Neg
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

private theorem profBasis3_swapUV_iff (raw out : ProfBasis3) :
    out = profBasis3SwapUV raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.v k ∧
        profVec3Coord out.v k = profVec3Coord raw.u k ∧
        profVec3Coord out.w k = profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3SwapUV at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => exact False.elim (nat_not_add_lt hk)
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3SwapUV
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

public theorem brep_prof_basis3_restore_ok_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3RestoreOkSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_restore_ok.body xs m Q X := by
  dsimp [brep_prof_basis3_restore_ok]
  rintro ⟨rawPtr, outPtr, ⟨⟩⟩ m Q X ⟨raw, out, hRaw, hOut, hRawOk, hOutOk, hQ⟩
  dsimp only [Func.wp, brep_prof_basis3_restore_ok_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (d0, d1, d2, i, ()) ml =>
          ml = m ∧ i.toNat ≤ 3 ∧
          (d0 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.u k ∧
            profVec3Coord out.v k = -profVec3Coord raw.v k ∧
            profVec3Coord out.w k = profVec3Coord raw.w k) ∧
          (d1 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.u k ∧
            profVec3Coord out.v k = profVec3Coord raw.v k ∧
            profVec3Coord out.w k = -profVec3Coord raw.w k) ∧
          (d2 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.v k ∧
            profVec3Coord out.v k = profVec3Coord raw.u k ∧
            profVec3Coord out.w k = profVec3Coord raw.w k))
        (μ := fun (_, _, _, i, ()) => 3 - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _,
          ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩,
          ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩,
          ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩⟩
      · rename_i ih hiLe hd0 hd1 hd2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < 3 := by
                have hlt : i.toNat < (3 : BitVec 64).toNat := by assumption
                exact hlt
              have hi1Nat := bv_add1_of_lt hiLt (by decide)
              have ⟨lru, lrv, lrw⟩ := profBasis3_restore_loads hRaw i hiLt
              have ⟨lou, lov, low⟩ := profBasis3_restore_loads hOut i hiLt
              have hruB := profVec3_coord_bounded hRawOk.1 i.toNat hiLt
              have hrvB := profVec3_coord_bounded hRawOk.2.1 i.toNat hiLt
              have hrwB := profVec3_coord_bounded hRawOk.2.2 i.toNat hiLt
              have houB := profVec3_coord_bounded hOutOk.1 i.toNat hiLt
              have hovB := profVec3_coord_bounded hOutOk.2.1 i.toNat hiLt
              have howB := profVec3_coord_bounded hOutOk.2.2 i.toNat hiLt
              apply wp_load64_bz lru; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lrv; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lrw; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lou; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz lov; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_bz low
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change 3 - (i + 1#64).toNat < 3 - i.toNat
                    rw [hi1Nat]; exact nat_sub_succ_lt hiLt
                · ftactic =>
                    refine ⟨rfl, by change (i + 1#64).toNat ≤ 3; rw [hi1Nat]; exact hiLt,
                      ?_, ?_, ?_⟩
                    · rw [bv64_or4_eq_zero_iff, hd0,
                        bv64_ofInt_sub_zero_iff houB hruB,
                        bv64_ofInt_add_zero_iff hovB hrvB,
                        bv64_ofInt_sub_zero_iff howB hrwB]
                      change _ ↔ ∀ k, k < (i + 1#64).toNat → _
                      rw [hi1Nat]; exact forall_lt_succ_iff
                    · rw [bv64_or4_eq_zero_iff, hd1,
                        bv64_ofInt_sub_zero_iff houB hruB,
                        bv64_ofInt_sub_zero_iff hovB hrvB,
                        bv64_ofInt_add_zero_iff howB hrwB]
                      change _ ↔ ∀ k, k < (i + 1#64).toNat → _
                      rw [hi1Nat]; exact forall_lt_succ_iff
                    · rw [bv64_or4_eq_zero_iff, hd2,
                        bv64_ofInt_sub_zero_iff houB hrvB,
                        bv64_ofInt_sub_zero_iff hovB hruB,
                        bv64_ofInt_sub_zero_iff howB hrwB]
                      change _ ↔ ∀ k, k < (i + 1#64).toNat → _
                      rw [hi1Nat]; exact forall_lt_succ_iff
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 :=
                nat_eq_of_le_not_lt hiLe (by assumption : ¬ i.toNat < (3 : BitVec 64).toNat)
              have h0 : out = profBasis3NegV raw :=
                (profBasis3_negV_iff raw out).mpr fun k hk =>
                  hd0.mp (by assumption) k (hi3 ▸ hk)
              exact ⟨fun _ => Or.inl h0, fun _ => rfl⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 :=
                nat_eq_of_le_not_lt hiLe (by assumption : ¬ i.toNat < (3 : BitVec 64).toNat)
              have h1 : out = profBasis3NegW raw :=
                (profBasis3_negW_iff raw out).mpr fun k hk =>
                  hd1.mp (by assumption) k (hi3 ▸ hk)
              exact ⟨fun _ => Or.inr (Or.inl h1), fun _ => rfl⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 :=
                nat_eq_of_le_not_lt hiLe (by assumption : ¬ i.toNat < (3 : BitVec 64).toNat)
              have h2 : out = profBasis3SwapUV raw :=
                (profBasis3_swapUV_iff raw out).mpr fun k hk =>
                  hd2.mp (by assumption) k (hi3 ▸ hk)
              exact ⟨fun _ => Or.inr (Or.inr h2), fun _ => rfl⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hi3 : i.toNat = 3 :=
                nat_eq_of_le_not_lt hiLe (by assumption : ¬ i.toNat < (3 : BitVec 64).toNat)
              rename_i _hEnd hne0 hne1
              refine ⟨fun h01 => absurd h01 (by decide), fun hR => ?_⟩
              rcases hR with h0 | h1 | h2
              · exact False.elim (hne0 (hd0.mpr fun k hk =>
                  (profBasis3_negV_iff raw out).mp h0 k (hi3 ▸ hk)))
              · exact False.elim (hne1 (hd1.mpr fun k hk =>
                  (profBasis3_negW_iff raw out).mp h1 k (hi3 ▸ hk)))
              · exact False.elim ((by assumption : d2 ≠ 0#64) (hd2.mpr fun k hk =>
                  (profBasis3_swapUV_iff raw out).mp h2 k (hi3 ▸ hk)))

#assert_std3 brep_prof_basis3_restore_ok_wp

/-! ## 3. `brep_prof_check_arc2d_exact_wp` (`1`) -/

private theorem arc2d_sqDist_bv_eq (px py cx cy : Int) :
    (BitVec.ofInt 64 px - BitVec.ofInt 64 cx) * (BitVec.ofInt 64 px - BitVec.ofInt 64 cx) +
      (BitVec.ofInt 64 py - BitVec.ofInt 64 cy) * (BitVec.ofInt 64 py - BitVec.ofInt 64 cy) =
      BitVec.ofInt 64 (arcSqDist px py cx cy) := by
  unfold arcSqDist
  simp only [bv64_ofInt_sub_bz, bv64_ofInt_mul_bz, bv64_ofInt_add_bz]

public theorem brep_prof_check_arc2d_exact_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckArc2dExactSpec xs m Q X →
      Func.wp Γ brep_prof_check_arc2d_exact.body xs m Q X := by
  dsimp [brep_prof_check_arc2d_exact]
  rintro ⟨arcPtr, ⟨⟩⟩ m Q X ⟨a, hA, hQ⟩
  rcases hA with ⟨hrcx, hrcy, hrsx, hrsy, hrex, hrey, hrccw, _,
    lcx, lcy, lsx, lsy, lex, ley, lccw, _⟩
  dsimp only [Func.wp, brep_prof_check_arc2d_exact_body]
  apply wp_load64_bz lcx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lcy; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lsx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lsy; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lex; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz ley; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lccw
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrcx (by assumption) hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrcy (by assumption) hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrsx (by assumption) hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrsy (by assumption) hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrex (by assumption) hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrey (by assumption) hOk.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        refine fail6_iff_prof fun hOk => ?_
        have hle := (bv64_toNat_le_iff_prof hrccw (B := 1) (by decide)).mpr
          ⟨hOk.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.1⟩
        have hgt : (1 : BitVec 64).toNat < (BitVec.ofInt 64 a.ccw).toNat := by assumption
        exact Nat.not_lt_of_ge hle hgt
    · ftactic => exact Or.inr rfl
    · ftactic =>
        rename_i hcx hcy hsx hsy _hex _hey _hccw
        have hbcx : arcCoordBounded a.cx := bv64_shift_not_gt_1m hrcx hcx
        have hbcy : arcCoordBounded a.cy := bv64_shift_not_gt_1m hrcy hcy
        have hbsx : arcCoordBounded a.sx := bv64_shift_not_gt_1m hrsx hsx
        have hbsy : arcCoordBounded a.sy := bv64_shift_not_gt_1m hrsy hsy
        have hsb := arc2d_sqDist_bounds hbsx hbsy hbcx hbcy
        have hsle : (BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy)).sle 0#64 = true := by
          rw [← arc2d_sqDist_bv_eq]; assumption
        have hle0 := bv64_sle0_true_prof
          (profInI64Range_of_bounds hsb.1 hsb.2 (by decide) (by decide)) hsle
        exact fail6_iff_prof fun hOk => Int.not_le.mpr hOk.2.2.2.2.2.2.2.2.1 hle0
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hne : BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy) ≠
            BitVec.ofInt 64 (arcSqDist a.ex a.ey a.cx a.cy) := by
          rw [← arc2d_sqDist_bv_eq, ← arc2d_sqDist_bv_eq]; assumption
        refine fail6_iff_prof fun hOk => hne ?_
        rw [hOk.2.2.2.2.2.2.2.2.2]
    · ftactic => exact Or.inl rfl
    · ftactic =>
        rename_i hcx hcy hsx hsy hex hey hccw hsfC
        have hbcx : arcCoordBounded a.cx := bv64_shift_not_gt_1m hrcx hcx
        have hbcy : arcCoordBounded a.cy := bv64_shift_not_gt_1m hrcy hcy
        have hbsx : arcCoordBounded a.sx := bv64_shift_not_gt_1m hrsx hsx
        have hbsy : arcCoordBounded a.sy := bv64_shift_not_gt_1m hrsy hsy
        have hbex : arcCoordBounded a.ex := bv64_shift_not_gt_1m hrex hex
        have hbey : arcCoordBounded a.ey := bv64_shift_not_gt_1m hrey hey
        have hccwOk : 0 ≤ a.ccw ∧ a.ccw ≤ 1 :=
          (bv64_toNat_le_iff_prof hrccw (B := 1) (by decide)).mp (Nat.le_of_not_lt hccw)
        have hsb := arc2d_sqDist_bounds hbsx hbsy hbcx hbcy
        have heb := arc2d_sqDist_bounds hbex hbey hbcx hbcy
        have hsRng := profInI64Range_of_bounds hsb.1 hsb.2 (by decide) (by decide)
        have heRng := profInI64Range_of_bounds heb.1 heb.2 (by decide) (by decide)
        have hpos : 0 < arcSqDist a.sx a.sy a.cx a.cy := by
          have hsf : (BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy)).sle 0#64 = false := by
            rw [← arc2d_sqDist_bv_eq]; exact hsfC
          exact bv64_sle0_false_prof hsRng hsf
        have heq : arcSqDist a.sx a.sy a.cx a.cy = arcSqDist a.ex a.ey a.cx a.cy := by
          have hbv : BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy) =
              BitVec.ofInt 64 (arcSqDist a.ex a.ey a.cx a.cy) := by
            rw [← arc2d_sqDist_bv_eq, ← arc2d_sqDist_bv_eq]; assumption
          exact (bv64_ofInt_eq_iff_prof hsRng heRng).mp hbv
        exact ⟨fun _ => ⟨hbcx, hbcy, hbsx, hbsy, hbex, hbey, hccwOk.1, hccwOk.2, hpos, heq⟩,
          fun _ => rfl⟩

#assert_std3 brep_prof_check_arc2d_exact_wp

/-! ## 4. `brep_prof_check_revolve_bounds_wp` (`2`) -/

private theorem bv64_sub1_toNat_prof {n : Nat} (hn : 1 ≤ n) (hhi : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
  have hn' := bv_ofNat_toNat_lt hhi
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hn']; exact hn)), hn']; rfl

public theorem brep_prof_check_revolve_bounds_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckRevolveBoundsSpec xs m Q X →
      Func.wp Γ brep_prof_check_revolve_bounds.body xs m Q X := by
  dsimp [brep_prof_check_revolve_bounds]
  rintro ⟨ptsPtr, nBv, sweepBv, ⟨⟩⟩ m Q X ⟨pts, sweepFlag, rfl, hSwRng, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64Lt : pts.length < 2 ^ 64 := Nat.lt_trans hLen (by decide)
  have hLen64 := bv_ofNat_toNat_lt hLen64Lt
  dsimp only [Func.wp, brep_prof_check_revolve_bounds_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hlt : pts.length < 3 := by
          have h1 : (BitVec.ofNat 64 pts.length).toNat < (3 : BitVec 64).toNat := by assumption
          rwa [hLen64] at h1
        exact fail6_iff_prof fun hOk => Nat.not_lt_of_ge hOk.1 hlt
    · ftactic => exact Or.inr rfl
    · ftactic =>
        refine fail6_iff_prof fun hOk => ?_
        have hle := (bv64_toNat_le_iff_prof hSwRng (B := 1) (by decide)).mpr
          ⟨hOk.2.1, hOk.2.2.1⟩
        have hgt : (1 : BitVec 64).toNat < (BitVec.ofInt 64 sweepFlag).toNat := by assumption
        exact Nat.not_lt_of_ge hle hgt
    · ftactic =>
        have hLenGe3 : 3 ≤ pts.length := by
          have hge : ¬ (BitVec.ofNat 64 pts.length).toNat < (3 : BitVec 64).toNat := by assumption
          rw [hLen64] at hge; exact Nat.le_of_not_lt hge
        have hSwOk : 0 ≤ sweepFlag ∧ sweepFlag ≤ 1 :=
          (bv64_toNat_le_iff_prof hSwRng (B := 1) (by decide)).mp (Nat.le_of_not_lt
            (by assumption : ¬ (1 : BitVec 64).toNat < (BitVec.ofInt 64 sweepFlag).toNat))
        -- Loop 1: check half-plane bounds `0 <= r <= 2^20`, `|z| <= 2^20` and accumulate `r_or`.
        floop_inv
          (inv := fun (rOr, i, ()) ml =>
            ml = m ∧ i.toNat ≤ pts.length ∧
            (∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
              revolvePtBounded (pts[k]'hk)) ∧
            (rOr = 0#64 ↔ ∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
              (pts[k]'hk).r = 0))
          (μ := fun (_, i, ()) => pts.length - i.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _),
            ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩⟩
        · rename_i ih hiLe hBndPrev hOrPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < pts.length := by
                  have h1 : i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  rwa [hLen64] at h1
                have hi1Nat := bv_add1_of_lt hiLt hLen64Lt
                have ⟨hrRng, hzRng, lR, lZ⟩ := hArr i.toNat hiLt
                have lR' : loadVal m i64 (ptsPtr + i * (16 : BitVec 64)) =
                    some (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r) := by
                  rw [bv64_mul16_eq_prof]; exact lR
                have lZ' : loadVal m i64 (ptsPtr + i * (16 : BitVec 64) + 8#64) =
                    some (BitVec.ofInt 64 (pts[i.toNat]'hiLt).z) := by
                  rw [bv64_mul16_eq_prof]; exact lZ
                apply wp_load64_bz lR'; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_bz lZ'
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      refine fail6_iff_prof fun hOk => ?_
                      have hpt := hOk.2.2.2.1 i.toNat hiLt
                      have hle := (bv64_toNat_le_iff_prof hrRng (B := 1048576) (by decide)).mpr
                        ⟨hpt.1, hpt.2.1⟩
                      have hgt : (1048576 : BitVec 64).toNat <
                          (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r).toNat := by assumption
                      exact Nat.not_lt_of_ge hle hgt
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      refine fail6_iff_prof fun hOk => ?_
                      have hpt := hOk.2.2.2.1 i.toNat hiLt
                      exact bv64_shift_gt_1m hzRng (by assumption) ⟨hpt.2.2.1, hpt.2.2.2⟩
                  · ftactic =>
                      change pts.length - (i + 1#64).toNat < pts.length - i.toNat
                      rw [hi1Nat]; exact nat_sub_succ_lt hiLt
                  · ftactic =>
                      have hrOk : 0 ≤ (pts[i.toNat]'hiLt).r ∧
                          (pts[i.toNat]'hiLt).r ≤ profRevCoordBound :=
                        (bv64_toNat_le_iff_prof hrRng (B := 1048576) (by decide)).mp
                          (Nat.le_of_not_lt (by assumption : ¬ (1048576 : BitVec 64).toNat <
                            (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r).toNat))
                      have hzOk : -profRevCoordBound ≤ (pts[i.toNat]'hiLt).z ∧
                          (pts[i.toNat]'hiLt).z ≤ profRevCoordBound :=
                        bv64_shift_not_gt_1m hzRng (by assumption)
                      refine ⟨rfl, by change (i + 1#64).toNat ≤ pts.length; rw [hi1Nat]; exact hiLt,
                        fun k hk hkL => ?_, ?_⟩
                      · change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact ⟨hrOk.1, hrOk.2, hzOk.1, hzOk.2⟩
                        · exact hBndPrev k (nat_lt_succ_of_le_ne (hi1Nat ▸ hk) hkeq) hkL
                      · rw [bv64_or_eq_zero_iff_b3, hOrPrev, bv64_ofInt_eq_zero_iff_prof hrRng]
                        constructor
                        · rintro ⟨hprev0, hcur0⟩ k hk hkL
                          change k < (i + 1#64).toNat at hk
                          by_cases hkeq : k = i.toNat
                          · subst hkeq; exact hcur0
                          · exact hprev0 k (nat_lt_succ_of_le_ne (hi1Nat ▸ hk) hkeq) hkL
                        · intro hall
                          exact ⟨fun k hk hkL => hall k (by
                              change k < (i + 1#64).toNat; rw [hi1Nat]; exact Nat.lt_succ_of_lt hk)
                              hkL,
                            hall i.toNat (by
                              change i.toNat < (i + 1#64).toNat; rw [hi1Nat]
                              exact Nat.lt_succ_self _) hiLt⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hiEnd : i.toNat = pts.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  exact nat_eq_of_le_not_lt hiLe (hLen64 ▸ hge)
                have hAllZero : ∀ (k : Nat) (hk : k < pts.length), (pts[k]'hk).r = 0 :=
                  fun k hk => hOrPrev.mp (by assumption) k (hiEnd ▸ hk) hk
                exact fail6_iff_prof fun hOk => by
                  rcases hOk.2.2.2.2.1 with ⟨k, hk, hpos⟩
                  exact Int.ne_of_gt hpos (hAllZero k hk)
            · ftactic =>
                have hiEnd : i.toNat = pts.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  exact nat_eq_of_le_not_lt hiLe (hLen64 ▸ hge)
                have hAllBnd : ∀ (k : Nat) (hk : k < pts.length), revolvePtBounded (pts[k]'hk) :=
                  fun k hk => hBndPrev k (hiEnd ▸ hk) hk
                have hHasPos : ∃ (k : Nat) (hk : k < pts.length), 0 < (pts[k]'hk).r := by
                  apply Classical.byContradiction; intro hNo
                  have hAll0 : ∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
                      (pts[k]'hk).r = 0 := by
                    intro k _ hk
                    have hge0 := (hAllBnd k hk).1
                    by_cases hgt : 0 < (pts[k]'hk).r
                    · exact False.elim (hNo ⟨k, hk, hgt⟩)
                    · exact Int.le_antisymm (Int.not_lt.mp hgt) hge0
                  exact (by assumption : rOr ≠ 0#64) (hOrPrev.mpr hAll0)
                -- Loop 2: consecutive distinctness `(r_j, z_j) != (r_{j+1}, z_{j+1})`.
                floop_inv
                  (inv := fun (j, ()) ml =>
                    ml = m ∧ j.toNat + 1 ≤ pts.length ∧
                    ∀ (k : Nat), k < j.toNat → ∀ (hk : k + 1 < pts.length),
                      (pts[k]'(Nat.lt_of_succ_lt hk)).r ≠ (pts[k + 1]'hk).r ∨
                      (pts[k]'(Nat.lt_of_succ_lt hk)).z ≠ (pts[k + 1]'hk).z)
                  (μ := fun (j, ()) => pts.length - (j.toNat + 1))
                · fjump
                  exact ⟨rfl, Nat.le_trans (by decide) hLenGe3,
                    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
                · rename_i ihJ hjLe hAdjPrev
                  have hj1Nat := bv_add1_toNat (x := j) (Nat.lt_of_le_of_lt hjLe hLen64Lt)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat + 1 < pts.length := by
                          have h1 : (j + 1).toNat < (BitVec.ofNat 64 pts.length).toNat := by
                            assumption
                          change (j + 1#64).toNat < _ at h1
                          rwa [hj1Nat, hLen64] at h1
                        have hjLt0 : j.toNat < pts.length := Nat.lt_of_succ_lt hjLt
                        have ⟨hr0, hz0, lR0, lZ0⟩ := hArr j.toNat hjLt0
                        have ⟨hr1, hz1, lR1, lZ1⟩ := hArr (j.toNat + 1) hjLt
                        have lR0' : loadVal m i64 (ptsPtr + j * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[j.toNat]'hjLt0).r) := by
                          rw [bv64_mul16_eq_prof]; exact lR0
                        have lZ0' : loadVal m i64 (ptsPtr + j * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[j.toNat]'hjLt0).z) := by
                          rw [bv64_mul16_eq_prof]; exact lZ0
                        have lR1' : loadVal m i64 (ptsPtr + (j + 1#64) * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[j.toNat + 1]'hjLt).r) := by
                          rw [bv64_mul16_eq_prof, hj1Nat]; exact lR1
                        have lZ1' : loadVal m i64 (ptsPtr + (j + 1#64) * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[j.toNat + 1]'hjLt).z) := by
                          rw [bv64_mul16_eq_prof, hj1Nat]; exact lZ1
                        apply wp_load64_bz lR0'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lZ0'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lR1'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lZ1'
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hEq := (bv64_ofInt_sub_or_zero_iff_prof hr0 hr1 hz0 hz1).mp
                                (by assumption)
                              refine fail6_iff_prof fun hOk => ?_
                              rcases hOk.2.2.2.2.2.1 j.toNat hjLt with hne | hne
                              · exact hne hEq.1
                              · exact hne hEq.2
                          · ftactic =>
                              change pts.length - ((j + 1#64).toNat + 1) <
                                pts.length - (j.toNat + 1)
                              rw [hj1Nat]; exact nat_sub_succ_lt hjLt
                          · ftactic =>
                              have hNe : (pts[j.toNat]'hjLt0).r ≠ (pts[j.toNat + 1]'hjLt).r ∨
                                  (pts[j.toNat]'hjLt0).z ≠ (pts[j.toNat + 1]'hjLt).z := by
                                apply Classical.byContradiction; intro hNot
                                have heqR : (pts[j.toNat]'hjLt0).r =
                                    (pts[j.toNat + 1]'hjLt).r :=
                                  Classical.byContradiction fun h => hNot (Or.inl h)
                                have heqZ : (pts[j.toNat]'hjLt0).z =
                                    (pts[j.toNat + 1]'hjLt).z :=
                                  Classical.byContradiction fun h => hNot (Or.inr h)
                                exact (by assumption : _ ≠ 0#64)
                                  ((bv64_ofInt_sub_or_zero_iff_prof hr0 hr1 hz0 hz1).mpr
                                    ⟨heqR, heqZ⟩)
                              refine ⟨rfl, by
                                  change (j + 1#64).toNat + 1 ≤ pts.length; rw [hj1Nat]; exact hjLt,
                                fun k hk hkL => ?_⟩
                              change k < (j + 1#64).toNat at hk
                              by_cases hkeq : k = j.toNat
                              · subst hkeq; exact hNe
                              · exact hAdjPrev k (nat_lt_succ_of_le_ne (hj1Nat ▸ hk) hkeq) hkL
                    · ftactic =>
                        have hjEnd : j.toNat + 1 = pts.length := by
                          have hge : ¬ (j + 1).toNat < (BitVec.ofNat 64 pts.length).toNat := by
                            assumption
                          change ¬ (j + 1#64).toNat < _ at hge
                          rw [hj1Nat, hLen64] at hge
                          exact nat_eq_of_le_not_lt hjLe hge
                        have hAllAdj : ∀ (k : Nat) (hk : k + 1 < pts.length),
                            (pts[k]'(Nat.lt_of_succ_lt hk)).r ≠ (pts[k + 1]'hk).r ∨
                            (pts[k]'(Nat.lt_of_succ_lt hk)).z ≠ (pts[k + 1]'hk).z :=
                          fun k hk => hAdjPrev k
                            (by rw [← hjEnd] at hk; exact Nat.lt_of_succ_lt_succ hk) hk
                        have hLenPos : 0 < pts.length := Nat.lt_of_lt_of_le (by decide) hLenGe3
                        have hLastLt : pts.length - 1 < pts.length :=
                          Nat.sub_lt hLenPos (by decide)
                        have hLastSub := bv64_sub1_toNat_prof hLenPos hLen64Lt
                        have ⟨hrL, hzL, lRL, lZL⟩ := hArr (pts.length - 1) hLastLt
                        have ⟨hrF, hzF, lRF, lZF⟩ := hArr 0 hLenPos
                        have lRL' : loadVal m i64
                            (ptsPtr + (BitVec.ofNat 64 pts.length - 1#64) * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[pts.length - 1]'hLastLt).r) := by
                          rw [bv64_mul16_eq_prof, hLastSub]; exact lRL
                        have lZL' : loadVal m i64
                            (ptsPtr + (BitVec.ofNat 64 pts.length - 1#64) * (16 : BitVec 64) +
                              8#64) =
                            some (BitVec.ofInt 64 (pts[pts.length - 1]'hLastLt).z) := by
                          rw [bv64_mul16_eq_prof, hLastSub]; exact lZL
                        have lRF' : loadVal m i64 (ptsPtr + 0#64 * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[0]'hLenPos).r) := by
                          rw [bv64_mul16_eq_prof]; exact lRF
                        have lZF' : loadVal m i64 (ptsPtr + 0#64 * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[0]'hLenPos).z) := by
                          rw [bv64_mul16_eq_prof]; exact lZF
                        apply wp_load64_bz lRL'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lZL'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lRF'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_bz lZF'
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hEq := (bv64_ofInt_sub_or_zero_iff_prof hrL hrF hzL hzF).mp
                                (by assumption)
                              refine fail6_iff_prof fun hOk => ?_
                              rcases hOk.2.2.2.2.2.2 hLenPos hLastLt with hne | hne
                              · exact hne hEq.1
                              · exact hne hEq.2
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hClose : (pts[pts.length - 1]'hLastLt).r ≠
                                  (pts[0]'hLenPos).r ∨
                                  (pts[pts.length - 1]'hLastLt).z ≠
                                    (pts[0]'hLenPos).z := by
                                apply Classical.byContradiction; intro hNot
                                have heqR : (pts[pts.length - 1]'hLastLt).r =
                                    (pts[0]'hLenPos).r :=
                                  Classical.byContradiction fun h => hNot (Or.inl h)
                                have heqZ : (pts[pts.length - 1]'hLastLt).z =
                                    (pts[0]'hLenPos).z :=
                                  Classical.byContradiction fun h => hNot (Or.inr h)
                                exact (by assumption : _ ≠ 0#64)
                                  ((bv64_ofInt_sub_or_zero_iff_prof hrL hrF hzL hzF).mpr
                                    ⟨heqR, heqZ⟩)
                              exact ⟨fun _ => ⟨hLenGe3, hSwOk.1, hSwOk.2, hAllBnd, hHasPos,
                                hAllAdj, fun _ _ => hClose⟩, fun _ => rfl⟩

#assert_std3 brep_prof_check_revolve_bounds_wp

/-! ## 5. `brep_prof_check_mirror_det_flip_wp` (`3`) -/

private theorem profVec3NormSq_range {v : ProfVec3} (hv : profVec3Bounded v) :
    profInI64Range (profVec3NormSq v) := by
  rcases hv with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
  unfold profMirrorCoordBound at *
  unfold profVec3NormSq profVec3Dot
  have hx := sq_le_4096 hx1 hx2
  have hy := sq_le_4096 hy1 hy2
  have hz := sq_le_4096 hz1 hz2
  exact profInI64Range_of_bounds
    (Int.add_nonneg (Int.add_nonneg hx.1 hy.1) hz.1)
    (Int.add_le_add (Int.add_le_add hx.2 hy.2) hz.2)
    (by decide) (by decide)
where
  sq_le_4096 {a : Int} (h1 : -4096 ≤ a) (h2 : a ≤ 4096) :
      0 ≤ a * a ∧ a * a ≤ 16777216 := by
    have hsub : 0 ≤ 4096 - a := Int.sub_nonneg.mpr h2
    have hadd : 0 ≤ 4096 + a := by
      have := Int.add_le_add_left h1 4096
      rwa [Int.add_right_neg] at this
    have h0 : 0 ≤ (4096 - a) * (4096 + a) := Int.mul_nonneg hsub hadd
    have hexp : (4096 - a) * (4096 + a) = 16777216 - a * a := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a 4096,
        ← Int.sub_sub, Int.add_sub_cancel]; rfl
    rw [hexp] at h0
    exact ⟨int_sq_nonneg a, Int.sub_nonneg.mp h0⟩

private theorem profVec3NormSq_bv_eq (v : ProfVec3) :
    BitVec.ofInt 64 v.x * BitVec.ofInt 64 v.x +
      BitVec.ofInt 64 v.y * BitVec.ofInt 64 v.y +
      BitVec.ofInt 64 v.z * BitVec.ofInt 64 v.z =
      BitVec.ofInt 64 (profVec3NormSq v) := by
  unfold profVec3NormSq profVec3Dot
  simp only [bv64_ofInt_mul_bz, bv64_ofInt_add_bz]

public theorem brep_prof_check_mirror_det_flip_wp (Γ : Env)
    (hBnd : Γ.Has "brep_prof_basis3_bounded" brepProfBasis3BoundedSpec)
    (hDet : Γ.Has "brep_prof_basis3_det" brepProfBasis3DetSpec)
    (hHouse : Γ.Has "brep_prof_basis3_householder_ok" brepProfBasis3HouseholderOkSpec)
    (hRest : Γ.Has "brep_prof_basis3_restore_ok" brepProfBasis3RestoreOkSpec) :
    ∀ xs m Q X, brepProfCheckMirrorDetFlipSpec xs m Q X →
      Func.wp Γ brep_prof_check_mirror_det_flip.body xs m Q X := by
  dsimp [brep_prof_check_mirror_det_flip]
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨mc, hM, hQ⟩
  have hMorig : MirrorFrameCertAt mPtr mc m := hM
  rcases hM with ⟨hrnx, hrny, hrnz, hrloop, _, lnx, lny, lnz, lloop, hInB, hRawB, hOutB, _⟩
  dsimp only [Func.wp, brep_prof_check_mirror_det_flip_body]
  apply wp_load64_bz lnx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lny; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_bz lnz
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrnx (by assumption) ⟨hOk.1.1, hOk.1.2.1⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrny (by assumption) ⟨hOk.1.2.2.1, hOk.1.2.2.2.1⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrnz (by assumption) ⟨hOk.1.2.2.2.2.1, hOk.1.2.2.2.2.2⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        rename_i hnxC hnyC hnzC
        have hnx := bv64_shift_not_gt_4096 hrnx hnxC
        have hny := bv64_shift_not_gt_4096 hrny hnyC
        have hnz := bv64_shift_not_gt_4096 hrnz hnzC
        have hnBnd : profVec3Bounded mc.normal := ⟨hnx.1, hnx.2, hny.1, hny.2, hnz.1, hnz.2⟩
        have hsle : (BitVec.ofInt 64 (profVec3NormSq mc.normal)).sle 0#64 = true := by
          rw [← profVec3NormSq_bv_eq]; assumption
        have hle0 := bv64_sle0_true_prof (profVec3NormSq_range hnBnd) hsle
        exact fail6_iff_prof fun hOk => Int.not_le.mpr hOk.2.1 hle0
    · ftactic =>
        rename_i hnxC hnyC hnzC
        have hnx := bv64_shift_not_gt_4096 hrnx hnxC
        have hny := bv64_shift_not_gt_4096 hrny hnyC
        have hnz := bv64_shift_not_gt_4096 hrnz hnzC
        have hnBnd : profVec3Bounded mc.normal := ⟨hnx.1, hnx.2, hny.1, hny.2, hnz.1, hnz.2⟩
        have hsf : (BitVec.ofInt 64 (profVec3NormSq mc.normal)).sle 0#64 = false := by
          rw [← profVec3NormSq_bv_eq]; assumption
        have hnPos := bv64_sle0_false_prof (profVec3NormSq_range hnBnd) hsf
        apply wp_load64_bz lloop
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              refine fail6_iff_prof fun hOk => ?_
              have hne : BitVec.ofInt 64 mc.loopReversed ≠ 1#64 := by assumption
              exact hne (by rw [hOk.2.2.1]; rfl)
          · ftactic =>
              have hLoop : mc.loopReversed = 1 :=
                (bv64_ofInt_eq_iff_prof hrloop ⟨by decide, by decide⟩).mp
                  (by simpa using (by assumption : BitVec.ofInt 64 mc.loopReversed = 1#64))
              apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
              refine ⟨mc.inBasis, hInB, fun rcIn _ hInIff => ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_prof fun hOk =>
                      (by assumption : rcIn ≠ 1#64) (hInIff.mpr hOk.2.2.2.1)
                · ftactic =>
                    have hInOk : profBasis3Bounded mc.inBasis := hInIff.mp (by assumption)
                    apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
                    refine ⟨mc.rawBasis, hRawB, fun rcRaw _ hRawIff => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_prof fun hOk =>
                            (by assumption : rcRaw ≠ 1#64) (hRawIff.mpr hOk.2.2.2.2.1)
                      · ftactic =>
                          have hRawOk : profBasis3Bounded mc.rawBasis := hRawIff.mp (by assumption)
                          apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
                          refine ⟨mc.outBasis, hOutB, fun rcOut _ hOutIff => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                exact fail6_iff_prof fun hOk =>
                                  (by assumption : rcOut ≠ 1#64) (hOutIff.mpr hOk.2.2.2.2.2.1)
                            · ftactic =>
                                have hOutOk : profBasis3Bounded mc.outBasis :=
                                  hOutIff.mp (by assumption)
                                apply wp_call_of_spec; apply hHouse; dsimp only [vals, Arg.val]
                                refine ⟨mc, hMorig, hnBnd, hInOk, hRawOk,
                                  fun rcH _ hHIff => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      exact fail6_iff_prof fun hOk =>
                                        (by assumption : rcH ≠ 1#64)
                                          (hHIff.mpr hOk.2.2.2.2.2.2.1)
                                  · ftactic =>
                                      have hHouseOk : profBasis3HouseholderEq mc.normal
                                          mc.inBasis mc.rawBasis :=
                                        hHIff.mp (by assumption)
                                      apply wp_call_of_spec; apply hRest
                                      dsimp only [vals, Arg.val]
                                      refine ⟨mc.rawBasis, mc.outBasis, hRawB, hOutB, hRawOk,
                                        hOutOk, fun rcR _ hRIff => ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                            exact fail6_iff_prof fun hOk =>
                                              (by assumption : rcR ≠ 1#64)
                                                (hRIff.mpr hOk.2.2.2.2.2.2.2.1)
                                        · ftactic =>
                                            have hRestOk :
                                                profBasis3RestoredFrom mc.rawBasis mc.outBasis :=
                                              hRIff.mp (by assumption)
                                            have hdInB := (profBasis3Det_bounds hInOk).2.2.2.2.2.2
                                            have hdRawB := (profBasis3Det_bounds hRawOk).2.2.2.2.2.2
                                            have hdOutB := (profBasis3Det_bounds hOutOk).2.2.2.2.2.2
                                            apply wp_call_of_spec; apply hDet
                                            dsimp only [vals, Arg.val]
                                            refine ⟨mc.inBasis, hInB, hInOk, ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact Or.inr rfl
                                              · ftactic =>
                                                  have hle := bv64_sle0_true_prof
                                                    (v := profBasis3Det mc.inBasis)
                                                    (profInI64Range_of_bounds hdInB.1 hdInB.2
                                                      (by decide) (by decide))
                                                    (by assumption)
                                                  exact fail6_iff_prof fun hOk =>
                                                    Int.not_le.mpr hOk.2.2.2.2.2.2.2.2.1 hle
                                              · ftactic =>
                                                  have hdInPos := bv64_sle0_false_prof
                                                    (v := profBasis3Det mc.inBasis)
                                                    (profInI64Range_of_bounds hdInB.1 hdInB.2
                                                      (by decide) (by decide))
                                                    (by assumption)
                                                  have hdRawEq :
                                                      profBasis3Det mc.rawBasis =
                                                        -profBasis3Det mc.inBasis :=
                                                    householder_eq_implies_det_neg hnPos hHouseOk
                                                  have hdOutEq :
                                                      profBasis3Det mc.outBasis =
                                                        profBasis3Det mc.inBasis :=
                                                    householder_restored_preserves_det hnPos
                                                      hHouseOk hRestOk
                                                  apply wp_call_of_spec; apply hDet
                                                  dsimp only [vals, Arg.val]
                                                  refine ⟨mc.rawBasis, hRawB, hRawOk, ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hDet
                                                      dsimp only [vals, Arg.val]
                                                      refine ⟨mc.outBasis, hOutB, hOutOk, ?_⟩
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact Or.inl rfl
                                                        · ftactic =>
                                                            exact ⟨fun _ => ⟨hnBnd, hnPos, hLoop,
                                                              hInOk, hRawOk, hOutOk, hHouseOk,
                                                              hRestOk, hdInPos, hdRawEq,
                                                              hdOutEq⟩, fun _ => rfl⟩

#assert_std3 brep_prof_check_mirror_det_flip_wp

/-! ## 6. `brep_toponame_edge_key_cmp_wp` (`4`) -/

private theorem mod32_64_eq {x : Nat} (hx : x < 2 ^ 32) : x % 2 ^ 32 % 2 ^ 64 = x := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]

private theorem zext32_lt_of_bv {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : x % 2 ^ 32 % 2 ^ 64 < y % 2 ^ 32 % 2 ^ 64) : x < y := by
  rwa [mod32_64_eq hx, mod32_64_eq hy] at h

private theorem zext32_le_of_not_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : ¬ x % 2 ^ 32 % 2 ^ 64 < y % 2 ^ 32 % 2 ^ 64) : y ≤ x := by
  rw [mod32_64_eq hx, mod32_64_eq hy] at h
  exact Nat.le_of_not_lt h

private theorem zext32_eq_of_not_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h1 : ¬ x % 2 ^ 32 % 2 ^ 64 < y % 2 ^ 32 % 2 ^ 64)
    (h2 : ¬ y % 2 ^ 32 % 2 ^ 64 < x % 2 ^ 32 % 2 ^ 64) : x = y :=
  Nat.le_antisymm (zext32_le_of_not_lt hy hx h2) (zext32_le_of_not_lt hx hy h1)

private theorem zext32_gt_nat_of_bv {x n : Nat} (hx : x < 2 ^ 32)
    (h : n < x % 2 ^ 32 % 2 ^ 64) : n < x := by
  rwa [mod32_64_eq hx] at h

private theorem zext32_le_nat_of_not_gt {x n : Nat} (hx : x < 2 ^ 32)
    (h : ¬ n < x % 2 ^ 32 % 2 ^ 64) : x ≤ n := by
  rw [mod32_64_eq hx] at h
  exact Nat.le_of_not_lt h

public theorem brep_toponame_edge_key_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameEdgeKeyCmpSpec xs m Q X →
      Func.wp Γ brep_toponame_edge_key_cmp.body xs m Q X := by
  dsimp [brep_toponame_edge_key_cmp]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, hQ⟩
  rcases hA with ⟨ha0, ha1, ha2, ha3, _, ha5, _, _, la0, la1, la2, la3, _, la5, _, _⟩
  rcases hB with ⟨hb0, hb1, hb2, hb3, _, hb5, _, _, lb0, lb1, lb2, lb3, _, lb5, _, _⟩
  dsimp only [Func.wp, brep_toponame_edge_key_cmp_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load32_m la5; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_m lb5
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : a.key.entityKind < b.key.entityKind := zext32_lt_of_bv ha5 hb5 (by assumption)
        have hcmp : edgeKeyCmp a.key b.key = 0 := by unfold edgeKeyCmp profNatCmp3; simp [hlt]
        simpa [hcmp] using hQ
    · ftactic =>
        have hgt : b.key.entityKind < a.key.entityKind := zext32_lt_of_bv hb5 ha5 (by assumption)
        have hcmp : edgeKeyCmp a.key b.key = 2 := by
          unfold edgeKeyCmp profNatCmp3
          have hne : ¬ a.key.entityKind < b.key.entityKind := Nat.lt_asymm hgt
          simp [hne, hgt]
        simpa [hcmp] using hQ
    · ftactic =>
        have heqK : a.key.entityKind = b.key.entityKind :=
          zext32_eq_of_not_lt ha5 hb5 (by assumption) (by assumption)
        apply wp_load32_m la0; sym => fsteps_nogrp; ftactic =>
        apply wp_load32_m lb0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : a.key.creatorFeature < b.key.creatorFeature :=
                zext32_lt_of_bv ha0 hb0 (by assumption)
              have hcmp : edgeKeyCmp a.key b.key = 0 := by
                unfold edgeKeyCmp profNatCmp3; simp [heqK, hlt]
              simpa [hcmp] using hQ
          · ftactic =>
              have hgt : b.key.creatorFeature < a.key.creatorFeature :=
                zext32_lt_of_bv hb0 ha0 (by assumption)
              have hcmp : edgeKeyCmp a.key b.key = 2 := by
                unfold edgeKeyCmp profNatCmp3
                have hne : ¬ a.key.creatorFeature < b.key.creatorFeature := Nat.lt_asymm hgt
                simp [heqK, hne, hgt]
              simpa [hcmp] using hQ
          · ftactic =>
              have heqC : a.key.creatorFeature = b.key.creatorFeature :=
                zext32_eq_of_not_lt ha0 hb0 (by assumption) (by assumption)
              apply wp_load32_m la1; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m la2
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (aLo, aHi, ()) ml =>
                      m = ml ∧ aLo.toNat = edgeFaceLo a.key ∧ aHi.toNat = edgeFaceHi a.key)
                  · rintro _J0 ⟨aLo, aHi, ⟨⟩⟩ ml ⟨rfl, haLo, haHi⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_m lb1; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_m lb2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64, i64])
                          (P := fun (bLo, bHi, ()) ml =>
                            m = ml ∧ bLo.toNat = edgeFaceLo b.key ∧ bHi.toNat = edgeFaceHi b.key)
                        · rintro _J1 ⟨bLo, bHi, ⟨⟩⟩ ml ⟨rfl, hbLo, hbHi⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : edgeFaceLo a.key < edgeFaceLo b.key := by
                                  have h1 : aLo.toNat < bLo.toNat := by assumption
                                  rwa [haLo, hbLo] at h1
                                have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                  unfold edgeKeyCmp profNatCmp3; simp [heqK, heqC, hlt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have hgt : edgeFaceLo b.key < edgeFaceLo a.key := by
                                  have h1 : bLo.toNat < aLo.toNat := by assumption
                                  rwa [haLo, hbLo] at h1
                                have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                  unfold edgeKeyCmp profNatCmp3
                                  have hne : ¬ edgeFaceLo a.key < edgeFaceLo b.key :=
                                    Nat.lt_asymm hgt
                                  simp [heqK, heqC, hne, hgt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by
                                  have h1 : ¬ aLo.toNat < bLo.toNat := by assumption
                                  have h2 : ¬ bLo.toNat < aLo.toNat := by assumption
                                  rw [haLo, hbLo] at h1 h2
                                  exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
                                have hlt : edgeFaceHi a.key < edgeFaceHi b.key := by
                                  have h1 : aHi.toNat < bHi.toNat := by assumption
                                  rwa [haHi, hbHi] at h1
                                have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                  unfold edgeKeyCmp profNatCmp3; simp [heqK, heqC, heqLo, hlt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by
                                  have h1 : ¬ aLo.toNat < bLo.toNat := by assumption
                                  have h2 : ¬ bLo.toNat < aLo.toNat := by assumption
                                  rw [haLo, hbLo] at h1 h2
                                  exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
                                have hgt : edgeFaceHi b.key < edgeFaceHi a.key := by
                                  have h1 : bHi.toNat < aHi.toNat := by assumption
                                  rwa [haHi, hbHi] at h1
                                have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                  unfold edgeKeyCmp profNatCmp3
                                  have hne : ¬ edgeFaceHi a.key < edgeFaceHi b.key :=
                                    Nat.lt_asymm hgt
                                  simp [heqK, heqC, heqLo, hne, hgt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by
                                  have h1 : ¬ aLo.toNat < bLo.toNat := by assumption
                                  have h2 : ¬ bLo.toNat < aLo.toNat := by assumption
                                  rw [haLo, hbLo] at h1 h2
                                  exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
                                have heqHi : edgeFaceHi a.key = edgeFaceHi b.key := by
                                  have h1 : ¬ aHi.toNat < bHi.toNat := by assumption
                                  have h2 : ¬ bHi.toNat < aHi.toNat := by assumption
                                  rw [haHi, hbHi] at h1 h2
                                  exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
                                apply wp_load32_m la3; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_m lb3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlt : a.key.edgeRank < b.key.edgeRank :=
                                        zext32_lt_of_bv ha3 hb3 (by assumption)
                                      have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        simp [heqK, heqC, heqLo, heqHi, hlt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have hgt : b.key.edgeRank < a.key.edgeRank :=
                                        zext32_lt_of_bv hb3 ha3 (by assumption)
                                      have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        have hne : ¬ a.key.edgeRank < b.key.edgeRank :=
                                          Nat.lt_asymm hgt
                                        simp [heqK, heqC, heqLo, heqHi, hne, hgt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have heqR : a.key.edgeRank = b.key.edgeRank :=
                                        zext32_eq_of_not_lt ha3 hb3 (by assumption) (by assumption)
                                      have hcmp : edgeKeyCmp a.key b.key = 1 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        simp [heqK, heqC, heqLo, heqHi, heqR]
                                      simpa [hcmp] using hQ
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hgt : b.key.faceB < b.key.faceA :=
                                  zext32_lt_of_bv hb2 hb1 (by assumption)
                                refine ⟨rfl, ?_, ?_⟩
                                · rw [bv32_zext64_toNat_m _ hb2]; unfold edgeFaceLo
                                  exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm
                                · rw [bv32_zext64_toNat_m _ hb1]; unfold edgeFaceHi
                                  exact (Nat.max_eq_left (Nat.le_of_lt hgt)).symm
                            · ftactic =>
                                have hle : b.key.faceA ≤ b.key.faceB :=
                                  zext32_le_of_not_lt hb2 hb1 (by assumption)
                                refine ⟨rfl, ?_, ?_⟩
                                · rw [bv32_zext64_toNat_m _ hb1]; unfold edgeFaceLo
                                  exact (Nat.min_eq_left hle).symm
                                · rw [bv32_zext64_toNat_m _ hb2]; unfold edgeFaceHi
                                  exact (Nat.max_eq_right hle).symm
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hgt : a.key.faceB < a.key.faceA :=
                            zext32_lt_of_bv ha2 ha1 (by assumption)
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [bv32_zext64_toNat_m _ ha2]; unfold edgeFaceLo
                            exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm
                          · rw [bv32_zext64_toNat_m _ ha1]; unfold edgeFaceHi
                            exact (Nat.max_eq_left (Nat.le_of_lt hgt)).symm
                      · ftactic =>
                          have hle : a.key.faceA ≤ a.key.faceB :=
                            zext32_le_of_not_lt ha2 ha1 (by assumption)
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [bv32_zext64_toNat_m _ ha1]; unfold edgeFaceLo
                            exact (Nat.min_eq_left hle).symm
                          · rw [bv32_zext64_toNat_m _ ha2]; unfold edgeFaceHi
                            exact (Nat.max_eq_right hle).symm

#assert_std3 brep_toponame_edge_key_cmp_wp

/-! ## 7. `brep_toponame_check_edge_lineage_wp` (`5`) -/

private theorem zext32_eq_bv_iff_prof {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_m a ha] at hn; exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_m a ha]; exact h

private def EdgeEntryOk (entries : List EdgeLineageEntryModel) (feat : Nat)
    (k : Nat) (hk : k < entries.length) : Prop :=
  let e := entries[k]'hk
  e.key.entityKind = 1 ∧
  e.key.creatorFeature ≤ feat ∧
  e.key.faceA ≠ e.key.faceB ∧
  e.key.orientBit ≤ 1 ∧
  e.kept ≤ 1 ∧
  (e.kept = 1 → e.edgeIdx = ((entries.take k).filter fun x => x.kept == 1).length)

public theorem brep_toponame_check_edge_lineage_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_edge_key_cmp" brepTopoNameEdgeKeyCmpSpec) :
    ∀ xs m Q X, brepTopoNameCheckEdgeLineageSpec xs m Q X →
      Func.wp Γ brep_toponame_check_edge_lineage.body xs m Q X := by
  dsimp [brep_toponame_check_edge_lineage]
  rintro ⟨edgesPtr, nBv, featBv, ⟨⟩⟩ m Q X ⟨entries, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64Lt : entries.length < 2 ^ 64 := Nat.lt_trans hLen (by decide)
  have hLen64 := bv_ofNat_toNat_lt hLen64Lt
  dsimp only [Func.wp, brep_toponame_check_edge_lineage_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : entries.length = 0 := by
          have hbv : BitVec.ofNat 64 entries.length = 0#64 := by assumption
          have hn := congrArg BitVec.toNat hbv
          rw [hLen64] at hn; exact hn
        exact fail6_iff_prof fun hOk => Nat.ne_of_gt hOk.1 h0
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hge : 2 ^ 32 ≤ featBv.toNat := by
          have h1 : (0x100000000 : BitVec 64).toNat ≤ featBv.toNat := by assumption
          have hM : (0x100000000 : BitVec 64).toNat = 2 ^ 32 := rfl
          rwa [hM] at h1
        exact fail6_iff_prof fun hOk => Nat.not_lt_of_ge hge hOk.2.1
    · ftactic =>
        have hPos : 0 < entries.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 entries.length ≠ 0#64 := by assumption
          have hz : entries.length = 0 := Nat.eq_zero_of_not_pos h0
          exact hne (by simp [hz])
        have hFeat32 : featBv.toNat < 2 ^ 32 := by
          have h1 : ¬ (0x100000000 : BitVec 64).toNat ≤ featBv.toNat := by assumption
          have hM : (0x100000000 : BitVec 64).toNat = 2 ^ 32 := rfl
          rw [hM] at h1; exact Nat.lt_of_not_ge h1
        -- Loop 1: per-entry field invariants and sequential kept-edge indexing.
        floop_inv
          (inv := fun (keptCnt, i, ()) ml =>
            ml = m ∧ i.toNat ≤ entries.length ∧
            keptCnt.toNat = ((entries.take i.toNat).filter fun x => x.kept == 1).length ∧
            ∀ (k : Nat), k < i.toNat → ∀ (hk : k < entries.length),
              EdgeEntryOk entries featBv.toNat k hk)
          (μ := fun (_, i, ()) => entries.length - i.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
        · rename_i ih hiLe hKeptEq hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < entries.length := by
                  have h1 : i.toNat < (BitVec.ofNat 64 entries.length).toNat := by assumption
                  rwa [hLen64] at h1
                have hKeptLeI : keptCnt.toNat ≤ i.toNat := by
                  rw [hKeptEq]
                  exact Nat.le_trans (List.length_filter_le _ _)
                    (by rw [List.length_take]; exact Nat.min_le_left _ _)
                have hi1Nat := bv_add1_of_lt hiLt hLen64Lt
                have hE := hArr i.toNat hiLt
                rw [← bv64_mul32_bz] at hE
                rcases hE with ⟨hcf32, hfa32, hfb32, _, hori32, hkind32, hidx32, hkept32,
                  lcf, lfa, lfb, _, lori, lkind, lidx, lkept⟩
                let e := entries[i.toNat]'hiLt
                apply wp_load32_m lcf; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lfa; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lfb; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lori; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lkind; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lidx; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_m lkept
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hne : e.key.entityKind ≠ 1 := by
                        intro h1
                        exact (by assumption : BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.entityKind) ≠ 1#64)
                          ((zext32_eq_bv_iff_prof hkind32).mpr h1)
                      exact fail6_iff_prof fun hOk =>
                        hne (hOk.2.2.1 i.toNat hiLt).1
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hgt : featBv.toNat < e.key.creatorFeature :=
                        zext32_gt_nat_of_bv hcf32 (by assumption)
                      exact fail6_iff_prof fun hOk =>
                        Nat.not_lt_of_ge (hOk.2.2.1 i.toNat hiLt).2.1 hgt
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have heq : e.key.faceA = e.key.faceB :=
                        (zext32_eq_iff_prof hfa32 hfb32).mp (by assumption)
                      exact fail6_iff_prof fun hOk =>
                        (hOk.2.2.1 i.toNat hiLt).2.2.1 heq
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hgt : 1 < e.key.orientBit :=
                        zext32_gt_nat_of_bv hori32 (by assumption)
                      exact fail6_iff_prof fun hOk =>
                        Nat.not_lt_of_ge (hOk.2.2.1 i.toNat hiLt).2.2.2.1 hgt
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hgt : 1 < e.kept :=
                        zext32_gt_nat_of_bv hkept32 (by assumption)
                      exact fail6_iff_prof fun hOk =>
                        Nat.not_lt_of_ge (hOk.2.2.1 i.toNat hiLt).2.2.2.2.1 hgt
                  · ftactic =>
                      have hKind1 : e.key.entityKind = 1 := by
                        simpa using (zext32_eq_bv_iff_prof hkind32 (b := 1)).mp (by assumption)
                      have hCfLe : e.key.creatorFeature ≤ featBv.toNat :=
                        zext32_le_nat_of_not_gt hcf32 (by assumption)
                      have hFaceNe : e.key.faceA ≠ e.key.faceB :=
                        fun h => (by assumption : BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.faceA) ≠ BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.faceB)) ((zext32_eq_iff_prof hfa32 hfb32).mpr h)
                      have hOriLe1 : e.key.orientBit ≤ 1 :=
                        zext32_le_nat_of_not_gt hori32 (by assumption)
                      have hKeptLe1 : e.kept ≤ 1 :=
                        zext32_le_nat_of_not_gt hkept32 (by assumption)
                      apply wp_join_group (ts := [])
                        (P := fun _ ml => m = ml ∧ (e.kept = 1 → e.edgeIdx = keptCnt.toNat))
                      · rintro _J0 ⟨⟩ ml ⟨rfl, hSeqCur⟩
                        dsimp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change entries.length - (i + 1#64).toNat <
                                entries.length - i.toNat
                              rw [hi1Nat]; exact nat_sub_succ_lt hiLt
                          · ftactic =>
                              have hKeptSumLt : keptCnt.toNat + e.kept < 2 ^ 64 :=
                                Nat.lt_of_le_of_lt (Nat.add_le_add hKeptLeI hKeptLe1)
                                  (Nat.lt_of_le_of_lt hiLt hLen64Lt)
                              have hKeptAdd :
                                  (keptCnt + BitVec.zeroExtend 64
                                    (BitVec.ofNat 32 e.kept)).toNat =
                                  keptCnt.toNat + e.kept := by
                                rw [BitVec.toNat_add, bv32_zext64_toNat_m _ hkept32,
                                  Nat.mod_eq_of_lt hKeptSumLt]
                              refine ⟨rfl, by
                                  change (i + 1#64).toNat ≤ entries.length; rw [hi1Nat]; exact hiLt,
                                ?_, fun k hk hkL => ?_⟩
                              · change (keptCnt + BitVec.zeroExtend 64
                                    (BitVec.ofNat 32 e.kept)).toNat =
                                  ((entries.take (i + 1#64).toNat).filter
                                    fun x => x.kept == 1).length
                                rw [hKeptAdd, hi1Nat,
                                  filter_take_succ_len _ entries i.toNat hiLt, ← hKeptEq]
                                dsimp only [e] at hKeptLe1 ⊢
                                rcases nat_eq_zero_or_one hKeptLe1 with hk0 | hk1
                                · simp [hk0]
                                · simp [hk1]
                              · change k < (i + 1#64).toNat at hk
                                by_cases hkeq : k = i.toNat
                                · subst hkeq
                                  exact ⟨hKind1, hCfLe, hFaceNe, hOriLe1, hKeptLe1,
                                    fun hk1 => by rw [hSeqCur hk1, hKeptEq]⟩
                                · exact hPrev k (nat_lt_succ_of_le_ne (hi1Nat ▸ hk) hkeq) hkL
                      · intro J0 hJ0
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hk1 : e.kept = 1 := by
                                simpa using (zext32_eq_bv_iff_prof hkept32 (b := 1)).mp
                                  (by assumption)
                              have hne : e.edgeIdx ≠ keptCnt.toNat :=
                                fun h => (by assumption : BitVec.zeroExtend 64
                                  (BitVec.ofNat 32 e.edgeIdx) ≠ keptCnt)
                                  ((zext32_eq_bv_iff_prof hidx32).mpr h)
                              exact fail6_iff_prof fun hOk => by
                                have hseq := (hOk.2.2.1 i.toNat hiLt).2.2.2.2.2 hk1
                                exact hne (by rw [hseq, ← hKeptEq])
                          · ftactic =>
                              exact ⟨rfl, fun _ =>
                                (zext32_eq_bv_iff_prof hidx32).mp (by assumption)⟩
                          · ftactic =>
                              have hne1 : e.kept ≠ 1 :=
                                fun h => (by assumption : BitVec.zeroExtend 64
                                  (BitVec.ofNat 32 e.kept) ≠ 1#64)
                                  ((zext32_eq_bv_iff_prof hkept32 (b := 1#64)).mpr h)
                              exact ⟨rfl, fun h1 => absurd h1 hne1⟩
            · ftactic =>
                have hiEnd : i.toNat = entries.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 entries.length).toNat := by assumption
                  exact nat_eq_of_le_not_lt hiLe (hLen64 ▸ hge)
                have hAllEntries : ∀ (k : Nat) (hk : k < entries.length),
                    EdgeEntryOk entries featBv.toNat k hk :=
                  fun k hk => hPrev k (hiEnd ▸ hk) hk
                -- Loop 2: strict adjacent canonical provenance key order.
                floop_inv
                  (inv := fun (j, ()) ml =>
                    ml = m ∧ j.toNat + 1 ≤ entries.length ∧
                    ∀ (k : Nat), k < j.toNat → ∀ (hk : k + 1 < entries.length),
                      edgeKeyLt (entries[k]'(Nat.lt_of_succ_lt hk)).key (entries[k + 1]'hk).key)
                  (μ := fun (j, ()) => entries.length - (j.toNat + 1))
                · fjump
                  exact ⟨rfl, hPos, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
                · rename_i ihJ hjLe hAdjPrev
                  have hj1Nat := bv_add1_toNat (x := j) (Nat.lt_of_le_of_lt hjLe hLen64Lt)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat + 1 < entries.length := by
                          have h1 : (j + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                            assumption
                          change (j + 1#64).toNat < _ at h1
                          rwa [hj1Nat, hLen64] at h1
                        have hjLt0 : j.toNat < entries.length := Nat.lt_of_succ_lt hjLt
                        have hEj : EdgeLineageEntryAt (edgesPtr + j * (32 : BitVec 64))
                            (entries[j.toNat]'hjLt0) m := by
                          rw [bv64_mul32_bz]; exact hArr j.toNat hjLt0
                        have hEj1 : EdgeLineageEntryAt (edgesPtr + (j + 1#64) * (32 : BitVec 64))
                            (entries[j.toNat + 1]'hjLt) m := by
                          rw [bv64_mul32_bz, hj1Nat]; exact hArr (j.toNat + 1) hjLt
                        apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
                        refine ⟨entries[j.toNat]'hjLt0, entries[j.toNat + 1]'hjLt,
                          hEj, hEj1, ?_⟩
                        sym =>
                          fsteps
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              refine fail6_iff_prof fun hOk => ?_
                              have hlt : edgeKeyCmp (entries[j.toNat]'hjLt0).key
                                  (entries[j.toNat + 1]'hjLt).key = 0 :=
                                hOk.2.2.2 j.toNat (j.toNat + 1) hjLt0 hjLt (Nat.lt_succ_self _)
                              exact (by assumption : BitVec.ofNat 64
                                (edgeKeyCmp (entries[j.toNat]'hjLt0).key
                                  (entries[j.toNat + 1]'hjLt).key) ≠ 0#64) (by simp [hlt])
                          · ftactic =>
                              change entries.length - ((j + 1#64).toNat + 1) <
                                entries.length - (j.toNat + 1)
                              rw [hj1Nat]; exact nat_sub_succ_lt hjLt
                          · ftactic =>
                              have hZero : edgeKeyCmp (entries[j.toNat]'hjLt0).key
                                  (entries[j.toNat + 1]'hjLt).key = 0 := by
                                have hbv : BitVec.ofNat 64
                                    (edgeKeyCmp (entries[j.toNat]'hjLt0).key
                                      (entries[j.toNat + 1]'hjLt).key) = 0#64 := by assumption
                                have hnat := congrArg BitVec.toNat hbv
                                rcases edgeKeyCmp_values (entries[j.toNat]'hjLt0).key
                                    (entries[j.toNat + 1]'hjLt).key with h | h | h <;>
                                  simp [h] at hnat ⊢
                              refine ⟨rfl, by
                                  change (j + 1#64).toNat + 1 ≤ entries.length
                                  rw [hj1Nat]; exact hjLt,
                                fun k hk hkL => ?_⟩
                              change k < (j + 1#64).toNat at hk
                              by_cases hkeq : k = j.toNat
                              · subst hkeq; exact hZero
                              · exact hAdjPrev k (nat_lt_succ_of_le_ne (hj1Nat ▸ hk) hkeq) hkL
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                        have hjEnd : j.toNat + 1 = entries.length := by
                          have hge : ¬ (j + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                            assumption
                          change ¬ (j + 1#64).toNat < _ at hge
                          rw [hj1Nat, hLen64] at hge
                          exact nat_eq_of_le_not_lt hjLe hge
                        have hSorted : EdgeTableSorted entries :=
                          edgeTableSorted_of_adj entries fun k hk =>
                            hAdjPrev k (by rw [← hjEnd] at hk; exact Nat.lt_of_succ_lt_succ hk) hk
                        exact ⟨fun _ => ⟨hPos, hFeat32, hAllEntries, hSorted⟩, fun _ => rfl⟩

#assert_std3 brep_toponame_check_edge_lineage_wp

/-! ## 8. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepProfilesCertUnit`) -/

@[expose] public def brepProfilesCertEnv : Env :=
  Env.ofTable brepProfilesCertSpecs

public theorem brepProfilesCertSegCert :
    SegCert [] brepProfilesCert_fns brepProfilesCertSpecs := by
  intro Γ _ hOwn
  have hBnd : Γ.Has "brep_prof_basis3_bounded" brepProfBasis3BoundedSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_bounded", [i64], [i64], brepProfBasis3BoundedSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hDet : Γ.Has "brep_prof_basis3_det" brepProfBasis3DetSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_det", [i64], [i64], brepProfBasis3DetSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hHouse : Γ.Has "brep_prof_basis3_householder_ok" brepProfBasis3HouseholderOkSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_householder_ok", [i64], [i64],
      brepProfBasis3HouseholderOkSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hRest : Γ.Has "brep_prof_basis3_restore_ok" brepProfBasis3RestoreOkSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_restore_ok", [i64, i64], [i64],
      brepProfBasis3RestoreOkSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hCmp : Γ.Has "brep_toponame_edge_key_cmp" brepTopoNameEdgeKeyCmpSpec :=
    hOwn.has (e := ⟨"brep_toponame_edge_key_cmp", [i64, i64], [i64],
      brepTopoNameEdgeKeyCmpSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  simp only [TableImpl, brepProfilesCert_fns, brepProfilesCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_bounded_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_det_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_householder_ok_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_restore_ok_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_arc2d_exact_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_revolve_bounds_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_mirror_det_flip_wp Γ hBnd hDet hHouse hRest⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_edge_key_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_check_edge_lineage_wp Γ hCmp⟩,
    trivial⟩

public theorem brepProfilesCertMod_checkAcyclic : brepProfilesCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepProfilesCert_allFns_wf : AllFns Fn.Wf brepProfilesCertMod.fns := by
  simp only [AllFns, brepProfilesCertMod, brepProfilesCert_fns]
  exact ⟨brep_prof_basis3_bounded_wf, brep_prof_basis3_det_wf,
    brep_prof_basis3_householder_ok_wf, brep_prof_basis3_restore_ok_wf,
    brep_prof_check_arc2d_exact_wf, brep_prof_check_revolve_bounds_wf,
    brep_prof_check_mirror_det_flip_wf, brep_toponame_edge_key_cmp_wf,
    brep_toponame_check_edge_lineage_wf, trivial⟩

public theorem brepProfilesCertSpecs_sigs :
    brepProfilesCertSpecs.map SpecEntry.sig = brepProfilesCertMod.fns.map Fn.sig := by
  rfl

public theorem brepProfilesCertMod_ok :
    ModuleOk brepProfilesCertEnv brepProfilesCertMod :=
  ModuleOk.ofCanonicalSigs brepProfilesCertMod_checkAcyclic brepProfilesCert_allFns_wf
    brepProfilesCertSpecs_sigs fun Γ hSat => brepProfilesCertSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepProfilesCertUnit : QbeUnit :=
  ⟨brepProfilesCertMod, brepProfilesCertEnv, brepProfilesCertMod_ok⟩

#assert_std3 brepProfilesCertEnv
#assert_std3 brepProfilesCertSegCert
#assert_std3 brepProfilesCertMod_checkAcyclic
#assert_std3 brepProfilesCert_allFns_wf
#assert_std3 brepProfilesCertSpecs_sigs
#assert_std3 brepProfilesCertMod_ok
#assert_std3 brepProfilesCertUnit

end LeanQbe.T.Examples.BRep.Proofs
