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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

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
open LeanQbe.T.FC.Index64
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Dcel2DCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Private Load, BitVec, Arithmetic & Array-Accessor Micro-Kit -/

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

private theorem lt64_of_58_dc {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem add1_lt64_of_lt58_dc {a b : Nat} (hab : a < b) (hb : b < 2 ^ 58) : a + 1 < 2 ^ 64 :=
  lt64_of_58_dc (Nat.lt_of_le_of_lt hab hb)
private theorem bv_pos_of_ne0_dc {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem ofNat_pos_of_ne0_dc {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => h (h0 ▸ rfl)
private theorem mod64_dc {n : Nat} (hn : n < 2 ^ 64) : n % 2 ^ 64 = n := Nat.mod_eq_of_lt hn
private theorem mod32_64_dc {n : Nat} (hn : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem raw_sub_ofNat_dc {n : Nat} {x : BitVec 64} (hn : n < 2 ^ 64) (hle : x.toNat ≤ n) :
    (2 ^ 64 - x.toNat + n) % 2 ^ 64 = n - x.toNat := by
  have h1 : (BitVec.ofNat 64 n - x).toNat = (2 ^ 64 - x.toNat + n) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [← h1, bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hn]; exact hle),
    bv64_ofNat_toNat_of_lt hn]

private theorem nat_le_dc {x y na nb : Nat} (hx : x = na) (hy : y = nb) (h : x ≤ y) : na ≤ nb :=
  hx ▸ hy ▸ h
private theorem nat_lt_dc {x y na nb : Nat} (hx : x = na) (hy : y = nb) (h : x < y) : na < nb :=
  hx ▸ hy ▸ h
private theorem nat_not_le_dc {x y na nb : Nat} (hx : x = na) (hy : y = nb) (h : ¬ x ≤ y) :
    nb < na := Nat.lt_of_not_le (hx ▸ hy ▸ h)
private theorem nat_not_lt_dc {x y na nb : Nat} (hx : x = na) (hy : y = nb) (h : ¬ x < y) :
    nb ≤ na := Nat.le_of_not_lt (hx ▸ hy ▸ h)
private theorem loop_dec_dc {n : Nat} {i : BitVec 64} (hi : i.toNat < n)
    (hi1 : (i + 1#64).toNat = i.toNat + 1) : n - (i + 1#64).toNat < n - i.toNat :=
  hi1 ▸ Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)
private theorem loop_le_succ_dc {n : Nat} {i : BitVec 64} (hi : i.toNat < n)
    (hi1 : (i + 1#64).toNat = i.toNat + 1) : (i + 1#64).toNat ≤ n := hi1 ▸ hi
private theorem lt_of_lt_add1_ne_dc {k : Nat} {i : BitVec 64}
    (hi1 : (i + 1#64).toNat = i.toNat + 1) (h : k < (i + 1#64).toNat) (hne : k ≠ i.toNat) :
    k < i.toNat := by rw [hi1] at h; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne

private theorem bv32_zext64_toNat_dc (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv64_mul32_dc (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem bv64_mul64_dc (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem bv64_ofInt_toInt_dc {v : Int} (hv : dcel2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

private theorem bv64_ofInt_eq_iff_dc {a b : Int}
    (ha : dcel2dInI64Range a) (hb : dcel2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_dc ha, bv64_ofInt_toInt_dc hb] at hi; exact hi
  · intro h; subst h; rfl

private theorem bv64_ofInt_eq_zero_iff_dc {v : Int} (hv : dcel2dInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  bv64_ofInt_eq_iff_dc (b := 0) hv ⟨by decide, by decide⟩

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
    exact ⟨fun _ => Int.not_lt.mp h, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => Bool.noConfusion hf, fun hle => absurd h (Int.not_lt.mpr hle)⟩

private theorem bv64_ofInt_mul_dc (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

private theorem bv64_ofInt_sub_dc (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem bv64_shift_le_iff_dc {v : Int} (hv : dcel2dInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have hB64 : B < 2 ^ 64 := Nat.lt_trans hB (by decide)
  have hBInt : (B : Int) < 2 ^ 60 := Int.ofNat_lt.mpr hB
  rw [show ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 = (BitVec.ofInt 64 (v + (B : Int))).toNat by
    rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hB64]]
  constructor
  · intro hle
    have h2w : 2 * (BitVec.ofInt 64 (v + (B : Int))).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_left hB (by decide : 0 < 2)) (by decide : 0 < 2)) (by decide))
    have hPos : (BitVec.ofInt 64 (v + (B : Int))).toInt =
        ((BitVec.ofInt 64 (v + (B : Int))).toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [h2w, ↓reduceIte]
    have hNonneg : 0 ≤ (BitVec.ofInt 64 (v + (B : Int))).toInt := hPos ▸ Int.natCast_nonneg _
    have hLe2B : (BitVec.ofInt 64 (v + (B : Int))).toInt ≤ ((2 * B : Nat) : Int) :=
      hPos ▸ Int.ofNat_le.mpr hle
    by_cases hlt : v + (B : Int) < 2 ^ 63
    · have hEq : (BitVec.ofInt 64 (v + (B : Int))).toInt = v + (B : Int) :=
        BitVec.toInt_ofInt_eq_self (by decide)
          (Int.le_trans hv.1 (Int.le_add_of_nonneg_right (Int.natCast_nonneg B))) hlt
      rw [hEq] at hNonneg hLe2B
      refine ⟨?_, ?_⟩
      · have h1 := Int.add_le_add_right hNonneg (-(B : Int))
        rwa [Int.zero_add, Int.add_neg_cancel_right] at h1
      · rw [Nat.two_mul, Int.natCast_add] at hLe2B
        exact Int.le_of_add_le_add_right hLe2B
    · have hge : (2 ^ 63 : Int) ≤ v + (B : Int) := Int.not_lt.mp hlt
      have hsub : BitVec.ofInt 64 (v + (B : Int)) = BitVec.ofInt 64 (v + (B : Int) - 2 ^ 64) := by
        rw [← bv64_ofInt_sub_dc]; simp
      have h1 : v + (B : Int) < 2 ^ 63 + 2 ^ 60 := Int.add_lt_add hv.2 hBInt
      have hEq : (BitVec.ofInt 64 (v + (B : Int))).toInt = v + (B : Int) - 2 ^ 64 := by
        rw [hsub]
        exact BitVec.toInt_ofInt_eq_self (by decide)
          (by rw [show (-2 ^ 63 : Int) = 2 ^ 63 - 2 ^ 64 by decide]
              exact Int.sub_le_sub_right hge _)
          (Int.lt_of_lt_of_le (Int.sub_lt_sub_right h1 _) (by decide))
      rw [hEq] at hNonneg
      exact absurd hNonneg (Int.not_le.mpr
        (Int.lt_of_lt_of_le (Int.sub_lt_sub_right h1 _) (by decide)))
  · rintro ⟨hlo, hhi⟩
    have hnn : 0 ≤ v + (B : Int) := by
      have h1 := Int.add_le_add_right hlo (B : Int)
      have h0 : -(B : Int) + (B : Int) = 0 := by
        rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_self]
      rwa [h0] at h1
    have hup : v + (B : Int) ≤ ((2 * B : Nat) : Int) := by
      rw [Nat.two_mul, Int.natCast_add]; exact Int.add_le_add_right hhi _
    have hEqN : (((v + (B : Int)).toNat : Nat) : Int) = v + (B : Int) := Int.toNat_of_nonneg hnn
    have hLeN : (v + (B : Int)).toNat ≤ 2 * B := Int.ofNat_le.mp (hEqN ▸ hup)
    have hLt64 : (v + (B : Int)).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hLeN
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hB (by decide : 0 < 2)) (by decide))
    rw [← hEqN, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact hLeN

private theorem bv64_shift_not_gt_1m_dc {v : Int} (hv : dcel2dInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    -dcel2dTangentBound ≤ v ∧ v ≤ dcel2dTangentBound :=
  (bv64_shift_le_iff_dc hv (B := 1048576) (by decide)).mp (Nat.le_of_not_lt h)

private theorem bv64_shift_gt_1m_dc {v : Int} (hv : dcel2dInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ (-dcel2dTangentBound ≤ v ∧ v ≤ dcel2dTangentBound) := fun hb =>
  Nat.not_le.mpr h ((bv64_shift_le_iff_dc hv (B := 1048576) (by decide)).mpr hb)

private theorem zext32_eq_iff_dc {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔ a = b :=
  ⟨fun h => by have hn := congrArg BitVec.toNat h
               rwa [bv32_zext64_toNat_dc a ha, bv32_zext64_toNat_dc b hb] at hn,
   fun h => h ▸ rfl⟩

private theorem zext32_eq_bv_iff_dc {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat :=
  ⟨fun h => bv32_zext64_toNat_dc a ha ▸ congrArg BitVec.toNat h,
   fun h => BitVec.eq_of_toNat_eq ((bv32_zext64_toNat_dc a ha).trans h)⟩

private theorem bv32_ofNat_eq_iff_dc {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b :=
  ⟨fun h => by
    have hn := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn,
   fun h => h ▸ rfl⟩

private theorem bv64_or_eq_zero_iff_dc (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  refine ⟨fun h => ⟨BitVec.eq_of_getElem_eq fun k hk => ?_, BitVec.eq_of_getElem_eq fun k hk => ?_⟩,
    fun ⟨hx, hy⟩ => by rw [hx, hy]; rfl⟩
  · have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
    simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.1
  · have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
    simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.2

private theorem bv64_and1_eq_zero_iff_dc (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  exact ⟨fun h => h1 ▸ congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (h1.trans h)⟩

private theorem fail0_iff_dc {P : Prop} (hNot : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail0_zext_ne_dc {P : Prop} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ BitVec.zeroExtend 64 (BitVec.ofNat 32 b))
    (hP : P → a = b) : (0#64 : BitVec 64) = 1#64 ↔ P :=
  fail0_iff_dc fun hp => hne ((zext32_eq_iff_dc ha hb).mpr (hP hp))

private theorem fail0_zext_bv_ne_dc {P : Prop} {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ b) (hP : P → a = b.toNat) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  fail0_iff_dc fun hp => hne ((zext32_eq_bv_iff_dc ha).mpr (hP hp))

private theorem fail0_ofNat_bv_ne_dc {P : Prop} {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (hne : BitVec.ofNat 64 a ≠ b) (hP : P → a = b.toNat) : (0#64 : BitVec 64) = 1#64 ↔ P :=
  fail0_iff_dc fun hp =>
    hne (BitVec.eq_of_toNat_eq ((bv64_ofNat_toNat_of_lt ha).trans (hP hp)))

private theorem fail0_bv32_ne_dc {P : Prop} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hne : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b) (hP : P → a = b) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  fail0_iff_dc fun hp => hne ((bv32_ofNat_eq_iff_dc ha hb).mpr (hP hp))

private theorem fail6_iff_dc {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_zext_ne_dc {P : Prop} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ BitVec.zeroExtend 64 (BitVec.ofNat 32 b))
    (hP : P → a = b) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_dc fun hp => hne ((zext32_eq_iff_dc ha hb).mpr (hP hp))

private theorem fail6_zext_bv_ne_dc {P : Prop} {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ b)
    (hP : P → a = b.toNat) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_dc fun hp => hne ((zext32_eq_bv_iff_dc ha).mpr (hP hp))

private theorem fail6_bv32_ne_dc {P : Prop} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hne : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b)
    (hP : P → a = b) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_dc fun hp => hne ((bv32_ofNat_eq_iff_dc ha hb).mpr (hP hp))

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
  rw [bv64_mul32_dc, bv64_ofNat_toNat_of_lt (lt64_of_58_dc (Nat.lt_trans hn hArr.1))]
  exact hArr.2 n hn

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
  dsimp only [brep_dcel2d_angle_lt]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haBnd, hbBnd, hQ⟩
  rcases hA with ⟨_, _, _, _, haxR, hayR, hakR, _, _, _, _, _, lax, lay, lak, _⟩
  rcases hB with ⟨_, _, _, _, hbxR, hbyR, hbkR, _, _, _, _, _, lbx, lby, lbk, _⟩
  have h0R : dcel2dInI64Range 0 := ⟨by decide, by decide⟩
  have hCrBnd := dcel2dAngleLt_cross_in_i64 haBnd hbBnd
  have hCrR : dcel2dInI64Range (a.tx * b.ty - a.ty * b.tx) :=
    ⟨Int.le_trans (by decide) hCrBnd.1, Int.lt_of_le_of_lt hCrBnd.2 (by decide)⟩
  have hHaLt : dcel2dHalfPlane a.tx a.ty < 2 := by unfold dcel2dHalfPlane; split <;> decide
  have hHbLt : dcel2dHalfPlane b.tx b.ty < 2 := by unfold dcel2dHalfPlane; split <;> decide
  have hHaM := mod64_dc (Nat.lt_trans hHaLt (by decide))
  have hHbM := mod64_dc (Nat.lt_trans hHbLt (by decide))
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [bv64_ofInt_mul_dc, bv64_ofInt_mul_dc, bv64_ofInt_sub_dc]
  dsimp only [Func.wp, brep_dcel2d_angle_lt_body]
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
                    exact ⟨fun _ => Or.inl (nat_lt_dc hHaM hHbM (by assumption)), fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hgt := nat_lt_dc hHbM hHaM (by assumption)
                    exact fail0_iff_dc fun h => by
                      rcases h with h1 | ⟨h2, _⟩
                      · exact Nat.lt_irrefl _ (Nat.lt_trans h1 hgt)
                      · exact Nat.lt_irrefl _ (h2 ▸ hgt)
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH := Nat.le_antisymm
                      (nat_not_lt_dc hHbM hHaM (by assumption))
                      (nat_not_lt_dc hHaM hHbM (by assumption))
                    have hslt : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = true := by assumption
                    rw [hCrEq] at hslt
                    have hpos := (bv64_ofInt_slt_true_iff_dc h0R hCrR).mp hslt
                    exact ⟨fun _ => Or.inr ⟨hEqH, Or.inl hpos⟩, fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH := Nat.le_antisymm
                      (nat_not_lt_dc hHbM hHaM (by assumption))
                      (nat_not_lt_dc hHaM hHbM (by assumption))
                    have hslt : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = true := by
                      assumption
                    rw [hCrEq] at hslt
                    have hneg := (bv64_ofInt_slt_true_iff_dc hCrR h0R).mp hslt
                    exact fail0_iff_dc fun h => by
                      rcases h with h1 | ⟨_, h2 | ⟨h3, _⟩⟩
                      · exact Nat.lt_irrefl _ (hEqH ▸ h1)
                      · exact Int.lt_irrefl _ (Int.lt_trans h2 hneg)
                      · exact Int.lt_irrefl _ (h3 ▸ hneg)
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH := Nat.le_antisymm
                      (nat_not_lt_dc hHbM hHaM (by assumption))
                      (nat_not_lt_dc hHaM hHbM (by assumption))
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hCr0 := Int.le_antisymm
                      ((bv64_ofInt_slt_false_iff_dc h0R hCrR).mp h1)
                      ((bv64_ofInt_slt_false_iff_dc hCrR h0R).mp h2)
                    have hkLt := (bv64_ofInt_slt_true_iff_dc hakR hbkR).mp (by assumption)
                    exact ⟨fun _ => Or.inr ⟨hEqH, Or.inr ⟨hCr0, hkLt⟩⟩, fun _ => rfl⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH := Nat.le_antisymm
                      (nat_not_lt_dc hHbM hHaM (by assumption))
                      (nat_not_lt_dc hHaM hHbM (by assumption))
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hle := (bv64_ofInt_slt_false_iff_dc h0R hCrR).mp h1
                    have hkGe := (bv64_ofInt_slt_false_iff_dc hakR hbkR).mp (by assumption)
                    exact fail0_iff_dc fun h => by
                      rcases h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
                      · exact Nat.lt_irrefl _ (hEqH ▸ h1)
                      · exact Int.not_lt.mpr hle h2
                      · exact Int.not_lt.mpr hkGe h3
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
                    have hb1 := (dcel2dHalfPlane_eq_one_iff b.tx b.ty).mpr fun h =>
                      h.elim (Int.not_lt.mpr hbyLe) (fun h2 => Int.not_lt.mpr hbxLe h2.2)
                    exact ⟨rfl, by rw [hb1]; rfl⟩
                · ftactic =>
                    have hbyLe := (bv64_ofInt_slt_false_iff_dc h0R hbyR).mp (by assumption)
                    have hbyNe : b.ty ≠ 0 := fun h =>
                      (by assumption : BitVec.ofInt 64 b.ty ≠ 0#64)
                        ((bv64_ofInt_eq_zero_iff_dc hbyR).mpr h)
                    have hb1 := (dcel2dHalfPlane_eq_one_iff b.tx b.ty).mpr fun h =>
                      h.elim (Int.not_lt.mpr hbyLe) (fun h2 => hbyNe h2.1)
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
              have ha1 := (dcel2dHalfPlane_eq_one_iff a.tx a.ty).mpr fun h =>
                h.elim (Int.not_lt.mpr hayLe) (fun h2 => Int.not_lt.mpr haxLe h2.2)
              exact ⟨rfl, by rw [ha1]; rfl⟩
          · ftactic =>
              have hayLe := (bv64_ofInt_slt_false_iff_dc h0R hayR).mp (by assumption)
              have hayNe : a.ty ≠ 0 := fun h =>
                (by assumption : BitVec.ofInt 64 a.ty ≠ 0#64)
                  ((bv64_ofInt_eq_zero_iff_dc hayR).mpr h)
              have ha1 := (dcel2dHalfPlane_eq_one_iff a.tx a.ty).mpr fun h =>
                h.elim (Int.not_lt.mpr hayLe) (fun h2 => hayNe h2.1)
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
      have hdiv : 4 / 2 ^ (k + 3) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 3 k)))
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
  · rw [h0, show BitVec.zeroExtend 64 ((0#32 : BitVec 32) >>> 2#32) = 0#64 by decide]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hori with rfl | rfl <;> simp
  · rw [h4, show BitVec.zeroExtend 64 ((4#32 : BitVec 32) >>> 2#32) = 1#64 by decide]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hori with rfl | rfl <;> simp

private theorem bv32_bit0_cases_dc (fl : BitVec 32) :
    fl &&& 1#32 = 0#32 ∨ fl &&& 1#32 = 1#32 := by
  have h1 : (fl &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem bv32_bit0_zext64_eq_iff_dc (fl : BitVec 32) {hc : BitVec 64}
    (h01 : hc = 0#64 ∨ hc = 1#64) :
    BitVec.zeroExtend 64 (fl &&& 1#32) = hc ↔
    ((fl &&& dcel2dCycHasConicFlag) ≠ 0#32 ↔ hc = 1#64) := by
  change _ ↔ ((fl &&& 1#32) ≠ 0#32 ↔ hc = 1#64)
  rcases bv32_bit0_cases_dc fl with h0 | h1
  · rw [h0]; rcases h01 with rfl | rfl <;> simp
  · rw [h1]; rcases h01 with rfl | rfl <;> simp

public theorem brep_dcel2d_check_one_cycle_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckOneCycleSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_one_cycle.body xs m Q X := by
  dsimp only [brep_dcel2d_check_one_cycle]
  rintro ⟨hesPtr, nHeBv, cycPtr, ⟨⟩⟩ m Q X ⟨hes, cyc, rfl, hArrH, hCyc, hQ⟩
  have hLenH := hArrH.1
  have hLenHM := mod64_dc (lt64_of_58_dc hLenH)
  rcases hCyc with ⟨hFid32, hRep32, hClen32, hOri32, _, _, _,
    lFid, lRep, lClen, lOri, _, lCfl, _, _⟩
  have hRepN := bv32_zext64_toNat_dc cyc.repHe hRep32
  have hRepM := mod32_64_dc hRep32
  have hClenM := mod32_64_dc hClen32
  have hOriM := mod32_64_dc hOri32
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  dsimp only [Func.wp, brep_dcel2d_check_one_cycle_body]
  apply wp_load32_dc lRep; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lClen; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lFid; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lOri; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_dc lCfl
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        exact fail0_iff_dc fun hOk =>
          Nat.not_lt.mpr (nat_le_dc hLenHM hRepM (by assumption)) hOk.1
    · ftactic => exact Or.inl rfl
    · ftactic =>
        exact fail0_iff_dc fun hOk =>
          Nat.not_le.mpr (nat_lt_dc hClenM h2N (by assumption)) hOk.2.1
    · ftactic => exact Or.inl rfl
    · ftactic =>
        exact fail0_iff_dc fun hOk =>
          Nat.not_le.mpr (nat_lt_dc hLenHM hClenM (by assumption)) hOk.2.2.1
    · ftactic => exact Or.inl rfl
    · ftactic =>
        exact fail0_iff_dc fun hOk =>
          Nat.not_le.mpr (nat_lt_dc h1N hOriM (by assumption)) hOk.2.2.2.1
    · ftactic =>
        have hRepLt := nat_not_le_dc hLenHM hRepM (by assumption)
        have hClenGe2 := nat_not_lt_dc hClenM h2N (by assumption)
        have hClenLe := nat_not_lt_dc hLenHM hClenM (by assumption)
        have hOriLe1 := nat_not_lt_dc h1N hOriM (by assumption)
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
          refine ⟨rfl, Nat.zero_le _, by simp [hRepN, dcel2dNextIter], Or.inl rfl,
            ⟨fun hc => absurd hc (by decide), fun hf => by simp [dcel2dCycleHasConic] at hf⟩,
            fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        · rename_i ih hStLe hCurEq hHc01 hHcIff hPrev
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hStLt := nat_lt_dc (rfl : step.toNat = step.toNat) hClenM (by assumption)
                exact fail0_iff_dc fun hOk =>
                  Nat.not_lt.mpr (nat_le_dc hLenHM hCurEq (by assumption))
                    (hOk.2.2.2.2.1 step.toNat hStLt).1
            · ftactic =>
                have hStLt := nat_lt_dc (rfl : step.toNat = step.toNat) hClenM (by assumption)
                have hSt1Nat := bv64_add1_toNat
                  (add1_lt64_of_lt58_dc (Nat.lt_of_lt_of_le hStLt hClenLe) hLenH)
                have hCurLt := nat_not_le_dc hLenHM (rfl : cur.toNat = cur.toNat) (by assumption)
                have hH := heArr_at_bv hArrH cur hCurLt
                have hNx32 := hH.2.2.2.1
                have hHFid32 := hH.2.2.2.2.2.1
                let he := hes[cur.toNat]'hCurLt
                have hHeEq : hes.getD (dcel2dNextIter hes step.toNat cyc.repHe) default = he := by
                  rw [← hCurEq, list_getD_eq_getElem hes default hCurLt]
                apply wp_load32_dc hH.2.2.2.2.2.2.2.2.2.2.2.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      exact fail0_zext_ne_dc hHFid32 hFid32 (by assumption) fun hOk => by
                        have h := (hOk.2.2.2.2.1 step.toNat hStLt).2.1
                        rwa [hHeEq] at h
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
                                have hNxN := bv32_zext64_toNat_dc he.next hNx32
                                have hNxM := mod32_64_dc hNx32
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inl rfl
                                  · ftactic =>
                                      exact fail0_iff_dc fun hOk => by
                                        have h := (hOk.2.2.2.2.1 step.toNat hStLt).2.2.2.2
                                        rw [hHeEq] at h
                                        exact Nat.not_lt.mpr
                                          (nat_le_dc hLenHM hNxM (by assumption)) h
                                  · ftactic => exact loop_dec_dc hStLt hSt1Nat
                                  · ftactic =>
                                      have hNxLt := nat_not_le_dc hLenHM hNxM (by assumption)
                                      refine ⟨rfl, loop_le_succ_dc hStLt hSt1Nat, ?_, hHc'01, ?_,
                                        fun s hs => ?_⟩
                                      · change (BitVec.zeroExtend 64
                                            (BitVec.ofNat 32 he.next)).toNat =
                                          dcel2dNextIter hes (step + 1#64).toNat cyc.repHe
                                        rw [hSt1Nat, dcel2dNextIter_succ_right, hHeEq]
                                        exact hNxN
                                      · change hc' = 1#64 ↔
                                          dcel2dCycleHasConic hes (step + 1#64).toNat cyc.repHe
                                        rw [hSt1Nat]; exact hHc'Iff
                                      · by_cases hseq : s = step.toNat
                                        · subst hseq
                                          exact ⟨hCurEq ▸ hCurLt, hFidOk, hMinOk, hOutOk,
                                            hHeEq ▸ hNxLt⟩
                                        · exact hPrev s (lt_of_lt_add1_ne_dc hSt1Nat hs hseq)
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
                              have hStPos : 0 < step.toNat := by assumption
                              exact fail0_iff_dc fun hOk =>
                                Nat.not_lt.mpr (nat_le_dc hCurEq hRepM (by assumption))
                                  ((hOk.2.2.2.2.1 step.toNat hStLt).2.2.1 hStPos)
                          · ftactic =>
                              exact ⟨rfl, fun _ => nat_not_le_dc hCurEq hRepM (by assumption)⟩
                          · ftactic =>
                              exact ⟨rfl, fun h => absurd h
                                (by assumption : ¬ BitVec.toNat (0 : BitVec 64) < step.toNat)⟩
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hStEnd := Nat.le_antisymm hStLe
                  (nat_not_lt_dc (rfl : step.toNat = step.toNat) hClenM (by assumption))
                rw [hStEnd] at hCurEq
                have hne : dcel2dNextIter hes cyc.cycleLen cyc.repHe ≠ cyc.repHe := by
                  intro hEq
                  apply (by assumption :
                    cur ≠ BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.repHe))
                  apply BitVec.eq_of_toNat_eq; rw [hCurEq, hRepN]; exact hEq
                exact fail0_iff_dc fun hOk => hne hOk.2.2.2.2.2.1
            · ftactic =>
                have hStEnd := Nat.le_antisymm hStLe
                  (nat_not_lt_dc (rfl : step.toNat = step.toNat) hClenM (by assumption))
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
  dsimp only [brep_dcel2d_check_vertex_star]
  rintro ⟨hesPtr, nHeBv, starsPtr, posBv, degBv, vBv, ⟨⟩⟩ m Q X
    ⟨hes, stars, rfl, hStLen, hArrH, hArrS, hQ⟩
  have hLenH := hArrH.1
  have hLenH64 := lt64_of_58_dc hLenH
  have hLenHM := mod64_dc hLenH64
  dsimp only [Func.wp, brep_dcel2d_check_vertex_star_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hgt := nat_lt_dc hLenHM (rfl : posBv.toNat = posBv.toNat) (by assumption)
        exact fail0_iff_dc fun hOk =>
          Nat.not_le.mpr (Nat.lt_of_lt_of_le hgt (Nat.le_add_right _ _)) (hStLen ▸ hOk.2.1)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h0 : degBv.toNat = 0 := by rw [(by assumption : degBv = 0#64)]; rfl
        exact fail0_iff_dc fun hOk => absurd (h0 ▸ hOk.1) (Nat.lt_irrefl 0)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hPosLe := nat_not_lt_dc hLenHM (rfl : posBv.toNat = posBv.toNat) (by assumption)
        have hSubM := raw_sub_ofNat_dc hLenH64 hPosLe
        exact fail0_iff_dc fun hOk =>
          Nat.not_le.mpr (nat_lt_dc hSubM (rfl : degBv.toNat = degBv.toNat) (by assumption))
            (Nat.le_sub_of_add_le' (hStLen ▸ hOk.2.1))
    · ftactic =>
        have hPosLe := nat_not_lt_dc hLenHM (rfl : posBv.toNat = posBv.toNat) (by assumption)
        have hDegPos := bv_pos_of_ne0_dc (x := degBv) (by assumption)
        have hSubM := raw_sub_ofNat_dc hLenH64 hPosLe
        have hSumLe : posBv.toNat + degBv.toNat ≤ hes.length :=
          Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hPosLe
            (nat_not_lt_dc hSubM (rfl : degBv.toNat = degBv.toNat) (by assumption))
        have hPosLtS : posBv.toNat < stars.length :=
          hStLen ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hDegPos) hSumLe
        have hS0 := starArr_at_bv hArrS posBv hPosLtS
        have hHe0_64 := hS0.2.1
        have hHe0N := bv64_ofNat_toNat_of_lt hHe0_64
        have hHe0M := mod64_dc hHe0_64
        let st0 := stars[posBv.toNat]'hPosLtS
        have hSt0Eq : stars.getD posBv.toNat default = st0 := list_getD_eq_getElem stars default _
        apply wp_load64_dc hS0.2.2.2.2.2.2.2.2.2.1
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hge := nat_le_dc hLenHM hHe0M (by assumption)
              exact fail0_iff_dc fun hOk => by
                have h0 := (hOk.2.2 0 hDegPos).2.2.2.2.1
                simp only [Nat.add_zero, hSt0Eq] at h0
                exact Nat.not_lt.mpr hge h0
          · ftactic =>
              have hHe0Lt := nat_not_le_dc hLenHM hHe0M (by assumption)
              floop_inv
                (inv := fun (k, ()) ml =>
                  ml = m ∧ k.toNat ≤ degBv.toNat ∧
                  ∀ j : Nat, j < k.toNat →
                    StarEntryStepOk hes stars posBv.toNat degBv.toNat vBv.toNat j)
                (μ := fun (k, ()) => degBv.toNat - k.toNat)
              · fjump
                exact ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
              · rename_i ih hkLe hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < degBv.toNat := by assumption
                      have hIdxLtH : posBv.toNat + k.toNat < hes.length :=
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hSumLe
                      have hk1Nat := bv64_add1_toNat
                        (add1_lt64_of_lt58_dc (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hIdxLtH)
                          hLenH)
                      have hIdxNat : (posBv + k).toNat = posBv.toNat + k.toNat :=
                        bv64_add_toNat (lt64_of_58_dc (Nat.lt_trans hIdxLtH hLenH))
                      have hIdxLtS : posBv.toNat + k.toNat < stars.length := hStLen ▸ hIdxLtH
                      have hSk := starArr_at_idx hArrS (posBv + k) hIdxNat hIdxLtS
                      have hV64 := hSk.1; have hHe64 := hSk.2.1
                      have hSf64 := hSk.2.2.1; have hSd64 := hSk.2.2.2.1
                      have hTxR := hSk.2.2.2.2.1; have hTyR := hSk.2.2.2.2.2.1
                      have hKpR := hSk.2.2.2.2.2.2.1
                      let st := stars[posBv.toNat + k.toNat]'hIdxLtS
                      have hStEq : stars.getD (posBv.toNat + k.toNat) default = st :=
                        list_getD_eq_getElem stars default hIdxLtS
                      sym =>
                        ftactic => apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            exact fail0_ofNat_bv_ne_dc hV64 (by assumption) fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).1; rwa [hStEq] at h
                        ftactic =>
                          have hVOk : st.vertId = vBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.vertId = vBv)
                            rwa [bv64_ofNat_toNat_of_lt hV64] at hn
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            exact fail0_ofNat_bv_ne_dc hSf64 (by assumption) fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).2.1; rwa [hStEq] at h
                        ftactic =>
                          have hSfOk : st.starFirst = posBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.starFirst = posBv)
                            rwa [bv64_ofNat_toNat_of_lt hSf64] at hn
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            exact fail0_ofNat_bv_ne_dc hSd64 (by assumption) fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).2.2.1; rwa [hStEq] at h
                        ftactic =>
                          have hSdOk : st.starDeg = degBv.toNat := by
                            have hn := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 st.starDeg = degBv)
                            rwa [bv64_ofNat_toNat_of_lt hSd64] at hn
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
                              rw [hStEq] at hb
                              exact hb.2.2.2.2.1.elim (· hx0) (· hy0)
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
                          have hHeN := bv64_ofNat_toNat_of_lt hHe64
                          have hHeM := mod64_dc hHe64
                          apply wp_load64_dc hSk.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            have hge := nat_le_dc hLenHM hHeM (by assumption)
                            exact fail0_iff_dc fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.1
                              rw [hStEq] at h; exact Nat.not_lt.mpr hge h
                        ftactic =>
                          have hHeLt := nat_not_le_dc hLenHM hHeM (by assumption)
                          have hHeAt := heArr_at_ofNat hArrH hHeLt
                          let heRec := hes[st.heId]'hHeLt
                          have hHeRecEq : hes.getD st.heId default = heRec :=
                            list_getD_eq_getElem hes default hHeLt
                          apply wp_load32_dc hHeAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            exact fail0_zext_bv_ne_dc hHeAt.1 (by assumption) fun hOk => by
                              have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.1
                              rwa [hStEq, hHeRecEq] at h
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
                                list_getD_eq_getElem hes default hNxtLt
                              sym =>
                                fsteps_nogrp
                                ftactic => apply wp_load32_dc hHeAt.2.2.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply wp_load32_dc hNxtAt.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                · ftactic => exact Or.inl rfl
                                · ftactic =>
                                    exact fail0_bv32_ne_dc hHeAt.2.2.2.2.1 hNxtAt.2.2.1
                                      (by assumption) fun hOk => by
                                        have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.2.2
                                        rwa [hStEq, hHeRecEq, hNxtRecEq] at h
                                · ftactic => exact loop_dec_dc hkLt hk1Nat
                                · ftactic =>
                                    have hRotOk :=
                                      (bv32_ofNat_eq_iff_dc hHeAt.2.2.2.2.1 hNxtAt.2.2.1).mp
                                        (by assumption)
                                    refine ⟨rfl, loop_le_succ_dc hkLt hk1Nat, fun j hj => ?_⟩
                                    by_cases hjeq : j = k.toNat
                                    · subst hjeq; unfold StarEntryStepOk; dsimp only
                                      rw [hStEq, hHeRecEq, hSt0Eq]
                                      refine ⟨hVOk, hSfOk, hSdOk, hTanOk, hHeLt, hVfOk,
                                        hAngOk, hNxtLt, ?_⟩
                                      rw [hNxtRecEq]; exact hRotOk
                                    · exact hPrev j (lt_of_lt_add1_ne_dc hk1Nat hj hjeq)
                            · intro J2 hJ2
                              have hk1Raw : (k.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 =
                                  k.toNat + 1 := mod64_dc
                                (add1_lt64_of_lt58_dc
                                  (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hIdxLtH) hLenH)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk1Lt := nat_lt_dc hk1Raw
                                      (rfl : degBv.toNat = degBv.toNat) (by assumption)
                                    have hNxtLtH : posBv.toNat + k.toNat + 1 < hes.length :=
                                      Nat.lt_of_lt_of_le
                                        (Nat.add_assoc _ _ _ ▸ Nat.add_lt_add_left hk1Lt _) hSumLe
                                    have hNxtIdxNat :
                                        (posBv + k + 1#64).toNat = posBv.toNat + k.toNat + 1 := by
                                      rw [bv64_add1_toNat
                                        (hIdxNat ▸ lt64_of_58_dc (Nat.lt_trans hNxtLtH hLenH)),
                                        hIdxNat]
                                    have hNxtLtS : posBv.toNat + k.toNat + 1 < stars.length :=
                                      hStLen ▸ hNxtLtH
                                    have hSn := starArr_at_idx hArrS (posBv + k + 1#64)
                                      hNxtIdxNat hNxtLtS
                                    let stN := stars[posBv.toNat + k.toNat + 1]'hNxtLtS
                                    have hSnEq :
                                        stars.getD (posBv.toNat + k.toNat + 1) default = stN :=
                                      list_getD_eq_getElem stars default hNxtLtS
                                    have hSnHeM := mod64_dc hSn.2.1
                                    apply wp_load64_dc hSn.2.2.2.2.2.2.2.2.2.1
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact Or.inl rfl
                                      · ftactic =>
                                          have hge := nat_le_dc hLenHM hSnHeM (by assumption)
                                          exact fail0_iff_dc fun hOk => by
                                            have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.2.1
                                            simp only [hk1Lt, ↓reduceIte, hSnEq] at h
                                            exact Nat.not_lt.mpr hge h
                                      · ftactic =>
                                          have hlt := nat_not_le_dc hLenHM hSnHeM (by assumption)
                                          simp only [hk1Lt, ↓reduceIte, hSnEq]
                                          exact ⟨trivial, hlt, rfl⟩
                                · ftactic =>
                                    have hk1Ge : ¬ k.toNat + 1 < degBv.toNat := fun h =>
                                      (by assumption :
                                        ¬ (k.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 <
                                          degBv.toNat) (hk1Raw.symm ▸ h)
                                    simp only [hk1Ge, ↓reduceIte, hSt0Eq]
                                    exact ⟨trivial, hHe0Lt, rfl⟩
                          · intro J1 hJ1
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inl rfl
                              · ftactic =>
                                  have hkPos : 0 < k.toNat := by assumption
                                  have hEq0 : st.heId = st0.heId := by
                                    have hn := congrArg BitVec.toNat
                                      (by assumption :
                                        BitVec.ofNat 64 st.heId = BitVec.ofNat 64 st0.heId)
                                    rw [hHeN, hHe0N] at hn; exact hn
                                  exact fail0_iff_dc fun hOk => by
                                    have h := (hOk.2.2 k.toNat hkLt).2.2.2.2.2.2.1 hkPos
                                    rw [hStEq, hSt0Eq] at h; exact h.1 hEq0
                              · ftactic =>
                                  have hkPos : 0 < k.toNat := by assumption
                                  have hNe0 : st.heId ≠ st0.heId := fun hEq =>
                                    (by assumption :
                                      BitVec.ofNat 64 st.heId ≠ BitVec.ofNat 64 st0.heId)
                                      (by rw [hEq])
                                  have hPrevIdxNat :
                                      (posBv + k - 1#64).toNat = posBv.toNat + k.toNat - 1 := by
                                    rw [bv64_sub_toNat (a := posBv + k) (b := 1#64)
                                      (hIdxNat ▸ Nat.le_trans hkPos (Nat.le_add_left _ _)),
                                      hIdxNat]; rfl
                                  have hPrevLtS : posBv.toNat + k.toNat - 1 < stars.length :=
                                    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hIdxLtS
                                  have hSpAt := starArr_at_idx hArrS (posBv + k - 1#64)
                                    hPrevIdxNat hPrevLtS
                                  let stP := stars[posBv.toNat + k.toNat - 1]'hPrevLtS
                                  have hSpEq :
                                      stars.getD (posBv.toNat + k.toNat - 1) default = stP :=
                                    list_getD_eq_getElem stars default hPrevLtS
                                  have hPrevTan :=
                                    (hPrev (k.toNat - 1) (Nat.sub_lt hkPos Nat.zero_lt_one)).2.2.2.1
                                  rw [(Nat.add_sub_assoc hkPos posBv.toNat).symm, hSpEq] at hPrevTan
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
                              · ftactic =>
                                  exact ⟨rfl, fun h =>
                                    absurd h (by assumption : ¬ (0#64 : BitVec 64).toNat < k.toNat)⟩
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hkEnd := Nat.le_antisymm hkLe (Nat.le_of_not_lt (by assumption))
                      exact ⟨fun _ => ⟨hDegPos, hStLen.symm ▸ hSumLe,
                        fun j hj => hPrev j (hkEnd.symm ▸ hj)⟩, fun _ => rfl⟩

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
  dsimp only [brep_dcel2d_check_twins]
  rintro ⟨hesPtr, nHeBv, nVertsBv, nFacesBv, ⟨⟩⟩ m Q X ⟨hes, rfl, hArrH, hQ⟩
  have hLenH := hArrH.1
  have hLenH64 := bv64_ofNat_toNat_of_lt (lt64_of_58_dc hLenH)
  have hLenHM := mod64_dc (lt64_of_58_dc hLenH)
  have hMaxN : BitVec.toNat (0x0FFFFFFF : BitVec 64) = dcel2dMaxCount := rfl
  dsimp only [Func.wp, brep_dcel2d_check_twins_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 :=
          hLenH64 ▸ congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hes.length = 0#64)
        exact fail6_iff_dc fun hOk => absurd (h0 ▸ hOk.1) (Nat.lt_irrefl 0)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_dc fun hOk =>
          Nat.not_le.mpr (nat_lt_dc hMaxN hLenHM (by assumption)) hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hodd : hes.length % 2 ≠ 0 := fun h =>
          (by assumption : (BitVec.ofNat 64 hes.length &&& 1#64) ≠ 0#64)
            ((bv64_and1_eq_zero_iff_dc _).mpr (by rw [hLenH64]; exact h))
        exact fail6_iff_dc fun hOk => hodd hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nVertsBv.toNat = 0 := by rw [(by assumption : nVertsBv = 0#64)]; rfl
        exact fail6_iff_dc fun hOk => absurd (h0 ▸ hOk.2.2.2.1) (Nat.lt_irrefl 0)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_dc fun hOk => Nat.not_le.mpr
          (nat_lt_dc hMaxN (rfl : nVertsBv.toNat = nVertsBv.toNat) (by assumption)) hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nFacesBv.toNat = 0 := by rw [(by assumption : nFacesBv = 0#64)]; rfl
        exact fail6_iff_dc fun hOk => absurd (h0 ▸ hOk.2.2.2.2.2.1) (Nat.lt_irrefl 0)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_dc fun hOk => Nat.not_le.mpr
          (nat_lt_dc hMaxN (rfl : nFacesBv.toNat = nFacesBv.toNat) (by assumption))
          hOk.2.2.2.2.2.2.1
    · ftactic =>
        have hHePos := ofNat_pos_of_ne0_dc (by assumption)
        have hHeLe := nat_not_lt_dc hMaxN hLenHM (by assumption)
        have hHeEven : hes.length % 2 = 0 :=
          hLenH64 ▸ (bv64_and1_eq_zero_iff_dc (BitVec.ofNat 64 hes.length)).mp (by assumption)
        have hVPos := bv_pos_of_ne0_dc (x := nVertsBv) (by assumption)
        have hVLe := nat_not_lt_dc hMaxN (rfl : nVertsBv.toNat = nVertsBv.toNat) (by assumption)
        have hFPos := bv_pos_of_ne0_dc (x := nFacesBv) (by assumption)
        have hFLe := nat_not_lt_dc hMaxN (rfl : nFacesBv.toNat = nFacesBv.toNat) (by assumption)
        floop_inv
          (inv := fun (e, ()) ml =>
            ml = m ∧ e.toNat ≤ hes.length ∧
            ∀ (k : Nat) (hk : k < hes.length), k < e.toNat →
              TwinHeOk hes nVertsBv.toNat nFacesBv.toNat k hk)
          (μ := fun (e, ()) => hes.length - e.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
        · rename_i ih heLe hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heLt := nat_lt_dc (rfl : e.toNat = e.toNat) hLenHM (by assumption)
                have he1Nat := bv64_add1_toNat (add1_lt64_of_lt58_dc heLt hLenH)
                have hH := heArr_at_bv hArrH e heLt
                let h := hes[e.toNat]'heLt
                have hVf32 := hH.1; have hVt32 := hH.2.1; have hTw32 := hH.2.2.1
                have hNx32 := hH.2.2.2.1; have hPr32 := hH.2.2.2.2.1
                have hFid32 := hH.2.2.2.2.2.1; have hCid32 := hH.2.2.2.2.2.2.1
                have hVfM := mod32_64_dc hVf32; have hVtM := mod32_64_dc hVt32
                have hTwM := mod32_64_dc hTw32; have hNxM := mod32_64_dc hNx32
                have hPrM := mod32_64_dc hPr32; have hFidM := mod32_64_dc hFid32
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
                      exact fail6_iff_dc fun hOk => Nat.not_lt.mpr
                        (nat_le_dc (rfl : nVertsBv.toNat = nVertsBv.toNat) hVfM (by assumption))
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).1
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => Nat.not_lt.mpr
                        (nat_le_dc (rfl : nVertsBv.toNat = nVertsBv.toNat) hVtM (by assumption))
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.1
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have heq := (zext32_eq_iff_dc hVf32 hVt32).mp (by assumption)
                      exact fail6_iff_dc fun hOk =>
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.1 heq
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => Nat.not_lt.mpr
                        (nat_le_dc (rfl : nFacesBv.toNat = nFacesBv.toNat) hFidM (by assumption))
                        (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.1
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨htw, _⟩
                        exact Nat.not_lt.mpr (nat_le_dc hLenHM hTwM (by assumption)) htw
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨_, hnx, _⟩
                        exact Nat.not_lt.mpr (nat_le_dc hLenHM hNxM (by assumption)) hnx
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      exact fail6_iff_dc fun hOk => by
                        rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with ⟨_, _, hpr, _⟩
                        exact Nat.not_lt.mpr (nat_le_dc hLenHM hPrM (by assumption)) hpr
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
                      have hVfLt := nat_not_le_dc (rfl : nVertsBv.toNat = nVertsBv.toNat) hVfM
                        (by assumption)
                      have hVtLt := nat_not_le_dc (rfl : nVertsBv.toNat = nVertsBv.toNat) hVtM
                        (by assumption)
                      have hVfNeVt : h.vFrom ≠ h.vTo := fun heq =>
                        (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vFrom) ≠
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vTo))
                          ((zext32_eq_iff_dc hVf32 hVt32).mpr heq)
                      have hFidLt := nat_not_le_dc (rfl : nFacesBv.toNat = nFacesBv.toNat) hFidM
                        (by assumption)
                      have hTwLt := nat_not_le_dc hLenHM hTwM (by assumption)
                      have hNxLt := nat_not_le_dc hLenHM hNxM (by assumption)
                      have hPrLt := nat_not_le_dc hLenHM hPrM (by assumption)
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
                            exact fail6_zext_bv_ne_dc hTwAt.2.2.1 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, hinv, _⟩; exact hinv
                        ftactic =>
                          have hTwInv := (zext32_eq_bv_iff_dc hTwAt.2.2.1).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_ne_dc hTwAt.1 hVt32 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, hvf, _⟩; exact hvf
                        ftactic =>
                          have hTwVfOk := (zext32_eq_iff_dc hTwAt.1 hVt32).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_ne_dc hTwAt.2.1 hVf32 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, hvt, _⟩; exact hvt
                        ftactic =>
                          have hTwVtOk := (zext32_eq_iff_dc hTwAt.2.1 hVf32).mp (by assumption)
                          apply wp_load32_dc hTwAt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_bv32_ne_dc hTwAt.2.2.2.2.2.2.1 hCid32 (by assumption)
                              fun hOk => by
                                rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                  ⟨_, _, _, _, _, _, _, hcid, _⟩; exact hcid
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
                                ⟨_, _, _, _, _, _, _, _, hfl, _⟩; exact hne hfl
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have heq := (zext32_eq_bv_iff_dc hNx32).mp (by assumption)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, hne, _⟩; exact hne heq
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have heq := (zext32_eq_bv_iff_dc hPr32).mp (by assumption)
                            exact fail6_iff_dc fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, hne, _⟩; exact hne heq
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
                            exact fail6_zext_bv_ne_dc hNxAt.2.2.2.2.1 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, hnp, _⟩; exact hnp
                        ftactic =>
                          have hNxPrOk := (zext32_eq_bv_iff_dc hNxAt.2.2.2.2.1).mp (by assumption)
                          have hPrAt := heArr_at_zext hArrH hPr32 hPrLt
                          let pr := hes[h.prev]'hPrLt
                          apply wp_load32_dc hPrAt.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_bv_ne_dc hPrAt.2.2.2.1 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpn, _⟩; exact hpn
                        ftactic =>
                          have hPrNxOk := (zext32_eq_bv_iff_dc hPrAt.2.2.2.1).mp (by assumption)
                          apply wp_load32_dc hNxAt.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_ne_dc hNxAt.1 hVt32 (by assumption) fun hOk => by
                              rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnvf, _⟩; exact hnvf
                        ftactic =>
                          have hNxVfOk := (zext32_eq_iff_dc hNxAt.1 hVt32).mp (by assumption)
                          apply wp_load32_dc hNxAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_ne_dc hNxAt.2.2.2.2.2.1 hFid32 (by assumption)
                              fun hOk => by
                                rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnf, _⟩; exact hnf
                        ftactic =>
                          have hNxFidOk :=
                            (zext32_eq_iff_dc hNxAt.2.2.2.2.2.1 hFid32).mp (by assumption)
                          apply wp_load32_dc hPrAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_zext_ne_dc hPrAt.2.2.2.2.2.1 hFid32 (by assumption)
                              fun hOk => by
                                rcases (hOk.2.2.2.2.2.2.2 e.toNat heLt).2.2.2.2.2 with
                                  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩; exact hpf
                        · ftactic => exact loop_dec_dc heLt he1Nat
                        · ftactic =>
                            have hPrFidOk :=
                              (zext32_eq_iff_dc hPrAt.2.2.2.2.2.1 hFid32).mp (by assumption)
                            refine ⟨rfl, loop_le_succ_dc heLt he1Nat, fun k hk hkl => ?_⟩
                            by_cases hkeq : k = e.toNat
                            · subst hkeq
                              exact ⟨hVfLt, hVtLt, hVfNeVt, hFidLt, hAct, hTwLt, hNxLt, hPrLt,
                                hTwNe, hTwInv, hTwVfOk, hTwVtOk, hTwCidOk, hTwFlOk, hNxNe, hPrNe,
                                hNxPrOk, hPrNxOk, hNxVfOk, hNxFidOk, hPrFidOk⟩
                            · exact hPrev k hk (lt_of_lt_add1_ne_dc he1Nat hkl hkeq)
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have heEnd := Nat.le_antisymm heLe
                  (nat_not_lt_dc (rfl : e.toNat = e.toNat) hLenHM (by assumption))
                exact ⟨fun _ => ⟨hHePos, hHeLe, hHeEven, hVPos, hVLe, hFPos, hFLe,
                  fun k hk => hPrev k hk (heEnd.symm ▸ hk)⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_twins_wp

end LeanQbe.T.Examples.BRep.Proofs
