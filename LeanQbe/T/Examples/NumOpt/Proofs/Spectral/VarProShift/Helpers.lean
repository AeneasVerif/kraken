/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import Init.Grind

/-!
# `NumOpt.Proofs.Spectral.VarProShift.Helpers`: Shared Pure Math & Wire-Copy Lemmas (`<= std3`)

Reusable pure mathematical and wire-decoding lemmas for the 3-function `bwen_varpro_shift_apply.h`
FrameCalc V2 proofs:
1. Exact binary64 subtraction `f64Sub_int_exact_123` for `a ∈ [m, m + 1)` (`m ∈ {1, 2, 3}`) via
   `fsub_isNearestF64` + explicit exact binary64 witness `w`.
2. 4-corner interval product enclosure `iv_mul_rect_enclose` and midpoint row-error bound
   `apply_entry_err_bound`.
3. `BWN1` verbatim-`X`/header/tail copy soundness (`decodeProbWords_of_varpro_copy`) yielding
   standalone `decodeProbWords pws = some P`, `decodeProbWords outPws = some Psh`,
   `SameRegAndBox P Psh`, and `Psh.X = P.X`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

private theorem le_addR {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

public section

/-! ## 1. Exact IEEE-754 Binary64 Constants & Exact Subtraction on `[0, 4]` -/

public theorem f64IsFinite_three : f64IsFinite 0x4008000000000000#64 = true := by
  rw [f64IsFinite_iff_exp_lt]; decide
public theorem f64ValRat_three : f64ValRat 0x4008000000000000#64 = 3 := by
  unfold f64ValRat f64MagRat
  rw [show f64Sign 0x4008000000000000#64 = false from rfl,
      show f64Exp 0x4008000000000000#64 = 1024 from rfl,
      show f64Mant 0x4008000000000000#64 = 2 ^ 51 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, show (1024 == 0) = false from rfl]
  have h1 : (2 ^ 52 + 2 ^ 51 : Nat) = 3 * 2 ^ 51 := by decide
  rw [h1, Rat.natCast_mul, ← pow2Z_ofNat_eq 51, Rat.mul_assoc, ← pow2Z_add]
  have h0 : ((51 : Nat) : Int) + (((1024 : Nat) : Int) - 1075) = 0 := by decide
  rw [h0, pow2Z_zero]; grind

public theorem f64IsFinite_four : f64IsFinite 0x4010000000000000#64 = true := by
  rw [f64IsFinite_iff_exp_lt]; decide
public theorem f64ValRat_four : f64ValRat 0x4010000000000000#64 = 4 := by
  unfold f64ValRat f64MagRat
  rw [show f64Sign 0x4010000000000000#64 = false from rfl,
      show f64Exp 0x4010000000000000#64 = 1025 from rfl,
      show f64Mant 0x4010000000000000#64 = 0 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, show (1025 == 0) = false from rfl]
  rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]
  have h2 : ((52 : Nat) : Int) + (((1025 : Nat) : Int) - 1075) = ((2 : Nat) : Int) := by decide
  rw [h2, pow2Z_ofNat_eq 2]; grind

public theorem f64IsFinite_five : f64IsFinite 0x4014000000000000#64 = true := by
  rw [f64IsFinite_iff_exp_lt]; decide
public theorem f64ValRat_five : f64ValRat 0x4014000000000000#64 = 5 := by
  unfold f64ValRat f64MagRat
  rw [show f64Sign 0x4014000000000000#64 = false from rfl,
      show f64Exp 0x4014000000000000#64 = 1025 from rfl,
      show f64Mant 0x4014000000000000#64 = 2 ^ 50 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, show (1025 == 0) = false from rfl]
  have h1 : (2 ^ 52 + 2 ^ 50 : Nat) = 5 * 2 ^ 50 := by decide
  rw [h1, Rat.natCast_mul, ← pow2Z_ofNat_eq 50, Rat.mul_assoc, ← pow2Z_add]
  have h0 : ((50 : Nat) : Int) + (((1025 : Nat) : Int) - 1075) = 0 := by decide
  rw [h0, pow2Z_zero]; grind

private theorem pow2_le_div_two_pow_log2 {k : Nat} (hk : 0 < k) :
    2 ^ Nat.log2 k ≤ k ∧ k < 2 ^ (Nat.log2 k + 1) :=
  ⟨Nat.log2_self_le (Nat.ne_of_gt hk), Nat.lt_log2_self⟩

/-- Every dyadic rational `k * 2^(-52)` with `0 ≤ k < 2^52` is an exact finite `binary64`. -/
private theorem exists_f64_dyadic_52 (k : Nat) (hk : k < 2 ^ 52) :
    ∃ w : BitVec 64, f64IsFinite w = true ∧ f64ValRat w = (k : Rat) * pow2Z (-52) := by
  by_cases hz : k = 0
  · subst hz
    refine ⟨0#64, f64IsFinite_zero, ?_⟩
    rw [f64ValRat_zero]; grind
  · have hpos : 0 < k := Nat.pos_of_ne_zero hz
    obtain ⟨hlo, hhi⟩ := pow2_le_div_two_pow_log2 hpos
    have hrLt : Nat.log2 k < 52 := (Nat.log2_lt hz).mpr hk
    let sh : Nat := 52 - Nat.log2 k
    let exp : Nat := 1023 - sh
    let mant : Nat := k * 2 ^ sh - 2 ^ 52
    have hsh1 : 1 ≤ sh ∧ sh ≤ 52 := ⟨Nat.sub_pos_of_lt hrLt, Nat.sub_le 52 _⟩
    have hexp : 971 ≤ exp ∧ exp ≤ 1022 :=
      ⟨Nat.le_sub_of_add_le (Nat.add_le_add_left hsh1.2 971), Nat.sub_le_sub_left hsh1.1 1023⟩
    have hloM : 2 ^ 52 ≤ k * 2 ^ sh := by
      have hmul : 2 ^ Nat.log2 k * 2 ^ sh ≤ k * 2 ^ sh := Nat.mul_le_mul_right _ hlo
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hrLt)] at hmul
      exact hmul
    have hhiM : k * 2 ^ sh < 2 ^ 53 := by
      have hmul : k * 2 ^ sh < 2 ^ (Nat.log2 k + 1) * 2 ^ sh :=
        Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos sh)
      rw [← Nat.pow_add, Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt hrLt)] at hmul
      exact hmul
    have hmantLt : mant < 2 ^ 52 := by
      have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
      exact Nat.sub_lt_left_of_lt_add hloM (h53 ▸ hhiM)
    let w : BitVec 64 := BitVec.ofNat 64 (exp * 2 ^ 52 + mant)
    have hwVal : exp * 2 ^ 52 + mant < 2 ^ 63 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmantLt _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp.2) _) (by decide))
    have hwToNat : w.toNat = exp * 2 ^ 52 + mant := by
      dsimp only [w]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hwVal (by decide))
    have hsign : f64Sign w = false := by
      rw [Bool.eq_false_iff]; intro ht
      exact Nat.not_le.mpr hwVal (hwToNat ▸ (f64Sign_iff_ge w).mp ht)
    have hexpW : f64Exp w = exp := by
      unfold f64Exp
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hwToNat]
      have hm11 : (2047#64 : BitVec 64).toNat = 2 ^ 11 - 1 := rfl
      rw [hm11, Nat.and_two_pow_sub_one_eq_mod]
      have hdiv : (exp * 2 ^ 52 + mant) / 2 ^ 52 = exp := by
        rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hmantLt, Nat.add_zero]
      rw [hdiv]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hexp.2 (by decide))
    have hmantW : f64Mant w = mant := by
      unfold f64Mant
      rw [BitVec.toNat_and, hwToNat]
      have hm52 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
      rw [hm52, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hmantLt]
    refine ⟨w, (f64IsFinite_iff_exp_lt w).mpr
      (Nat.lt_of_le_of_lt (hexpW.symm ▸ hexp.2) (by decide)), ?_⟩
    unfold f64ValRat f64MagRat
    rw [hsign, hexpW, hmantW]
    have hnz : (exp == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hexp.1))
    simp only [Bool.false_eq_true, ↓reduceIte, hnz]
    have hnat : 2 ^ 52 + mant = k * 2 ^ sh := Nat.add_sub_of_le hloM
    have haddM : ((2 ^ 52 + mant : Nat) : Rat) = (k : Rat) * pow2Z (sh : Int) := by
      rw [hnat, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
    rw [haddM, Rat.mul_assoc, ← pow2Z_add]
    have heq : (sh : Int) + ((exp : Int) - 1075) = -52 := by
      dsimp only [exp]
      rw [Int.ofNat_sub (Nat.le_trans hsh1.2 (by decide))]; grind
    rw [heq]

private theorem f64_exp_eq_of_range {a : BitVec 64} (ha : f64IsFinite a = true)
    (hlo : 1 ≤ f64ValRat a) (hhi : f64ValRat a < 4) :
    f64Sign a = false ∧ (f64Exp a = 1023 ∨ f64Exp a = 1024) := by
  have hsign : f64Sign a = false := by
    by_cases hs : f64Sign a = true
    · exfalso
      unfold f64ValRat at hlo
      rw [hs] at hlo; simp only [↓reduceIte] at hlo
      have hnn := f64MagRat_nonneg a
      grind
    · cases h : f64Sign a <;> simp_all
  refine ⟨hsign, ?_⟩
  have hmag : f64ValRat a = f64MagRat a := by
    unfold f64ValRat; rw [hsign]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hmag] at hlo hhi
  have hexpLt : f64Exp a < 2047 := (f64IsFinite_iff_exp_lt a).mp ha
  have hmanLt : f64Mant a < 2 ^ 52 := f64Mant_lt a
  by_cases h0 : f64Exp a = 0
  · exfalso
    unfold f64MagRat at hlo
    rw [h0] at hlo; simp only [beq_self_eq_true, ↓reduceIte] at hlo
    have hlt1 : (f64Mant a : Rat) * pow2Z (-1074) < 1 := by
      have h1 : (f64Mant a : Rat) < ((2 ^ 52 : Nat) : Rat) := by exact_mod_cast hmanLt
      have h2 := Rat.mul_lt_mul_of_pos_right h1 (pow2Z_pos (-1074))
      rw [← pow2Z_ofNat_eq 52, ← pow2Z_add] at h2
      have h3 : pow2Z (((52 : Nat) : Int) + -1074) < pow2Z 0 := by
        have hle : pow2Z (((52 : Nat) : Int) + -1074) ≤ pow2Z (-1) := pow2Z_le_of_le (by decide)
        have hneg1 : pow2Z (-1) = (1 : Rat) / 2 := pow2Z_neg_one
        have hz : pow2Z 0 = 1 := pow2Z_zero
        grind
      rw [pow2Z_zero] at h3; grind
    grind
  · have hnz : (f64Exp a == 0) = false := beq_false_of_ne h0
    unfold f64MagRat at hlo hhi
    dsimp only at hlo hhi
    rw [hnz] at hlo hhi; simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi
    have hge_pow : pow2Z ((f64Exp a : Int) - 1023) ≤
        ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) := by
      have h1 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant a : Nat) : Rat) := by
        exact_mod_cast Nat.le_add_right (2 ^ 52) (f64Mant a)
      have h2 := Rat.mul_le_mul_of_nonneg_right h1
        (Rat.le_of_lt (pow2Z_pos ((f64Exp a : Int) - 1075)))
      rw [← pow2Z_ofNat_eq 52, ← pow2Z_add] at h2
      have he : ((52 : Nat) : Int) + ((f64Exp a : Int) - 1075) = (f64Exp a : Int) - 1023 := by grind
      rwa [he] at h2
    have hlt_pow : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) <
        pow2Z ((f64Exp a : Int) - 1022) := by
      have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
      have h1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
        exact_mod_cast h53.symm ▸ Nat.add_lt_add_left hmanLt (2 ^ 52)
      have h2 := Rat.mul_lt_mul_of_pos_right h1 (pow2Z_pos ((f64Exp a : Int) - 1075))
      rw [← pow2Z_ofNat_eq 53, ← pow2Z_add] at h2
      have he : ((53 : Nat) : Int) + ((f64Exp a : Int) - 1075) = (f64Exp a : Int) - 1022 := by grind
      rwa [he] at h2
    by_cases hlt1023 : f64Exp a < 1023
    · exfalso
      have hle : pow2Z ((f64Exp a : Int) - 1022) ≤ pow2Z 0 :=
        pow2Z_le_of_le (by have : (f64Exp a : Int) < 1023 := Int.ofNat_lt.mpr hlt1023; grind)
      rw [pow2Z_zero] at hle; grind
    · by_cases hgt1024 : 1024 < f64Exp a
      · exfalso
        have hp2 : pow2Z ((2 : Nat) : Int) = 4 := by rw [pow2Z_ofNat_eq 2]; grind
        have hle : pow2Z ((2 : Nat) : Int) ≤ pow2Z ((f64Exp a : Int) - 1023) :=
          pow2Z_le_of_le (by
            have : (1024 : Int) < (f64Exp a : Int) := Int.ofNat_lt.mpr hgt1024; grind)
        rw [hp2] at hle; grind
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt1023) with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Nat.le_antisymm (Nat.le_of_not_lt hgt1024) h)

/-- **Exact Binary64 Integer-Part Subtraction on `[1, 4)` (`<= std3`):**
For finite `a` with `m ≤ f64ValRat a < m + 1` (`m ∈ {1, 2, 3}`) and exact float constant `mBits`
with `f64ValRat mBits = m`, `f64Sub a mBits` is **100% exact**:
`f64ValRat (f64Sub a mBits) = f64ValRat a - m`! -/
public theorem f64Sub_int_exact_123 {a mBits : BitVec 64} {m : Nat}
    (ha : f64IsFinite a = true) (hm : f64IsFinite mBits = true)
    (hfin : f64IsFinite (f64Sub a mBits) = true)
    (hmVal : f64ValRat mBits = (m : Rat))
    (hmRange : m = 1 ∨ m = 2 ∨ m = 3)
    (hlo : (m : Rat) ≤ f64ValRat a) (hhi : f64ValRat a < (m : Rat) + 1) :
    f64ValRat (f64Sub a mBits) = f64ValRat a - (m : Rat) := by
  have ha1 : 1 ≤ f64ValRat a := by rcases hmRange with rfl | rfl | rfl <;> grind
  have ha4 : f64ValRat a < 4 := by rcases hmRange with rfl | rfl | rfl <;> grind
  obtain ⟨hsign, hexp⟩ := f64_exp_eq_of_range ha ha1 ha4
  have hmanLt : f64Mant a < 2 ^ 52 := f64Mant_lt a
  have hnear := fsub_isNearestF64 ha hm hfin
  rw [hmVal] at hnear
  have hex : ∃ k : Nat, k < 2 ^ 52 ∧ f64ValRat a - (m : Rat) = (k : Rat) * pow2Z (-52) := by
    unfold f64ValRat f64MagRat
    rw [hsign]
    rcases hexp with he1023 | he1024
    · rw [he1023]
      have hnz : (1023 == 0) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hnz]
      have hval : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z (((1023 : Nat) : Int) - 1075) =
          1 + (f64Mant a : Rat) * pow2Z (-52) := by
        rw [Rat.natCast_add, Rat.add_mul, ← pow2Z_ofNat_eq 52, ← pow2Z_add]
        have h0 : ((52 : Nat) : Int) + (((1023 : Nat) : Int) - 1075) = 0 := by decide
        have hm52 : ((1023 : Nat) : Int) - 1075 = -52 := by decide
        rw [h0, pow2Z_zero, hm52]
      have hval' : f64ValRat a = 1 + (f64Mant a : Rat) * pow2Z (-52) := by
        unfold f64ValRat f64MagRat; rw [hsign, he1023]; simpa [hnz] using hval
      have hm1 : m = 1 := by
        have hlt2 : (f64Mant a : Rat) * pow2Z (-52) < 1 := by
          have h1 : (f64Mant a : Rat) < ((2 ^ 52 : Nat) : Rat) := by exact_mod_cast hmanLt
          have h2 := Rat.mul_lt_mul_of_pos_right h1 (pow2Z_pos (-52))
          rw [← pow2Z_ofNat_eq 52, ← pow2Z_add] at h2
          have : ((52 : Nat) : Int) + -52 = 0 := by decide
          rw [this, pow2Z_zero] at h2; exact h2
        rcases hmRange with rfl | rfl | rfl <;> grind
      subst hm1
      refine ⟨f64Mant a, hmanLt, ?_⟩
      rw [hval]; grind
    · rw [he1024]
      have hnz : (1024 == 0) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hnz]
      have hval : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z (((1024 : Nat) : Int) - 1075) =
          2 + ((2 * f64Mant a : Nat) : Rat) * pow2Z (-52) := by
        rw [Rat.natCast_add, Rat.add_mul, ← pow2Z_ofNat_eq 52, ← pow2Z_add]
        have h1 : ((52 : Nat) : Int) + (((1024 : Nat) : Int) - 1075) = ((1 : Nat) : Int) := by
          decide
        rw [h1, pow2Z_ofNat_eq 1]
        have hm51 : pow2Z (((1024 : Nat) : Int) - 1075) = 2 * pow2Z (-52) := by
          have : (((1024 : Nat) : Int) - 1075) = (-52 : Int) + 1 := by decide
          rw [this, pow2Z_add_one]
        rw [hm51, Rat.natCast_mul]; grind
      have hval' : f64ValRat a = 2 + ((2 * f64Mant a : Nat) : Rat) * pow2Z (-52) := by
        unfold f64ValRat f64MagRat; rw [hsign, he1024]; simpa [hnz] using hval
      have h52 : 2 ^ 52 = 2 * 2 ^ 51 := by decide
      by_cases hhalf : f64Mant a < 2 ^ 51
      · have h2mLt : 2 * f64Mant a < 2 ^ 52 :=
          h52.symm ▸ Nat.mul_lt_mul_of_pos_left hhalf (by decide)
        have hlt1 : ((2 * f64Mant a : Nat) : Rat) * pow2Z (-52) < 1 := by
          have h1 : ((2 * f64Mant a : Nat) : Rat) < ((2 ^ 52 : Nat) : Rat) := by
            exact_mod_cast h2mLt
          have h2 := Rat.mul_lt_mul_of_pos_right h1 (pow2Z_pos (-52))
          rw [← pow2Z_ofNat_eq 52, ← pow2Z_add] at h2
          have : ((52 : Nat) : Int) + -52 = 0 := by decide
          rw [this, pow2Z_zero] at h2; exact h2
        have hm2 : m = 2 := by
          have hnn : 0 ≤ ((2 * f64Mant a : Nat) : Rat) * pow2Z (-52) :=
            Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (pow2Z_pos (-52)))
          rcases hmRange with rfl | rfl | rfl <;> grind
        subst hm2
        exact ⟨2 * f64Mant a, h2mLt, by rw [hval]; grind⟩
      · have h2mGe : 2 ^ 52 ≤ 2 * f64Mant a :=
          h52.symm ▸ Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hhalf)
        have hge1 : 1 ≤ ((2 * f64Mant a : Nat) : Rat) * pow2Z (-52) := by
          have h1 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 * f64Mant a : Nat) : Rat) := by
            exact_mod_cast h2mGe
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-52)))
          rw [← pow2Z_ofNat_eq 52, ← pow2Z_add] at h2
          have : ((52 : Nat) : Int) + -52 = 0 := by decide
          rw [this, pow2Z_zero] at h2; exact h2
        have hm3 : m = 3 := by rcases hmRange with rfl | rfl | rfl <;> grind
        subst hm3
        have hklt : 2 * f64Mant a - 2 ^ 52 < 2 ^ 52 :=
          Nat.sub_lt_left_of_lt_add h2mGe
            (by rw [← Nat.two_mul]; exact Nat.mul_lt_mul_of_pos_left hmanLt (by decide))
        refine ⟨2 * f64Mant a - 2 ^ 52, hklt, ?_⟩
        rw [hval]
        have hsub : ((2 * f64Mant a - 2 ^ 52 : Nat) : Rat) =
            ((2 * f64Mant a : Nat) : Rat) - ((2 ^ 52 : Nat) : Rat) := by
          have hadd : (2 * f64Mant a - 2 ^ 52) + 2 ^ 52 = 2 * f64Mant a := Nat.sub_add_cancel h2mGe
          have hcast := congrArg (fun x : Nat => (x : Rat)) hadd
          rw [Rat.natCast_add] at hcast; grind
        have h52pow : ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) = 1 := by
          rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]
          have : ((52 : Nat) : Int) + -52 = 0 := by decide
          rw [this, pow2Z_zero]
        rw [hsub]; grind
  obtain ⟨k, hk, hq⟩ := hex
  obtain ⟨w, hwFin, hwVal⟩ := exists_f64_dyadic_52 k hk
  have hle := hnear.2 w hwFin
  rw [hq, hwVal] at hle
  have hzero : (f64ValRat (f64Sub a mBits) - (k : Rat) * pow2Z (-52)).abs ≤ 0 := by
    simpa [Rat.sub_self, Rat.abs] using hle
  have hnn := rat_abs_nonneg (f64ValRat (f64Sub a mBits) - (k : Rat) * pow2Z (-52))
  have heq0 : f64ValRat (f64Sub a mBits) - (k : Rat) * pow2Z (-52) = 0 := by
    unfold Rat.abs at hzero; split at hzero <;> grind
  rw [hq]; grind

/-! ## 2. Interval Product Enclosure & Row-Error Bounds -/

/-- 4-corner outward-rounded interval multiplication enclosure:
for `wl ≤ w ≤ wh` and `vl ≤ v ≤ vh`, if `pLo ≤ min(corners)` and `max(corners) ≤ pHi`,
then `pLo ≤ w * v ≤ pHi`! -/
public theorem iv_mul_rect_enclose {wl w wh vl v vh pLo pHi : Rat}
    (hwl : wl ≤ w) (hwh : w ≤ wh) (hvl : vl ≤ v) (hvh : v ≤ vh)
    (hl00 : pLo ≤ wl * vl) (hl01 : pLo ≤ wl * vh)
    (hl10 : pLo ≤ wh * vl) (hl11 : pLo ≤ wh * vh)
    (hh00 : wl * vl ≤ pHi) (hh01 : wl * vh ≤ pHi)
    (hh10 : wh * vl ≤ pHi) (hh11 : wh * vh ≤ pHi) :
    pLo ≤ w * v ∧ w * v ≤ pHi := by
  have hstep1 : ∀ u : Rat, vl ≤ u → u ≤ vh →
      (pLo ≤ wl * u ∧ wl * u ≤ pHi) ∧ (pLo ≤ wh * u ∧ wh * u ≤ pHi) := fun u hul huh => by
    constructor
    · by_cases hw0 : 0 ≤ wl
      · exact ⟨Rat.le_trans hl00 (Rat.mul_le_mul_of_nonneg_left hul hw0),
               Rat.le_trans (Rat.mul_le_mul_of_nonneg_left huh hw0) hh01⟩
      · have hnw : 0 ≤ -wl := by grind
        have h1 := Rat.mul_le_mul_of_nonneg_left hul hnw
        have h2 := Rat.mul_le_mul_of_nonneg_left huh hnw
        grind
    · by_cases hw0 : 0 ≤ wh
      · exact ⟨Rat.le_trans hl10 (Rat.mul_le_mul_of_nonneg_left hul hw0),
               Rat.le_trans (Rat.mul_le_mul_of_nonneg_left huh hw0) hh11⟩
      · have hnw : 0 ≤ -wh := by grind
        have h1 := Rat.mul_le_mul_of_nonneg_left hul hnw
        have h2 := Rat.mul_le_mul_of_nonneg_left huh hnw
        grind
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hstep1 v hvl hvh
  by_cases hv0 : 0 ≤ v
  · exact ⟨Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hwl hv0),
           Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hwh hv0) h4⟩
  · have hnv : 0 ≤ -v := by grind
    have ha := Rat.mul_le_mul_of_nonneg_right hwl hnv
    have hb := Rat.mul_le_mul_of_nonneg_right hwh hnv
    grind

public theorem apply_entry_err_bound {sRn sLo sHi exact e1 e2 ei : Rat}
    (hlo : sLo ≤ exact) (hhi : exact ≤ sHi)
    (he1 : sRn - sLo ≤ e1) (he2 : sHi - sRn ≤ e2)
    (hei1 : e1 ≤ ei) (hei2 : e2 ≤ ei) :
    (sRn - exact).abs ≤ ei ∧ 0 ≤ ei := by
  have h1 : sRn - exact ≤ ei := by grind
  have h2 : exact - sRn ≤ ei := by grind
  have hnn : 0 ≤ ei := by grind
  refine ⟨?_, hnn⟩
  unfold Rat.abs; split <;> grind

public theorem ratSq_le_of_abs_le {x y : Rat} (h : x.abs ≤ y) :
    ratSq x ≤ y * y := by
  have hnn : 0 ≤ x.abs := rat_abs_nonneg x
  have hy : 0 ≤ y := Rat.le_trans hnn h
  have hsq : ratSq x = x.abs * x.abs := by
    unfold ratSq Rat.abs; split <;> grind
  rw [hsq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hnn)
    (Rat.mul_le_mul_of_nonneg_right h hy)

public theorem foldl_range_add_step (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc t => acc + f t) 0 =
      (List.range k).foldl (fun acc t => acc + f t) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; rfl

public theorem finSum_eq_foldl_range {n : Nat} (f : Fin n → Rat) (g : Nat → Rat)
    (h : ∀ i : Fin n, f i = g i.val) :
    finSum f = (List.range n).foldl (fun acc t => acc + g t) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n) (init : Rat),
      ((List.finRange n).take m).foldl (fun acc i => acc + f i) init =
        (List.range m).foldl (fun acc t => acc + g t) init := by
    intro m
    induction m with
    | zero => intro _ init; rfl
    | succ k ih =>
      intro hk init
      have htk : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
        simp [List.getElem_finRange]
      rw [htk, List.foldl_append, List.range_succ, List.foldl_append, ih (Nat.le_of_lt hk)]
      simp only [List.foldl_cons, List.foldl_nil, h ⟨k, hk⟩]
  have hfull := hgen n (Nat.le_refl n) 0
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

public theorem normSq_vecSub_eq_foldl {n : Nat} (a b : RVec n) :
    normSq (vecSub a b) =
      (List.range n).foldl (fun acc t =>
        acc + if h : t < n then ratSq (a ⟨t, h⟩ - b ⟨t, h⟩) else 0) 0 := by
  unfold normSq vecSub
  refine finSum_eq_foldl_range _ _ fun i => ?_
  rw [dite_eq_left i.isLt]

/-! ## 3. `BWN1` Verbatim-`X` & Tail Copy Decoding Bridge -/

private theorem buildUnifiedProbFromValidated_castV
    (ws : List (BitVec 64)) {n n' p p' ng ng' : Nat} (hnEq : n' = n) (hpEq : p' = p)
    (hngEq : ng' = ng)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hn' : 1 ≤ n' ∧ n' ≤ bwenMaxDim) (hp' : 1 ≤ p' ∧ p' ≤ bwenMaxDim) (hng' : ng' ≤ p') :
    buildUnifiedProbFromValidated ws n' p' ng' (8 + n' * p') hn' hp' hng'
      (fun i j => f64ValRat (ws.getD (8 + j.val * n' + i.val) 0#64))
      ((List.finRange n').all fun i =>
        (List.finRange p').all fun j => f64IsFinite (ws.getD (8 + j.val * n' + i.val) 0#64)) =
    buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
      (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
      ((List.finRange n).all fun i =>
        (List.finRange p).all fun j => f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) := by
  subst hnEq hpEq hngEq; rfl

public theorem decodeProbWords_of_varpro_copy {pws outPws : List (BitVec 64)}
    {n p ng : Nat}
    (hlen : pws.length * 8 = bwenProbBytesSize n p ng)
    (houtLen : outPws.length = pws.length)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hmag : pws.getD 0 0#64 = bwenWireMagic)
    (hver : pws.getD 1 0#64 = bwenWireVersion)
    (hnW : (pws.getD 2 0#64).toNat = n)
    (hpW : (pws.getD 3 0#64).toNat = p)
    (hngW : (pws.getD 4 0#64).toNat = ng)
    (hfl : pws.getD 5 0#64 = 0#64)
    (htot : (pws.getD 7 0#64).toNat = bwenProbBytesSize n p ng)
    (hxIn : ∀ (i : Fin n) (j : Fin p), f64IsFinite (pws.getD (8 + j.val * n + i.val) 0#64) = true)
    (hyIn : ∀ i : Fin n, f64IsFinite (pws.getD (8 + n * p + i.val) 0#64) = true)
    (hxCopy : ∀ (k : Nat), k < n * p → outPws.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64)
    (hyOut : ∀ i : Fin n, f64IsFinite (outPws.getD (8 + n * p + i.val) 0#64) = true)
    (htailLp : probNonnegVecOk pws p (8 + n * p + n) = true)
    (htailLn : probNonnegVecOk pws p (8 + n * p + n + p) = true)
    (htailRho : probNonnegVecOk pws p (8 + n * p + n + p + p) = true)
    (htailBox : probBoxOk pws p (8 + n * p + n + p + p + p)
      (8 + n * p + n + p + p + p + p) = true)
    (htailGrp : probGrpOk pws p ng
      (8 + n * p + n + p + p + p + p + p)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8) = true)
    (hhdrCopy : outPws.take 8 = pws.take 8)
    (htailCopy : outPws.drop (8 + n * p + n) = pws.drop (8 + n * p + n)) :
    ∃ (P Psh : UnifiedProb) (hPn : P.n = n) (_hPp : P.p = p) (_hPng : P.ng = ng)
      (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh),
      decodeProbWords pws = some P ∧
      decodeProbWords outPws = some Psh ∧
      (∀ (i : Fin P.n) (j : Fin P.p),
        Psh.X ⟨i.val, hN.symm ▸ i.isLt⟩ ⟨j.val, hsame.hp.symm ▸ j.isLt⟩ = P.X i j) ∧
      (∀ i : Fin n,
        P.y ⟨i.val, hPn.symm ▸ i.isLt⟩ = f64ValRat (pws.getD (8 + n * p + i.val) 0#64) ∧
        Psh.y ⟨i.val, (hN.trans hPn).symm ▸ i.isLt⟩ =
          f64ValRat (outPws.getD (8 + n * p + i.val) 0#64)) := by
  have hsz := bwenProbBytesSize_eq_of_valid hn.1 hn.2 hp.1 hp.2 hng
  have hsz64 : 64 ≤ bwenProbBytesSize n p ng := by
    rw [hsz]; unfold bwenWireHdrBytes; split
    · exact le_addR (le_addR (le_addR (le_addR (le_addR (le_addR (Nat.le_refl 64))))))
    · exact le_addR (le_addR (le_addR (Nat.le_refl 64)))
  have hszNe : bwenProbBytesSize n p ng ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hsz64)
  have hpLen8 : 8 ≤ pws.length :=
    Nat.le_of_mul_le_mul_right (hlen.symm ▸ hsz64) (by decide : 0 < 8)
  have hgetHdr : ∀ k : Nat, k < 8 → outPws.getD k 0#64 = pws.getD k 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD k 0#64) hhdrCopy
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk] using h1
  have hgetTail : ∀ k : Nat, 8 + n * p + n ≤ k →
      outPws.getD k 0#64 = pws.getD k 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD (k - (8 + n * p + n)) 0#64) htailCopy
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h1
    rwa [Nat.add_sub_of_le hk] at h1
  have hflatLt : ∀ (i : Fin n) (j : Fin p), j.val * n + i.val < n * p := fun i j => by
    have h1 : j.val * n + n ≤ p * n := by
      have := Nat.mul_le_mul_right n j.isLt; rwa [Nat.succ_mul] at this
    rw [Nat.mul_comm p n] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h1
  have hxOut : ∀ (i : Fin n) (j : Fin p),
      f64IsFinite (outPws.getD (8 + j.val * n + i.val) 0#64) = true := fun i j => by
    rw [Nat.add_assoc, hxCopy _ (hflatLt i j), ← Nat.add_assoc]; exact hxIn i j
  have hmkP : ∀ (ws : List (BitVec 64)),
      ws.length = pws.length →
      (∀ k < 8, ws.getD k 0#64 = pws.getD k 0#64) →
      (∀ k, 8 + n * p + n ≤ k → ws.getD k 0#64 = pws.getD k 0#64) →
      (∀ (i : Fin n) (j : Fin p), f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64) = true) →
      (∀ i : Fin n, f64IsFinite (ws.getD (8 + n * p + i.val) 0#64) = true) →
      ∃ (Q : UnifiedProb) (hQn : Q.n = n) (hQp : Q.p = p) (hQng : Q.ng = ng),
        decodeProbWords ws = some Q ∧
        (∀ (i : Fin n) (j : Fin p),
          Q.X ⟨i.val, hQn.symm ▸ i.isLt⟩ ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64)) ∧
        (∀ i : Fin n,
          Q.y ⟨i.val, hQn.symm ▸ i.isLt⟩ = f64ValRat (ws.getD (8 + n * p + i.val) 0#64)) ∧
        (∀ j : Fin p,
          Q.lamPos ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            f64ValRat (pws.getD (8 + n * p + n + j.val) 0#64) ∧
          Q.lamNeg ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            f64ValRat (pws.getD (8 + n * p + n + p + j.val) 0#64) ∧
          Q.rho ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            f64ValRat (pws.getD (8 + n * p + n + p + p + j.val) 0#64) ∧
          Q.lo ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            (decodeLoBound (pws.getD (8 + n * p + n + p + p + p + j.val) 0#64)).getD none ∧
          Q.hi ⟨j.val, hQp.symm ▸ j.isLt⟩ =
            (decodeHiBound (pws.getD (8 + n * p + n + p + p + p + p + j.val) 0#64)).getD none) ∧
        (∀ k : Fin ((if ng == 0 then 1 else ng) + 1),
          Q.gPtr ⟨k.val, by rw [hQng]; exact k.isLt⟩ =
            probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) k) ∧
        (∀ g : Fin (if ng == 0 then 1 else ng),
          Q.gKind ⟨g.val, by rw [hQng]; exact g.isLt⟩ =
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).getD .bwen ∧
          Q.gWeight ⟨g.val, by rw [hQng]; exact g.isLt⟩ =
            probGWFn pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
                bwenAlign8 (ng * 4) / 8) g) := by
    intro ws hwl hwh hwt hwx hwy
    have hhdr : ws.getD 0 0#64 = bwenWireMagic ∧ ws.getD 1 0#64 = bwenWireVersion ∧
        ws.getD 5 0#64 = 0#64 ∧
        1 ≤ (ws.getD 2 0#64).toNat ∧ (ws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
        1 ≤ (ws.getD 3 0#64).toNat ∧ (ws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
        (ws.getD 4 0#64).toNat ≤ (ws.getD 3 0#64).toNat ∧
        bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
          (ws.getD 4 0#64).toNat ≠ 0 ∧
        (ws.getD 7 0#64).toNat =
          bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
            (ws.getD 4 0#64).toNat ∧
        ws.length * 8 =
          bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
            (ws.getD 4 0#64).toNat := by
      rw [hwh 0 (by decide), hwh 1 (by decide), hwh 2 (by decide), hwh 3 (by decide),
        hwh 4 (by decide), hwh 5 (by decide), hwh 7 (by decide), hnW, hpW, hngW, hwl]
      exact ⟨hmag, hver, hfl, hn.1, hn.2, hp.1, hp.2, hng, hszNe, htot, hlen⟩
    have hxOk : ((List.finRange n).all fun i =>
        (List.finRange p).all fun j =>
          f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) = true :=
      List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => hwx i j
    have hyOk : probYOk ws n (8 + n * p) = true :=
      List.all_eq_true.mpr fun i _ => hwy i
    have hnnEq : ∀ off, 8 + n * p + n ≤ off →
        probNonnegVecOk ws p off = probNonnegVecOk pws p off := fun off ho => by
      unfold probNonnegVecOk; congr 1; funext j; rw [hwt (off + j.val) (le_addR ho)]
    have h5p : 8 + n * p + n ≤ 8 + n * p + n + p + p + p + p + p :=
      le_addR (le_addR (le_addR (le_addR (le_addR (Nat.le_refl _)))))
    have hboxEq : probBoxOk ws p (8 + n * p + n + p + p + p) (8 + n * p + n + p + p + p + p) =
        probBoxOk pws p (8 + n * p + n + p + p + p) (8 + n * p + n + p + p + p + p) := by
      unfold probBoxOk; congr 1; funext j
      rw [hwt _ (le_addR (le_addR (le_addR (le_addR (Nat.le_refl _))))),
        hwt _ (le_addR (le_addR (le_addR (le_addR (le_addR (Nat.le_refl _))))))]
    have hgpEq : probGPtrFn ws p ng (8 + n * p + n + p + p + p + p + p) =
        probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) := by
      funext k; unfold probGPtrFn
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        unfold getU32Word; rw [hwt _ (le_addR h5p)]
    have hgkEq : probGKindOpt ws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) =
        probGKindOpt pws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) := by
      funext g; unfold probGKindOpt
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        unfold getU32Word; rw [hwt _ (le_addR (le_addR h5p))]
    have hgwEq : probGWFn ws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) =
        probGWFn pws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) := by
      funext g; unfold probGWFn
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; rw [hwt _ (le_addR (le_addR (le_addR h5p)))]
    have hgrpEq : probGrpOk ws p ng
          (8 + n * p + n + p + p + p + p + p)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) = true := by
      unfold probGrpOk at htailGrp ⊢
      dsimp only at htailGrp ⊢
      rw [hgpEq, hgkEq]
      have hall : (fun g : Fin (if ng == 0 then 1 else ng) =>
            decide (probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.castSucc <
              probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.succ) &&
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).isSome &&
            (if ng == 0 then true else
              let w := ws.getD (8 + n * p + n + p + p + p + p + p +
                bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + g.val) 0#64
              f64IsFinite w && decide (0 ≤ f64ValRat w))) =
          (fun g : Fin (if ng == 0 then 1 else ng) =>
            decide (probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.castSucc <
              probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.succ) &&
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).isSome &&
            (if ng == 0 then true else
              let w := pws.getD (8 + n * p + n + p + p + p + p + p +
                bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + g.val) 0#64
              f64IsFinite w && decide (0 ≤ f64ValRat w))) := by
        funext g; by_cases h0 : (ng == 0) = true
        · simp only [h0, ↓reduceIte]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          rw [hwt _ (le_addR (le_addR (le_addR h5p)))]
      rw [hall]; exact htailGrp
    have hlpW : probNonnegVecOk ws p (8 + n * p + n) = true := by
      rw [hnnEq _ (Nat.le_refl _)]; exact htailLp
    have hlnW : probNonnegVecOk ws p (8 + n * p + n + p) = true := by
      rw [hnnEq _ (Nat.le_add_right _ _)]; exact htailLn
    have hrhoW : probNonnegVecOk ws p (8 + n * p + n + p + p) = true := by
      rw [hnnEq _ (le_addR (Nat.le_add_right _ _))]; exact htailRho
    have hboxW : probBoxOk ws p (8 + n * p + n + p + p + p)
        (8 + n * p + n + p + p + p + p) = true := by
      rw [hboxEq]; exact htailBox
    have hdec : decodeProbWords ws =
        buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
          (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
          ((List.finRange n).all fun i =>
            (List.finRange p).all fun j =>
              f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) := by
      unfold decodeProbWords
      rw [ite_eq_right (Nat.not_lt.mpr (hwl.symm ▸ hpLen8)), dite_eq_left hhdr]
      have hn' : (ws.getD 2 0#64).toNat = n := by rw [hwh 2 (by decide), hnW]
      have hp' : (ws.getD 3 0#64).toNat = p := by rw [hwh 3 (by decide), hpW]
      have hng' : (ws.getD 4 0#64).toNat = ng := by rw [hwh 4 (by decide), hngW]
      exact buildUnifiedProbFromValidated_castV ws hn' hp' hng' hn hp hng _ _ _
    have hbuild : buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
        (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
        ((List.finRange n).all fun i =>
          (List.finRange p).all fun j => f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) =
        some {
          n := n, p := p, ng := ng, hn := hn, hp := hp, hng := hng,
          X := fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64),
          y := fun i => f64ValRat (ws.getD (8 + n * p + i.val) 0#64),
          lamPos := fun j => f64ValRat (ws.getD (8 + n * p + n + j.val) 0#64),
          lamNeg := fun j => f64ValRat (ws.getD (8 + n * p + n + p + j.val) 0#64),
          rho := fun j => f64ValRat (ws.getD (8 + n * p + n + p + p + j.val) 0#64),
          lo := fun j =>
            (decodeLoBound (ws.getD (8 + n * p + n + p + p + p + j.val) 0#64)).getD none,
          hi := fun j =>
            (decodeHiBound (ws.getD (8 + n * p + n + p + p + p + p + j.val) 0#64)).getD none,
          hlamPos := probNonnegVec_sound hlpW,
          hlamNeg := probNonnegVec_sound hlnW,
          hrho := probNonnegVec_sound hrhoW,
          hbox := probBox_sound hboxW,
          gPtr := probGPtrFn ws p ng (8 + n * p + n + p + p + p + p + p),
          gKind := fun g => (probGKindOpt ws ng
            (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).getD .bwen,
          gWeight := probGWFn ws ng
            (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
              bwenAlign8 (ng * 4) / 8),
          hgPtr0 := probGrp_gPtr0 hgrpEq,
          hgPtrLast := probGrp_gPtrLast hgrpEq,
          hgPtrMono := probGrp_gPtrMono hgrpEq,
          hgWeight := probGrp_gWeight hgrpEq } := by
      unfold buildUnifiedProbFromValidated; dsimp only
      exact dite_eq_left ⟨hxOk, hyOk, hlpW, hlnW, hrhoW, hboxW, hgrpEq⟩
    refine ⟨_, rfl, rfl, rfl, hdec.trans hbuild, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro j; dsimp only
      exact ⟨by rw [hwt _ (Nat.le_add_right _ _)],
        by rw [hwt _ (le_addR (Nat.le_add_right _ _))],
        by rw [hwt _ (le_addR (le_addR (Nat.le_add_right _ _)))],
        by rw [hwt _ (le_addR (le_addR (le_addR (Nat.le_add_right _ _))))],
        by rw [hwt _ (le_addR (le_addR (le_addR (le_addR (Nat.le_add_right _ _)))))]⟩
    · intro k; dsimp only; exact congrFun hgpEq k
    · intro g; dsimp only; exact ⟨congrArg (·.getD .bwen) (congrFun hgkEq g), congrFun hgwEq g⟩
  obtain ⟨P, hPn, hPp, hPng, hdecP, hPX, hPy, hPreg, hPgp, hPgk⟩ :=
    hmkP pws rfl (fun _ _ => rfl) (fun _ _ => rfl) hxIn hyIn
  obtain ⟨Psh, hPshn, hPshp, hPshng, hdecPsh, hPshX, hPshY, hPshreg, hPshgp, hPshgk⟩ :=
    hmkP outPws houtLen hgetHdr hgetTail hxOut hyOut
  have hsame : SameRegAndBox P Psh := by
    refine ⟨hPshp.trans hPp.symm, hPshng.trans hPng.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact (hPshreg ⟨j.val, hPp ▸ j.isLt⟩).1.trans (hPreg ⟨j.val, hPp ▸ j.isLt⟩).1.symm
    · intro j
      exact (hPshreg ⟨j.val, hPp ▸ j.isLt⟩).2.1.trans (hPreg ⟨j.val, hPp ▸ j.isLt⟩).2.1.symm
    · intro j
      exact (hPshreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.1.trans (hPreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.1.symm
    · intro j
      exact (hPshreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.2.1.trans
        (hPreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.2.1.symm
    · intro j
      exact (hPshreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.2.2.trans
        (hPreg ⟨j.val, hPp ▸ j.isLt⟩).2.2.2.2.symm
    · intro k
      have hk : k.val < (if ng == 0 then 1 else ng) + 1 := by
        dsimp only [UnifiedProb.effNg] at k; rw [← hPng]; exact k.isLt
      exact (hPshgp ⟨k.val, hk⟩).trans (hPgp ⟨k.val, hk⟩).symm
    · intro g
      have hg : g.val < if ng == 0 then 1 else ng := by
        dsimp only [UnifiedProb.effNg] at g; rw [← hPng]; exact g.isLt
      exact (hPshgk ⟨g.val, hg⟩).1.trans (hPgk ⟨g.val, hg⟩).1.symm
    · intro g
      have hg : g.val < if ng == 0 then 1 else ng := by
        dsimp only [UnifiedProb.effNg] at g; rw [← hPng]; exact g.isLt
      exact (hPshgk ⟨g.val, hg⟩).2.trans (hPgk ⟨g.val, hg⟩).2.symm
  have hXeq : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, (hPshn.trans hPn.symm).symm ▸ i.isLt⟩
        ⟨j.val, hsame.hp.symm ▸ j.isLt⟩ = P.X i j := fun i j => by
    have hi : i.val < n := hPn ▸ i.isLt
    have hj : j.val < p := hPp ▸ j.isLt
    have h1 := hPshX ⟨i.val, hi⟩ ⟨j.val, hj⟩
    have h2 := hPX ⟨i.val, hi⟩ ⟨j.val, hj⟩
    rw [Nat.add_assoc, hxCopy _ (hflatLt ⟨i.val, hi⟩ ⟨j.val, hj⟩), ← Nat.add_assoc] at h1
    exact h1.trans h2.symm
  exact ⟨P, Psh, hPn, hPp, hPng, hPshn.trans hPn.symm, hsame, hdecP, hdecPsh, hXeq,
    fun i => ⟨hPy i, hPshY i⟩⟩

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
