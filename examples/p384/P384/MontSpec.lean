import P384.FieldSpec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

namespace P384

theorem mul64_lo_hi_eq (a b : BitVec 64) :
    let prod : ℤ := (a.toNat : ℤ) * (b.toNat : ℤ)
    let lo : BitVec 64 := BitVec.ofInt 64 prod
    let hi : BitVec 64 := BitVec.ofInt 64 (prod >>> 64)
    (lo.toNat : ℤ) + 2 ^ 64 * (hi.toNat : ℤ) = (a.toNat : ℤ) * (b.toNat : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod_nn : 0 ≤ (a.toNat : ℤ) * (b.toNat : ℤ) := by positivity
  have hprod_lt : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
  have hlo : (BitVec.ofInt 64 ((a.toNat : ℤ) * (b.toNat : ℤ))).toNat =
      (a.toNat * b.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_ofInt]
    rw [← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  have hshift : ((a.toNat : ℤ) * (b.toNat : ℤ)) >>> 64 =
      (((a.toNat * b.toNat) / 2 ^ 64 : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Int.shiftRight_eq_div_pow]
    push_cast; rfl
  have hhi_lt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  have hhi : (BitVec.ofInt 64 (((a.toNat : ℤ) * (b.toNat : ℤ)) >>> 64)).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [hshift, BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_eq_of_lt hhi_lt]
  dsimp only
  rw [hlo, hhi]
  omega

theorem mul64_mul_eq_ofInt (a b : BitVec 64) :
    a * b = BitVec.ofInt 64 ((a.toNat : ℤ) * (b.toNat : ℤ)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofInt, ← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast]

theorem rotateRight32_low32_eq_ushiftRight32_low32 (x : BitVec 64) :
    (x.rotateRight 32).extractLsb' 0 32 = (x.ushiftRight 32).extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight, hi]

theorem low32_toNat (x : BitVec 64) :
    (x.extractLsb' 0 32).toNat = x.toNat % 2 ^ 32 := by
  simp [BitVec.extractLsb']

theorem hi32_toNat (x : BitVec 64) :
    ((x.ushiftRight 32).extractLsb' 0 32).toNat = x.toNat / 2 ^ 32 := by
  have hx := x.isLt
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  omega

theorem shl32_toNat (x : BitVec 64) :
    (x <<< 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by
  have hx := x.isLt
  rw [BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  have : x.toNat = x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32) := by omega
  conv_lhs => rw [this]
  have h1 : (x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32)) * 2 ^ 32 =
      (x.toNat % 2 ^ 32) * 2 ^ 32 + (x.toNat / 2 ^ 32) * 2 ^ 64 := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem mont_word_red_identity (x : BitVec 64) (rb : Bool)
    (c32 : BitVec 32) (cf0 : Bool)
    (hc32 : (c32.toNat : ℤ) + (if cf0 then (2 ^ 32 : ℤ) else 0) =
      ((x.toNat % 2 ^ 32 : ℕ) : ℤ) + ((x.toNat / 2 ^ 32 : ℕ) : ℤ))
    (rax' : BitVec 64) (cf1 : Bool)
    (hrax' : (rax'.toNat : ℤ) - (if cf1 then (2 ^ 64 : ℤ) else 0) =
      ((x <<< 32).toNat : ℤ) - (c32.toNat : ℤ) - (if cf0 then 1 else 0))
    (rcx' : BitVec 64) (cf2 : Bool)
    (hrcx' : (rcx'.toNat : ℤ) - (if cf2 then (2 ^ 64 : ℤ) else 0) =
      (c32.toNat : ℤ) - (if cf1 then 1 else 0))
    (rcx'' : BitVec 64) (cf3 : Bool)
    (hrcx'' : (rcx''.toNat : ℤ) + (if cf3 then (2 ^ 64 : ℤ) else 0) =
      ((x + (x <<< 32)).toNat : ℤ) + (rcx'.toNat : ℤ))
    (rdx' : BitVec 64) (cf4 : Bool)
    (hrdx' : (rdx'.toNat : ℤ) + (if cf4 then (2 ^ 64 : ℤ) else 0) =
      (if rb then (1 : ℤ) else 0) + (if cf3 then 1 else 0)) :
    let m := x + (x <<< 32)
    (x.toNat : ℤ) + (m.toNat : ℤ) * (p : ℤ) - (if rb then (2 ^ 192 : ℤ) else 0) =
      (m.toNat : ℤ) * (2 ^ 384 : ℤ) -
        ((rax'.toNat : ℤ) + 2 ^ 64 * (rcx''.toNat : ℤ) + 2 ^ 128 * (rdx'.toNat : ℤ)) * 2 ^ 64 := by
  have hx := x.isLt
  have hc32_lt := c32.isLt
  have hrax_lt := rax'.isLt
  have hrcx'_lt := rcx'.isLt
  have hrcx''_lt := rcx''.isLt
  have hrdx_lt := rdx'.isLt
  have hshl : (x <<< 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := shl32_toNat x
  have hm_eq : ((x + (x <<< 32)).toNat : ℤ) =
      ((x.toNat % 2 ^ 32 : ℕ) : ℤ) + 2 ^ 32 * (c32.toNat : ℤ) := by
    rw [BitVec.toNat_add, hshl]
    cases cf0 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc32 <;> omega
  have hcf2_false : cf2 = false := by
    cases cf0 <;> cases cf1 <;> cases cf2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at hc32 hrax' hrcx' ⊢ <;>
      omega
  have hcf4_false : cf4 = false := by
    cases rb <;> cases cf3 <;> cases cf4 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hrdx' ⊢ <;>
      omega
  rw [hcf2_false] at hrcx'
  rw [hcf4_false] at hrdx'
  have hpC : (p : ℤ) = 2 ^ 384 - (2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) := by
    rw [p_formula]; norm_num
  have hcf0_mul : (if cf0 then (2 ^ 32 : ℤ) else 0) = 2 ^ 32 * (if cf0 then (1 : ℤ) else 0) := by
    cases cf0 <;> decide
  have hcf1_mul : (if cf1 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if cf1 then (1 : ℤ) else 0) := by
    cases cf1 <;> decide
  have hcf3_mul : (if cf3 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if cf3 then (1 : ℤ) else 0) := by
    cases cf3 <;> decide
  have hrb_mul : (if rb then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if rb then (1 : ℤ) else 0) := by
    cases rb <;> simp
  have hx_split : (x.toNat : ℤ) =
      ((x.toNat % 2 ^ 32 : ℕ) : ℤ) + 2 ^ 32 * ((x.toNat / 2 ^ 32 : ℕ) : ℤ) := by omega
  have hshl_z : ((x <<< 32).toNat : ℤ) = 2 ^ 32 * ((x.toNat % 2 ^ 32 : ℕ) : ℤ) := by
    rw [hshl]; push_cast; ring
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at hrcx' hrdx'
  rw [hcf0_mul] at hc32
  rw [hcf1_mul, hshl_z] at hrax'
  rw [hcf3_mul] at hrcx''
  dsimp only
  rw [hpC, hrb_mul, hx_split, hm_eq]
  rw [hm_eq] at hrcx''
  linear_combination
    - 2 ^ 32 * hc32 + 2 ^ 64 * hrax' + 2 ^ 128 * hrcx' + 2 ^ 128 * hrcx'' + 2 ^ 192 * hrdx'

theorem mont_step_sub3_identity {x r1 r2 r3 r1' r2' r3' rax' rcx'' rdx' : BitVec 64}
    {rb b1 b2 b3 : Bool}
    (hred : (x.toNat : ℤ) + ((x + (x <<< 32)).toNat : ℤ) * (p : ℤ) -
        (if rb then (2 ^ 192 : ℤ) else 0) =
      ((x + (x <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) -
        ((rax'.toNat : ℤ) + 2 ^ 64 * (rcx''.toNat : ℤ) + 2 ^ 128 * (rdx'.toNat : ℤ)) * 2 ^ 64)
    (hs1 : (r1'.toNat : ℤ) - (if b1 then (2 ^ 64 : ℤ) else 0) = (r1.toNat : ℤ) - (rax'.toNat : ℤ))
    (hs2 : (r2'.toNat : ℤ) - (if b2 then (2 ^ 64 : ℤ) else 0) =
      (r2.toNat : ℤ) - (rcx''.toNat : ℤ) - (if b1 then 1 else 0))
    (hs3 : (r3'.toNat : ℤ) - (if b3 then (2 ^ 64 : ℤ) else 0) =
      (r3.toNat : ℤ) - (rdx'.toNat : ℤ) - (if b2 then 1 else 0)) :
    (x.toNat : ℤ) + 2 ^ 64 * (r1.toNat : ℤ) + 2 ^ 128 * (r2.toNat : ℤ) + 2 ^ 192 * (r3.toNat : ℤ) -
        (if rb then (2 ^ 192 : ℤ) else 0) + ((x + (x <<< 32)).toNat : ℤ) * (p : ℤ) =
      2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
        (if b3 then (2 ^ 192 : ℤ) else 0)) +
      ((x + (x <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) := by
  have hb1 : (if b1 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if b1 then (1 : ℤ) else 0) := by
    cases b1 <;> decide
  have hb2 : (if b2 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if b2 then (1 : ℤ) else 0) := by
    cases b2 <;> decide
  have hb3 : (if b3 then (2 ^ 192 : ℤ) else 0) = 2 ^ 128 * (if b3 then (2 ^ 64 : ℤ) else 0) := by
    cases b3 <;> simp
  rw [hb1] at hs1
  rw [hb2] at hs2
  rw [hb3]
  linear_combination hred - 2 ^ 64 * hs1 - 2 ^ 128 * hs2 - 2 ^ 192 * hs3

theorem cond_sub_p_int {s t : ℕ} (hs_lt : s < 2 ^ 384) (ht_lt : t < 2 ^ 384)
    (c1 c2 : Bool)
    (hlt : (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ))
    (hsub : (t : ℤ) - (if c2 then (2 ^ 384 : ℤ) else 0) =
      (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ)) :
    (if c2 then s else t) < p ∧
    (((if c2 then s else t) : ℕ) : Fp) = ((s + if c1 then 2 ^ 384 else 0 : ℕ) : Fp) := by
  have hpR : p < 2 ^ 384 := p_lt_R
  cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at hlt hsub ⊢
  · have hle : p ≤ s := by omega
    have ht_eq : t = s - p := by omega
    refine ⟨by omega, ?_⟩
    rw [ht_eq, Nat.cast_sub hle, ZMod.natCast_self, sub_zero]
  · exact ⟨by omega, trivial⟩
  · have hle : p ≤ s + 2 ^ 384 := by omega
    have ht_eq : t = s + 2 ^ 384 - p := by omega
    refine ⟨by omega, ?_⟩
    rw [ht_eq, Nat.cast_sub hle, ZMod.natCast_self, sub_zero]
  · omega

theorem mont_final_accounting {T m acc sum : ℕ}
    (hT : T < p * 2 ^ 384) (hm : m < 2 ^ 384) (hsum_lt : sum < 2 ^ 384)
    (borrow_final c_add : Bool)
    (hmont : (T : ℤ) + (m : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m : ℤ) + (acc : ℤ) - (if borrow_final then (2 ^ 384 : ℤ) else 0)))
    (hadd : (sum : ℤ) + (if c_add then (2 ^ 384 : ℤ) else 0) = (acc : ℤ) + (m : ℤ)) :
    let c1 : Bool := c_add && !borrow_final
    (if borrow_final then 0xffffffffffffffff#64 else 0#64) + BitVec.ofNat 64 c_add.toNat =
      BitVec.ofNat 64 c1.toNat ∧
    (sum : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) ∧
    ((sum + if c1 then 2 ^ 384 else 0 : ℕ) : Fp) = (T : Fp) * (R_inv_p : Fp) := by
  have hS_eq : (T : ℤ) + (m : ℤ) * (p : ℤ) =
      2 ^ 384 * ((sum : ℤ) + (if c_add then (2 ^ 384 : ℤ) else 0) -
        (if borrow_final then (2 ^ 384 : ℤ) else 0)) := by
    linear_combination hmont - 2 ^ 384 * hadd
  have hmp_nn : (0 : ℤ) ≤ (m : ℤ) * (p : ℤ) := by positivity
  have hno_neg : !(borrow_final && !c_add) = true := by
    cases borrow_final <;> cases c_add
    · rfl
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hS_eq
      have hsum_z : (sum : ℤ) < 2 ^ 384 := by exact_mod_cast hsum_lt
      linarith
    · rfl
  have hc1_bv : (if borrow_final then 0xffffffffffffffff#64 else 0#64) +
      BitVec.ofNat 64 c_add.toNat = BitVec.ofNat 64 (c_add && !borrow_final).toNat := by
    cases borrow_final <;> cases c_add <;> simp_all
  have hS_nat : T + m * p = 2 ^ 384 * (sum + if (c_add && !borrow_final) then 2 ^ 384 else 0) := by
    apply Nat.cast_injective (R := ℤ)
    cases borrow_final <;> cases c_add <;>
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
        ↓reduceIte, add_zero, sub_zero] at hS_eq hno_neg ⊢
    · push_cast; linarith
    · push_cast; linarith
    · cases hno_neg
    · push_cast; linarith
  have hS_lt : (sum : ℤ) + (if (c_add && !borrow_final) then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
    have hbound : T + m * p < 2 * p * 2 ^ 384 := by nlinarith
    have hlt_nat : sum + (if (c_add && !borrow_final) then 2 ^ 384 else 0) < 2 * p := by nlinarith
    cases hc : (c_add && !borrow_final) <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at hlt_nat ⊢ <;>
      omega
  have hS_fp : ((sum + if (c_add && !borrow_final) then 2 ^ 384 else 0 : ℕ) : Fp) =
      (T : Fp) * (R_inv_p : Fp) := by
    have hcast := congrArg (Nat.cast (R := Fp)) hS_nat
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero] at hcast
    have hR : ((2 ^ 384 : ℕ) : Fp) = (R : Fp) := rfl
    calc ((sum + if (c_add && !borrow_final) then 2 ^ 384 else 0 : ℕ) : Fp)
        = (R_inv_p : Fp) * ((R : Fp) *
            ((sum + if (c_add && !borrow_final) then 2 ^ 384 else 0 : ℕ) : Fp)) := by
          rw [← mul_assoc, R_inv_p_mul_R, one_mul]
      _ = (R_inv_p : Fp) * (T : Fp) := by
          congr 1
          simpa [R] using hcast.symm
      _ = (T : Fp) * (R_inv_p : Fp) := mul_comm _ _
  exact ⟨hc1_bv, hS_lt, hS_fp⟩

theorem mul_lt_p_mul_R {a b : ℕ} (ha : a < p) (hb : b < p) : a * b < p * 2 ^ 384 := by
  have hpR : p < 2 ^ 384 := p_lt_R
  nlinarith

theorem mul_canonical_toFpMont {r a b : Limbs6}
    (h : r.toFp = ((a.toNat * b.toNat : ℕ) : Fp) * (R_inv_p : Fp)) :
    r.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧ r.toFpMont = a.toFpMont * b.toFpMont := by
  have h1 : r.toFp = a.toFp * b.toFp * (R_inv_p : Fp) := by
    simpa [Limbs6.toFp, Nat.cast_mul] using h
  exact ⟨h1, Limbs6.toFpMont_eq_mul_of_mont h1⟩

theorem mulacc6_no_overflow {acc a : Limbs6} {bj : BitVec 64} {out : ℕ} {of_f cf_f : Bool}
    (h : (out : ℤ) + (if of_f then (2 ^ 448 : ℤ) else 0) + (if cf_f then (2 ^ 448 : ℤ) else 0) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ)) :
    of_f = false ∧ cf_f = false ∧ (out : ℤ) = (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
  have hacc := acc.toNat_lt
  have ha := a.toNat_lt
  have hbj := bj.isLt
  have hbound : acc.toNat + a.toNat * bj.toNat < 2 ^ 448 := by nlinarith
  have hbound_z : (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) < 2 ^ 448 := by
    exact_mod_cast hbound
  cases of_f <;> cases cf_f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, true_and] at h ⊢ <;>
    linarith

end P384
