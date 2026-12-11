import P384.FieldSpec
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
  have hprod_lt : a.toNat * b.toNat < 2 ^ 128 := by nlinarith [a.isLt, b.isLt]
  have hlo : (BitVec.ofInt 64 ((a.toNat : ℤ) * (b.toNat : ℤ))).toNat =
      (a.toNat * b.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_ofInt, ← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  have hshift : ((a.toNat : ℤ) * (b.toNat : ℤ)) >>> 64 =
      (((a.toNat * b.toNat) / 2 ^ 64 : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Int.shiftRight_eq_div_pow]; push_cast; rfl
  have hhi : (BitVec.ofInt 64 (((a.toNat : ℤ) * (b.toNat : ℤ)) >>> 64)).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [hshift, BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hlo, hhi]
  omega

theorem mul64_mul_eq_ofInt (a b : BitVec 64) :
    a * b = BitVec.ofInt 64 ((a.toNat : ℤ) * (b.toNat : ℤ)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofInt, ← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast]

theorem rotateRight32_low32_eq_ushiftRight32_low32 (x : BitVec 64) :
    (x.rotateRight 32).extractLsb' 0 32 = (x.ushiftRight 32).extractLsb' 0 32 := by
  grind

theorem low32_toNat (x : BitVec 64) :
    (x.extractLsb' 0 32).toNat = x.toNat % 2 ^ 32 := by
  grind

theorem hi32_toNat (x : BitVec 64) :
    ((x.ushiftRight 32).extractLsb' 0 32).toNat = x.toNat / 2 ^ 32 := by
  grind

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
  have : (x <<< 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by grind
  have := p_formula
  grind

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
  grind

theorem cond_sub_p_int {s t : ℕ} (ht_lt : t < 2 ^ 384)
    (c1 c2 : Bool)
    (hlt : (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ))
    (hsub : (t : ℤ) - (if c2 then (2 ^ 384 : ℤ) else 0) =
      (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ)) :
    (if c2 then s else t) < p ∧
    (((if c2 then s else t) : ℕ) : Fp) = ((s + if c1 then 2 ^ 384 else 0 : ℕ) : Fp) := by
  have hpR : p < 2 ^ 384 := p_lt_R
  refine ⟨by grind, ?_⟩
  cases c2
  · have hle : p ≤ s + if c1 then 2 ^ 384 else 0 := by grind
    have ht_eq : t = (s + if c1 then 2 ^ 384 else 0) - p := by grind
    rw [show (if false = true then s else t) = t from rfl, ht_eq, Nat.cast_sub hle,
      ZMod.natCast_self, sub_zero]
  · simp only [↓reduceIte]
    have : c1 = false := by grind
    simp [this]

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
  have hS_nat : T + m * p = 2 ^ 384 * (sum + if (c_add && !borrow_final) then 2 ^ 384 else 0) := by
    grind
  have hbound : T + m * p < 2 * p * 2 ^ 384 := by nlinarith
  have hS_lt : (sum : ℤ) + (if (c_add && !borrow_final) then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
    have : sum + (if (c_add && !borrow_final) then 2 ^ 384 else 0) < 2 * p := by nlinarith
    grind
  have hno_neg : !(borrow_final && !c_add) = true := by grind
  refine ⟨by cases borrow_final <;> cases c_add <;> simp_all, hS_lt, ?_⟩
  have hcast := congrArg (Nat.cast (R := Fp)) hS_nat
  push_cast at hcast
  rw [ZMod.natCast_self, mul_zero, add_zero] at hcast
  calc ((sum + if (c_add && !borrow_final) then 2 ^ 384 else 0 : ℕ) : Fp)
      = (R_inv_p : Fp) * ((R : Fp) *
          ((sum + if (c_add && !borrow_final) then 2 ^ 384 else 0 : ℕ) : Fp)) := by
        rw [← mul_assoc, R_inv_p_mul_R, one_mul]
    _ = (R_inv_p : Fp) * (T : Fp) := by congr 1; simpa [R] using hcast.symm
    _ = (T : Fp) * (R_inv_p : Fp) := mul_comm _ _

theorem mul_lt_p_mul_R {a b : ℕ} (ha : a < p) (hb : b < p) : a * b < p * 2 ^ 384 := by
  have hpR : p < 2 ^ 384 := p_lt_R
  nlinarith

theorem mul_canonical_toFpMont {r a b : Limbs6}
    (h : r.toFp = ((a.toNat * b.toNat : ℕ) : Fp) * (R_inv_p : Fp)) :
    r.toFpMont = a.toFpMont * b.toFpMont := by
  grind [Limbs6.toFpMont]

theorem mulacc6_no_overflow {acc a : Limbs6} {bj : BitVec 64} {out : ℕ} {of_f cf_f : Bool}
    (h : (out : ℤ) + (if of_f then (2 ^ 448 : ℤ) else 0) + (if cf_f then (2 ^ 448 : ℤ) else 0) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ)) :
    of_f = false ∧ cf_f = false ∧ (out : ℤ) = (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
  have : acc.toNat + a.toNat * bj.toNat < 2 ^ 448 := by nlinarith [acc.toNat_lt, a.toNat_lt, bj.isLt]
  grind

end P384
