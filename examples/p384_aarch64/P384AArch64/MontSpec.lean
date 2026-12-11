import P384AArch64.FieldSpec
import Kraken.AArch64.Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

namespace P384

theorem mul64_umulh_eq (a b : BitVec 64) :
    let lo : BitVec 64 := a * b
    let hi : BitVec 64 := (BitVec.ofInt 128 (a.unsigned * b.unsigned)).extractLsb' 64 64
    (lo.toNat : ℤ) + 2 ^ 64 * (hi.toNat : ℤ) = (a.toNat : ℤ) * (b.toNat : ℤ) := by
  have hprod_lt : a.toNat * b.toNat < 2 ^ 128 := by nlinarith [a.isLt, b.isLt]
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi : ((BitVec.ofInt 128 (a.unsigned * b.unsigned)).extractLsb' 64 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    simp only [BitVec.unsigned, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt]
    rw [← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt hprod_lt, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hlo, hhi]
  omega

/-- Single-word P-384 Montgomery reduction identity matching AArch64's sequence:
    `lsl x10, rx, #32; adds rx, rx, x10; lsr x11, rx, #32; cinc x12, x11, cs;
     subs x10, x10, x12; sbc x11, x11, xzr; adds x11, x11, rx; adc x12, rb, xzr`. -/
theorem mont_word_red_aarch64_identity (x : BitVec 64) (rb : Bool)
    (m : BitVec 64) (cf0 : Bool)
    (hm : m = x + (x <<< 32))
    (hcf0 : (m.toNat : ℤ) + (if cf0 then (2 ^ 64 : ℤ) else 0) =
      (x.toNat : ℤ) + ((x <<< 32).toNat : ℤ))
    (t0 : BitVec 64) (c1 : Bool)
    (ht0 : (t0.toNat : ℤ) - (if !c1 then (2 ^ 64 : ℤ) else 0) =
      ((x <<< 32).toNat : ℤ) - (((m >>> 32) + if cf0 then 1#64 else 0#64).toNat : ℤ))
    (t1 : BitVec 64) (c3 : Bool)
    (ht1 : (t1.toNat : ℤ) + (if c3 then (2 ^ 64 : ℤ) else 0) =
      (((m >>> 32) - (if !c1 then 1#64 else 0#64)).toNat : ℤ) + (m.toNat : ℤ))
    (t2 : BitVec 64)
    (ht2 : t2 = (if rb then 1#64 else 0#64) + (if c3 then 1#64 else 0#64)) :
    (x.toNat : ℤ) + (m.toNat : ℤ) * (p : ℤ) - (if rb then (2 ^ 192 : ℤ) else 0) =
      (m.toNat : ℤ) * (2 ^ 384 : ℤ) -
        ((t0.toNat : ℤ) + 2 ^ 64 * (t1.toNat : ℤ) + 2 ^ 128 * (t2.toNat : ℤ)) * 2 ^ 64 := by
  have hshl : (x <<< 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by grind
  have hshr : (m >>> 32).toNat = m.toNat / 2 ^ 32 := by grind
  have hp := p_formula
  have ht2_nat : (t2.toNat : ℤ) = (if rb then 1 else 0) + (if c3 then 1 else 0) := by
    subst ht2; cases rb <;> cases c3 <;> decide
  have hcinc : (((m >>> 32) + if cf0 then 1#64 else 0#64).toNat : ℤ) =
      ((m.toNat / 2 ^ 32 : ℕ) : ℤ) + (if cf0 then 1 else 0) := by
    have : (m >>> 32).toNat < 2 ^ 32 := by grind
    cases cf0 <;> grind
  have hno_bor : !c1 = true → 1 ≤ (m >>> 32).toNat := by
    intro hb
    by_contra hlt
    have h0 : (m >>> 32).toNat = 0 := by omega
    have hxlo : x.toNat % 2 ^ 32 = m.toNat % 2 ^ 32 := by grind
    grind
  have ht1a : (((m >>> 32) - (if !c1 then 1#64 else 0#64)).toNat : ℤ) =
      ((m.toNat / 2 ^ 32 : ℕ) : ℤ) - (if !c1 then 1 else 0) := by
    cases c1
    · have h1 := hno_bor rfl
      grind
    · grind
  have hdiv_m : (m.toNat : ℤ) = 2 ^ 32 * ((m.toNat / 2 ^ 32 : ℕ) : ℤ) + ((m.toNat % 2 ^ 32 : ℕ) : ℤ) := by omega
  have hshl_z : ((x <<< 32).toNat : ℤ) = ((x.toNat % 2 ^ 32 : ℕ) : ℤ) * 2 ^ 32 := by
    rw [hshl]; push_cast; ring
  have hmod_eq : m.toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
    rw [hshl_z] at hcf0; omega
  rw [hshl_z] at hcf0 ht0
  have hmod_eq_z : ((m.toNat % 2 ^ 32 : ℕ) : ℤ) = ((x.toNat % 2 ^ 32 : ℕ) : ℤ) := by
    exact_mod_cast hmod_eq
  have hp_z : (p : ℤ) = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by
    unfold p; norm_num
  rw [hcinc] at ht0
  rw [ht1a] at ht1
  rw [hp_z]
  have hcf0_eq : (if cf0 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if cf0 then (1 : ℤ) else 0) := by
    cases cf0 <;> norm_num
  have hc1_eq : (if !c1 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if !c1 then (1 : ℤ) else 0) := by
    cases c1 <;> norm_num
  have hc3_eq : (if c3 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c3 then (1 : ℤ) else 0) := by
    cases c3 <;> norm_num
  have hrb_eq : (if rb then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if rb then (1 : ℤ) else 0) := by
    cases rb <;> norm_num
  rw [hcf0_eq] at hcf0
  rw [hc1_eq] at ht0
  rw [hc3_eq] at ht1
  rw [hrb_eq]
  linear_combination -hcf0 + 2 ^ 64 * ht0 + 2 ^ 128 * ht1 + 2 ^ 192 * ht2_nat
    - (2 ^ 96 - 2 ^ 32) * hdiv_m - (2 ^ 96 - 2 ^ 32) * hmod_eq_z

theorem mont_step_sub3_identity {x r1 r2 r3 r1' r2' r3' t0 t1 t2 : BitVec 64}
    {rb b1 b2 b3 : Bool}
    (hred : (x.toNat : ℤ) + ((x + (x <<< 32)).toNat : ℤ) * (p : ℤ) -
        (if rb then (2 ^ 192 : ℤ) else 0) =
      ((x + (x <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) -
        ((t0.toNat : ℤ) + 2 ^ 64 * (t1.toNat : ℤ) + 2 ^ 128 * (t2.toNat : ℤ)) * 2 ^ 64)
    (hs1 : (r1'.toNat : ℤ) - (if b1 then (2 ^ 64 : ℤ) else 0) = (r1.toNat : ℤ) - (t0.toNat : ℤ))
    (hs2 : (r2'.toNat : ℤ) - (if b2 then (2 ^ 64 : ℤ) else 0) =
      (r2.toNat : ℤ) - (t1.toNat : ℤ) - (if b1 then 1 else 0))
    (hs3 : (r3'.toNat : ℤ) - (if b3 then (2 ^ 64 : ℤ) else 0) =
      (r3.toNat : ℤ) - (t2.toNat : ℤ) - (if b2 then 1 else 0)) :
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

theorem mulacc6_no_overflow {acc a : Limbs6} {bj : BitVec 64} {out : ℕ} {c1 c2 : Bool}
    (h : (out : ℤ) + (if c1 then (2 ^ 448 : ℤ) else 0) + (if c2 then (2 ^ 448 : ℤ) else 0) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ)) :
    c1 = false ∧ c2 = false ∧ (out : ℤ) = (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
  have : acc.toNat + a.toNat * bj.toNat < 2 ^ 448 := by nlinarith [acc.toNat_lt, a.toNat_lt, bj.isLt]
  grind

end P384
