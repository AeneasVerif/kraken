/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.RodataCert
import LeanQbe.T.Logic.LimbGrind

/-!
# Field & Modular-`n` Arithmetic Proofs (`P256.Verify4Bio.FieldMath`)

Pure `<= std3` (ZERO Kraken imports) arithmetic lemmas for all field/scalar operations in
`p256_verify_mega_c{0..3}`:
1. `words32Nat` structural lemmas and 32-bit carry/borrow/MAC identities.
2. 8-limb conditional subtract `p256` (`.Lcsub_p_reg`), modular subtraction (`.Lfe_sub_cadd_p`),
   and halving (`fe_halve`).
3. 2-core distributed Montgomery reduction (`montRed8_strict_spec`), Mode 1 fused `*3`
   (`fusedMul3_fold_spec`, Bug 3 fix), and 8-limb CIOS mod `n256` (`ciosModN_spec`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.LimbGrind

@[expose] public section

/-! ## 1. `words32Nat` & 32-Bit Carry/Borrow/MAC Identities -/

theorem words32Nat_nil : words32Nat [] = 0 := rfl

theorem words32Nat_cons (w : W32) (ws : L32) :
    words32Nat (w :: ws) = w.toNat + 2 ^ 32 * words32Nat ws := rfl

theorem words32Nat_append (a b : L32) :
    words32Nat (a ++ b) = words32Nat a + 2 ^ (32 * a.length) * words32Nat b := by
  induction a with
  | nil => simp [words32Nat]
  | cons hd tl ih =>
    simp only [List.cons_append, words32Nat, List.length_cons, ih]
    rw [show 32 * (tl.length + 1) = 32 + 32 * tl.length by omega, Nat.pow_add]
    grind

theorem words32Nat_lt (ws : L32) : words32Nat ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [words32Nat]
  | cons hd tl ih =>
    simp only [words32Nat, List.length_cons]
    have hhd := hd.isLt
    rw [show 32 * (tl.length + 1) = 32 + 32 * tl.length by omega, Nat.pow_add]
    have h1 : 2 ^ 32 * (words32Nat tl + 1) ≤ 2 ^ 32 * 2 ^ (32 * tl.length) :=
      Nat.mul_le_mul_left _ ih
    omega

theorem words32Nat_lt_pow256 {ws : L32} (hl : ws.length = 8) : words32Nat ws < 2 ^ 256 := by
  simpa [hl] using words32Nat_lt ws

theorem words32Nat_eq_zero_iff (ws : L32) :
    words32Nat ws = 0 ↔ ∀ w ∈ ws, w = 0#32 := by
  induction ws with
  | nil => simp [words32Nat]
  | cons hd tl ih =>
    simp only [words32Nat, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have h1 : hd.toNat = 0 := by omega
      have h2 : words32Nat tl = 0 := by omega
      exact ⟨BitVec.eq_of_toNat_eq h1, ih.mp h2⟩
    · rintro ⟨rfl, htl⟩
      simp [ih.mpr htl]

theorem words32Nat_inj {a b : L32} (hl : a.length = b.length)
    (heq : words32Nat a = words32Nat b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases hl
  | cons ha ta ih =>
    cases b with
    | nil => cases hl
    | cons hb tb =>
      simp only [words32Nat] at heq
      have hha := ha.isLt
      have hhb := hb.isLt
      have hhd : ha.toNat = hb.toNat := by omega
      have htl : words32Nat ta = words32Nat tb := by omega
      rw [BitVec.eq_of_toNat_eq hhd, ih (Nat.succ.inj hl) htl]

def natToWords32 : Nat → Nat → L32
  | 0, _ => []
  | k + 1, n => w32 (n % 2 ^ 32) :: natToWords32 k (n / 2 ^ 32)

theorem natToWords32_length (k n : Nat) : (natToWords32 k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ j ih => simp [natToWords32, ih]

theorem words32Nat_natToWords32 (k n : Nat) :
    words32Nat (natToWords32 k n) = n % 2 ^ (32 * k) := by
  induction k generalizing n with
  | zero => simp [natToWords32, words32Nat, Nat.mod_one]
  | succ j ih =>
    simp only [natToWords32, words32Nat, ih, BitVec.toNat_ofNat]
    have hmod : n % 2 ^ 32 % 2 ^ 32 = n % 2 ^ 32 := Nat.mod_mod _ _
    have hpow : 2 ^ (32 * (j + 1)) = 2 ^ 32 * 2 ^ (32 * j) := by
      rw [show 32 * (j + 1) = 32 + 32 * j by omega, Nat.pow_add]
    rw [hmod, hpow, Nat.mod_mul]

theorem natToWords32_words32Nat (ws : L32) : natToWords32 ws.length (words32Nat ws) = ws := by
  apply words32Nat_inj (natToWords32_length _ _)
  rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (words32Nat_lt ws)]

theorem bv32_add_carry (a b : W32) :
    (a + b).toNat + (if (a + b).ult b then 1 else 0) * 2 ^ 32 = a.toNat + b.toNat := by
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hm : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
    rw [hm, ite_eq_right (by omega)]
    omega
  · have hm : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by omega
    rw [hm, ite_eq_left (by omega)]
    omega

theorem bv32_add_carry_left (a b : W32) :
    (a + b).toNat + (if (a + b).ult a then 1 else 0) * 2 ^ 32 = a.toNat + b.toNat := by
  rw [BitVec.add_comm, Nat.add_comm a.toNat]
  exact bv32_add_carry b a

theorem bv32_sub_borrow (a b : W32) :
    (a - b).toNat + b.toNat = a.toNat + (if a.ult b then 1 else 0) * 2 ^ 32 := by
  simp only [BitVec.ult, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem bv32_not_toNat (a : W32) : (~~~a).toNat + a.toNat = 2 ^ 32 - 1 := by
  have h : (~~~a).toNat = 2 ^ 32 - 1 - a.toNat := BitVec.toNat_not
  have ha := a.isLt
  omega

/-- Pure 32×32 unsigned high-word product (matches `rvMulhu`). -/
def mulhu32 (a b : W32) : W32 :=
  (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32

theorem bv32_mul_mulhu32 (a b : W32) :
    (a * b).toNat + (mulhu32 a b).toNat * 2 ^ 32 = a.toNat * b.toNat := by
  unfold mulhu32
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have h1 : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    simpa only [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using h1
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hprod,
    Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32)]
  omega

/-- Exact 64-bit fused multiply-accumulate (`DWMAC_A0`):
`lo + hi * 2^32 = a * b + w + c` for any 32-bit `a, b, w, c`. -/
theorem dwmac_spec (a b w c : W32) :
    let lo1 := a * b
    let hi1 := mulhu32 a b
    let s1 := lo1 + w
    let c1 := if s1.ult w then 1#32 else 0#32
    let lo := s1 + c
    let c2 := if lo.ult c then 1#32 else 0#32
    let hi := hi1 + c1 + c2
    lo.toNat + hi.toNat * 2 ^ 32 = a.toNat * b.toNat + w.toNat + c.toNat := by
  have hm := bv32_mul_mulhu32 a b
  have h1 := bv32_add_carry (a * b) w
  have h2 := bv32_add_carry (a * b + w) c
  have ha := a.isLt
  have hb := b.isLt
  have hw := w.isLt
  have hc := c.isLt
  have hprod : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htot : (a * b + w + c).toNat +
      ((mulhu32 a b).toNat + (if (a * b + w).ult w then 1 else 0) +
        (if (a * b + w + c).ult c then 1 else 0)) * 2 ^ 32 =
      a.toNat * b.toNat + w.toNat + c.toNat := by
    lia
  have hsumLt : (mulhu32 a b).toNat +
      (if (a * b + w).ult w then 1 else 0) +
      (if (a * b + w + c).ult c then 1 else 0) < 2 ^ 32 := by
    have hmax : a.toNat * b.toNat + w.toNat + c.toNat < 2 ^ 32 * 2 ^ 32 := by lia
    lia
  have hc1_eq : (if (a * b + w).ult w then (1#32 : W32) else 0#32).toNat =
      if (a * b + w).ult w then 1 else 0 := by
    cases (a * b + w).ult w <;> rfl
  have hc2_eq : (if (a * b + w + c).ult c then (1#32 : W32) else 0#32).toNat =
      if (a * b + w + c).ult c then 1 else 0 := by
    cases (a * b + w + c).ult c <;> rfl
  have hhiEq :
      (mulhu32 a b + (if (a * b + w).ult w then 1#32 else 0#32) +
        (if (a * b + w + c).ult c then 1#32 else 0#32)).toNat =
      (mulhu32 a b).toNat + (if (a * b + w).ult w then 1 else 0) +
        (if (a * b + w + c).ult c then 1 else 0) := by
    simp only [BitVec.toNat_add, hc1_eq, hc2_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hhiEq]
  exact htot

/-! ## 2. 8-Limb Conditional Subtract `p256` (`.Lcsub_p_reg`) & Modular Field Ops -/

/-- Exact bit-predicate of `.Lcsub_p_reg`: for 8 limbs `u0..u7` and carry `c ∈ {0, 1}`,
`csubPFlag` equals `1` iff `U + c * 2^256 ≥ p256`. -/
def csubPFlag (u0 u1 u2 u3 u4 u5 u6 u7 c : W32) : W32 :=
  let a3 := (u0 &&& u1) &&& u2
  let t0 := if a3 + 1#32 == 0#32 then 1#32 else 0#32
  let t0 := if (t0 ||| ((u3 ||| u4) ||| u5)) != 0#32 then 1#32 else 0#32
  let s6 := u6 + t0
  let t1 := if s6.ult t0 then 1#32 else 0#32
  let s6' := s6 + (0xfffffffe#32 : W32)
  let a5 := if s6'.ult 0xfffffffe#32 then 1#32 else 0#32
  let t0 := t1 ||| a5
  let s7 := u7 + t0
  let t0 := if s7.ult t0 then 1#32 else 0#32
  t0 ||| c

private theorem csubPFlag_hi (f : Bool) (u6 u7 : W32) :
    let t0 : W32 := if f then 1#32 else 0#32
    let s6 := u6 + t0
    let t1 := if s6.ult t0 then 1#32 else 0#32
    let s6' := s6 + 0xfffffffe#32
    let a5 := if s6'.ult 0xfffffffe#32 then 1#32 else 0#32
    let t0' := t1 ||| a5
    let s7 := u7 + t0'
    (if s7.ult t0' then (1#32 : W32) else 0#32) =
      if u7 = 0xffffffff#32 ∧ (2 ≤ u6.toNat ∨ (u6.toNat = 1 ∧ f = true))
      then 1#32 else 0#32 := by
  have h6 := u6.isLt
  have h7 := u7.isLt
  have h0n : (0#32 : W32).toNat = 0 := rfl
  have h1n : (1#32 : W32).toNat = 1 := rfl
  have hfen : (0xfffffffe#32 : W32).toNat = 4294967294 := rfl
  have hffn : (0xffffffff#32 : W32).toNat = 4294967295 := rfl
  have hlt0 : ∀ x : W32, x.ult 0#32 = false := fun x => by
    unfold BitVec.ult
    rw [h0n]
    exact decide_eq_false (Nat.not_lt_zero _)
  have hlt1 : ∀ x : W32, x.ult 1#32 = decide (x.toNat = 0) := fun x => by
    unfold BitVec.ult
    rw [h1n]
    by_cases h : x.toNat = 0
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hltM2 : ∀ x : W32, (x + 0xfffffffe#32).ult 0xfffffffe#32 = decide (2 ≤ x.toNat) := fun x =>
    by
    have hx := x.isLt
    unfold BitVec.ult
    rw [BitVec.toNat_add, hfen]
    by_cases h : 2 ≤ x.toNat
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have ht0' : (let t0 : W32 := if f then 1#32 else 0#32
      let s6 := u6 + t0
      (if s6.ult t0 then (1#32 : W32) else 0#32) |||
        (if (s6 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32)) =
      if 2 ≤ u6.toNat ∨ (u6.toNat = 1 ∧ f = true) then 1#32 else 0#32 := by
    cases f
    · dsimp only
      rw [ite_eq_right Bool.false_ne_true, BitVec.add_zero, hlt0, hltM2,
        ite_eq_right Bool.false_ne_true, BitVec.zero_or]
      by_cases h2 : 2 ≤ u6.toNat
      · rw [decide_eq_true h2, ite_eq_left rfl, ite_eq_left (Or.inl h2)]
      · rw [decide_eq_false h2, ite_eq_right Bool.false_ne_true,
          ite_eq_right (by intro h; rcases h with h | ⟨_, hf⟩; exact h2 h; cases hf)]
    · dsimp only
      rw [ite_eq_left rfl, hlt1, hltM2]
      by_cases h0 : u6.toNat = 0
      · have hs : (u6 + 1#32).toNat = 1 := by
          rw [BitVec.toNat_add, h0, h1n]
        rw [hs, decide_eq_false (by omega), decide_eq_false (by omega),
          ite_eq_right Bool.false_ne_true, ite_eq_right (by omega)]
        rfl
      · by_cases hm : u6.toNat = 4294967295
        · have hs : (u6 + 1#32).toNat = 0 := by
            rw [BitVec.toNat_add, hm, h1n]
          rw [hs, decide_eq_true rfl, decide_eq_false (by omega),
            ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ite_eq_left (by omega)]
          rfl
        · have hs : (u6 + 1#32).toNat = u6.toNat + 1 := by
            rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          have hge2 : 2 ≤ u6.toNat ∨ (u6.toNat = 1 ∧ true = true) := by
            by_cases h1 : u6.toNat = 1
            · exact Or.inr ⟨h1, rfl⟩
            · exact Or.inl (by omega)
          rw [hs, decide_eq_false (by omega), decide_eq_true (by omega),
            ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left hge2]
          rfl
  dsimp only
  rw [ht0']
  by_cases h6c : 2 ≤ u6.toNat ∨ (u6.toNat = 1 ∧ f = true)
  · rw [ite_eq_left h6c, hlt1]
    by_cases h7m : u7 = 0xffffffff#32
    · subst h7m
      rw [show (0xffffffff#32 + 1#32 : W32).toNat = 0 from rfl, decide_eq_true rfl,
        ite_eq_left rfl, ite_eq_left ⟨rfl, h6c⟩]
    · have hne : (u7 + 1#32).toNat ≠ 0 := by
        intro hz
        apply h7m
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, h1n] at hz
        rw [hffn]
        omega
      rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true, ite_eq_right (fun h => h7m h.1)]
  · rw [ite_eq_right h6c, BitVec.add_zero, hlt0, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h => h6c h.2)]

theorem csubPFlag_spec (u0 u1 u2 u3 u4 u5 u6 u7 c : W32) (hc : c = 0#32 ∨ c = 1#32) :
    let U := words32Nat [u0, u1, u2, u3, u4, u5, u6, u7]
    csubPFlag u0 u1 u2 u3 u4 u5 u6 u7 c =
      if p256 ≤ U + c.toNat * 2 ^ 256 then 1#32 else 0#32 := by
  have hlo : (u0 &&& u1 &&& u2) + 1#32 = 0#32 ↔
      u0 = 0xffffffff#32 ∧ u1 = 0xffffffff#32 ∧ u2 = 0xffffffff#32 := by
    constructor
    · intro h
      have hall : u0 &&& u1 &&& u2 = 0xffffffff#32 := by
        generalize u0 &&& u1 &&& u2 = x at h ⊢
        bv_omega
      refine ⟨?_, ?_, ?_⟩
      all_goals
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hb := congrArg (fun x => x.getLsbD i) hall
        have hff : (0xffffffff#32 : W32).getLsbD i = true := by
          rw [show (0xffffffff#32 : W32) = BitVec.allOnes 32 from rfl, BitVec.getLsbD_allOnes]
          exact decide_eq_true hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hff] at hb
        rw [hff]
        grind
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have hmid : (u3 ||| u4 ||| u5) = 0#32 ↔ u3 = 0#32 ∧ u4 = 0#32 ∧ u5 = 0#32 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      all_goals
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hb := congrArg (fun x => x.getLsbD i) h
        simp [hi] at hb ⊢
        grind
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have hUge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] ↔
      u7 = 0xffffffff#32 ∧
      (2 ≤ u6.toNat ∨
        (u6.toNat = 1 ∧
          ((u3 ||| u4 ||| u5) ≠ 0#32 ∨ (u0 &&& u1 &&& u2) + 1#32 = 0#32))) := by
    have h6 := u6.isLt
    have h7 := u7.isLt
    simp only [hlo, ne_eq, hmid]
    let lo3 := words32Nat [u0, u1, u2]
    let mid3 := words32Nat [u3, u4, u5]
    let lo6 := lo3 + 2 ^ 96 * mid3
    have hlo3Lt : lo3 < 2 ^ 96 := words32Nat_lt [u0, u1, u2]
    have hmid3Lt : mid3 < 2 ^ 96 := words32Nat_lt [u3, u4, u5]
    have hlo6Lt : lo6 < 2 ^ 192 := by
      have h1 : 2 ^ 96 * (mid3 + 1) ≤ 2 ^ 96 * 2 ^ 96 := Nat.mul_le_mul_left _ hmid3Lt
      have h2 : (2 ^ 96 : Nat) * 2 ^ 96 = 2 ^ 192 := by decide
      omega
    have hUeq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] =
        lo6 + 2 ^ 192 * (u6.toNat + 2 ^ 32 * u7.toNat) := by
      dsimp only [lo6, lo3, mid3, words32Nat]
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc, Nat.mul_zero,
        Nat.add_zero]
    have hpeq : p256 = (2 ^ 96 - 1) + 2 ^ 192 * (1 + 2 ^ 32 * (2 ^ 32 - 1)) := by decide
    have hlo3Max : lo3 = 2 ^ 96 - 1 ↔
        u0 = 0xffffffff#32 ∧ u1 = 0xffffffff#32 ∧ u2 = 0xffffffff#32 := by
      have h0 := u0.isLt
      have h1 := u1.isLt
      have h2 := u2.isLt
      dsimp only [lo3, words32Nat]
      constructor
      · intro h
        have ha : u0.toNat = 2 ^ 32 - 1 ∧ u1.toNat = 2 ^ 32 - 1 ∧ u2.toNat = 2 ^ 32 - 1 := by omega
        exact ⟨BitVec.eq_of_toNat_eq ha.1, BitVec.eq_of_toNat_eq ha.2.1,
          BitVec.eq_of_toNat_eq ha.2.2⟩
      · rintro ⟨rfl, rfl, rfl⟩
        decide
    have hmid3Zero : mid3 = 0 ↔ u3 = 0#32 ∧ u4 = 0#32 ∧ u5 = 0#32 := by
      dsimp only [mid3]
      rw [words32Nat_eq_zero_iff]
      simp
    rw [hUeq, hpeq, ← hlo3Max, ← hmid3Zero]
    constructor
    · intro hge
      have hu7 : u7.toNat = 2 ^ 32 - 1 := by
        by_cases hne : u7.toNat = 2 ^ 32 - 1
        · exact hne
        · have h1 : u6.toNat + 2 ^ 32 * u7.toNat + 1 ≤ 1 + 2 ^ 32 * (2 ^ 32 - 1) := by omega
          have h2 : 2 ^ 192 * (u6.toNat + 2 ^ 32 * u7.toNat + 1) ≤
              2 ^ 192 * (1 + 2 ^ 32 * (2 ^ 32 - 1)) := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_succ] at h2
          omega
      refine ⟨BitVec.eq_of_toNat_eq hu7, ?_⟩
      by_cases hu6 : 2 ≤ u6.toNat
      · exact Or.inl hu6
      · right
        have hu6eq : u6.toNat = 1 := by
          by_cases h1 : u6.toNat = 1
          · exact h1
          · have h0 : u6.toNat = 0 := by omega
            rw [hu7, h0] at hge
            have hstep : 2 ^ 192 * (0 + 2 ^ 32 * (2 ^ 32 - 1)) + 2 ^ 192 =
                2 ^ 192 * (1 + 2 ^ 32 * (2 ^ 32 - 1)) := by
              rw [← Nat.mul_succ]
            omega
        refine ⟨hu6eq, ?_⟩
        rw [hu7, hu6eq] at hge
        have hlo6ge : 2 ^ 96 - 1 ≤ lo6 := by omega
        by_cases hm0 : mid3 = 0
        · right
          dsimp only [lo6] at hlo6ge
          rw [hm0] at hlo6ge
          omega
        · exact Or.inl hm0
    · rintro ⟨rfl, h6c⟩
      have hu7 : (0xffffffff#32 : W32).toNat = 2 ^ 32 - 1 := by decide
      rw [hu7]
      rcases h6c with h6ge | ⟨hu6eq, hrest⟩
      · have h1 : 1 + 2 ^ 32 * (2 ^ 32 - 1) + 1 ≤ u6.toNat + 2 ^ 32 * (2 ^ 32 - 1) := by omega
        have h2 : 2 ^ 192 * (1 + 2 ^ 32 * (2 ^ 32 - 1) + 1) ≤
            2 ^ 192 * (u6.toNat + 2 ^ 32 * (2 ^ 32 - 1)) := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_succ] at h2
        have h3 : (2 ^ 96 - 1 : Nat) ≤ 2 ^ 192 := by decide
        omega
      · rw [hu6eq]
        rcases hrest with hmne | hlo3m
        · have hm1 : 1 ≤ mid3 := by omega
          have h1 : 2 ^ 96 * 1 ≤ 2 ^ 96 * mid3 := Nat.mul_le_mul_left _ hm1
          dsimp only [lo6]
          omega
        · dsimp only [lo6]
          rw [hlo3m]
          omega
  unfold csubPFlag
  dsimp only
  rcases hc with rfl | rfl
  · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, BitVec.or_zero,
      hUge]
    let f : Bool :=
      ((if (u0 &&& u1 &&& u2) + 1#32 == 0#32 then (1#32 : W32) else 0#32) |||
        (u3 ||| u4 ||| u5)) != 0#32
    have hf : f = true ↔ ((u3 ||| u4 ||| u5) ≠ 0#32 ∨ (u0 &&& u1 &&& u2) + 1#32 = 0#32) := by
      dsimp only [f]
      by_cases h1 : (u0 &&& u1 &&& u2) + 1#32 = 0#32
      · simp [h1]
      · simp [h1]
    have hhi := csubPFlag_hi f u6 u7
    dsimp only at hhi ⊢
    rw [hhi]
    simp only [hf]
  · have hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + (1#32).toNat * 2 ^ 256 := by
      have hp : p256 < 2 ^ 256 := p256_lt_pow256
      simp only [show (1#32 : W32).toNat = 1 from rfl]
      omega
    rw [ite_eq_left hge]
    have hor1 : ∀ b : Bool, (if b then (1#32 : W32) else 0#32) ||| 1#32 = 1#32 := fun b => by
      cases b <;> rfl
    exact hor1 _

private theorem ite01_toNat_le (b : Bool) : (if b then (1#32 : W32) else 0#32).toNat ≤ 1 := by
  cases b <;> decide

private theorem add_carry_eq (x y : W32) :
    (x + y).toNat + (if (x + y).ult y then (1#32 : W32) else 0#32).toNat * 2 ^ 32 =
      x.toNat + y.toNat := by
  have h := bv32_add_carry x y
  cases hb : (x + y).ult y <;> simp [hb] at h ⊢ <;> omega

private theorem sub_borrow_eq (x y : W32) :
    (x - y).toNat + y.toNat =
      x.toNat + (if x.ult y then (1#32 : W32) else 0#32).toNat * 2 ^ 32 := by
  have h := bv32_sub_borrow x y
  cases hb : x.ult y <;> simp [hb] at h ⊢ <;> omega

private theorem tele_csubP (B u0 u1 u2 u3 u4 u5 u6 u7 r0 r1 r2 r3 r4 r5 r6 r7
    k0 k1 k2 k3 k4 k5 k6 b3 b6 a7 w : Int)
    (e0 : r0 + k0 * B = u0 + 1) (e1 : r1 + k1 * B = u1 + k0)
    (e2 : r2 + k2 * B = u2 + k1) (e3 : r3 + b3 = u3 + k3 * B)
    (e4 : r4 + k3 = u4 + k4 * B) (e5 : r5 + k4 = u5 + k5 * B)
    (e6 : r6 + b6 = u6 + k6 * B) (e7 : r7 + w * B = u7 + a7)
    (hb3 : b3 + k2 = 1) (hb6 : b6 = 1 + k5) (ha7 : a7 + k6 = 1) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) +
      (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) + w * B ^ 8 =
    (u0 + B * (u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))))) + B ^ 8 := by
  have t7 : r6 + B * r7 = u6 + B * u7 + B - (1 + k5) - w * B ^ 2 := by
    have h6 : r6 = u6 + k6 * B - (1 + k5) := by omega
    have h7 : r7 = u7 + (1 - k6) - w * B := by omega
    rw [h6, h7]
    grobner
  have t5 : r5 + B * (r6 + B * r7) = u5 + B * (u6 + B * u7) + B ^ 2 - B - k4 - w * B ^ 3 := by
    have h5 : r5 = u5 + k5 * B - k4 := by omega
    rw [t7, h5]
    grobner
  have t4 : r4 + B * (r5 + B * (r6 + B * r7)) =
      u4 + B * (u5 + B * (u6 + B * u7)) + B ^ 3 - B ^ 2 - k3 - w * B ^ 4 := by
    have h4 : r4 = u4 + k4 * B - k3 := by omega
    rw [t5, h4]
    grobner
  have t3 : r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))) =
      u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))) + B ^ 4 - B ^ 3 - 1 + k2 - w * B ^ 5 := by
    have h3 : r3 = u3 + k3 * B - (1 - k2) := by omega
    rw [t4, h3]
    grobner
  have t2 : r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7)))) =
      u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7)))) +
      B ^ 5 - B ^ 4 - B + k1 - w * B ^ 6 := by
    have h2 : r2 = u2 + k1 - k2 * B := by omega
    rw [t3, h2]
    grobner
  have t1 : r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))) =
      u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))) +
      B ^ 6 - B ^ 5 - B ^ 2 + k0 - w * B ^ 7 := by
    have h1 : r1 = u1 + k0 - k1 * B := by omega
    rw [t2, h1]
    grobner
  have h0 : r0 = u0 + 1 - k0 * B := by omega
  rw [t1, h0]
  grobner

private theorem tele_feSub (B u0 u1 u2 u3 u4 u5 u6 u7 r0 r1 r2 r3 r4 r5 s6a r6 r7
    k0 k1 k2 k3 k4 k5 k6a k6b k6 a3 w : Int)
    (e0 : r0 + 1 = u0 + k0 * B) (e1 : r1 + k0 = u1 + k1 * B)
    (e2 : r2 + k1 = u2 + k2 * B) (e3 : r3 + k3 * B = u3 + a3)
    (e4 : r4 + k4 * B = u4 + k3) (e5 : r5 + k5 * B = u5 + k4)
    (e6a : s6a + k6a * B = u6 + k5) (e6b : r6 + k6b * B = s6a + 1)
    (e7 : r7 + 1 + w * B = u7 + k6)
    (ha3 : a3 + k2 = 1) (hk6 : k6 = k6b + k6a) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) +
      (w + 1) * B ^ 8 =
    (u0 + B * (u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))))) +
      (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) := by
  have t7 : r6 + B * r7 = u6 + B * u7 - B + (1 + k5) - w * B ^ 2 := by
    have h6 : r6 = u6 + k5 + 1 - k6 * B := by grobner
    have h7 : r7 = u7 + k6 - 1 - w * B := by omega
    rw [h6, h7]
    grobner
  have t5 : r5 + B * (r6 + B * r7) = u5 + B * (u6 + B * u7) - B ^ 2 + B + k4 - w * B ^ 3 := by
    have h5 : r5 = u5 + k4 - k5 * B := by omega
    rw [t7, h5]
    grobner
  have t4 : r4 + B * (r5 + B * (r6 + B * r7)) =
      u4 + B * (u5 + B * (u6 + B * u7)) - B ^ 3 + B ^ 2 + k3 - w * B ^ 4 := by
    have h4 : r4 = u4 + k3 - k4 * B := by omega
    rw [t5, h4]
    grobner
  have t3 : r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))) =
      u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))) - B ^ 4 + B ^ 3 + 1 - k2 - w * B ^ 5 := by
    have h3 : r3 = u3 + (1 - k2) - k3 * B := by omega
    rw [t4, h3]
    grobner
  have t2 : r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7)))) =
      u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7)))) -
      B ^ 5 + B ^ 4 + B - k1 - w * B ^ 6 := by
    have h2 : r2 = u2 + k2 * B - k1 := by omega
    rw [t3, h2]
    grobner
  have t1 : r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))) =
      u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))) -
      B ^ 6 + B ^ 5 + B ^ 2 - k0 - w * B ^ 7 := by
    have h1 : r1 = u1 + k1 * B - k0 := by omega
    rw [t2, h1]
    grobner
  have h0 : r0 = u0 + k0 * B - 1 := by omega
  rw [t1, h0]
  grobner

private theorem csubP_sub_one (u0 u1 u2 u3 u4 u5 u6 u7 k0 k1 k2 b3 k3 k4 k5 b6 k6 a7 : W32)
    (c : Nat)
    (hlo : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256)
    (hhi : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256 < 2 ^ 256 + p256)
    (hk0 : k0 = if (u0 + 1#32).ult 1#32 then 1#32 else 0#32)
    (hk1 : k1 = if (u1 + k0).ult k0 then 1#32 else 0#32)
    (hk2 : k2 = if (u2 + k1).ult k1 then 1#32 else 0#32)
    (hb3e : b3 = 1#32 - k2)
    (hk3 : k3 = if u3.ult b3 then 1#32 else 0#32)
    (hk4 : k4 = if u4.ult k3 then 1#32 else 0#32)
    (hk5 : k5 = if u5.ult k4 then 1#32 else 0#32)
    (hb6e : b6 = 1#32 + k5)
    (hk6 : k6 = if u6.ult b6 then 1#32 else 0#32)
    (ha7e : a7 = 1#32 - k6) :
    words32Nat [u0 + 1#32, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256 - p256 := by
  have hk2le : k2.toNat ≤ 1 := hk2 ▸ ite01_toNat_le _
  have hk5le : k5.toNat ≤ 1 := hk5 ▸ ite01_toNat_le _
  have hk6le : k6.toNat ≤ 1 := hk6 ▸ ite01_toNat_le _
  have hb3 : b3.toNat + k2.toNat = 1 := by
    rw [hb3e, BitVec.toNat_sub, show (1#32 : W32).toNat = 1 from rfl]
    omega
  have hb6 : b6.toNat = 1 + k5.toNat := by
    rw [hb6e, BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl]
    omega
  have ha7 : a7.toNat + k6.toNat = 1 := by
    rw [ha7e, BitVec.toNat_sub, show (1#32 : W32).toNat = 1 from rfl]
    omega
  have e0 : (u0 + 1#32).toNat + k0.toNat * 2 ^ 32 = u0.toNat + 1 := by
    rw [hk0]; simpa only [show (1#32 : W32).toNat = 1 from rfl] using add_carry_eq u0 1#32
  have e1 : (u1 + k0).toNat + k1.toNat * 2 ^ 32 = u1.toNat + k0.toNat := by
    rw [hk1]; exact add_carry_eq u1 k0
  have e2 : (u2 + k1).toNat + k2.toNat * 2 ^ 32 = u2.toNat + k1.toNat := by
    rw [hk2]; exact add_carry_eq u2 k1
  have e3 : (u3 - b3).toNat + b3.toNat = u3.toNat + k3.toNat * 2 ^ 32 := by
    rw [hk3]; exact sub_borrow_eq u3 b3
  have e4 : (u4 - k3).toNat + k3.toNat = u4.toNat + k4.toNat * 2 ^ 32 := by
    rw [hk4]; exact sub_borrow_eq u4 k3
  have e5 : (u5 - k4).toNat + k4.toNat = u5.toNat + k5.toNat * 2 ^ 32 := by
    rw [hk5]; exact sub_borrow_eq u5 k4
  have e6 : (u6 - b6).toNat + b6.toNat = u6.toNat + k6.toNat * 2 ^ 32 := by
    rw [hk6]; exact sub_borrow_eq u6 b6
  have e7 : (u7 + a7).toNat = (u7.toNat + a7.toNat) % 2 ^ 32 := BitVec.toNat_add u7 a7
  have hu7 := u7.isLt
  have hltU := words32Nat_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
  have hltR := words32Nat_lt_pow256 (ws := [u0 + 1#32, u1 + k0, u2 + k1, u3 - b3, u4 - k3,
    u5 - k4, u6 - b6, u7 + a7]) rfl
  have hwrap : (u7 + a7).toNat = u7.toNat + a7.toNat ∨
      (u7 + a7).toNat + 2 ^ 32 = u7.toNat + a7.toNat := by
    by_cases h : u7.toNat + a7.toNat < 2 ^ 32
    · left; rw [e7, Nat.mod_eq_of_lt h]
    · right; rw [e7]; omega
  have htele : ∀ (w : Nat), (u7 + a7).toNat + w * 2 ^ 32 = u7.toNat + a7.toNat →
      (words32Nat [u0 + 1#32, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4,
        u6 - b6, u7 + a7] : Int) + (p256 : Int) + (w : Int) * 2 ^ 256 =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] : Int) + 2 ^ 256 := by
    intro w hw
    have hpi : (p256 : Int) = (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 +
        (2 ^ 32 : Int) ^ 3 - 1 := by decide
    have hB8 : ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 := by decide
    have hres := tele_csubP (2 ^ 32 : Int) u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat
      u6.toNat u7.toNat (u0 + 1#32).toNat (u1 + k0).toNat (u2 + k1).toNat (u3 - b3).toNat
      (u4 - k3).toNat (u5 - k4).toNat (u6 - b6).toNat (u7 + a7).toNat k0.toNat k1.toNat k2.toNat
      k3.toNat k4.toNat k5.toNat k6.toNat b3.toNat b6.toNat a7.toNat w
      (by exact_mod_cast e0) (by exact_mod_cast e1) (by exact_mod_cast e2) (by exact_mod_cast e3)
      (by exact_mod_cast e4) (by exact_mod_cast e5) (by exact_mod_cast e6) (by exact_mod_cast hw)
      (by exact_mod_cast hb3) (by exact_mod_cast hb6) (by exact_mod_cast ha7)
    simp only [words32Nat, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_zero,
      Int.mul_zero, Int.add_zero]
    rw [hpi, ← hB8]
    exact hres
  have hpLt : p256 < 2 ^ 256 := p256_lt_pow256
  rcases hwrap with hw0 | hw1
  · have h1 := htele 0 (by simpa using hw0)
    have hnat : words32Nat [u0 + 1#32, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4,
        u6 - b6, u7 + a7] + p256 = words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 := by
      omega
    have hc1 : c = 1 := by omega
    subst hc1
    omega
  · have h1 := htele 1 (by simpa using hw1)
    have hnat : words32Nat [u0 + 1#32, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4,
        u6 - b6, u7 + a7] + p256 = words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] := by
      omega
    have hc0 : c = 0 := by omega
    subst hc0
    omega

/-- Exact arithmetic of `.Lcsub_p_sub_only`: subtracting `t0 * p256` from `U + c * 2^256`
(when `t0 ∈ {0, 1}` and `t0 * p256 ≤ U + c * 2^256 < 2^256 + t0 * p256`). -/
theorem csubP_sub_spec (u0 u1 u2 u3 u4 u5 u6 u7 : W32) (c : Nat) (t0 : W32)
    (ht0 : t0 = 0#32 ∨ t0 = 1#32)
    (hlo : t0.toNat * p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256)
    (hhi : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256 <
      2 ^ 256 + t0.toNat * p256) :
    let r0 := u0 + t0
    let k0 := if r0.ult t0 then 1#32 else 0#32
    let r1 := u1 + k0
    let k1 := if r1.ult k0 then 1#32 else 0#32
    let r2 := u2 + k1
    let k2 := if r2.ult k1 then 1#32 else 0#32
    let b3 := t0 - k2
    let r3 := u3 - b3
    let k3 := if u3.ult b3 then 1#32 else 0#32
    let r4 := u4 - k3
    let k4 := if u4.ult k3 then 1#32 else 0#32
    let r5 := u5 - k4
    let k5 := if u5.ult k4 then 1#32 else 0#32
    let b6 := t0 + k5
    let r6 := u6 - b6
    let k6 := if u6.ult b6 then 1#32 else 0#32
    let a7 := t0 - k6
    let r7 := u7 + a7
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] =
      words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c * 2 ^ 256 - t0.toNat * p256 := by
  rcases ht0 with rfl | rfl
  · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.sub_zero, Nat.add_zero,
      BitVec.add_zero, BitVec.sub_zero, BitVec.sub_self,
      show ∀ x : W32, x.ult 0#32 = false from fun x => by
        unfold BitVec.ult; rw [show (0#32 : W32).toNat =
          0 from rfl]; exact decide_eq_false (Nat.not_lt_zero _),
      Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢
    have hlt := words32Nat_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
    have hc0 : c = 0 := by omega
    subst hc0
    omega
  · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hlo hhi ⊢
    exact csubP_sub_one u0 u1 u2 u3 u4 u5 u6 u7 _ _ _ _ _ _ _ _ _ _ c hlo hhi
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem feSub_caddP_one (u0 u1 u2 u3 u4 u5 u6 u7 k0 k1 k2 a3 k3 k4 k5 s6a k6a r6 k6b k6 :
    W32)
    (a b : Nat) (ha : a < p256) (hb : b < p256)
    (heq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + b = a + 2 ^ 256)
    (hk0 : k0 = if u0.ult 1#32 then 1#32 else 0#32)
    (hk1 : k1 = if u1.ult k0 then 1#32 else 0#32)
    (hk2 : k2 = if u2.ult k1 then 1#32 else 0#32)
    (ha3e : a3 = 1#32 - k2)
    (hk3 : k3 = if (u3 + a3).ult a3 then 1#32 else 0#32)
    (hk4 : k4 = if (u4 + k3).ult k3 then 1#32 else 0#32)
    (hk5 : k5 = if (u5 + k4).ult k4 then 1#32 else 0#32)
    (hs6a : s6a = u6 + k5)
    (hk6a : k6a = if s6a.ult k5 then 1#32 else 0#32)
    (hr6e : r6 = s6a + 1#32)
    (hk6b : k6b = if r6.ult 1#32 then 1#32 else 0#32)
    (hk6e : k6 = k6b + k6a) :
    words32Nat [u0 - 1#32, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6, u7 + k6 - 1#32] =
      a + p256 - b ∧
    words32Nat [u0 - 1#32, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6, u7 + k6 - 1#32] <
      p256 := by
  have hk2le : k2.toNat ≤ 1 := hk2 ▸ ite01_toNat_le _
  have hk6ale : k6a.toNat ≤ 1 := hk6a ▸ ite01_toNat_le _
  have hk6ble : k6b.toNat ≤ 1 := hk6b ▸ ite01_toNat_le _
  have ha3 : a3.toNat + k2.toNat = 1 := by
    rw [ha3e, BitVec.toNat_sub, show (1#32 : W32).toNat = 1 from rfl]
    omega
  have hk6 : k6.toNat = k6b.toNat + k6a.toNat := by
    rw [hk6e, BitVec.toNat_add]
    omega
  have e0 : (u0 - 1#32).toNat + 1 = u0.toNat + k0.toNat * 2 ^ 32 := by
    rw [hk0]; simpa only [show (1#32 : W32).toNat = 1 from rfl] using sub_borrow_eq u0 1#32
  have e1 : (u1 - k0).toNat + k0.toNat = u1.toNat + k1.toNat * 2 ^ 32 := by
    rw [hk1]; exact sub_borrow_eq u1 k0
  have e2 : (u2 - k1).toNat + k1.toNat = u2.toNat + k2.toNat * 2 ^ 32 := by
    rw [hk2]; exact sub_borrow_eq u2 k1
  have e3 : (u3 + a3).toNat + k3.toNat * 2 ^ 32 = u3.toNat + a3.toNat := by
    rw [hk3]; exact add_carry_eq u3 a3
  have e4 : (u4 + k3).toNat + k4.toNat * 2 ^ 32 = u4.toNat + k3.toNat := by
    rw [hk4]; exact add_carry_eq u4 k3
  have e5 : (u5 + k4).toNat + k5.toNat * 2 ^ 32 = u5.toNat + k4.toNat := by
    rw [hk5]; exact add_carry_eq u5 k4
  have e6a : s6a.toNat + k6a.toNat * 2 ^ 32 = u6.toNat + k5.toNat := by
    rw [hk6a, hs6a]; exact add_carry_eq u6 k5
  have e6b : r6.toNat + k6b.toNat * 2 ^ 32 = s6a.toNat + 1 := by
    rw [hk6b, hr6e]; simpa only [show (1#32 : W32).toNat = 1 from rfl] using add_carry_eq s6a 1#32
  have hu7 := u7.isLt
  have hr7 : (u7 + k6 - 1#32).toNat = (u7.toNat + k6.toNat + (2 ^ 32 - 1)) % 2 ^ 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl]
    omega
  have hwrap : (u7 + k6 - 1#32).toNat + 1 = u7.toNat + k6.toNat ∨
      (u7 + k6 - 1#32).toNat + 1 = u7.toNat + k6.toNat + 2 ^ 32 ∨
      (u7 + k6 - 1#32).toNat + 1 + 2 ^ 32 = u7.toNat + k6.toNat := by
    by_cases h0 : u7.toNat + k6.toNat = 0
    · right; left; rw [hr7, h0]
    · by_cases hlt : u7.toNat + k6.toNat ≤ 2 ^ 32
      · left; rw [hr7]; omega
      · right; right; rw [hr7]; omega
  have htele : ∀ (w : Int), ((u7 + k6 - 1#32).toNat : Int) + 1 + w * 2 ^ 32 =
      (u7.toNat : Int) + (k6.toNat : Int) →
      (words32Nat [u0 - 1#32, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6,
        u7 + k6 - 1#32] : Int) + (w + 1) * 2 ^ 256 =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] : Int) + (p256 : Int) := by
    intro w hw
    have hpi : (p256 : Int) = (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 +
        (2 ^ 32 : Int) ^ 3 - 1 := by decide
    have hB8 : ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 := by decide
    have hres := tele_feSub (2 ^ 32 : Int) u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat
      u6.toNat u7.toNat (u0 - 1#32).toNat (u1 - k0).toNat (u2 - k1).toNat (u3 + a3).toNat
      (u4 + k3).toNat (u5 + k4).toNat s6a.toNat r6.toNat (u7 + k6 - 1#32).toNat k0.toNat k1.toNat
      k2.toNat k3.toNat k4.toNat k5.toNat k6a.toNat k6b.toNat k6.toNat a3.toNat w
      (by exact_mod_cast e0) (by exact_mod_cast e1) (by exact_mod_cast e2) (by exact_mod_cast e3)
      (by exact_mod_cast e4) (by exact_mod_cast e5) (by exact_mod_cast e6a)
      (by exact_mod_cast e6b) hw (by exact_mod_cast ha3) (by exact_mod_cast hk6)
    simp only [words32Nat, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_zero,
      Int.mul_zero, Int.add_zero]
    rw [hpi, ← hB8]
    exact hres
  have hltU := words32Nat_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
  have hltR := words32Nat_lt_pow256 (ws := [u0 - 1#32, u1 - k0, u2 - k1, u3 + a3, u4 + k3,
    u5 + k4, r6, u7 + k6 - 1#32]) rfl
  rcases hwrap with hw0 | hwM | hwP
  · have h1 := htele 0 (by exact_mod_cast hw0)
    have hnat : words32Nat [u0 - 1#32, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6,
        u7 + k6 - 1#32] + 2 ^ 256 = words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + p256 := by
      omega
    omega
  · have h1 := htele (-1) (by
      have : ((u7 + k6 - 1#32).toNat : Int) + 1 = (u7.toNat : Int) + (k6.toNat : Int) + 2 ^ 32 := by
        exact_mod_cast hwM
      omega)
    omega
  · have h1 := htele 1 (by
      have : ((u7 + k6 - 1#32).toNat : Int) + 1 + 2 ^ 32 = (u7.toNat : Int) + (k6.toNat : Int) := by
        exact_mod_cast hwP
      omega)
    omega

/-- Exact arithmetic of `.Lfe_sub_cadd_p`: given `a, b < p256` with `a - b = U - borrow * 2^256`,
conditionally adding `borrow * p256` yields exact `fpSub a b < p256`. -/
theorem feSub_caddP_spec (u0 u1 u2 u3 u4 u5 u6 u7 t0 : W32) (a b : Nat)
    (ha : a < p256) (hb : b < p256) (ht0 : t0 = 0#32 ∨ t0 = 1#32)
    (heq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + b = a + t0.toNat * 2 ^ 256) :
    let k0 := if u0.ult t0 then 1#32 else 0#32
    let r0 := u0 - t0
    let k1 := if u1.ult k0 then 1#32 else 0#32
    let r1 := u1 - k0
    let k2 := if u2.ult k1 then 1#32 else 0#32
    let r2 := u2 - k1
    let a3 := t0 - k2
    let r3 := u3 + a3
    let k3 := if r3.ult a3 then 1#32 else 0#32
    let r4 := u4 + k3
    let k4 := if r4.ult k3 then 1#32 else 0#32
    let r5 := u5 + k4
    let k5 := if r5.ult k4 then 1#32 else 0#32
    let s6a := u6 + k5
    let k6a := if s6a.ult k5 then 1#32 else 0#32
    let r6 := s6a + t0
    let k6b := if r6.ult t0 then 1#32 else 0#32
    let k6 := k6b + k6a
    let r7 := u7 + k6 - t0
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] = fpSub a b ∧
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] < p256 := by
  have hfp : fpSub a b = if b ≤ a then a - b else a + p256 - b := by
    unfold fpSub
    have hp : 0 < p256 := by decide
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    by_cases hba : b ≤ a
    · rw [ite_eq_left hba]
      have h1 : a + (p256 - b) = (a - b) + p256 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hba, show a + (p256 - b) = a + p256 - b by omega,
        Nat.mod_eq_of_lt (by omega)]
  rcases ht0 with rfl | rfl
  · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at heq
    have hba : b ≤ a := by omega
    simp only [BitVec.sub_zero, BitVec.add_zero, BitVec.sub_self,
      show ∀ x : W32, x.ult 0#32 = false from fun x => by
        unfold BitVec.ult; rw [show (0#32 : W32).toNat =
          0 from rfl]; exact decide_eq_false (Nat.not_lt_zero _),
      Bool.false_eq_true, ↓reduceIte]
    rw [hfp, ite_eq_left hba]
    omega
  · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at heq
    have hult := words32Nat_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
    have hnba : ¬(b ≤ a) := by omega
    rw [hfp, ite_eq_right hnba]
    exact feSub_caddP_one u0 u1 u2 u3 u4 u5 u6 u7 _ _ _ _ _ _ _ _ _ _ _ _ a b ha hb heq
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Exact halving mod `p256`: if `x < p256` and `out = (x + (x % 2) * p256) / 2`, then
`out < p256` and `(2 * out) % p256 = x`. -/
theorem feHalve_spec {x : Nat} (hx : x < p256) :
    let out := (x + (x % 2) * p256) / 2
    out < p256 ∧ (2 * out) % p256 = x ∧ toFp out * 2 = toFp x := by
  have hpOdd : p256 % 2 = 1 := p256_odd
  have hmul : 2 * ((x + (x % 2) * p256) / 2) = x + (x % 2) * p256 := by
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h2 | h2 <;> rw [h2] <;> omega
  have hlt : (x + (x % 2) * p256) / 2 < p256 := by
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h2 | h2 <;> rw [h2] <;> omega
  have hmod : (2 * ((x + (x % 2) * p256) / 2)) % p256 = x := by
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  refine ⟨hlt, hmod, ?_⟩
  apply Fin.ext
  change ((x + x % 2 * p256) / 2 % p256 * (2 % p256)) % p256 = x % p256
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide : 2 < p256), Nat.mul_comm, hmod,
    Nat.mod_eq_of_lt hx]

/-! ## 3. 2-Core Distributed Montgomery Reduction & Fused Mode 0 / 1 / 2 Math -/

/-- Exact bound and congruence of 8-limb Montgomery reduction mod `p256` when `A, B < p256`:
`A * B + Q * p256 = (U + c * 2^256) * 2^256` implies `c ≤ 1`, `U + c * 2^256 < 2 * p256`,
and `(U + c * 2^256) % p256 = montMul A B`. -/
theorem montRed8_strict_spec {A B Q U c : Nat}
    (hA : A < p256) (hB : B < p256) (hQ : Q < 2 ^ 256) (hU : U < 2 ^ 256)
    (heq : A * B + Q * p256 = (U + c * 2 ^ 256) * 2 ^ 256) :
    c ≤ 1 ∧ U + c * 2 ^ 256 < 2 * p256 ∧ (U + c * 2 ^ 256) % p256 = montMul A B := by
  have hp : p256 < 2 ^ 256 := p256_lt_pow256
  have hAB : A * B < p256 * 2 ^ 256 := Nat.mul_lt_mul_of_lt_of_lt hA (by omega)
  have hQp : Q * p256 < 2 ^ 256 * p256 := Nat.mul_lt_mul_of_pos_right hQ (by decide)
  have hlt2p : U + c * 2 ^ 256 < 2 * p256 := by
    have h1 : (U + c * 2 ^ 256) * 2 ^ 256 < (2 * p256) * 2 ^ 256 := by
      rw [← heq]
      have hcomm : 2 ^ 256 * p256 = p256 * 2 ^ 256 := Nat.mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hc1 : c ≤ 1 := by omega
  have hcong : (2 ^ 256 * ((U + c * 2 ^ 256) % p256)) % p256 = (A * B) % p256 := by
    rw [Nat.mul_mod_mod, Nat.mul_comm (2 ^ 256), ← heq, Nat.add_mul_mod_self_right]
  refine ⟨hc1, hlt2p, ?_⟩
  exact mont_cancel_mod hcong p256R_mul_RInv (Nat.mod_lt _ (by decide : 0 < p256))

/-- **Mode 1 Fused Triple Spec (Bug 3 Fix):**
Given `U < 2^256` and `c ≤ 1` with `U + c * 2^256 < 2 * p256` and
`(U + c * 2^256) % p256 = m`, let `3 * (U + c * 2^256) = V + t0 * 2^256` (`V < 2^256`),
and fold `W = V + t0 * p256Delta`. Then `t0 ≤ 5`, `W < 2 * p256`, and `W % p256 = fpMul 3 m`. -/
theorem fusedMul3_fold_spec {U c V t0 m : Nat}
    (_hU : U < 2 ^ 256) (h2p : U + c * 2 ^ 256 < 2 * p256)
    (hm : (U + c * 2 ^ 256) % p256 = m) (hV : V < 2 ^ 256)
    (h3 : V + t0 * 2 ^ 256 = 3 * (U + c * 2 ^ 256)) :
    t0 ≤ 5 ∧
    V + t0 * p256Delta < 2 * p256 ∧
    (V + t0 * p256Delta) % p256 = fpMul 3 m := by
  have hp : p256 < 2 ^ 256 := p256_lt_pow256
  have hd : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hdlt : p256Delta < 2 ^ 224 := p256Delta_lt_pow224
  have ht0 : t0 ≤ 5 := by omega
  have hWlt : V + t0 * p256Delta < 2 * p256 := by
    have hp2 : 2 ^ 256 + 5 * 2 ^ 224 < 2 * p256 := by decide
    have hmul : t0 * p256Delta ≤ 5 * 2 ^ 224 := Nat.mul_le_mul ht0 (by omega)
    omega
  have hWeq : V + t0 * p256Delta + t0 * p256 = 3 * (U + c * 2 ^ 256) := by
    rw [← h3]
    grind
  have hmod : (V + t0 * p256Delta) % p256 = fpMul 3 m := by
    unfold fpMul
    rw [← hm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hWeq, Nat.add_mul_mod_self_right]
  exact ⟨ht0, hWlt, hmod⟩

/-- **8-Limb CIOS Multiplication mod `n256` (`fe_mul_mod_n`):**
If `A < n256`, `B < n256`, `Q < 2^256`, `T < 2 * n256`, and
`A * B + Q * n256 = T * 2^256`, then `T % n256 = ordMontMul A B` and
`if T < n256 then T else T - n256` equals `ordMontMul A B < n256`. -/
theorem ciosModN_spec {A B Q T : Nat}
    (hA : A < n256) (hB : B < n256) (hQ : Q < 2 ^ 256)
    (heq : A * B + Q * n256 = T * 2 ^ 256) :
    T < 2 * n256 ∧
    (if T < n256 then T else T - n256) = ordMontMul A B ∧
    ordMontMul A B < n256 := by
  have hn : n256 < 2 ^ 256 := n256_lt_pow256
  have hAB : A * B < n256 * 2 ^ 256 := Nat.mul_lt_mul_of_lt_of_lt hA (by omega)
  have hQn : Q * n256 < 2 ^ 256 * n256 := Nat.mul_lt_mul_of_pos_right hQ n256_pos
  have hTlt : T < 2 * n256 := by
    have h1 : T * 2 ^ 256 < (2 * n256) * 2 ^ 256 := by
      rw [← heq]
      have hcomm : 2 ^ 256 * n256 = n256 * 2 ^ 256 := Nat.mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hcong : (2 ^ 256 * (T % n256)) % n256 = (A * B) % n256 := by
    rw [Nat.mul_mod_mod, Nat.mul_comm (2 ^ 256), ← heq, Nat.add_mul_mod_self_right]
  have hmod : T % n256 = ordMontMul A B := by
    unfold ordMontMul
    exact mont_cancel_mod hcong n256R_mul_RInv_mod (Nat.mod_lt _ n256_pos)
  refine ⟨hTlt, ?_, Nat.mod_lt _ n256_pos⟩
  by_cases hlt : T < n256
  · rw [ite_eq_left hlt, ← hmod, Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right hlt, ← hmod]
    have hT : T = (T - n256) + n256 := by omega
    have hsub : T % n256 = T - n256 := by
      have h1 : ((T - n256) + n256) % n256 = T - n256 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← hT] at h1
      exact h1
    exact hsub.symm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
