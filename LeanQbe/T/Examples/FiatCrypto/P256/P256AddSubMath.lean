module

public import LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath

/-!
# NIST P-256 Constant-Time `add` / `sub` / `opp` / `to_mont` / `from_mont` (`P256AddSubMath`)

Pure `Nat`/`Int`/`BitVec` constant-time modular arithmetic over NIST P-256
`p256 = 2^256 - 2^224 + 2^192 + 2^96 - 1` (`<= std3`, zero Mathlib, zero IR imports).
Plugs directly into `PR-FC-2` / `PR-FC-2b` (`SatK` / `WeightStream` / `P256ADX`):
- `p256_add` (`add4` -> `5`-limb `p256CondSub5` handling `a + b >= 2^256`, canonical `< p256` out)
- `p256_sub` (`sub4` + conditional `+ p256` via `select4`, canonical `< p256` out)
- `p256_opp` & `p256_opp_masked` (constant-time `(-a) mod p256`, proved limb-for-limb identical)
- `p256_from_mont` (`4`-step word-by-word Montgomery reduction `-p256^{-1} mod 2^64 = 1` +
  `p256CondSub5`, canonical `< p256` out for all `Limbs64 4` inputs)
- `p256_to_mont` (`4`-step word-by-word Montgomery multiply by `R^2 mod p256` + `p256CondSub5`,
  canonical `< p256` out for all `Limbs64 4` inputs, plus round-trip & `P256ADX.p256Mul` bridges)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath

open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath

@[expose] public section

export SatLimbMath (W64 evalSat evalBv64 bvToLimbs64 limbs64ToBv Limbs64 limb mulSplit64
  addCarry64 subBorrow64 select64 select4 add4 sub4 mulRowAcc4)

/-- NIST P-256 prime modulus `2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def p256 : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- Canonical little-endian `4×64` limbs of `p256`. -/
def p256Limbs : List Nat :=
  [0xffffffffffffffff, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001]

/-- Little-endian `4×64` limbs of `1`. -/
def p256OneLimbs : List Nat := [1, 0, 0, 0]

/-- Little-endian `4×64` limbs of Montgomery `1` (`2^256 mod p256`). -/
def p256MontOneLimbs : List Nat :=
  [0x0000000000000001, 0xffffffff00000000, 0xffffffffffffffff, 0x00000000fffffffe]

/-- Little-endian `4×64` limbs of `R^2 mod p256 = (2^256 * 2^256) mod p256`. -/
def p256R2Limbs : List Nat :=
  [0x0000000000000003, 0xfffffffbffffffff, 0xfffffffffffffffe, 0x00000004fffffffd]

/-- Little-endian `4×64` limbs of `R^{-1} mod p256 = (2^256)^{-1} mod p256`. -/
def p256RInvLimbs : List Nat :=
  [0x0000000300000000, 0x00000001fffffffe, 0xfffffffd00000002, 0xfffffffe00000003]

/-- Montgomery radix `R = 2^256`. -/
def p256R : Nat := 2 ^ 256

/-- Exact modular inverse of `2^256` modulo `p256`. -/
def p256RInv : Nat := evalSat p256RInvLimbs

/-- Canonical Montgomery multiplication `(a * b * R⁻¹) mod p256`. -/
def p256MontMul (a b : Nat) : Nat := (a * b * p256RInv) % p256

/-- Canonical Montgomery squaring `(a * a * R⁻¹) mod p256`. -/
def p256MontSqr (a : Nat) : Nat := (a * a * p256RInv) % p256

/-- `5 -> 4`-limb constant-time conditional subtraction of `p256` (matching `condSubP256K`). -/
def p256CondSub5 (u : List Nat) : List Nat :=
  let u0 := limb u 0; let u1 := limb u 1; let u2 := limb u 2; let u3 := limb u 3
  let u4 := limb u 4
  let (d, w3) := sub4 [u0, u1, u2, u3] p256Limbs
  let (_, w4) := subBorrow64 w3 u4 0
  select4 w4 d [u0, u1, u2, u3]

/-- Constant-time P-256 modular addition (`< p256` in, `< p256` out). -/
def p256_add (a b : List Nat) : List Nat :=
  let (s, c) := add4 a b
  p256CondSub5 [limb s 0, limb s 1, limb s 2, limb s 3, c]

/-- Constant-time P-256 modular subtraction (`< p256` in, `< p256` out). -/
def p256_sub (a b : List Nat) : List Nat :=
  let (d, bw) := sub4 a b
  let (s, _) := add4 d p256Limbs
  select4 bw d s

/-- Constant-time P-256 modular negation (`(-a) mod p256`, `< p256` in, `< p256` out). -/
def p256_opp (a : List Nat) : List Nat :=
  p256_sub [0, 0, 0, 0] a

/-- Alternative mask-based P-256 modular negation (`select (a != 0) 0 (p256 - a)`). -/
def p256_opp_masked (a : List Nat) : List Nat :=
  let b0 := BitVec.ofNat 64 (limb a 0)
  let b1 := BitVec.ofNat 64 (limb a 1)
  let b2 := BitVec.ofNat 64 (limb a 2)
  let b3 := BitVec.ofNat 64 (limb a 3)
  let nz := (b0 ||| b1 ||| b2 ||| b3).toNat
  let (d, _) := sub4 p256Limbs a
  select4 nz [0, 0, 0, 0] d

/-- `5`-limb `acc + ai * b` (carry-out of limb `4` is `0` when `acc < 2*p256` and `b < p256`). -/
def p256AddMulLimb5 (acc : List Nat) (ai : Nat) (b : List Nat) : List Nat :=
  let row := mulRowAcc4 (limb b 0) (limb b 1) (limb b 2) (limb b 3) ai
    (limb acc 0) (limb acc 1) (limb acc 2) (limb acc 3)
  let (v4, _) := addCarry64 0 (limb acc 4) (limb row 4)
  [limb row 0, limb row 1, limb row 2, limb row 3, v4]

/-- Single `64`-bit word-by-word P-256 Montgomery reduction step (`-p256^{-1} mod 2^64 = 1`):
computes `(u + u[0] * p256) / 2^64` in `5` limbs `[r0, r1, r2, r3, r4]`. -/
def p256MontStep5 (u : List Nat) : List Nat :=
  let q := limb u 0
  let row := mulRowAcc4
    (limb p256Limbs 0) (limb p256Limbs 1) (limb p256Limbs 2) (limb p256Limbs 3) q
    (limb u 0) (limb u 1) (limb u 2) (limb u 3)
  let (r3, r4) := addCarry64 0 (limb u 4) (limb row 4)
  [limb row 1, limb row 2, limb row 3, r3, r4]

/-- Constant-time conversion out of Montgomery domain (`a * 2^{-256} mod p256`, `< p256` out). -/
def p256_from_mont (a : List Nat) : List Nat :=
  let s0 := [limb a 0, limb a 1, limb a 2, limb a 3, 0]
  let s1 := p256MontStep5 s0
  let s2 := p256MontStep5 s1
  let s3 := p256MontStep5 s2
  let s4 := p256MontStep5 s3
  p256CondSub5 s4

/-- `4`-step word-by-word P-256 Montgomery multiplication (`a * b * 2^{-256} mod p256`). -/
def p256_wbw_mul (a b : List Nat) : List Nat :=
  let acc0 := [0, 0, 0, 0, 0]
  let acc1 := p256MontStep5 (p256AddMulLimb5 acc0 (limb a 0) b)
  let acc2 := p256MontStep5 (p256AddMulLimb5 acc1 (limb a 1) b)
  let acc3 := p256MontStep5 (p256AddMulLimb5 acc2 (limb a 2) b)
  let acc4 := p256MontStep5 (p256AddMulLimb5 acc3 (limb a 3) b)
  p256CondSub5 acc4

/-- Constant-time conversion into Montgomery domain (`(a * 2^256) mod p256`, `< p256` out). -/
def p256_to_mont (a : List Nat) : List Nat :=
  p256_wbw_mul a p256R2Limbs

end

/-! ## Algebraic Step Lemmas & P-256 Constants (`<= std3`) -/

public section

export SatLimbMath (evalBv64_eq_evalSat limbs64_bvToLimbs64 bvToLimbs64_limbs64ToBv
  evalSat_lt_pow eq_of_limbs64_evalSat_eq limbs64_4_unpack limbs64_5_unpack mulSplit64_spec
  mulSplit64_eq addCarry64_spec addCarry64_carry_le_one addCarry64_eq addCarry64_eq_le
  subBorrow64_spec subBorrow64_eq add4_spec sub4_spec select4_eq mulRowAcc4_spec)

theorem evalSat_p256Limbs : evalSat p256Limbs = p256 := by decide
theorem evalSat_p256OneLimbs : evalSat p256OneLimbs = 1 := by decide
theorem evalSat_p256MontOneLimbs : evalSat p256MontOneLimbs = 2 ^ 256 % p256 := by decide
theorem evalSat_p256R2Limbs : evalSat p256R2Limbs = (2 ^ 256 * 2 ^ 256) % p256 := by decide
theorem p256R2_lt_p256 : evalSat p256R2Limbs < p256 := by decide
theorem p256_pos : 0 < p256 := by decide
theorem p256_lt_pow256 : p256 < 2 ^ 256 := by decide
theorem pow256_lt_two_p256 : 2 ^ 256 < 2 * p256 := by decide
theorem p256_mul_rInv_mod : (2 ^ 256 * p256RInv) % p256 = 1 := by decide
theorem p256R_mul_RInv_mod : (p256R * p256RInv) % p256 = 1 := p256_mul_rInv_mod
theorem p256RInv_lt_p256 : p256RInv < p256 := by decide

theorem limbs64_p256Limbs : Limbs64 4 p256Limbs := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [p256Limbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem limbs64_p256OneLimbs : Limbs64 4 p256OneLimbs := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [p256OneLimbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem limbs64_p256MontOneLimbs : Limbs64 4 p256MontOneLimbs := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [p256MontOneLimbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem limbs64_p256R2Limbs : Limbs64 4 p256R2Limbs := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [p256R2Limbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-! ## `p256CondSub5`, `p256_add`, `p256_sub`, `p256_opp` Correctness (`<= std3`) -/

theorem p256CondSub5_spec {u : List Nat} (hu : Limbs64 5 u) (hlt2 : evalSat u < 2 * p256) :
    Limbs64 4 (p256CondSub5 u) ∧
    evalSat (p256CondSub5 u) = evalSat u % p256 ∧
    evalSat (p256CondSub5 u) < p256 := by
  obtain ⟨u0, u1, u2, u3, u4, rfl, hu0, hu1, hu2, hu3, hu4⟩ := limbs64_5_unpack hu
  dsimp only [p256CondSub5, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hu_lo_limbs : Limbs64 4 [u0, u1, u2, u3] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rcases hsub : sub4 [u0, u1, u2, u3] p256Limbs with ⟨d, w3⟩
  have hs := sub4_spec hu_lo_limbs limbs64_p256Limbs
  rw [hsub, evalSat_p256Limbs] at hs
  rcases hs with ⟨hd_limbs, hw3_le, hd_eq, hw3_iff⟩
  dsimp only at hd_limbs hw3_le hd_eq hw3_iff
  rcases hsb4 : subBorrow64 w3 u4 0 with ⟨d4, w4⟩
  obtain ⟨hd4_lt, hw4_le, hd4_eq⟩ := subBorrow64_eq hsb4 hw3_le hu4 (by decide : 0 < 2 ^ 64)
  dsimp only
  rw [select4_eq w4 hd_limbs hu_lo_limbs]
  have hu_split : evalSat [u0, u1, u2, u3, u4] = evalSat [u0, u1, u2, u3] + 2 ^ 256 * u4 := by
    rw [evalSat5_def, evalSat4_def, ← B4_eq]
    clear hu hu0 hu1 hu2 hu3 hu4 hlt2 hu_lo_limbs hsub hd_limbs hw3_le hd_eq hw3_iff
      hsb4 hd4_lt hw4_le hd4_eq
    generalize (2 : Nat) ^ 64 = B
    grind
  have hd_lt : evalSat d < 2 ^ 256 := evalSat_lt_pow hd_limbs
  have hp_lt_R : p256 < 2 ^ 256 := p256_lt_pow256
  have hp_pos : 0 < p256 := p256_pos
  have hsub5 :
      (evalSat d + 2 ^ 256 * d4) + p256 =
      evalSat [u0, u1, u2, u3, u4] + w4 * (2 ^ 256 * 2 ^ 64) := by
    rw [hu_split]
    generalize evalSat d = D at hd_eq ⊢
    generalize evalSat [u0, u1, u2, u3] = Ulo at hd_eq ⊢
    generalize p256 = P at hd_eq ⊢
    generalize (2 : Nat) ^ 256 = R at hd_eq ⊢
    generalize (2 : Nat) ^ 64 = W at hd4_eq ⊢
    clear hu hu0 hu1 hu2 hu3 hu4 hlt2 hu_lo_limbs hsub hd_limbs hw3_le hw3_iff
      hsb4 hd4_lt hw4_le hu_split hd_lt hp_lt_R hp_pos
    grind
  by_cases hw4_0 : w4 = 0
  · simp only [hw4_0, ↓reduceIte]
    rw [hw4_0, Nat.zero_mul, Nat.add_zero] at hsub5
    refine ⟨hd_limbs, ?_, ?_⟩
    all_goals (
      generalize evalSat d = D at hd_lt hsub5 ⊢
      generalize evalSat [u0, u1, u2, u3, u4] = U at hlt2 hsub5 ⊢
      generalize p256 = P at hlt2 hp_lt_R hp_pos hsub5 ⊢
      generalize (2 : Nat) ^ 256 = R at hd_lt hp_lt_R hsub5
      clear hu hu0 hu1 hu2 hu3 hu4 hu_lo_limbs hsub hd_limbs hw3_le hd_eq hw3_iff
        hsb4 hd4_lt hw4_le hd4_eq hu_split hw4_0
      have hd4_0 : d4 = 0 := by
        rcases d4 with _ | d4'
        · rfl
        · have : R ≤ R * (d4' + 1) := Nat.le_mul_of_pos_right R (Nat.succ_pos d4')
          omega
      rw [hd4_0, Nat.mul_zero, Nat.add_zero] at hsub5
    )
    · have hD : D = U - P := by omega
      have hlt : U - P < P := by omega
      rw [hD]
      have hdecomp : U = (U - P) + P * 1 := by omega
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · omega
  · simp only [hw4_0, ↓reduceIte]
    have ⟨hu4_0, hw3_1⟩ : u4 = 0 ∧ w3 = 1 := by
      clear hu hu0 hu1 hu2 hu3 hu4 hlt2 hu_lo_limbs hsub hd_limbs hd_eq hw3_iff
        hsb4 hu_split hd_lt hp_lt_R hp_pos hsub5
      omega
    have hUlo_lt : evalSat [u0, u1, u2, u3] < p256 := by
      rcases Nat.lt_or_ge (evalSat [u0, u1, u2, u3]) p256 with h | h
      · exact h
      · have hw3_0 : w3 = 0 := hw3_iff.mpr h
        rw [hw3_0] at hw3_1; cases hw3_1
    have hU_eq : evalSat [u0, u1, u2, u3, u4] = evalSat [u0, u1, u2, u3] := by
      rw [hu_split, hu4_0, Nat.mul_zero, Nat.add_zero]
    rw [hU_eq]
    exact ⟨hu_lo_limbs, (Nat.mod_eq_of_lt hUlo_lt).symm, hUlo_lt⟩

/-- Headline theorem: constant-time P-256 addition `p256_add` (`< p256` canonical output). -/
theorem p256_add_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (ha_lt : evalSat a < p256) (hb_lt : evalSat b < p256) :
    Limbs64 4 (p256_add a b) ∧
    evalSat (p256_add a b) = (evalSat a + evalSat b) % p256 ∧
    evalSat (p256_add a b) < p256 := by
  dsimp only [p256_add]
  rcases h_add : add4 a b with ⟨s, c⟩
  have hs_spec := add4_spec ha hb
  rw [h_add] at hs_spec
  rcases hs_spec with ⟨hs_limbs, hc_le, hs_eq⟩
  dsimp only at hs_limbs hc_le hs_eq
  obtain ⟨s0, s1, s2, s3, rfl, hs0, hs1, hs2, hs3⟩ := limbs64_4_unpack hs_limbs
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hc_lt : c < 2 ^ 64 := by clear hs_eq ha hb ha_lt hb_lt h_add; omega
  have hu5 : Limbs64 5 [s0, s1, s2, s3, c] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hu5_eq : evalSat [s0, s1, s2, s3, c] = evalSat a + evalSat b := by
    rw [evalSat5_def]
    rw [evalSat4_def, ← B4_eq] at hs_eq
    have hcomm :
        s0 + 2 ^ 64 * (s1 + 2 ^ 64 * (s2 + 2 ^ 64 * (s3 + 2 ^ 64 * c))) =
        (s0 + 2 ^ 64 * (s1 + 2 ^ 64 * (s2 + 2 ^ 64 * s3))) +
          (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) * c := by
      clear hs_eq ha hb ha_lt hb_lt h_add hs0 hs1 hs2 hs3 hc_le hc_lt hu5
      generalize (2 : Nat) ^ 64 = B
      grind
    exact hcomm.trans hs_eq
  have hsum_lt2p : evalSat [s0, s1, s2, s3, c] < 2 * p256 := by
    rw [hu5_eq]
    generalize evalSat a = A at ha_lt ⊢
    generalize evalSat b = Bv at hb_lt ⊢
    generalize p256 = P at ha_lt hb_lt ⊢
    clear ha hb h_add hs0 hs1 hs2 hs3 hc_le hs_eq hc_lt hu5 hu5_eq
    omega
  have ⟨hcl, hcm, hclt⟩ := p256CondSub5_spec hu5 hsum_lt2p
  rw [hu5_eq] at hcm
  exact ⟨hcl, hcm, hclt⟩

/-- Headline theorem: constant-time P-256 subtraction `p256_sub` (`< p256` canonical output). -/
theorem p256_sub_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (ha_lt : evalSat a < p256) (hb_lt : evalSat b < p256) :
    Limbs64 4 (p256_sub a b) ∧
    evalSat (p256_sub a b) =
      (if evalSat b ≤ evalSat a then evalSat a - evalSat b
       else evalSat a + p256 - evalSat b) ∧
    (evalSat (p256_sub a b) : Int) = ((evalSat a : Int) - (evalSat b : Int)) % (p256 : Int) ∧
    evalSat (p256_sub a b) < p256 := by
  dsimp only [p256_sub]
  rcases h_sub : sub4 a b with ⟨d, bw⟩
  have hd_spec := sub4_spec ha hb
  rw [h_sub] at hd_spec
  rcases hd_spec with ⟨hd_limbs, hbw_le, hd_eq, hbw_iff⟩
  dsimp only at hd_limbs hbw_le hd_eq hbw_iff
  rcases h_add : add4 d p256Limbs with ⟨s, c⟩
  have hs_spec := add4_spec hd_limbs limbs64_p256Limbs
  rw [h_add, evalSat_p256Limbs] at hs_spec
  rcases hs_spec with ⟨hs_limbs, hc_le, hs_eq⟩
  dsimp only at hs_limbs hc_le hs_eq ⊢
  rw [select4_eq bw hd_limbs hs_limbs]
  by_cases h0 : bw = 0
  · simp only [h0, ↓reduceIte]
    have hle : evalSat b ≤ evalSat a := hbw_iff.mp h0
    simp only [hle, ↓reduceIte]
    rw [h0, Nat.zero_mul, Nat.add_zero] at hd_eq
    refine ⟨hd_limbs, ?_, ?_, ?_⟩
    all_goals (
      generalize evalSat d = D at hd_eq ⊢
      generalize evalSat a = A at ha_lt hle hd_eq ⊢
      generalize evalSat b = Bv at hb_lt hle hd_eq ⊢
      generalize p256 = P at ha_lt hb_lt ⊢
      clear ha hb h_sub hd_limbs hbw_le hbw_iff h_add hs_limbs hc_le hs_eq h0
    )
    · omega
    · have hd_val : D = A - Bv := by omega
      rw [hd_val]
      have hnn : (0 : Int) ≤ (A : Int) - (Bv : Int) := by omega
      have hlt_int : (A : Int) - (Bv : Int) < (P : Int) := by omega
      rw [Int.emod_eq_of_lt hnn hlt_int]
      omega
    · omega
  · simp only [h0, ↓reduceIte]
    have hlt : evalSat a < evalSat b := by
      rcases Nat.lt_or_ge (evalSat a) (evalSat b) with h | h
      · exact h
      · exact absurd (hbw_iff.mpr h) h0
    have hnot_le : ¬ evalSat b ≤ evalSat a := Nat.not_le_of_lt hlt
    simp only [hnot_le, ↓reduceIte]
    have hs_lt : evalSat s < 2 ^ 256 := evalSat_lt_pow hs_limbs
    have hp_lt_R : p256 < 2 ^ 256 := p256_lt_pow256
    refine ⟨hs_limbs, ?_, ?_, ?_⟩
    all_goals (
      generalize evalSat s = S at hs_lt hs_eq ⊢
      generalize evalSat d = D at hd_eq hs_eq
      generalize evalSat a = A at ha_lt hlt hnot_le hd_eq ⊢
      generalize evalSat b = Bv at hb_lt hlt hnot_le hd_eq ⊢
      generalize p256 = P at ha_lt hb_lt hp_lt_R hs_eq ⊢
      generalize (2 : Nat) ^ 256 = R at hp_lt_R hs_lt hd_eq hs_eq
      clear ha hb h_sub hd_limbs hbw_iff h_add hs_limbs
      have hW1 : bw = 1 := by omega
      rw [hW1, Nat.one_mul] at hd_eq
      have hC1 : c = 1 := by
        rcases c with _ | c'
        · simp at hs_eq; omega
        · have hc'0 : c' = 0 := by omega
          subst hc'0; rfl
      rw [hC1, Nat.mul_one] at hs_eq
    )
    · omega
    · have hs_val : S = A + P - Bv := by omega
      rw [hs_val]
      have hdiff : ((A : Int) - (Bv : Int)) =
          ((A + P - Bv : Nat) : Int) + (P : Int) * (-1) := by omega
      rw [hdiff, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · omega

/-- Headline theorem: constant-time P-256 negation `p256_opp` (`< p256` canonical output). -/
theorem p256_opp_correct {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    Limbs64 4 (p256_opp a) ∧
    evalSat (p256_opp a) = (p256 - evalSat a) % p256 ∧
    (evalSat (p256_opp a) : Int) = (-(evalSat a : Int)) % (p256 : Int) ∧
    evalSat (p256_opp a) < p256 := by
  dsimp only [p256_opp]
  have hz : Limbs64 4 [0, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hev0 : evalSat [0, 0, 0, 0] = 0 := by decide
  have ⟨hl, hv, hi, hlt⟩ := p256_sub_correct hz ha (by rw [hev0]; exact p256_pos) ha_lt
  rw [hev0] at hv hi
  have hmod : evalSat (p256_sub [0, 0, 0, 0] a) = (p256 - evalSat a) % p256 := by
    rw [hv]
    have hp := p256_pos
    generalize evalSat a = A at ha_lt ⊢
    generalize p256 = P at ha_lt hp ⊢
    clear ha hz hev0 hl hv hi hlt
    by_cases h0 : A ≤ 0
    · have ha0 : A = 0 := by omega
      subst ha0; simp
    · simp only [h0, ↓reduceIte, Nat.zero_add]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  exact ⟨hl, hmod, by simpa using hi, hlt⟩

/-- Equivalence theorem: mask-based `p256_opp_masked` equals `p256_opp` limb-for-limb. -/
theorem p256_opp_masked_eq {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    p256_opp_masked a = p256_opp a := by
  have ⟨hopp_limbs, hopp_val, _, _⟩ := p256_opp_correct ha ha_lt
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [p256_opp_masked, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases hsub : sub4 p256Limbs [a0, a1, a2, a3] with ⟨d, bw⟩
  have hs := sub4_spec limbs64_p256Limbs ha
  rw [hsub, evalSat_p256Limbs] at hs
  rcases hs with ⟨hd_limbs, _, hd_eq, hbw_iff⟩
  dsimp only at hd_limbs hd_eq hbw_iff ⊢
  have hz : Limbs64 4 [0, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  rw [select4_eq _ hz hd_limbs]
  let b0 := BitVec.ofNat 64 a0
  let b1 := BitVec.ofNat 64 a1
  let b2 := BitVec.ofNat 64 a2
  let b3 := BitVec.ofNat 64 a3
  by_cases hnz : (BitVec.ofNat 64 a0 ||| BitVec.ofNat 64 a1 |||
      BitVec.ofNat 64 a2 ||| BitVec.ofNat 64 a3).toNat = 0
  · simp only [hnz, ↓reduceIte]
    have hbv0 : (b0 ||| b1 ||| b2 ||| b3) = 0#64 := BitVec.eq_of_toNat_eq hnz
    have ha0_0 : a0 = 0 := by
      have hbit : b0 = 0#64 := by
        ext i hi
        have := congrArg (fun v : BitVec 64 => v[i]) hbv0
        simp at this ⊢
        exact this.1.1.1
      have htn := congrArg BitVec.toNat hbit
      dsimp only [b0] at htn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha0] at htn
      exact htn
    have ha1_0 : a1 = 0 := by
      have hbit : b1 = 0#64 := by
        ext i hi
        have := congrArg (fun v : BitVec 64 => v[i]) hbv0
        simp at this ⊢
        exact this.1.1.2
      have htn := congrArg BitVec.toNat hbit
      dsimp only [b1] at htn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1] at htn
      exact htn
    have ha2_0 : a2 = 0 := by
      have hbit : b2 = 0#64 := by
        ext i hi
        have := congrArg (fun v : BitVec 64 => v[i]) hbv0
        simp at this ⊢
        exact this.1.2
      have htn := congrArg BitVec.toNat hbit
      dsimp only [b2] at htn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2] at htn
      exact htn
    have ha3_0 : a3 = 0 := by
      have hbit : b3 = 0#64 := by
        ext i hi
        have := congrArg (fun v : BitVec 64 => v[i]) hbv0
        simp at this ⊢
        exact this.2
      have htn := congrArg BitVec.toNat hbit
      dsimp only [b3] at htn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha3] at htn
      exact htn
    subst ha0_0 ha1_0 ha2_0 ha3_0
    have hev0 : evalSat [0, 0, 0, 0] = 0 := by decide
    rw [hev0, Nat.sub_zero, Nat.mod_self] at hopp_val
    exact eq_of_limbs64_evalSat_eq hz hopp_limbs (hev0.trans hopp_val.symm)
  · simp only [hnz, ↓reduceIte]
    have hpos : 0 < evalSat [a0, a1, a2, a3] := by
      rcases Nat.eq_zero_or_pos (evalSat [a0, a1, a2, a3]) with h0 | hpos
      · rw [evalSat4_def] at h0
        have e0 : a0 = 0 := (Nat.add_eq_zero_iff.mp h0).1
        have h0' : a1 + 2 ^ 64 * (a2 + 2 ^ 64 * a3) = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h0).2 with hbad | h1
          · exact absurd hbad (by decide)
          · exact h1
        have e1 : a1 = 0 := (Nat.add_eq_zero_iff.mp h0').1
        have h0'' : a2 + 2 ^ 64 * a3 = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h0').2 with hbad | h2
          · exact absurd hbad (by decide)
          · exact h2
        have e2 : a2 = 0 := (Nat.add_eq_zero_iff.mp h0'').1
        have e3 : a3 = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h0'').2 with hbad | h3
          · exact absurd hbad (by decide)
          · exact h3
        subst e0 e1 e2 e3
        exact absurd (rfl : (0#64 ||| 0#64 ||| 0#64 ||| 0#64).toNat = 0) hnz
      · exact hpos
    have hbw0 : bw = 0 := hbw_iff.mpr (Nat.le_of_lt ha_lt)
    rw [hbw0, Nat.zero_mul, Nat.add_zero] at hd_eq
    have hd_val : evalSat d = (p256 - evalSat [a0, a1, a2, a3]) % p256 := by
      generalize evalSat d = D at hd_eq ⊢
      generalize evalSat [a0, a1, a2, a3] = A at hpos ha_lt hd_eq ⊢
      generalize p256 = P at ha_lt hd_eq ⊢
      clear ha hopp_limbs hopp_val ha0 ha1 ha2 ha3 hsub hd_limbs hbw_iff hz hnz hbw0
      have hD : D = P - A := by omega
      rw [hD, Nat.mod_eq_of_lt (by omega)]
    exact eq_of_limbs64_evalSat_eq hd_limbs hopp_limbs (hd_val.trans hopp_val.symm)

/-! ## Word-by-Word Montgomery Step, `p256_from_mont`, `p256_to_mont` (`<= std3`) -/

theorem p256MontStep5_spec {u : List Nat} (hu : Limbs64 5 u)
    (hu_bound : evalSat u + (limb u 0) * p256 < 2 ^ 64 * (2 * p256)) :
    Limbs64 5 (p256MontStep5 u) ∧
    2 ^ 64 * evalSat (p256MontStep5 u) = evalSat u + (limb u 0) * p256 ∧
    evalSat (p256MontStep5 u) < 2 * p256 := by
  obtain ⟨u0, u1, u2, u3, u4, rfl, hu0, hu1, hu2, hu3, hu4⟩ := limbs64_5_unpack hu
  dsimp only [p256MontStep5, p256Limbs, limb, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at hu_bound ⊢
  have ⟨hrow_limbs, hrow_eq⟩ := mulRowAcc4_spec
    (by decide : 0xffffffffffffffff < 2 ^ 64)
    (by decide : 0x00000000ffffffff < 2 ^ 64)
    (by decide : 0x0000000000000000 < 2 ^ 64)
    (by decide : 0xffffffff00000001 < 2 ^ 64)
    hu0 hu0 hu1 hu2 hu3
  have hp_val :
      evalSat [0xffffffffffffffff, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001] =
      p256 := evalSat_p256Limbs
  rw [hp_val] at hrow_eq
  obtain ⟨z0, q1, q2, q3, hc, hrow_def, hz0, hq1, hq2, hq3, hhc⟩ := limbs64_5_unpack hrow_limbs
  rw [hrow_def] at hrow_eq ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rcases htop : addCarry64 0 u4 hc with ⟨r3, r4⟩
  obtain ⟨hr3, hr4_le, htop_eq⟩ := addCarry64_eq_le htop (Nat.zero_le 1) hu4 hhc
  dsimp only
  have hr4_lt : r4 < 2 ^ 64 := Nat.lt_of_le_of_lt hr4_le (by decide : 1 < 2 ^ 64)
  have hlimbs : Limbs64 5 [q1, q2, q3, r3, r4] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  -- Prove z0 = 0 since p256 % 2^64 = 2^64 - 1, so (u0 + p256 * u0) % 2^64 = 0!
  have hz0_zero : z0 = 0 := by
    have hmod_lhs : (evalSat [z0, q1, q2, q3, hc]) % 2 ^ 64 = z0 := by
      dsimp only [evalSat]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz0]
    have hp_mod : p256 % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have hmod_rhs : (p256 * u0 + evalSat [u0, u1, u2, u3]) % 2 ^ 64 = 0 := by
      dsimp only [evalSat]
      rw [← Nat.add_assoc (p256 * u0) u0 _, Nat.add_mul_mod_self_left,
        Nat.add_mod, Nat.mul_mod, hp_mod, Nat.mod_eq_of_lt hu0, Nat.mod_add_mod]
      have hmul64 : (2 ^ 64 - 1) * u0 + u0 = 2 ^ 64 * u0 := by
        rw [Nat.sub_mul, Nat.one_mul]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left u0 (by decide : 0 < 2 ^ 64))
      rw [hmul64, Nat.mul_mod_right]
    rw [← hmod_lhs, hrow_eq, hmod_rhs]
  have halg : 2 ^ 64 * evalSat [q1, q2, q3, r3, r4] =
      evalSat [u0, u1, u2, u3, u4] + u0 * p256 := by
    rw [hz0_zero] at hrow_eq
    rw [evalSat5_def] at hrow_eq
    rw [evalSat4_def] at hrow_eq
    rw [evalSat5_def, evalSat5_def]
    generalize p256 = P at hrow_eq ⊢
    generalize (2 : Nat) ^ 64 = B at hrow_eq htop_eq ⊢
    clear hu hu0 hu1 hu2 hu3 hu4 hu_bound hrow_limbs hrow_def hz0 hq1 hq2 hq3 hhc
      htop hr3 hr4_le hr4_lt hlimbs hz0_zero
    grind
  have hlt2p : evalSat [q1, q2, q3, r3, r4] < 2 * p256 := by
    rw [← halg] at hu_bound
    exact Nat.lt_of_mul_lt_mul_left hu_bound
  exact ⟨hlimbs, halg, hlt2p⟩

private theorem cancel_p256_mont {x rhs : Nat}
    (hmont : (2 ^ 256 * x) % p256 = rhs % p256) (hx : x < p256) :
    x = (rhs * p256RInv) % p256 := by
  have h1 : ((2 ^ 256 * x) * p256RInv) % p256 = (rhs * p256RInv) % p256 := by
    rw [← mul_mod_idemp_l (2 ^ 256 * x), hmont, mul_mod_idemp_l]
  have h2 : ((2 ^ 256 * x) * p256RInv) % p256 = x := by
    rw [Nat.mul_right_comm, ← mul_mod_idemp_l (2 ^ 256 * p256RInv),
      p256_mul_rInv_mod, Nat.one_mul, Nat.mod_eq_of_lt hx]
  exact h2.symm.trans h1

private theorem mont_step_only_bound {U u0 P B : Nat}
    (hU : U < 2 * P) (hu0 : u0 < B) (hB : 1 ≤ B) :
    U + u0 * P < B * (2 * P) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · omega
  · have h1 : u0 * P ≤ (B - 1) * P := Nat.mul_le_mul_right P (Nat.le_pred_of_lt hu0)
    have h2 : (B - 1) * P + P = B * P := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : P ≤ B * P := Nat.le_mul_of_pos_left P hB
      omega
    have h3 : U + u0 * P < 2 * P + (B - 1) * P := Nat.add_lt_add_of_lt_of_le hU h1
    have h4 : 2 * P + (B - 1) * P = B * P + P := by omega
    have h5 : B * P + P ≤ B * P + B * P := Nat.add_le_add_left (Nat.le_mul_of_pos_left P hB) _
    have h6 : B * P + B * P = B * (2 * P) := by grind
    omega

private theorem mont4_chain_alg {B P S0 S1 S2 S3 S4 Q0 Q1 Q2 Q3 : Nat}
    (h1 : B * S1 = S0 + Q0 * P)
    (h2 : B * S2 = S1 + Q1 * P)
    (h3 : B * S3 = S2 + Q2 * P)
    (h4 : B * S4 = S3 + Q3 * P) :
    (B * (B * (B * B))) * S4 = S0 + P * (Q0 + B * (Q1 + B * (Q2 + B * Q3))) := by
  grind

private theorem wbw4_chain_alg {B P a0 a1 a2 a3 Bv A1 A2 A3 A4 Q0 Q1 Q2 Q3 : Nat}
    (h1 : B * A1 = a0 * Bv + Q0 * P)
    (h2 : B * A2 = (A1 + a1 * Bv) + Q1 * P)
    (h3 : B * A3 = (A2 + a2 * Bv) + Q2 * P)
    (h4 : B * A4 = (A3 + a3 * Bv) + Q3 * P) :
    (B * (B * (B * B))) * A4 =
      (a0 + B * (a1 + B * (a2 + B * a3))) * Bv +
      P * (Q0 + B * (Q1 + B * (Q2 + B * Q3))) := by
  grind

private theorem addMul5_alg
    {B v0 q1 q2 q3 hc v4 vc acc0 acc1 acc2 acc3 acc4 ai Bv : Nat}
    (hrow : v0 + B * (q1 + B * (q2 + B * (q3 + B * hc))) =
      Bv * ai + (acc0 + B * (acc1 + B * (acc2 + B * acc3))))
    (htop : v4 + B * vc = 0 + acc4 + hc) :
    (v0 + B * (q1 + B * (q2 + B * (q3 + B * v4)))) + (B * (B * (B * (B * B)))) * vc =
      (acc0 + B * (acc1 + B * (acc2 + B * (acc3 + B * acc4)))) + ai * Bv := by
  grind

/-- Headline theorem: `p256_from_mont` maps any `Limbs64 4` input to canonical `< p256` output. -/
theorem p256_from_mont_correct {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (p256_from_mont a) ∧
    (2 ^ 256 * evalSat (p256_from_mont a)) % p256 = evalSat a % p256 ∧
    evalSat (p256_from_mont a) = (evalSat a * p256RInv) % p256 ∧
    evalSat (p256_from_mont a) < p256 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [p256_from_mont, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hs0_limbs : Limbs64 5 [a0, a1, a2, a3, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · decide
  have hs0_eq : evalSat [a0, a1, a2, a3, 0] = evalSat [a0, a1, a2, a3] := by
    rw [evalSat5_def, evalSat4_def, Nat.mul_zero, Nat.add_zero]
  have hs0_lt : evalSat [a0, a1, a2, a3, 0] < 2 * p256 := by
    rw [hs0_eq]
    exact Nat.lt_trans (evalSat_lt_pow ha) pow256_lt_two_p256
  have limb0_lt : ∀ {v : List Nat}, Limbs64 5 v → limb v 0 < 2 ^ 64 := by
    intro v hv
    obtain ⟨v0, v1, v2, v3, v4, rfl, hv0, _⟩ := limbs64_5_unpack hv
    exact hv0
  have ⟨hs1_limbs, hs1_eq, hs1_lt⟩ := p256MontStep5_spec hs0_limbs
    (mont_step_only_bound hs0_lt (limb0_lt hs0_limbs) (by decide))
  have ⟨hs2_limbs, hs2_eq, hs2_lt⟩ := p256MontStep5_spec hs1_limbs
    (mont_step_only_bound hs1_lt (limb0_lt hs1_limbs) (by decide))
  have ⟨hs3_limbs, hs3_eq, hs3_lt⟩ := p256MontStep5_spec hs2_limbs
    (mont_step_only_bound hs2_lt (limb0_lt hs2_limbs) (by decide))
  have ⟨hs4_limbs, hs4_eq, hs4_lt⟩ := p256MontStep5_spec hs3_limbs
    (mont_step_only_bound hs3_lt (limb0_lt hs3_limbs) (by decide))
  have ⟨hout_limbs, hout_mod, hout_lt⟩ := p256CondSub5_spec hs4_limbs hs4_lt
  let q0 := limb [a0, a1, a2, a3, 0] 0
  let q1 := limb (p256MontStep5 [a0, a1, a2, a3, 0]) 0
  let q2 := limb (p256MontStep5 (p256MontStep5 [a0, a1, a2, a3, 0])) 0
  let q3 := limb (p256MontStep5 (p256MontStep5 (p256MontStep5 [a0, a1, a2, a3, 0]))) 0
  have h4steps :
      2 ^ 256 * evalSat
        (p256MontStep5 (p256MontStep5 (p256MontStep5 (p256MontStep5 [a0, a1, a2, a3, 0])))) =
      evalSat [a0, a1, a2, a3] +
        p256 * (q0 + 2 ^ 64 * (q1 + 2 ^ 64 * (q2 + 2 ^ 64 * q3))) := by
    rw [← B4_eq, ← hs0_eq]
    exact mont4_chain_alg hs1_eq hs2_eq hs3_eq hs4_eq
  have hmont_mod :
      (2 ^ 256 * evalSat (p256_from_mont [a0, a1, a2, a3])) % p256 =
      evalSat [a0, a1, a2, a3] % p256 := by
    change (2 ^ 256 * evalSat
      (p256CondSub5 (p256MontStep5 (p256MontStep5
        (p256MontStep5 (p256MontStep5 [a0, a1, a2, a3, 0])))))) % p256 = _
    rw [hout_mod, mul_mod_idemp_r, h4steps, Nat.add_mul_mod_self_left]
  have hexact_rinv :
      evalSat (p256_from_mont [a0, a1, a2, a3]) =
      (evalSat [a0, a1, a2, a3] * p256RInv) % p256 :=
    cancel_p256_mont hmont_mod hout_lt
  exact ⟨hout_limbs, hmont_mod, hexact_rinv, hout_lt⟩

theorem p256AddMulLimb5_spec {acc b : List Nat} {ai : Nat}
    (hacc : Limbs64 5 acc) (hacc_lt : evalSat acc < 2 * p256)
    (hai : ai < 2 ^ 64) (hb : Limbs64 4 b) (hb_lt : evalSat b < p256) :
    Limbs64 5 (p256AddMulLimb5 acc ai b) ∧
    evalSat (p256AddMulLimb5 acc ai b) = evalSat acc + ai * evalSat b := by
  obtain ⟨acc0, acc1, acc2, acc3, acc4, rfl, h0, h1, h2, h3, h4⟩ := limbs64_5_unpack hacc
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [p256AddMulLimb5, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have ⟨hrow_limbs, hrow_eq⟩ := mulRowAcc4_spec hb0 hb1 hb2 hb3 hai h0 h1 h2 h3
  obtain ⟨v0, q1, q2, q3, hc, hrow_def, hv0, hq1, hq2, hq3, hhc⟩ := limbs64_5_unpack hrow_limbs
  rw [hrow_def] at hrow_eq ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rcases htop : addCarry64 0 acc4 hc with ⟨v4, vc⟩
  obtain ⟨hv4, hvc_le, htop_eq⟩ := addCarry64_eq_le htop (Nat.zero_le 1) h4 hhc
  dsimp only
  have hlimbs : Limbs64 5 [v0, q1, q2, q3, v4] := by
    refine ⟨rfl, ?_⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hlimbs, ?_⟩
  have hrhs_lt320 : evalSat [acc0, acc1, acc2, acc3, acc4] + ai * evalSat [b0, b1, b2, b3] <
      2 ^ 64 * 2 ^ 256 := by
    have hcap : 2 * p256 + (2 ^ 64 - 1) * p256 ≤ 2 ^ 64 * 2 ^ 256 := by decide
    have hmul_b : ai * evalSat [b0, b1, b2, b3] ≤ (2 ^ 64 - 1) * p256 :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_of_lt hb_lt)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hacc_lt hmul_b) hcap
  have halg : evalSat [v0, q1, q2, q3, v4] + (2 ^ 64 * 2 ^ 256) * vc =
      evalSat [acc0, acc1, acc2, acc3, acc4] + ai * evalSat [b0, b1, b2, b3] := by
    rw [evalSat5_def, evalSat4_def acc0] at hrow_eq
    rw [evalSat5_def, evalSat5_def, ← B4_eq]
    exact addMul5_alg hrow_eq htop_eq
  exact drop_carry_lt halg hrhs_lt320

/-- Correctness of `4`-step word-by-word P-256 Montgomery multiplication `p256_wbw_mul`. -/
theorem p256_wbw_mul_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (hb_lt : evalSat b < p256) :
    Limbs64 4 (p256_wbw_mul a b) ∧
    (2 ^ 256 * evalSat (p256_wbw_mul a b)) % p256 = (evalSat a * evalSat b) % p256 ∧
    evalSat (p256_wbw_mul a b) < p256 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [p256_wbw_mul, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hacc0_limbs : Limbs64 5 [0, 0, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hacc0_eq : evalSat [0, 0, 0, 0, 0] = 0 := by decide
  have hacc0_lt : evalSat [0, 0, 0, 0, 0] < 2 * p256 := by decide
  have limb0_lt : ∀ {v : List Nat}, Limbs64 5 v → limb v 0 < 2 ^ 64 := by
    intro v hv
    obtain ⟨v0, v1, v2, v3, v4, rfl, hv0, _⟩ := limbs64_5_unpack hv
    exact hv0
  -- Step 0
  have ⟨hm0_l, hm0_eq⟩ := p256AddMulLimb5_spec hacc0_limbs hacc0_lt ha0 hb hb_lt
  have ⟨h1_l, h1_eq, h1_lt⟩ := p256MontStep5_spec hm0_l
    (by rw [hm0_eq]; exact wbw_combined_bound hacc0_lt ha0 hb_lt (limb0_lt hm0_l) (by decide))
  -- Step 1
  have ⟨hm1_l, hm1_eq⟩ := p256AddMulLimb5_spec h1_l h1_lt ha1 hb hb_lt
  have ⟨h2_l, h2_eq, h2_lt⟩ := p256MontStep5_spec hm1_l
    (by rw [hm1_eq]; exact wbw_combined_bound h1_lt ha1 hb_lt (limb0_lt hm1_l) (by decide))
  -- Step 2
  have ⟨hm2_l, hm2_eq⟩ := p256AddMulLimb5_spec h2_l h2_lt ha2 hb hb_lt
  have ⟨h3_l, h3_eq, h3_lt⟩ := p256MontStep5_spec hm2_l
    (by rw [hm2_eq]; exact wbw_combined_bound h2_lt ha2 hb_lt (limb0_lt hm2_l) (by decide))
  -- Step 3
  have ⟨hm3_l, hm3_eq⟩ := p256AddMulLimb5_spec h3_l h3_lt ha3 hb hb_lt
  have ⟨h4_l, h4_eq, h4_lt⟩ := p256MontStep5_spec hm3_l
    (by rw [hm3_eq]; exact wbw_combined_bound h3_lt ha3 hb_lt (limb0_lt hm3_l) (by decide))
  -- Final condSub5
  have ⟨hout_l, hout_mod, hout_lt⟩ := p256CondSub5_spec h4_l h4_lt
  refine ⟨hout_l, ?_, hout_lt⟩
  rw [hout_mod, mul_mod_idemp_r]
  rw [hacc0_eq, Nat.zero_add] at hm0_eq
  rw [hm0_eq] at h1_eq
  rw [hm1_eq] at h2_eq
  rw [hm2_eq] at h3_eq
  rw [hm3_eq] at h4_eq
  let u0 := p256AddMulLimb5 [0, 0, 0, 0, 0] a0 b
  let acc1 := p256MontStep5 u0
  let u1 := p256AddMulLimb5 acc1 a1 b
  let acc2 := p256MontStep5 u1
  let u2 := p256AddMulLimb5 acc2 a2 b
  let acc3 := p256MontStep5 u2
  let u3 := p256AddMulLimb5 acc3 a3 b
  let acc4 := p256MontStep5 u3
  have hcomb :
      2 ^ 256 * evalSat acc4 =
      evalSat [a0, a1, a2, a3] * evalSat b +
        p256 * (limb u0 0 + 2 ^ 64 * (limb u1 0 + 2 ^ 64 * (limb u2 0 + 2 ^ 64 * limb u3 0))) := by
    rw [← B4_eq, evalSat4_def]
    exact wbw4_chain_alg h1_eq h2_eq h3_eq h4_eq
  change (2 ^ 256 * evalSat acc4) % p256 = _
  rw [hcomb, Nat.add_mul_mod_self_left]

/-- Headline theorem: `p256_to_mont` maps any `Limbs64 4` input to `(2^256 * a) mod p256 < p256`. -/
theorem p256_to_mont_correct {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (p256_to_mont a) ∧
    evalSat (p256_to_mont a) = (2 ^ 256 * evalSat a) % p256 ∧
    evalSat (p256_to_mont a) < p256 := by
  dsimp only [p256_to_mont]
  have ⟨hl, hmont, hlt⟩ := p256_wbw_mul_correct ha limbs64_p256R2Limbs p256R2_lt_p256
  rw [evalSat_p256R2Limbs, mul_mod_idemp_r] at hmont
  have heval := cancel_p256_mont hmont hlt
  have hrhs : ((evalSat a * (2 ^ 256 * 2 ^ 256)) * p256RInv) % p256 =
      (2 ^ 256 * evalSat a) % p256 := by
    have hassoc :
        (evalSat a * (2 ^ 256 * 2 ^ 256)) * p256RInv =
        (2 ^ 256 * p256RInv) * (2 ^ 256 * evalSat a) := by
      generalize evalSat a = A
      generalize (2 : Nat) ^ 256 = R
      generalize p256RInv = I
      clear ha hl hmont hlt heval
      grind
    rw [hassoc, ← mul_mod_idemp_l (2 ^ 256 * p256RInv), p256_mul_rInv_mod, Nat.one_mul]
  exact ⟨hl, heval.trans hrhs, hlt⟩

/-- Round-trip theorem: `p256_from_mont (p256_to_mont a) = a` for canonical `< p256` inputs. -/
theorem p256_from_to_mont_roundtrip {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    p256_from_mont (p256_to_mont a) = a := by
  have ⟨hto_l, hto_eq, _⟩ := p256_to_mont_correct ha
  have ⟨hfr_l, _, hfr_eq, _⟩ := p256_from_mont_correct hto_l
  have hval : evalSat (p256_from_mont (p256_to_mont a)) = evalSat a := by
    rw [hfr_eq, hto_eq, mul_mod_idemp_l, Nat.mul_right_comm,
      ← mul_mod_idemp_l (2 ^ 256 * p256RInv), p256_mul_rInv_mod, Nat.one_mul]
    exact Nat.mod_eq_of_lt ha_lt
  exact eq_of_limbs64_evalSat_eq hfr_l ha hval

/-- Round-trip theorem: `p256_to_mont (p256_from_mont a) = a` for canonical `< p256` inputs. -/
theorem p256_to_from_mont_roundtrip {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    p256_to_mont (p256_from_mont a) = a := by
  have ⟨hfr_l, hfr_mont, _, _⟩ := p256_from_mont_correct ha
  have ⟨hto_l, hto_eq, _⟩ := p256_to_mont_correct hfr_l
  have hval : evalSat (p256_to_mont (p256_from_mont a)) = evalSat a := by
    rw [hto_eq, hfr_mont]
    exact Nat.mod_eq_of_lt ha_lt
  exact eq_of_limbs64_evalSat_eq hto_l ha hval

/-- Bridge theorem to `PR-FC-2`'s `P256ADX.p256Mul`: any `montMul` satisfying `P256ADX.eval_mul`
computes the exact same canonical limbs as `p256_to_mont a` when called on `p256R2Limbs`. -/
theorem p256_to_mont_eq_of_mul_spec
    (montMul : List Nat → List Nat → List Nat)
    (hmul : ∀ x y, Limbs64 4 x → Limbs64 4 y → evalSat y < p256 →
      (2 ^ 256 * evalSat (montMul x y)) % p256 = (evalSat x * evalSat y) % p256 ∧
      Limbs64 4 (montMul x y) ∧ (evalSat x < p256 → evalSat (montMul x y) < p256))
    {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    montMul a p256R2Limbs = p256_to_mont a := by
  have ⟨hm_mod, hm_limbs, hm_lt_fn⟩ := hmul a p256R2Limbs ha limbs64_p256R2Limbs p256R2_lt_p256
  have hm_lt := hm_lt_fn ha_lt
  have ⟨hto_limbs, _, hto_lt⟩ := p256_to_mont_correct ha
  have ⟨_, hwbw_mod, _⟩ := p256_wbw_mul_correct ha limbs64_p256R2Limbs p256R2_lt_p256
  change Limbs64 4 (p256_wbw_mul a p256R2Limbs) at hto_limbs
  change evalSat (p256_wbw_mul a p256R2Limbs) < p256 at hto_lt
  have heq_val : evalSat (montMul a p256R2Limbs) = evalSat (p256_wbw_mul a p256R2Limbs) :=
    (cancel_p256_mont hm_mod hm_lt).trans (cancel_p256_mont hwbw_mod hto_lt).symm
  exact eq_of_limbs64_evalSat_eq hm_limbs hto_limbs heq_val

/-- Bridge theorem to `PR-FC-2`'s `P256ADX.p256Mul`: any `montMul` satisfying `P256ADX.eval_mul`
computes the exact same canonical limbs as `p256_from_mont a` when called on `p256OneLimbs`. -/
theorem p256_from_mont_eq_of_mul_spec
    (montMul : List Nat → List Nat → List Nat)
    (hmul : ∀ x y, Limbs64 4 x → Limbs64 4 y → evalSat y < p256 →
      (2 ^ 256 * evalSat (montMul x y)) % p256 = (evalSat x * evalSat y) % p256 ∧
      Limbs64 4 (montMul x y) ∧ (evalSat x < p256 → evalSat (montMul x y) < p256))
    {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    montMul a p256OneLimbs = p256_from_mont a := by
  have hone_lt : evalSat p256OneLimbs < p256 := by rw [evalSat_p256OneLimbs]; decide
  have ⟨hm_mod, hm_limbs, hm_lt_fn⟩ := hmul a p256OneLimbs ha limbs64_p256OneLimbs hone_lt
  have hm_lt := hm_lt_fn ha_lt
  rw [evalSat_p256OneLimbs, Nat.mul_one] at hm_mod
  have ⟨hfr_limbs, hfr_mod, _, hfr_lt⟩ := p256_from_mont_correct ha
  have heq_val : evalSat (montMul a p256OneLimbs) = evalSat (p256_from_mont a) :=
    (cancel_p256_mont hm_mod hm_lt).trans (cancel_p256_mont hfr_mod hfr_lt).symm
  exact eq_of_limbs64_evalSat_eq hm_limbs hfr_limbs heq_val

end
end LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
