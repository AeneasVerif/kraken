module

public import LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
import LeanQbe.T.Logic.LimbGrindSyntax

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
open LeanQbe.T.LimbGrind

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

@[local fc_limb] private theorem evalSat_eq_evalRadix (xs : List Nat) :
    evalSat xs = evalRadix (2 ^ 64) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [evalSat, evalRadix, ih]

attribute [local fc_limb base] p256 p256R p256RInv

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

theorem limbs64_p256Limbs : Limbs64 4 p256Limbs := by c0_limb
theorem limbs64_p256OneLimbs : Limbs64 4 p256OneLimbs := by c0_limb
theorem limbs64_p256MontOneLimbs : Limbs64 4 p256MontOneLimbs := by c0_limb
theorem limbs64_p256R2Limbs : Limbs64 4 p256R2Limbs := by c0_limb

/-! ## `p256CondSub5`, `p256_add`, `p256_sub`, `p256_opp` Correctness (`<= std3`) -/

theorem p256CondSub5_spec {u : List Nat} (hu : Limbs64 5 u) (hlt2 : evalSat u < 2 * p256) :
    Limbs64 4 (p256CondSub5 u) ∧
    evalSat (p256CondSub5 u) = evalSat u % p256 ∧
    evalSat (p256CondSub5 u) < p256 := by
  obtain ⟨u0, u1, u2, u3, u4, rfl, hu0, hu1, hu2, hu3, hu4⟩ := limbs64_5_unpack hu
  dsimp only [p256CondSub5, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hu_lo_limbs : Limbs64 4 [u0, u1, u2, u3] := by c0_limb
  rcases hsub : sub4 [u0, u1, u2, u3] p256Limbs with ⟨d, w3⟩
  have hs := sub4_spec hu_lo_limbs limbs64_p256Limbs
  rw [hsub, evalSat_p256Limbs] at hs
  rcases hs with ⟨hd_limbs, hw3_le, hd_eq, _⟩
  rcases hsb4 : subBorrow64 w3 u4 0 with ⟨d4, w4⟩
  obtain ⟨hd4_lt, hw4_le, hd4_eq⟩ := subBorrow64_eq hsb4 hw3_le hu4 (by decide : 0 < 2 ^ 64)
  dsimp only at hd_limbs hw3_le hd_eq ⊢
  rw [select4_eq w4 hd_limbs hu_lo_limbs]
  have hu_split : evalSat [u0, u1, u2, u3, u4] = evalSat [u0, u1, u2, u3] + 2 ^ 256 * u4 := by
    c0_limb
  have ⟨hmod, hlt⟩ := condSub_ext_spec (evalSat_lt_pow hd_limbs) p256_lt_pow256 hlt2 hu_split
    hd_eq hd4_eq hd4_lt hw3_le hw4_le
  by_cases hw4_0 : w4 = 0 <;> simp only [hw4_0, ↓reduceIte] at hmod hlt ⊢
  · exact ⟨hd_limbs, hmod, hlt⟩
  · exact ⟨hu_lo_limbs, hmod, hlt⟩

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
  have hc_lt : c < 2 ^ 64 := by omega
  have hu5 : Limbs64 5 [s0, s1, s2, s3, c] := by c0_limb
  have hu5_eq : evalSat [s0, s1, s2, s3, c] = evalSat a + evalSat b := by c0_limb
  have hsum_lt2p : evalSat [s0, s1, s2, s3, c] < 2 * p256 := by rw [hu5_eq]; c0_limb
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
  rcases hd_spec with ⟨hd_limbs, hbw_le, hd_eq, _⟩
  dsimp only at hd_limbs hbw_le hd_eq
  rcases h_add : add4 d p256Limbs with ⟨s, c⟩
  have hs_spec := add4_spec hd_limbs limbs64_p256Limbs
  rw [h_add, evalSat_p256Limbs] at hs_spec
  rcases hs_spec with ⟨hs_limbs, hc_le, hs_eq⟩
  dsimp only at hs_limbs hc_le hs_eq ⊢
  rw [select4_eq bw hd_limbs hs_limbs]
  have ⟨hv, hi, hlt⟩ := modSub_select_spec ha_lt hb_lt (evalSat_lt_pow hd_limbs)
    (evalSat_lt_pow hs_limbs) hbw_le hc_le hd_eq hs_eq
  by_cases h0 : bw = 0 <;> simp only [h0, ↓reduceIte] at hv hi hlt ⊢
  · exact ⟨hd_limbs, hv, hi, hlt⟩
  · exact ⟨hs_limbs, hv, hi, hlt⟩

/-- Headline theorem: constant-time P-256 negation `p256_opp` (`< p256` canonical output). -/
theorem p256_opp_correct {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p256) :
    Limbs64 4 (p256_opp a) ∧
    evalSat (p256_opp a) = (p256 - evalSat a) % p256 ∧
    (evalSat (p256_opp a) : Int) = (-(evalSat a : Int)) % (p256 : Int) ∧
    evalSat (p256_opp a) < p256 := by
  dsimp only [p256_opp]
  have hz : Limbs64 4 [0, 0, 0, 0] := by c0_limb
  have hev0 : evalSat [0, 0, 0, 0] = 0 := by decide
  have ⟨hl, hv, hi, hlt⟩ := p256_sub_correct hz ha (by rw [hev0]; exact p256_pos) ha_lt
  rw [hev0] at hv hi
  exact ⟨hl, modOpp_of_sub_zero ha_lt hv, by simpa using hi, hlt⟩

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
  have hz : Limbs64 4 [0, 0, 0, 0] := by c0_limb
  rw [select4_eq _ hz hd_limbs]
  by_cases hnz : (BitVec.ofNat 64 a0 ||| BitVec.ofNat 64 a1 |||
      BitVec.ofNat 64 a2 ||| BitVec.ofNat 64 a3).toNat = 0
  · simp only [hnz, ↓reduceIte]
    have hbv0 : (BitVec.ofNat 64 a0 ||| BitVec.ofNat 64 a1 |||
        BitVec.ofNat 64 a2 ||| BitVec.ofNat 64 a3) = 0#64 := BitVec.eq_of_toNat_eq hnz
    simp only [bv_or_eq_zero] at hbv0
    have e0 := bv_ofNat_eq_zero_of_lt ha0 hbv0.1.1.1
    have e1 := bv_ofNat_eq_zero_of_lt ha1 hbv0.1.1.2
    have e2 := bv_ofNat_eq_zero_of_lt ha2 hbv0.1.2
    have e3 := bv_ofNat_eq_zero_of_lt ha3 hbv0.2
    subst e0 e1 e2 e3
    have hev0 : evalSat [0, 0, 0, 0] = 0 := by decide
    rw [hev0, Nat.sub_zero, Nat.mod_self] at hopp_val
    exact eq_of_limbs64_evalSat_eq hz hopp_limbs (hev0.trans hopp_val.symm)
  · simp only [hnz, ↓reduceIte]
    have hpos : 0 < evalSat [a0, a1, a2, a3] := by
      rcases Nat.eq_zero_or_pos (evalSat [a0, a1, a2, a3]) with h0 | hpos
      · rw [evalSat_eq_evalRadix, evalRadix_eq_zero_iff (by decide)] at h0
        have e0 := h0 a0 (by simp); have e1 := h0 a1 (by simp)
        have e2 := h0 a2 (by simp); have e3 := h0 a3 (by simp)
        subst e0 e1 e2 e3
        exact absurd (rfl : (0#64 ||| 0#64 ||| 0#64 ||| 0#64).toNat = 0) hnz
      · exact hpos
    have hbw0 : bw = 0 := hbw_iff.mpr (Nat.le_of_lt ha_lt)
    rw [hbw0, Nat.zero_mul, Nat.add_zero] at hd_eq
    have hd_val : evalSat d = (p256 - evalSat [a0, a1, a2, a3]) % p256 := by
      have hD : evalSat d = p256 - evalSat [a0, a1, a2, a3] := by c0_limb
      rw [hD, Nat.mod_eq_of_lt (by c0_limb)]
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
    (by decide : 0xffffffffffffffff < 2 ^ 64) (by decide : 0x00000000ffffffff < 2 ^ 64)
    (by decide : 0x0000000000000000 < 2 ^ 64) (by decide : 0xffffffff00000001 < 2 ^ 64)
    hu0 hu0 hu1 hu2 hu3
  change evalSat _ = evalSat p256Limbs * u0 + _ at hrow_eq
  rw [evalSat_p256Limbs] at hrow_eq
  obtain ⟨z0, q1, q2, q3, hc, hrow_def, hz0, hq1, hq2, hq3, hhc⟩ := limbs64_5_unpack hrow_limbs
  rw [hrow_def] at hrow_eq ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rcases htop : addCarry64 0 u4 hc with ⟨r3, r4⟩
  obtain ⟨hr3, hr4_le, htop_eq⟩ := addCarry64_eq_le htop (Nat.zero_le 1) hu4 hhc
  dsimp only
  have hr4_lt : r4 < 2 ^ 64 := Nat.lt_of_le_of_lt hr4_le (by decide : 1 < 2 ^ 64)
  have hlimbs : Limbs64 5 [q1, q2, q3, r3, r4] := by c0_limb
  have hz0_zero : z0 = 0 := by
    have hmod_lhs : (evalSat [z0, q1, q2, q3, hc]) % 2 ^ 64 = z0 := by
      rw [evalSat_eq_evalRadix]; exact evalRadix_mod_base _ hz0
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
    rw [hz0_zero] at hrow_eq; c0_limb
  have hlt2p : evalSat [q1, q2, q3, r3, r4] < 2 * p256 := by
    rw [← halg] at hu_bound; exact Nat.lt_of_mul_lt_mul_left hu_bound
  exact ⟨hlimbs, halg, hlt2p⟩

/-- Headline theorem: `p256_from_mont` maps any `Limbs64 4` input to canonical `< p256` output. -/
theorem p256_from_mont_correct {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (p256_from_mont a) ∧
    (2 ^ 256 * evalSat (p256_from_mont a)) % p256 = evalSat a % p256 ∧
    evalSat (p256_from_mont a) = (evalSat a * p256RInv) % p256 ∧
    evalSat (p256_from_mont a) < p256 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [p256_from_mont, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hs0_limbs : Limbs64 5 [a0, a1, a2, a3, 0] := by c0_limb
  have hs0_eq : evalSat [a0, a1, a2, a3, 0] = evalSat [a0, a1, a2, a3] := by c0_limb
  have hs0_lt : evalSat [a0, a1, a2, a3, 0] < 2 * p256 := by
    rw [hs0_eq]; exact Nat.lt_trans (evalSat_lt_pow ha) pow256_lt_two_p256
  have limb0_lt : ∀ {v : List Nat}, Limbs64 5 v → limb v 0 < 2 ^ 64 := fun hv => by
    obtain ⟨v0, _, _, _, _, rfl, hv0, _⟩ := limbs64_5_unpack hv; exact hv0
  have ⟨hs1_limbs, hs1_eq, hs1_lt⟩ := p256MontStep5_spec hs0_limbs
    (mont_step_bound hs0_lt (limb0_lt hs0_limbs) (by decide))
  have ⟨hs2_limbs, hs2_eq, hs2_lt⟩ := p256MontStep5_spec hs1_limbs
    (mont_step_bound hs1_lt (limb0_lt hs1_limbs) (by decide))
  have ⟨hs3_limbs, hs3_eq, hs3_lt⟩ := p256MontStep5_spec hs2_limbs
    (mont_step_bound hs2_lt (limb0_lt hs2_limbs) (by decide))
  have ⟨hs4_limbs, hs4_eq, hs4_lt⟩ := p256MontStep5_spec hs3_limbs
    (mont_step_bound hs3_lt (limb0_lt hs3_limbs) (by decide))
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
    rw [← hs0_eq]; c0_limb
  have hmont_mod :
      (2 ^ 256 * evalSat (p256_from_mont [a0, a1, a2, a3])) % p256 =
      evalSat [a0, a1, a2, a3] % p256 := by
    change (2 ^ 256 * evalSat
      (p256CondSub5 (p256MontStep5 (p256MontStep5
        (p256MontStep5 (p256MontStep5 [a0, a1, a2, a3, 0])))))) % p256 = _
    rw [hout_mod, mul_mod_idemp_r, h4steps, Nat.add_mul_mod_self_left]
  exact ⟨hout_limbs, hmont_mod, mont_cancel_mod hmont_mod p256_mul_rInv_mod hout_lt, hout_lt⟩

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
  obtain ⟨hv4, _, htop_eq⟩ := addCarry64_eq_le htop (Nat.zero_le 1) h4 hhc
  dsimp only
  refine ⟨by c0_limb, ?_⟩
  have hrhs_lt320 : evalSat [acc0, acc1, acc2, acc3, acc4] + ai * evalSat [b0, b1, b2, b3] <
      2 ^ 64 * 2 ^ 256 := by
    have hcap : 2 * p256 + (2 ^ 64 - 1) * p256 ≤ 2 ^ 64 * 2 ^ 256 := by decide
    have hmul_b : ai * evalSat [b0, b1, b2, b3] ≤ (2 ^ 64 - 1) * p256 :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_of_lt hb_lt)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hacc_lt hmul_b) hcap
  have halg : evalSat [v0, q1, q2, q3, v4] + (2 ^ 64 * 2 ^ 256) * vc =
      evalSat [acc0, acc1, acc2, acc3, acc4] + ai * evalSat [b0, b1, b2, b3] := by c0_limb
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
  have hacc0_limbs : Limbs64 5 [0, 0, 0, 0, 0] := by c0_limb
  have hacc0_eq : evalSat [0, 0, 0, 0, 0] = 0 := by decide
  have hacc0_lt : evalSat [0, 0, 0, 0, 0] < 2 * p256 := by decide
  have limb0_lt : ∀ {v : List Nat}, Limbs64 5 v → limb v 0 < 2 ^ 64 := fun hv => by
    obtain ⟨v0, _, _, _, _, rfl, hv0, _⟩ := limbs64_5_unpack hv; exact hv0
  have ⟨hm0_l, hm0_eq⟩ := p256AddMulLimb5_spec hacc0_limbs hacc0_lt ha0 hb hb_lt
  have ⟨h1_l, h1_eq, h1_lt⟩ := p256MontStep5_spec hm0_l
    (by rw [hm0_eq]; exact wbw_combined_bound hacc0_lt ha0 hb_lt (limb0_lt hm0_l) (by decide))
  have ⟨hm1_l, hm1_eq⟩ := p256AddMulLimb5_spec h1_l h1_lt ha1 hb hb_lt
  have ⟨h2_l, h2_eq, h2_lt⟩ := p256MontStep5_spec hm1_l
    (by rw [hm1_eq]; exact wbw_combined_bound h1_lt ha1 hb_lt (limb0_lt hm1_l) (by decide))
  have ⟨hm2_l, hm2_eq⟩ := p256AddMulLimb5_spec h2_l h2_lt ha2 hb hb_lt
  have ⟨h3_l, h3_eq, h3_lt⟩ := p256MontStep5_spec hm2_l
    (by rw [hm2_eq]; exact wbw_combined_bound h2_lt ha2 hb_lt (limb0_lt hm2_l) (by decide))
  have ⟨hm3_l, hm3_eq⟩ := p256AddMulLimb5_spec h3_l h3_lt ha3 hb hb_lt
  have ⟨h4_l, h4_eq, h4_lt⟩ := p256MontStep5_spec hm3_l
    (by rw [hm3_eq]; exact wbw_combined_bound h3_lt ha3 hb_lt (limb0_lt hm3_l) (by decide))
  have ⟨hout_l, hout_mod, hout_lt⟩ := p256CondSub5_spec h4_l h4_lt
  refine ⟨hout_l, ?_, hout_lt⟩
  rw [hout_mod, mul_mod_idemp_r]
  rw [hacc0_eq, Nat.zero_add] at hm0_eq
  rw [hm0_eq] at h1_eq; rw [hm1_eq] at h2_eq; rw [hm2_eq] at h3_eq; rw [hm3_eq] at h4_eq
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
    c0_limb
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
  have heval := mont_cancel_mod hmont p256_mul_rInv_mod hlt
  have hrhs : ((evalSat a * (2 ^ 256 * 2 ^ 256)) * p256RInv) % p256 =
      (2 ^ 256 * evalSat a) % p256 := by
    have hassoc : (evalSat a * (2 ^ 256 * 2 ^ 256)) * p256RInv =
        (2 ^ 256 * p256RInv) * (2 ^ 256 * evalSat a) := by c0_limb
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
    (mont_cancel_mod hm_mod p256_mul_rInv_mod hm_lt).trans
      (mont_cancel_mod hwbw_mod p256_mul_rInv_mod hto_lt).symm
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
    (mont_cancel_mod hm_mod p256_mul_rInv_mod hm_lt).trans
      (mont_cancel_mod hfr_mod p256_mul_rInv_mod hfr_lt).symm
  exact eq_of_limbs64_evalSat_eq hm_limbs hfr_limbs heq_val

end
end LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
