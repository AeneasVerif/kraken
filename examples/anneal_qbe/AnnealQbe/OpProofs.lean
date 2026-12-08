module

public import AnnealQbe.ValRel
public import LeanQbe.T.Ops
meta import LeanQbe.T.Native.Std3Guard

/-!
# Bitvector & Integer Operator Soundness (`AnnealQbe.OpProofs`)

Exact semantic equivalence lemmas connecting Anneal's `Trusted.MirSemantics.Ops`
(`decodeScalar`, `truncateBits`, `truncateScalar`, `evalBinOp`, `evalArithOp`, `evalShiftOp`,
`evalUnOp`, `evalIntToIntCast`) to `LeanQbe.T.OpCode.wp` across widths `n ∈ {8, 16, 32, 64}`
(strictly `<= std3`, zero `bv_decide`/`native_decide`, zero Mathlib).
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 0. Core integer / power helpers (zero Mathlib) -/

private theorem two_pow_pos_nat (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by omega)

private theorem two_pow_pos_int (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have := two_pow_pos_nat n
  omega

private theorem two_pow_ne_zero_int (n : Nat) : ((2 ^ n : Nat) : Int) ≠ 0 := by
  have := two_pow_pos_nat n
  omega

private theorem two_pow_dvd_int {m n : Nat} (h : m ≤ n) :
    ((2 ^ m : Nat) : Int) ∣ ((2 ^ n : Nat) : Int) := by
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 h
  exact ⟨(k : Int), by rw [hk, Int.natCast_mul]⟩

private theorem two_pow_le_int {m n : Nat} (h : m ≤ n) :
    ((2 ^ m : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) h
  omega

private theorem natCast_emod_natCast (a b : Nat) :
    (a : Int) % (b : Int) = ((a % b : Nat) : Int) :=
  (Int.natCast_emod a b).symm

private theorem natCast_pow_two (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n :=
  Int.natCast_pow 2 n

private theorem mod_two_pow_128_mod_eq (z : Int) {n : Nat} (h : n ≤ 128) :
    (z % ((2 ^ 128 : Nat) : Int)).toNat % 2 ^ n = (z % ((2 ^ n : Nat) : Int)).toNat := by
  have hdiv : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 128 : Nat) : Int) := two_pow_dvd_int h
  have hmod : (z % ((2 ^ 128 : Nat) : Int)) % ((2 ^ n : Nat) : Int) =
      z % ((2 ^ n : Nat) : Int) := Int.emod_emod_of_dvd z hdiv
  have hnn128 : 0 ≤ z % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg z (two_pow_ne_zero_int 128)
  have hnnN : 0 ≤ z % ((2 ^ n : Nat) : Int) := Int.emod_nonneg z (two_pow_ne_zero_int n)
  have hcoe : (((z % ((2 ^ 128 : Nat) : Int)).toNat % 2 ^ n : Nat) : Int) =
      z % ((2 ^ n : Nat) : Int) := by
    rw [← natCast_emod_natCast, Int.ofNat_toNat, Int.max_eq_left hnn128, hmod]
  omega

/-! ## 1. Low-level Anneal `Int`/`BitVec` helper bridges -/

public theorem intEmod_eq_emod (a : Int) {m : Nat} (hm : 0 < m) :
    intEmod a (Int.ofNat m) = a % (m : Int) := by
  cases a with
  | ofNat k =>
    change ((k % m : Nat) : Int) = (k : Int) % (m : Int)
    exact (natCast_emod_natCast k m).symm
  | negSucc k =>
    change Int.subNatNat m (Nat.succ (k % m)) = Int.negSucc k % (m : Int)
    have hlt : k % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt k hm)
    rw [Int.subNatNat_eq_coe, Int.negSucc_emod _ (by omega : (0 : Int) < (m : Int)),
      natCast_emod_natCast]
    omega

public theorem intEmod_toNat_eq (a : Int) {m : Nat} (hm : 0 < m) :
    (intEmod a (Int.ofNat m)).toNat = (a % (m : Int)).toNat := by
  rw [intEmod_eq_emod a hm]

public theorem bvToInt_eq_toInt {n : Nat} (x : BitVec n) : bvToInt x = x.toInt := by
  unfold bvToInt BitVec.toInt
  rfl

public theorem bvOfInt_eq_ofInt (n : Nat) (i : Int) : bvOfInt n i = BitVec.ofInt n i := by
  unfold bvOfInt
  have hpos : 0 < 2 ^ n := two_pow_pos_nat n
  have hpow : Nat.pow 2 n = 2 ^ n := rfl
  rw [hpow, intEmod_toNat_eq i hpos]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hnn : 0 ≤ i % ((2 ^ n : Nat) : Int) := Int.emod_nonneg i (two_pow_ne_zero_int n)
  have hlt : i % ((2 ^ n : Nat) : Int) < ((2 ^ n : Nat) : Int) :=
    Int.emod_lt_of_pos i (two_pow_pos_int n)
  have hltN : (i % ((2 ^ n : Nat) : Int)).toNat < 2 ^ n := by omega
  rw [Nat.mod_eq_of_lt hltN]

public theorem truncateBits_toNat {w : IntWidth} {n : Nat} (hn : w.bitWidth = n) (h64 : n ≤ 64)
    (hpos : 0 < n) (x : BitVec 128) :
    (truncateBits w x).toNat = x.toNat % 2 ^ n := by
  unfold truncateBits bvZeroExtend bvExtractLsb bvExtractLsb'
  rw [hn]
  have hsr : Nat.shiftRight x.toNat 0 = x.toNat := rfl
  rw [hsr]
  simp only [Nat.sub_zero, Nat.sub_add_cancel hpos, BitVec.toNat_ofNat]
  have hpow : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow)

public theorem truncateBits_eq_ofNat {w : IntWidth} {n : Nat} (hn : w.bitWidth = n) (h64 : n ≤ 64)
    (hpos : 0 < n) (x : BitVec 128) :
    truncateBits w x = BitVec.ofNat 128 (x.toNat % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateBits_toNat hn h64 hpos, BitVec.toNat_ofNat]
  have hpow : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow)).symm

public theorem scalarVal_wf_toNat_lt {sv : ScalarVal} {n : Nat}
    (hn : sv.width.bitWidth = n) (h64 : n ≤ 64) (hpos : 0 < n) (hwf : sv.wf = true) :
    sv.bits.toNat < 2 ^ n := by
  unfold ScalarVal.wf at hwf
  have heq : truncateBits sv.width sv.bits = sv.bits := beq_iff_eq.mp hwf
  have htn := congrArg BitVec.toNat heq
  rw [truncateBits_toNat hn h64 hpos] at htn
  rw [← htn]
  exact Nat.mod_lt _ (two_pow_pos_nat n)

public theorem signExtendBits_eq_toInt {w : IntWidth} {n : Nat} (hn : w.bitWidth = n)
    (h64 : n ≤ 64) (hpos : 0 < n) (x : BitVec 128) :
    signExtendBits w x = (BitVec.ofNat n x.toNat).toInt := by
  unfold signExtendBits bvSignExtend bvExtractLsb bvExtractLsb'
  rw [bvToInt_eq_toInt, bvOfInt_eq_ofInt, hn]
  have hsr : Nat.shiftRight x.toNat 0 = x.toNat := rfl
  rw [hsr]
  have heq : n - 1 - 0 + 1 = n := by omega
  have hlo : bvToInt (BitVec.ofNat (n - 1 - 0 + 1) x.toNat) = (BitVec.ofNat n x.toNat).toInt := by
    rw [bvToInt_eq_toInt, heq]
  rw [hlo, BitVec.toInt_ofInt]
  have h1 : -(2 ^ (n - 1) : Int) ≤ (BitVec.ofNat n x.toNat).toInt := BitVec.le_toInt _
  have h2 : (BitVec.ofNat n x.toNat).toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hpow : ((2 ^ (n - 1) : Nat) : Int) ≤ ((2 ^ 127 : Nat) : Int) := two_pow_le_int (by omega)
  rw [natCast_pow_two, natCast_pow_two] at hpow
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

public theorem decodeScalar_unsigned {sv : ScalarVal} {n : Nat} (hn : sv.width.bitWidth = n)
    (h64 : n ≤ 64) (hpos : 0 < n) (hs : sv.signed = false) :
    decodeScalar sv = ((BitVec.ofNat n sv.bits.toNat).toNat : Int) := by
  unfold decodeScalar
  rw [hs]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, truncateBits_toNat hn h64 hpos]
  rfl

public theorem decodeScalar_signed {sv : ScalarVal} {n : Nat} (hn : sv.width.bitWidth = n)
    (h64 : n ≤ 64) (hpos : 0 < n) (hs : sv.signed = true) :
    decodeScalar sv = (BitVec.ofNat n sv.bits.toNat).toInt := by
  unfold decodeScalar
  rw [hs]
  simp only [↓reduceIte]
  rw [signExtendBits_eq_toInt hn h64 hpos, truncateBits_toNat hn h64 hpos]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## 2. `truncateScalar` characterization for widths `n ≤ 64` -/

public theorem truncateScalar_ok_spec {w : IntWidth} {s : Bool} {n : Nat} {z : Int}
    {res : ScalarVal} {lossy : Bool}
    (hn : w.bitWidth = n) (h64 : n ≤ 64) (hpos : 0 < n)
    (htr : truncateScalar w s z = .ok (res, lossy)) :
    res.width = w ∧ res.signed = s ∧ res.wf = true ∧
    BitVec.ofNat n res.bits.toNat = BitVec.ofInt n z ∧
    (s = false → 0 ≤ z → z < (2 ^ 128 : Int) →
      lossy = decide (z < 0 ∨ (2 ^ n : Int) ≤ z)) ∧
    (s = true → -(2 ^ 127 : Int) ≤ z → z < (2 ^ 127 : Int) →
      lossy = decide (z < -(2 ^ (n - 1) : Int) ∨ (2 ^ (n - 1) : Int) ≤ z)) := by
  unfold truncateScalar at htr
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, fun h => by cases h⟩
    · unfold ScalarVal.wf
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_toNat_eq
      rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos, Nat.mod_mod]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, truncateBits_toNat hn h64 hpos, bvOfInt_eq_ofInt,
        BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.mod_mod]
      exact mod_two_pow_128_mod_eq z (by omega)
    · intro _ hlo hhi
      rw [bvOfInt_eq_ofInt]
      have hrawNat : (BitVec.ofInt 128 z).toNat = z.toNat := by
        rw [BitVec.toNat_ofInt]
        have hhi' : z < ((2 ^ 128 : Nat) : Int) := by rw [natCast_pow_two]; exact hhi
        rw [Int.emod_eq_of_lt hlo hhi']
      have htrNat : (truncateBits w (BitVec.ofInt 128 z)).toNat = z.toNat % 2 ^ n := by
        rw [truncateBits_toNat hn h64 hpos, hrawNat]
      by_cases hlt : z < (2 ^ n : Int)
      · have hlt' : z < ((2 ^ n : Nat) : Int) := by rw [natCast_pow_two]; exact hlt
        have hmod : z.toNat % 2 ^ n = z.toNat := Nat.mod_eq_of_lt (by omega)
        have hbeq : (truncateBits w (BitVec.ofInt 128 z) != BitVec.ofInt 128 z) = false := by
          have heq : truncateBits w (BitVec.ofInt 128 z) = BitVec.ofInt 128 z := by
            apply BitVec.eq_of_toNat_eq; rw [htrNat, hrawNat, hmod]
          simp [heq]
        rw [hbeq]
        symm
        exact decide_eq_false (by omega)
      · have hne : truncateBits w (BitVec.ofInt 128 z) ≠ BitVec.ofInt 128 z := by
          intro heq
          have htn := congrArg BitVec.toNat heq
          rw [htrNat, hrawNat] at htn
          have hmlt := Nat.mod_lt z.toNat (two_pow_pos_nat n)
          have hge' : ((2 ^ n : Nat) : Int) ≤ z := by rw [natCast_pow_two]; omega
          omega
        have hbeq : (truncateBits w (BitVec.ofInt 128 z) != BitVec.ofInt 128 z) = true := by
          simp [bne, hne]
        rw [hbeq]
        symm
        exact decide_eq_true (Or.inr (by omega))
  | true =>
    simp only [↓reduceIte] at htr
    split at htr
    · cases htr
    · simp only [Except.ok.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩
      have hwrap : bvToInt (bvOfInt 128 z) = z.bmod (2 ^ 128) := by
        rw [bvToInt_eq_toInt, bvOfInt_eq_ofInt, BitVec.toInt_ofInt]
      refine ⟨rfl, rfl, ?_, ?_, (fun h => by cases h), ?_⟩
      · unfold ScalarVal.wf
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toNat_eq
        rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos, Nat.mod_mod]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, truncateBits_toNat hn h64 hpos, bvOfInt_eq_ofInt,
          hwrap, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.mod_mod, Int.bmod_emod]
        exact mod_two_pow_128_mod_eq z (by omega)
      · intro _ hlo hhi
        have hzeq : bvToInt (bvOfInt 128 z) = z := by
          rw [hwrap]
          exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
        rw [hzeq]
        have hdec : signExtendBits w (truncateBits w (bvOfInt 128 z)) =
            (BitVec.ofInt n z).toInt := by
          rw [signExtendBits_eq_toInt hn h64 hpos, truncateBits_toNat hn h64 hpos, bvOfInt_eq_ofInt]
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.mod_mod]
          exact mod_two_pow_128_mod_eq z (by omega)
        rw [hdec, BitVec.toInt_ofInt]
        have hpow : (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by
          cases n with
          | zero => omega
          | succ k => simp [Int.pow_succ]; omega
        by_cases hin : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · have hb : z.bmod (2 ^ n) = z := by
            apply Int.bmod_eq_of_le_mul_two
            · rw [natCast_pow_two]; omega
            · rw [natCast_pow_two]; omega
          rw [hb]
          have h1 : (z != z) = false := by simp
          rw [h1]
          symm; exact decide_eq_false (by omega)
        · have hne : z.bmod (2 ^ n) ≠ z := by
            intro heq
            have h1 := @Int.le_bmod z (2 ^ n) (two_pow_pos_nat n)
            have h2 := @Int.bmod_lt z (2 ^ n) (two_pow_pos_nat n)
            rw [natCast_pow_two, hpow] at h1 h2
            omega
          have h1 : (z.bmod (2 ^ n) != z) = true := by simp [bne, hne]
          rw [h1]
          symm; exact decide_eq_true (by omega)

/-! ## 3. Signed & unsigned arithmetic / overflow bitvector identities -/

public theorem ofInt_add_nat {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n ((a.toNat : Int) + (b.toNat : Int)) = a + b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_add, ← Int.natCast_add, natCast_emod_natCast]
  rfl

public theorem ofInt_sub_nat {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n ((a.toNat : Int) - (b.toNat : Int)) = a - b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  have h1 : ((a.toNat : Int) - (b.toNat : Int)) + ((2 ^ n : Nat) : Int) =
      ((2 ^ n - b.toNat + a.toNat : Nat) : Int) := by omega
  rw [← Int.add_emod_right ((a.toNat : Int) - (b.toNat : Int)) ((2 ^ n : Nat) : Int), h1,
    natCast_emod_natCast]
  rfl

public theorem ofInt_mul_nat {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n ((a.toNat : Int) * (b.toNat : Int)) = a * b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_mul, ← Int.natCast_mul, natCast_emod_natCast]
  rfl

public theorem ofInt_add_int {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n (a.toInt + b.toInt) = a + b := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

public theorem ofInt_sub_int {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n (a.toInt - b.toInt) = a - b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]

public theorem ofInt_mul_int {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n (a.toInt * b.toInt) = a * b := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

public theorem umulw_hi_ne_zero_iff {n : Nat} (a b : BitVec n) :
    decide (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) ≠ 0#n) =
      decide (((a.toNat : Int) * (b.toNat : Int)) < 0 ∨
        (2 ^ n : Int) ≤ (a.toNat : Int) * (b.toNat : Int)) := by
  have ha := a.isLt; have hb := b.isLt
  have hbound : a.toNat * b.toNat / 2 ^ n < 2 ^ n := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul'' ha hb
  have htn : (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n)).toNat = a.toNat * b.toNat / 2 ^ n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  rw [← Int.natCast_mul, ← natCast_pow_two]
  by_cases hge : 2 ^ n ≤ a.toNat * b.toNat
  · have hpos : 0 < a.toNat * b.toNat / 2 ^ n := Nat.div_pos hge (two_pow_pos_nat n)
    have hne : BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) ≠ 0#n := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [htn, BitVec.toNat_zero] at this; omega
    rw [decide_eq_true hne]
    symm
    exact decide_eq_true (Or.inr (by omega))
  · have hzero : a.toNat * b.toNat / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    have heq : BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) = 0#n := by
      apply BitVec.eq_of_toNat_eq; rw [htn, hzero, BitVec.toNat_zero]
    simp only [heq, ne_eq, not_true_eq_false, decide_false]
    symm
    exact decide_eq_false (by omega)

public theorem signed_add_overflow_iff {n : Nat} (hpos : 0 < n) (a b : BitVec n) :
    ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).slt 0#n =
      decide (a.toInt + b.toInt < -(2 ^ (n - 1) : Int) ∨
        (2 ^ (n - 1) : Int) ≤ a.toInt + b.toInt) := by
  have hslt : ∀ x : BitVec n, x.slt 0#n = x.msb := fun x => by
    rw [BitVec.slt_eq_decide, BitVec.toInt_zero, BitVec.msb_eq_toInt]
  rw [hslt, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  have hma := BitVec.msb_eq_toInt (x := a)
  have hmb := BitVec.msb_eq_toInt (x := b)
  have hmr := BitVec.msb_eq_toInt (x := a + b)
  have ha1 : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hb1 : -(2 ^ (n - 1) : Int) ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hpow : (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by
    cases n with
    | zero => omega
    | succ k => simp [Int.pow_succ]; omega
  have hr : (a + b).toInt = (a.toInt + b.toInt).bmod (2 ^ n) := by
    rw [← ofInt_add_int, BitVec.toInt_ofInt]
  rw [hma, hmb, hmr, hr]
  have hbmEq : ∀ z : Int, -(2 ^ (n - 1) : Int) ≤ z → z < (2 ^ (n - 1) : Int) →
      z.bmod (2 ^ n) = z := fun z h1 h2 =>
    Int.bmod_eq_of_le_mul_two (by rw [natCast_pow_two]; omega) (by rw [natCast_pow_two]; omega)
  by_cases ha : a.toInt < 0 <;> by_cases hb : b.toInt < 0
  · by_cases hov : a.toInt + b.toInt < -(2 ^ (n - 1) : Int)
    · have hbm : (a.toInt + b.toInt).bmod (2 ^ n) = a.toInt + b.toInt + (2 ^ n : Int) := by
        have h1 := hbmEq (a.toInt + b.toInt + (2 ^ n : Int)) (by omega) (by omega)
        rw [← h1, ← natCast_pow_two]
        exact (Int.add_bmod_right _ _).symm
      rw [hbm]
      simp [ha, hb, show ¬(a.toInt + b.toInt + (2 ^ n : Int) < 0) by omega, hov]
    · have hbm := hbmEq (a.toInt + b.toInt) (by omega) (by omega)
      rw [hbm]
      simp [ha, hb, show a.toInt + b.toInt < 0 by omega, hov,
        show ¬((2 ^ (n - 1) : Int) ≤ a.toInt + b.toInt) by omega]
  · have hbm := hbmEq (a.toInt + b.toInt) (by omega) (by omega)
    rw [hbm]
    simp [ha, hb, show ¬(a.toInt + b.toInt < -(2 ^ (n - 1) : Int)) by omega,
      show ¬((2 ^ (n - 1) : Int) ≤ a.toInt + b.toInt) by omega]
  · have hbm := hbmEq (a.toInt + b.toInt) (by omega) (by omega)
    rw [hbm]
    simp [ha, hb, show ¬(a.toInt + b.toInt < -(2 ^ (n - 1) : Int)) by omega,
      show ¬((2 ^ (n - 1) : Int) ≤ a.toInt + b.toInt) by omega]
  · by_cases hov : (2 ^ (n - 1) : Int) ≤ a.toInt + b.toInt
    · have hbm : (a.toInt + b.toInt).bmod (2 ^ n) = a.toInt + b.toInt - (2 ^ n : Int) := by
        have h1 := hbmEq (a.toInt + b.toInt - (2 ^ n : Int)) (by omega) (by omega)
        rw [← h1, ← natCast_pow_two]
        exact (Int.sub_bmod_right _ _).symm
      rw [hbm]
      simp [ha, hb, show a.toInt + b.toInt - (2 ^ n : Int) < 0 by omega, hov]
    · have hbm := hbmEq (a.toInt + b.toInt) (by omega) (by omega)
      rw [hbm]
      simp [ha, hb, show ¬(a.toInt + b.toInt < 0) by omega, hov,
        show ¬(a.toInt + b.toInt < -(2 ^ (n - 1) : Int)) by omega]

public theorem signed_sub_overflow_iff {n : Nat} (hpos : 0 < n) (a b : BitVec n) :
    ((a ^^^ b) &&& (a ^^^ (a - b))).slt 0#n =
      decide (a.toInt - b.toInt < -(2 ^ (n - 1) : Int) ∨
        (2 ^ (n - 1) : Int) ≤ a.toInt - b.toInt) := by
  have hslt : ∀ x : BitVec n, x.slt 0#n = x.msb := fun x => by
    rw [BitVec.slt_eq_decide, BitVec.toInt_zero, BitVec.msb_eq_toInt]
  rw [hslt, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  have hma := BitVec.msb_eq_toInt (x := a)
  have hmb := BitVec.msb_eq_toInt (x := b)
  have hmr := BitVec.msb_eq_toInt (x := a - b)
  have ha1 : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hb1 : -(2 ^ (n - 1) : Int) ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hpow : (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by
    cases n with
    | zero => omega
    | succ k => simp [Int.pow_succ]; omega
  have hr : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ n) := by
    rw [← ofInt_sub_int, BitVec.toInt_ofInt]
  rw [hma, hmb, hmr, hr]
  have hbmEq : ∀ z : Int, -(2 ^ (n - 1) : Int) ≤ z → z < (2 ^ (n - 1) : Int) →
      z.bmod (2 ^ n) = z := fun z h1 h2 =>
    Int.bmod_eq_of_le_mul_two (by rw [natCast_pow_two]; omega) (by rw [natCast_pow_two]; omega)
  by_cases ha : a.toInt < 0 <;> by_cases hb : b.toInt < 0
  · have hbm := hbmEq (a.toInt - b.toInt) (by omega) (by omega)
    rw [hbm]
    simp [ha, hb, show ¬(a.toInt - b.toInt < -(2 ^ (n - 1) : Int)) by omega,
      show ¬((2 ^ (n - 1) : Int) ≤ a.toInt - b.toInt) by omega]
  · by_cases hov : a.toInt - b.toInt < -(2 ^ (n - 1) : Int)
    · have hbm : (a.toInt - b.toInt).bmod (2 ^ n) = a.toInt - b.toInt + (2 ^ n : Int) := by
        have h1 := hbmEq (a.toInt - b.toInt + (2 ^ n : Int)) (by omega) (by omega)
        rw [← h1, ← natCast_pow_two]
        exact (Int.add_bmod_right _ _).symm
      rw [hbm]
      simp [ha, hb, show ¬(a.toInt - b.toInt + (2 ^ n : Int) < 0) by omega, hov]
    · have hbm := hbmEq (a.toInt - b.toInt) (by omega) (by omega)
      rw [hbm]
      simp [ha, hb, show a.toInt - b.toInt < 0 by omega, hov,
        show ¬((2 ^ (n - 1) : Int) ≤ a.toInt - b.toInt) by omega]
  · by_cases hov : (2 ^ (n - 1) : Int) ≤ a.toInt - b.toInt
    · have hbm : (a.toInt - b.toInt).bmod (2 ^ n) = a.toInt - b.toInt - (2 ^ n : Int) := by
        have h1 := hbmEq (a.toInt - b.toInt - (2 ^ n : Int)) (by omega) (by omega)
        rw [← h1, ← natCast_pow_two]
        exact (Int.sub_bmod_right _ _).symm
      rw [hbm]
      simp [ha, hb, show a.toInt - b.toInt - (2 ^ n : Int) < 0 by omega, hov]
    · have hbm := hbmEq (a.toInt - b.toInt) (by omega) (by omega)
      rw [hbm]
      simp [ha, hb, show ¬(a.toInt - b.toInt < 0) by omega, hov,
        show ¬(a.toInt - b.toInt < -(2 ^ (n - 1) : Int)) by omega]
  · have hbm := hbmEq (a.toInt - b.toInt) (by omega) (by omega)
    rw [hbm]
    simp [ha, hb, show ¬(a.toInt - b.toInt < -(2 ^ (n - 1) : Int)) by omega,
      show ¬((2 ^ (n - 1) : Int) ≤ a.toInt - b.toInt) by omega]

private theorem signed_prod_bounds {n : Nat} (hpos : 0 < n) (a b : BitVec n) :
    -(2 ^ (n - 1) : Int) * (2 ^ n : Int) ≤ a.toInt * b.toInt ∧
    a.toInt * b.toInt < (2 ^ (n - 1) : Int) * (2 ^ n : Int) := by
  have ha1 : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  have hb1 : -(2 ^ (n - 1) : Int) ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
  let M : Int := 2 ^ (n - 1)
  have hMpos : 0 < M := by dsimp only [M]; rw [← natCast_pow_two]; exact two_pow_pos_int (n - 1)
  have hpow : (2 ^ n : Int) = 2 * M := by
    dsimp only [M]
    cases n with
    | zero => omega
    | succ k => simp [Int.pow_succ]; omega
  rw [hpow]
  have habsA : a.toInt.natAbs ≤ 2 ^ (n - 1) := by
    rw [← natCast_pow_two] at ha1 ha2; omega
  have habsB : b.toInt.natAbs ≤ 2 ^ (n - 1) := by
    rw [← natCast_pow_two] at hb1 hb2; omega
  have hmulAbs : a.toInt.natAbs * b.toInt.natAbs ≤ 2 ^ (n - 1) * 2 ^ (n - 1) :=
    Nat.mul_le_mul habsA habsB
  have hprodAbs : (a.toInt * b.toInt).natAbs ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [Int.natAbs_mul]; exact hmulAbs
  have hM2 : ((2 ^ (n - 1) * 2 ^ (n - 1) : Nat) : Int) = M * M := by
    dsimp only [M]; rw [Int.natCast_mul, natCast_pow_two]
  have h1 : -(M * M) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ M * M := by
    have : ((a.toInt * b.toInt).natAbs : Int) ≤ M * M := by rw [← hM2]; omega
    omega
  have hM2pos : 0 < M * M := Int.mul_pos hMpos hMpos
  have h2M : M * (2 * M) = 2 * (M * M) := by rw [← Int.mul_assoc, Int.mul_comm M 2, Int.mul_assoc]
  have hn2M : -M * (2 * M) = -(2 * (M * M)) := by rw [Int.neg_mul, h2M]
  change -M * (2 * M) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < M * (2 * M)
  rw [h2M, hn2M]
  omega

public theorem signed_mul_overflow_iff {n : Nat} (hpos : 0 < n) (a b : BitVec n) :
    decide ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n ≠
        (a * b).sshiftRight (n - 1)) =
      decide (a.toInt * b.toInt < -(2 ^ (n - 1) : Int) ∨
        (2 ^ (n - 1) : Int) ≤ a.toInt * b.toInt) := by
  have hpow : (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by
    cases n with
    | zero => omega
    | succ k => simp [Int.pow_succ]; omega
  have hpow2 : (2 ^ (n + n) : Int) = (2 ^ n : Int) * (2 ^ n : Int) := Int.pow_add 2 n n
  have ⟨hprodLo, hprodLt⟩ := signed_prod_bounds hpos a b
  have hssh : (a * b).sshiftRight (n - 1) =
      if (a * b).msb then BitVec.allOnes n else 0#n := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases hlt : n - 1 + i < n
    · have hi0 : i = 0 := by omega
      subst hi0
      have hge : (a * b)[n - 1 + 0] = (a * b).getLsbD (n - 1) := by
        simpa using (BitVec.getLsbD_eq_getElem (x := a * b) (i := n - 1) (by omega)).symm
      simp only [hlt, ↓reduceDIte, hge]
      by_cases hbit : (a * b).getLsbD (n - 1) = true <;> simp [hbit]
    · simp only [hlt, ↓reduceDIte]
      by_cases hbit : (a * b).getLsbD (n - 1) = true <;> simp [hbit]
  rw [hssh]
  let p : Int := a.toInt * b.toInt
  have hposN : (0 : Int) < ((2 ^ n : Nat) : Int) := two_pow_pos_int n
  have hneN : ((2 ^ n : Nat) : Int) ≠ 0 := two_pow_ne_zero_int n
  have hiVal : (BitVec.ofInt (n + n) p).extractLsb' n n =
      BitVec.ofInt n (p / ((2 ^ n : Nat) : Int)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hpowNat : ((2 ^ (n + n) : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      rw [natCast_pow_two, natCast_pow_two, hpow2]
    have hdiv : p % ((2 ^ (n + n) : Nat) : Int) =
        (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
          p % ((2 ^ n : Nat) : Int) := by
      have h1 := Int.mul_ediv_add_emod p ((2 ^ n : Nat) : Int)
      have h2 := Int.mul_ediv_add_emod (p / ((2 ^ n : Nat) : Int)) ((2 ^ n : Nat) : Int)
      have h3 : p = ((2 ^ (n + n) : Nat) : Int) *
          (p / ((2 ^ n : Nat) : Int) / ((2 ^ n : Nat) : Int)) +
          ((p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
            p % ((2 ^ n : Nat) : Int)) := by
        rw [hpowNat]
        calc p = ((2 ^ n : Nat) : Int) * (p / ((2 ^ n : Nat) : Int)) +
              p % ((2 ^ n : Nat) : Int) := h1.symm
          _ = ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) *
              (p / ((2 ^ n : Nat) : Int) / ((2 ^ n : Nat) : Int)) +
              (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int))) +
              p % ((2 ^ n : Nat) : Int) := by rw [h2]
          _ = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) *
              (p / ((2 ^ n : Nat) : Int) / ((2 ^ n : Nat) : Int)) +
              ((p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
              p % ((2 ^ n : Nat) : Int)) := by
            rw [Int.mul_add, Int.mul_assoc, Int.mul_comm ((2 ^ n : Nat) : Int)
              (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)), Int.add_assoc]
      have hlo1 := Int.emod_nonneg p hneN
      have hhi1 := Int.emod_lt_of_pos p hposN
      have hlo2 := Int.emod_nonneg (p / ((2 ^ n : Nat) : Int)) hneN
      have hhi2 := Int.emod_lt_of_pos (p / ((2 ^ n : Nat) : Int)) hposN
      have hmulLo : 0 ≤ (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) *
          ((2 ^ n : Nat) : Int) := Int.mul_nonneg hlo2 (by omega)
      have hmulHi : (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) *
          ((2 ^ n : Nat) : Int) + p % ((2 ^ n : Nat) : Int) < ((2 ^ (n + n) : Nat) : Int) := by
        have hstep : (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int) + 1) *
            ((2 ^ n : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.add_mul, Int.one_mul] at hstep
        rw [hpowNat]
        omega
      have hmod3 : (((2 ^ (n + n) : Nat) : Int) *
          (p / ((2 ^ n : Nat) : Int) / ((2 ^ n : Nat) : Int)) +
          ((p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
            p % ((2 ^ n : Nat) : Int))) % ((2 ^ (n + n) : Nat) : Int) =
          (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
            p % ((2 ^ n : Nat) : Int) := by
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hmulHi]
      exact (congrArg (· % ((2 ^ (n + n) : Nat) : Int)) h3).trans hmod3
    have hnn1 := Int.emod_nonneg p hneN
    have hlt1 := Int.emod_lt_of_pos p hposN
    have hnn2 := Int.emod_nonneg (p / ((2 ^ n : Nat) : Int)) hneN
    have hlt2 := Int.emod_lt_of_pos (p / ((2 ^ n : Nat) : Int)) hposN
    have hnn0 := Int.emod_nonneg p (two_pow_ne_zero_int (n + n))
    have hnat : (p % ((2 ^ (n + n) : Nat) : Int)).toNat =
        (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)).toNat * 2 ^ n +
          (p % ((2 ^ n : Nat) : Int)).toNat := by
      have hcoe : (((p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)).toNat * 2 ^ n +
          (p % ((2 ^ n : Nat) : Int)).toNat : Nat) : Int) =
          (p / ((2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int)) * ((2 ^ n : Nat) : Int) +
            p % ((2 ^ n : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.ofNat_toNat, Int.ofNat_toNat,
          Int.max_eq_left hnn1, Int.max_eq_left hnn2]
      omega
    rw [Nat.shiftRight_eq_div_pow, hnat, Nat.mul_comm _ (2 ^ n),
      Nat.mul_add_div (two_pow_pos_nat n),
      Nat.div_eq_of_lt (by omega : (p % ((2 ^ n : Nat) : Int)).toNat < 2 ^ n), Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  change decide ((BitVec.ofInt (n + n) p).extractLsb' n n ≠
      if (a * b).msb then BitVec.allOnes n else 0#n) =
    decide (p < -(2 ^ (n - 1) : Int) ∨ (2 ^ (n - 1) : Int) ≤ p)
  rw [hiVal]
  have hloEq : a * b = BitVec.ofInt n p := (ofInt_mul_int a b).symm
  rw [hloEq]
  by_cases hin : -(2 ^ (n - 1) : Int) ≤ p ∧ p < (2 ^ (n - 1) : Int)
  · have hmsb : (BitVec.ofInt n p).msb = decide (p < 0) := by
      rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt,
        Int.bmod_eq_of_le_mul_two (by rw [natCast_pow_two]; omega) (by rw [natCast_pow_two]; omega)]
    rw [hmsb]
    by_cases hneg : p < 0
    · have hq : p / ((2 ^ n : Nat) : Int) = -1 := by
        have h1 := Int.mul_ediv_add_emod p ((2 ^ n : Nat) : Int)
        have h2 := Int.emod_nonneg p hneN
        have h3 := Int.emod_lt_of_pos p hposN
        have h4 : -((2 ^ n : Nat) : Int) ≤ p := by rw [natCast_pow_two]; omega
        have hlt0 : p / ((2 ^ n : Nat) : Int) < 0 := by
          apply Classical.byContradiction; intro hge0
          have : 0 ≤ ((2 ^ n : Nat) : Int) * (p / ((2 ^ n : Nat) : Int)) :=
            Int.mul_nonneg (by omega) (by omega)
          omega
        have hgeM1 : -1 ≤ p / ((2 ^ n : Nat) : Int) := by
          apply Classical.byContradiction; intro hltM1
          have : ((2 ^ n : Nat) : Int) * (p / ((2 ^ n : Nat) : Int)) ≤
              ((2 ^ n : Nat) : Int) * (-2) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        omega
      have hall : BitVec.ofInt n (-1) = BitVec.allOnes n := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
        have h1 : (-1 : Int) + ((2 ^ n : Nat) : Int) = ((2 ^ n - 1 : Nat) : Int) := by
          have := two_pow_pos_nat n; omega
        rw [← Int.add_emod_right (-1) ((2 ^ n : Nat) : Int), h1,
          Int.emod_eq_of_lt (by omega) (by have := two_pow_pos_nat n; omega)]
        rfl
      rw [hq, hall]
      simp [hneg, show ¬(p < -(2 ^ (n - 1) : Int)) by omega,
        show ¬((2 ^ (n - 1) : Int) ≤ p) by omega]
    · have hq : p / ((2 ^ n : Nat) : Int) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by rw [natCast_pow_two]; omega)
      rw [hq]
      simp [hneg, show ¬(p < -(2 ^ (n - 1) : Int)) by omega,
        show ¬((2 ^ (n - 1) : Int) ≤ p) by omega]
  · have hov : p < -(2 ^ (n - 1) : Int) ∨ (2 ^ (n - 1) : Int) ≤ p := by omega
    rw [decide_eq_true hov]
    apply decide_eq_true
    intro heq
    have hqBound : -(2 ^ (n - 1) : Int) ≤ p / ((2 ^ n : Nat) : Int) ∧
        p / ((2 ^ n : Nat) : Int) < (2 ^ (n - 1) : Int) := by
      have h1 := Int.mul_ediv_add_emod p ((2 ^ n : Nat) : Int)
      have h2 := Int.emod_nonneg p hneN
      have h3 := Int.emod_lt_of_pos p hposN
      rw [natCast_pow_two] at h1 h2 h3
      have hmulLo : -(2 ^ (n - 1) : Int) ≤ p / (2 ^ n : Int) := by
        apply Classical.byContradiction; intro hlt
        have hstep : (2 ^ n : Int) * (p / (2 ^ n : Int)) ≤
            (2 ^ n : Int) * (-(2 ^ (n - 1) : Int) - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by rw [← natCast_pow_two]; omega)
        have hmulR : (2 ^ n : Int) * (-(2 ^ (n - 1) : Int) - 1) =
            -(2 ^ (n - 1) : Int) * (2 ^ n : Int) - (2 ^ n : Int) := by
          rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
        rw [hmulR] at hstep
        omega
      have hmulHi : p / (2 ^ n : Int) < (2 ^ (n - 1) : Int) := by
        apply Classical.byContradiction; intro hge
        have hstep : (2 ^ n : Int) * (2 ^ (n - 1) : Int) ≤ (2 ^ n : Int) * (p / (2 ^ n : Int)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by rw [← natCast_pow_two]; omega)
        rw [Int.mul_comm (2 ^ n : Int) (2 ^ (n - 1) : Int)] at hstep
        omega
      rw [natCast_pow_two]
      exact ⟨hmulLo, hmulHi⟩
    have hqInt : (BitVec.ofInt n (p / ((2 ^ n : Nat) : Int))).toInt =
        p / ((2 ^ n : Nat) : Int) := by
      rw [BitVec.toInt_ofInt]
      apply Int.bmod_eq_of_le_mul_two
      · rw [natCast_pow_two]; rw [natCast_pow_two] at hqBound; omega
      · rw [natCast_pow_two]; rw [natCast_pow_two] at hqBound; omega
    have hloInt : (BitVec.ofInt n p).msb =
        decide ((2 ^ (n - 1) : Int) ≤ p % ((2 ^ n : Nat) : Int)) := by
      rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
      have h1 := Int.emod_nonneg p hneN
      have h2 := Int.emod_lt_of_pos p hposN
      unfold Int.bmod
      dsimp only
      have hdiv2 : (((2 ^ n : Nat) : Int) + 1) / 2 = (2 ^ (n - 1) : Int) := by
        rw [natCast_pow_two, hpow]; omega
      rw [hdiv2, natCast_pow_two]
      rw [natCast_pow_two] at h1 h2
      by_cases hlt : p % (2 ^ n : Int) < (2 ^ (n - 1) : Int)
      · simp [hlt, show ¬(p % (2 ^ n : Int) < 0) by omega,
          show ¬((2 ^ (n - 1) : Int) ≤ p % (2 ^ n : Int)) by omega]
      · simp [hlt, show p % (2 ^ n : Int) - (2 ^ n : Int) < 0 by omega,
          show (2 ^ (n - 1) : Int) ≤ p % (2 ^ n : Int) by omega]
    have hdivEq := Int.mul_ediv_add_emod p ((2 ^ n : Nat) : Int)
    have h1 := Int.emod_nonneg p hneN
    have h2 := Int.emod_lt_of_pos p hposN
    rw [hloInt] at heq
    by_cases hm : (2 ^ (n - 1) : Int) ≤ p % ((2 ^ n : Nat) : Int)
    · simp only [hm, decide_true, ↓reduceIte] at heq
      have hq : p / ((2 ^ n : Nat) : Int) = -1 := by
        have hti := congrArg BitVec.toInt heq
        simp only [hqInt, BitVec.toInt_allOnes, hpos, ↓reduceIte] at hti
        exact hti
      rw [hq, natCast_pow_two] at hdivEq
      rw [natCast_pow_two] at h1 h2 hm
      omega
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
      have hq : p / ((2 ^ n : Nat) : Int) = 0 := by
        have hti := congrArg BitVec.toInt heq
        rw [hqInt, BitVec.toInt_zero] at hti
        exact hti
      rw [hq, natCast_pow_two] at hdivEq
      rw [natCast_pow_two] at h1 h2 hm
      omega

/-! ## 4. Division, remainder, shifts, bitwise, unary, and casts -/

public theorem intTdiv_eq_tdiv (a b : Int) : intTdiv a b = a.tdiv b := by
  cases a <;> cases b <;> rfl

public theorem intTmod_eq_tmod (a b : Int) : intTmod a b = a.tmod b := by
  cases a <;> cases b <;> rfl

public theorem signedMinInt_eq {w : IntWidth} {n : Nat} (hn : w.bitWidth = n) :
    signedMinInt w = -(2 ^ (n - 1) : Int) := by
  unfold signedMinInt
  rw [hn]

public theorem sdivDefined_of_no_fault {n : Nat} (hpos : 0 < n) (a b : BitVec n)
    (hb0 : b.toInt ≠ 0) (hmin : ¬(a.toInt = -(2 ^ (n - 1) : Int) ∧ b.toInt = -1)) :
    sdivDefined a b = true := by
  unfold sdivDefined
  have hbnz : b ≠ 0#n := by
    intro h; subst h; exact hb0 BitVec.toInt_zero
  have hne : (b != (0 : BitVec n)) = true := by
    change (b != 0#n) = true
    simp [bne, hbnz]
  rw [hne, Bool.true_and]
  cases hboth : (a == BitVec.intMin n && b == BitVec.allOnes n)
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    rcases hboth with ⟨rfl, rfl⟩
    apply hmin
    have h1 : (BitVec.intMin n).toInt = -(2 ^ (n - 1) : Int) := BitVec.toInt_intMin_of_pos hpos
    have h2 : (BitVec.allOnes n).toInt = -1 := by simp [BitVec.toInt_allOnes, hpos]
    exact ⟨h1, h2⟩

public theorem shift_amount_equiv {wr : IntWidth} {nl nr : Nat}
    (hnr : wr.bitWidth = nr)
    (hl : nl = 8 ∨ nl = 16 ∨ nl = 32 ∨ nl = 64)
    (hr : nr = 8 ∨ nr = 16 ∨ nr = 32 ∨ nr = 64)
    (r : ScalarVal) (hrw : r.width = wr) :
    (intEmod (decodeScalar r) (Int.ofNat nl)).toNat =
      ((BitVec.ofNat nr r.bits.toNat).setWidth nl).toNat % nl := by
  have hposl : 0 < nl := by omega
  have hposr : 0 < nr := by omega
  have h64r : nr ≤ 64 := by omega
  have hdvd_r : nl ∣ 2 ^ nr := by
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hdvd_l : nl ∣ 2 ^ nl := by
    rcases hl with rfl | rfl | rfl | rfl <;> decide
  rw [intEmod_toNat_eq _ hposl, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hmod1 : (r.bits.toNat % 2 ^ nr % 2 ^ nl) % nl = r.bits.toNat % nl := by
    rw [Nat.mod_mod_of_dvd _ hdvd_l, Nat.mod_mod_of_dvd _ hdvd_r]
  rw [hmod1]
  cases hs : r.signed with
  | false =>
    rw [decodeScalar_unsigned (hrw ▸ hnr) h64r hposr hs, BitVec.toNat_ofNat,
      natCast_emod_natCast, Int.toNat_natCast, Nat.mod_mod_of_dvd _ hdvd_r]
  | true =>
    rw [decodeScalar_signed (hrw ▸ hnr) h64r hposr hs]
    have hti : (BitVec.ofNat nr r.bits.toNat).toInt % (nl : Int) =
        ((r.bits.toNat % 2 ^ nr : Nat) : Int) % (nl : Int) := by
      unfold BitVec.toInt
      rw [BitVec.toNat_ofNat]
      split
      · rfl
      · obtain ⟨k, hk⟩ := hdvd_r
        have hdvdI : (nl : Int) ∣ ((2 ^ nr : Nat) : Int) := ⟨(k : Int), by rw [hk, Int.natCast_mul]⟩
        rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvdI, Int.sub_zero, Int.emod_emod]
    rw [hti, natCast_emod_natCast, Int.toNat_natCast, Nat.mod_mod_of_dvd _ hdvd_r]

public theorem ofInt_intShiftLeft {n : Nat} (x : BitVec n) (s : Bool) (amt : Nat) :
    BitVec.ofInt n (intShiftLeft (if s then x.toInt else (x.toNat : Int)) amt) = x <<< amt := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft]
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (((x.toNat <<< amt : Nat) : Int) % ((2 ^ n : Nat) : Int)).toNat =
      (x.toNat <<< amt) % 2 ^ n
    rw [natCast_emod_natCast]
    rfl
  | true =>
    simp only [↓reduceIte]
    cases hx : x.toInt with
    | ofNat k =>
      have hk : k = x.toNat := by
        unfold BitVec.toInt at hx
        rw [Int.ofNat_eq_natCast] at hx
        split at hx
        · omega
        · have := x.isLt; omega
      subst hk
      change (((x.toNat <<< amt : Nat) : Int) % ((2 ^ n : Nat) : Int)).toNat =
        (x.toNat <<< amt) % 2 ^ n
      rw [natCast_emod_natCast]
      rfl
    | negSucc k =>
      have hk : (k + 1 : Int) = ((2 ^ n : Nat) : Int) - (x.toNat : Int) := by
        unfold BitVec.toInt at hx
        split at hx
        · omega
        · omega
      simp only [intShiftLeft]
      have hsh : Nat.shiftLeft (k + 1) amt = (k + 1) * 2 ^ amt := Nat.shiftLeft_eq _ _
      have hshx : (x.toNat <<< amt) = x.toNat * 2 ^ amt := Nat.shiftLeft_eq _ _
      have hneg : Int.negSucc (Nat.shiftLeft (k + 1) amt - 1) =
          -(((k + 1) * 2 ^ amt : Nat) : Int) := by
        have hpos : 0 < (k + 1) * 2 ^ amt := Nat.mul_pos (by omega) (two_pow_pos_nat amt)
        rw [hsh]; omega
      rw [hneg, hshx]
      have heqMod : (-(((k + 1) * 2 ^ amt : Nat) : Int)) % ((2 ^ n : Nat) : Int) =
          ((x.toNat * 2 ^ amt : Nat) : Int) % ((2 ^ n : Nat) : Int) := by
        have hdiff : ((x.toNat * 2 ^ amt : Nat) : Int) - (-(((k + 1) * 2 ^ amt : Nat) : Int)) =
            ((2 ^ n : Nat) : Int) * ((2 ^ amt : Nat) : Int) := by
          have h1 : ((k + 1 : Nat) : Int) + (x.toNat : Int) = ((2 ^ n : Nat) : Int) := by omega
          rw [Int.natCast_mul, Int.natCast_mul, Int.sub_neg, ← Int.add_mul, Int.add_comm, h1]
        have hdvd : ((2 ^ n : Nat) : Int) ∣ (((x.toNat * 2 ^ amt : Nat) : Int) -
            (-(((k + 1) * 2 ^ amt : Nat) : Int))) := ⟨((2 ^ amt : Nat) : Int), hdiff⟩
        exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)).symm
      rw [heqMod, natCast_emod_natCast]
      rfl

public theorem ofInt_intShiftRight_unsigned {n : Nat} (x : BitVec n) (amt : Nat) :
    BitVec.ofInt n (intShiftRight (x.toNat : Int) amt) = x >>> amt := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ushiftRight]
  have hlt : x.toNat >>> amt < 2 ^ n := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  change (((x.toNat >>> amt : Nat) : Int) % ((2 ^ n : Nat) : Int)).toNat = x.toNat >>> amt
  rw [natCast_emod_natCast, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]

public theorem ofInt_intShiftRight_signed {n : Nat} (x : BitVec n) (amt : Nat) :
    BitVec.ofInt n (intShiftRight x.toInt amt) = x.sshiftRight amt := by
  have heq : intShiftRight x.toInt amt = x.toInt >>> amt := by
    cases x.toInt <;> rfl
  rw [heq]
  exact BitVec.sshiftRight_eq.symm

public theorem ofInt_intNot {n : Nat} (x : BitVec n) (s : Bool) :
    BitVec.ofInt n (intNot (if s then x.toInt else (x.toNat : Int))) = ~~~x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_not]
  have hx := x.isLt
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (Int.negSucc x.toNat % ((2 ^ n : Nat) : Int)).toNat = 2 ^ n - 1 - x.toNat
    have h : Int.negSucc x.toNat % ((2 ^ n : Nat) : Int) = ((2 ^ n - 1 - x.toNat : Nat) : Int) := by
      have h1 : Int.negSucc x.toNat + ((2 ^ n : Nat) : Int) =
          ((2 ^ n - 1 - x.toNat : Nat) : Int) := by omega
      rw [← Int.add_emod_right (Int.negSucc x.toNat) ((2 ^ n : Nat) : Int), h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h]
    rfl
  | true =>
    simp only [↓reduceIte]
    have hnot : intNot x.toInt = -x.toInt - 1 := by
      cases x.toInt <;> simp [intNot] <;> omega
    rw [hnot]
    have h1 : (-x.toInt - 1) % ((2 ^ n : Nat) : Int) = ((2 ^ n - 1 - x.toNat : Nat) : Int) := by
      unfold BitVec.toInt
      split
      · have h3 : -(x.toNat : Int) - 1 + ((2 ^ n : Nat) : Int) =
            ((2 ^ n - 1 - x.toNat : Nat) : Int) := by omega
        rw [← Int.add_emod_right (-(x.toNat : Int) - 1) ((2 ^ n : Nat) : Int), h3]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · have h2 : -((x.toNat : Int) - ((2 ^ n : Nat) : Int)) - 1 =
            ((2 ^ n - 1 - x.toNat : Nat) : Int) := by omega
        rw [h2]
        exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]
    rfl

public theorem ofInt_neg {n : Nat} (x : BitVec n) :
    BitVec.ofInt n (-x.toInt) = -x := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]

public theorem bvAnd_ofNat {n : Nat} (h64 : n ≤ 64) (a b : BitVec 128) :
    BitVec.ofNat n (bvAnd (BitVec.ofNat 128 (a.toNat % 2 ^ n))
      (BitVec.ofNat 128 (b.toNat % 2 ^ n))).toNat =
      BitVec.ofNat n a.toNat &&& BitVec.ofNat n b.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold bvAnd
  have hpow : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  have ha : a.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  have hb : b.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  simp only [BitVec.toNat_ofNat, BitVec.toNat_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  change ((a.toNat % 2 ^ n) &&& (b.toNat % 2 ^ n)) % 2 ^ 128 % 2 ^ n =
    (a.toNat % 2 ^ n) &&& (b.toNat % 2 ^ n)
  have hlt : (a.toNat % 2 ^ n) &&& (b.toNat % 2 ^ n) < 2 ^ n :=
    Nat.and_lt_two_pow _ (Nat.mod_lt _ (two_pow_pos_nat n))
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow), Nat.mod_eq_of_lt hlt]

public theorem bvOr_ofNat {n : Nat} (h64 : n ≤ 64) (a b : BitVec 128) :
    BitVec.ofNat n (bvOr (BitVec.ofNat 128 (a.toNat % 2 ^ n))
      (BitVec.ofNat 128 (b.toNat % 2 ^ n))).toNat =
      BitVec.ofNat n a.toNat ||| BitVec.ofNat n b.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold bvOr
  have hpow : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  have ha : a.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  have hb : b.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  change ((a.toNat % 2 ^ n) ||| (b.toNat % 2 ^ n)) % 2 ^ 128 % 2 ^ n =
    (a.toNat % 2 ^ n) ||| (b.toNat % 2 ^ n)
  have hlt : (a.toNat % 2 ^ n) ||| (b.toNat % 2 ^ n) < 2 ^ n :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (two_pow_pos_nat n))
      (Nat.mod_lt _ (two_pow_pos_nat n))
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow), Nat.mod_eq_of_lt hlt]

public theorem bvXor_ofNat {n : Nat} (h64 : n ≤ 64) (a b : BitVec 128) :
    BitVec.ofNat n (bvXor (BitVec.ofNat 128 (a.toNat % 2 ^ n))
      (BitVec.ofNat 128 (b.toNat % 2 ^ n))).toNat =
      BitVec.ofNat n a.toNat ^^^ BitVec.ofNat n b.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold bvXor
  have hpow : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  have ha : a.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  have hb : b.toNat % 2 ^ n < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (two_pow_pos_nat n)) hpow
  simp only [BitVec.toNat_ofNat, BitVec.toNat_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  change ((a.toNat % 2 ^ n) ^^^ (b.toNat % 2 ^ n)) % 2 ^ 128 % 2 ^ n =
    (a.toNat % 2 ^ n) ^^^ (b.toNat % 2 ^ n)
  have hlt : (a.toNat % 2 ^ n) ^^^ (b.toNat % 2 ^ n) < 2 ^ n :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (two_pow_pos_nat n))
      (Nat.mod_lt _ (two_pow_pos_nat n))
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow), Nat.mod_eq_of_lt hlt]

public theorem signExtend_cast_equiv {m n : Nat} (hn : n ≤ 64) (x : BitVec m) :
    BitVec.ofNat n ((BitVec.ofInt 128 x.toInt).toNat % 2 ^ n) = x.signExtend n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_mod,
    mod_two_pow_128_mod_eq x.toInt (by omega)]
  have hse : x.signExtend n = BitVec.ofInt n x.toInt := rfl
  rw [hse, BitVec.toNat_ofInt]

public theorem trunc_signed_cast_equiv {m n : Nat} (hn : n ≤ 64) (hnm : n ≤ m) (x : BitVec m) :
    BitVec.ofNat n ((BitVec.ofInt 128 x.toInt).toNat % 2 ^ n) = x.setWidth n := by
  rw [signExtend_cast_equiv hn x, BitVec.signExtend_eq_setWidth_of_le x hnm]

#assert_std3 truncateScalar_ok_spec
#assert_std3 signed_add_overflow_iff
#assert_std3 signed_sub_overflow_iff
#assert_std3 signed_mul_overflow_iff
#assert_std3 shift_amount_equiv
#assert_std3 ofInt_intShiftLeft
#assert_std3 ofInt_intShiftRight_signed
#assert_std3 signExtend_cast_equiv

end AnnealQbe
