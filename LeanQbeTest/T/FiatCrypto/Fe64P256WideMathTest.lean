module

import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math
import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
import LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
meta import LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fiat-Crypto Wave-1.5 Pure-Math Differential Parity & `std3` Tests (`Fe64P256WideMathTest`)

Arch-free (`0` x86-64 / AArch64 imports, `<= std3`) concrete `#guard` unit tests, multi-vector
differential parity checks against big-integer `Nat` modular arithmetic and
`fiat_curve25519_solinas_mul.asm`, and `#assert_std3` axiom checks on every headline theorem across:
1. `LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math` (`4×64` Solinas `2^255 - 19`)
2. `LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath`
   (`P-256` `add` / `sub` / `opp` / `to_mont` / `from_mont`)
3. `LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math` (`P-384` `6×64` & `Curve448` `8×56`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.Fe64P256WideMathTest

open LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.WideMath

/-! ## 1. Deterministic PRNG & Limb Helpers for Differential Parity -/

private def stepRng (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

private def genLimbs (seed n bits : Nat) : List Nat × Nat :=
  match n with
  | 0 => ([], seed)
  | k + 1 =>
    let s1 := stepRng seed
    let x := s1 % (2 ^ bits)
    let (rest, s2) := genLimbs s1 k bits
    (x :: rest, s2)

private def natToLimbs (x n bits : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 => (x % (2 ^ bits)) :: natToLimbs (x / (2 ^ bits)) k bits

/-! ## 2. `Fe64Math`: Exact Limb-for-Limb Parity vs `fiat_curve25519_solinas_mul.asm` -/

-- Vector 0: `(2^256 - 1)^2` in `fiat_curve25519_solinas_mul.asm` -> `[0x559, 0, 0, 0]` (`37^2`)
#guard Fe64Math.fe64_mul
    [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]
    [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff] ==
  [0x0000000000000559, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000]

-- Vector 1: `(p25519 - 1)^2` in `fiat_curve25519_solinas_mul.asm` -> `p25519 + 1` (`< 2^256`)
#guard Fe64Math.fe64_mul
    [0xffffffffffffffec, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]
    [0xffffffffffffffec, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff] ==
  [0xffffffffffffffee, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]

-- Canonical `fe64_freeze` maps `p25519 + 1` to `[1, 0, 0, 0]`
#guard Fe64Math.fe64_freeze
    [0xffffffffffffffee, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff] ==
  [1, 0, 0, 0]

-- Vector 2: Adversarial crafted `c3 == 1` carry overflow vector vs `.asm` -> `[0x3b, 0, 0, 0]`
#guard Fe64Math.fe64_mul
    [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]
    [0xb3e45306eb3e4531, 0xe45306eb3e45306e, 0x5306eb3e45306eb3, 0x06eb3e45306eb3e4] ==
  [0x000000000000003b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000]

-- Vector 3: Full 256-bit random vector vs `fiat_curve25519_solinas_mul.asm`
#guard Fe64Math.fe64_mul
    [0x123456789abcdef0, 0xfedcba9876543210, 0x0f1e2d3c4b5a6978, 0x8796a5b4c3d2e1f0]
    [0xa5a5a5a55a5a5a5a, 0x13579bdf2468ace0, 0xdeadbeefcafebabe, 0xf00dbabec0ffee01] ==
  [0x86e9c09d87acbf6c, 0xd077b2e422c10efc, 0x966906f0e1221733, 0xc3278ee1664c1221]

-- Adversarial `fe64_sub` double-borrow wraparound: `0 - (2^256 - 1)`
#guard (Fe64Math.evalSat (Fe64Math.fe64_sub [0, 0, 0, 0]
    [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) +
  Fe64Math.evalSat
    [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) %
  Fe64Math.p25519 == 0

private def checkFe64Differential (n seed : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    let (a, s1) := genLimbs seed 4 64
    let (b, s2) := genLimbs s1 4 64
    let va := Fe64Math.evalSat a
    let vb := Fe64Math.evalSat b
    let prod := Fe64Math.fe64_mul a b
    let sq := Fe64Math.fe64_sqr a
    let sum := Fe64Math.fe64_add a b
    let diff := Fe64Math.fe64_sub a b
    let af := Fe64Math.fe64_freeze a
    let bf := Fe64Math.fe64_freeze b
    let okMul := Fe64Math.evalSat prod % Fe64Math.p25519 == (va * vb) % Fe64Math.p25519
    let okSqr := sq == Fe64Math.fe64_mul a a
    let okAdd := Fe64Math.evalSat sum % Fe64Math.p25519 == (va + vb) % Fe64Math.p25519
    let okSub := (Fe64Math.evalSat diff + vb) % Fe64Math.p25519 == va % Fe64Math.p25519
    let okFrz := Fe64Math.evalSat af == va % Fe64Math.p25519 &&
      Fe64Math.evalSat af < Fe64Math.p25519
    let okCanAdd :=
      Fe64Math.evalSat (Fe64Math.fe64_add_canon af bf) ==
        (Fe64Math.evalSat af + Fe64Math.evalSat bf) % Fe64Math.p25519
    let okCanSub :=
      (Fe64Math.evalSat (Fe64Math.fe64_sub_canon af bf) + Fe64Math.evalSat bf) %
        Fe64Math.p25519 == Fe64Math.evalSat af
    let okCanOpp :=
      (Fe64Math.evalSat (Fe64Math.fe64_opp_canon af) + Fe64Math.evalSat af) %
        Fe64Math.p25519 == 0
    okMul && okSqr && okAdd && okSub && okFrz && okCanAdd && okCanSub && okCanOpp &&
      checkFe64Differential k s2

#guard checkFe64Differential 64 0x25519cafe

/-! ## 3. `P256AddSubMath`: Edge Vectors & 64-Vector Differential Parity -/

-- `(p256 - 1) + (p256 - 1) = p256 - 2` (exercises 5th-limb carry `a + b >= 2^256`!)
#guard
  let pm1 := natToLimbs (P256AddSubMath.p256 - 1) 4 64
  P256AddSubMath.evalSat (P256AddSubMath.p256_add pm1 pm1) == P256AddSubMath.p256 - 2

-- `0 - 1 = p256 - 1`, `opp 0 = 0`, `opp 1 = p256 - 1`, `to_mont 1`, `from_mont`
#guard P256AddSubMath.evalSat (P256AddSubMath.p256_sub [0, 0, 0, 0] [1, 0, 0, 0]) ==
  P256AddSubMath.p256 - 1
#guard P256AddSubMath.p256_opp [0, 0, 0, 0] == [0, 0, 0, 0]
#guard P256AddSubMath.p256_opp_masked [0, 0, 0, 0] == [0, 0, 0, 0]
#guard P256AddSubMath.evalSat (P256AddSubMath.p256_opp [1, 0, 0, 0]) == P256AddSubMath.p256 - 1
#guard P256AddSubMath.p256_to_mont [1, 0, 0, 0] == P256AddSubMath.p256MontOneLimbs
#guard P256AddSubMath.p256_from_mont P256AddSubMath.p256MontOneLimbs == [1, 0, 0, 0]

private def checkP256Differential (n seed : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    let (ra, s1) := genLimbs seed 4 64
    let (rb, s2) := genLimbs s1 4 64
    let va := P256AddSubMath.evalSat ra % P256AddSubMath.p256
    let vb := P256AddSubMath.evalSat rb % P256AddSubMath.p256
    let a := natToLimbs va 4 64
    let b := natToLimbs vb 4 64
    let addR := P256AddSubMath.p256_add a b
    let subR := P256AddSubMath.p256_sub a b
    let oppR := P256AddSubMath.p256_opp a
    let am := P256AddSubMath.p256_to_mont a
    let bm := P256AddSubMath.p256_to_mont b
    let prodM := P256AddSubMath.p256_wbw_mul am bm
    let prod := P256AddSubMath.p256_from_mont prodM
    let okAdd := P256AddSubMath.evalSat addR == (va + vb) % P256AddSubMath.p256
    let okSub :=
      P256AddSubMath.evalSat subR == (va + P256AddSubMath.p256 - vb) % P256AddSubMath.p256
    let okOpp := oppR == P256AddSubMath.p256_opp_masked a &&
      P256AddSubMath.evalSat oppR == (P256AddSubMath.p256 - va) % P256AddSubMath.p256
    let okRt := P256AddSubMath.p256_from_mont am == a &&
      P256AddSubMath.p256_to_mont (P256AddSubMath.p256_from_mont a) == a
    let okMul := P256AddSubMath.evalSat prod == (va * vb) % P256AddSubMath.p256
    okAdd && okSub && okOpp && okRt && okMul && checkP256Differential k s2

#guard checkP256Differential 64 0x256adbeef

/-! ## 4. `P384Curve448Math`: P-384 `6×64` Montgomery & Curve448 `8×56` Goldilocks Parity -/

-- P-384 edge checks: `(p384 - 1) + (p384 - 1) = p384 - 2`, Montgomery `1`, round-trip
#guard
  let pm1 := natToLimbs (P384Curve448Math.p384 - 1) 6 64
  P384Curve448Math.evalSat (P384Curve448Math.p384_add pm1 pm1) == P384Curve448Math.p384 - 2

#guard P384Curve448Math.p384_to_mont [1, 0, 0, 0, 0, 0] == P384Curve448Math.p384MontOneLimbs
#guard P384Curve448Math.p384_from_mont P384Curve448Math.p384MontOneLimbs == [1, 0, 0, 0, 0, 0]
#guard P384Curve448Math.p384_opp [0, 0, 0, 0, 0, 0] == [0, 0, 0, 0, 0, 0]

-- Adversarial `p384_mul` top-carry headroom vector: `(2^384 - 1) * (p384 - 1)`
#guard
  let allOnes := [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
                  0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]
  let pm1 := natToLimbs (P384Curve448Math.p384 - 1) 6 64
  let prod := P384Curve448Math.p384_mul allOnes pm1
  prod == P384Curve448Math.p384_mont_reduce (P384Curve448Math.mul6x6 allOnes pm1) &&
    (P384Curve448Math.R384 * P384Curve448Math.evalSat prod) % P384Curve448Math.p384 ==
      (P384Curve448Math.evalSat allOnes * (P384Curve448Math.p384 - 1)) % P384Curve448Math.p384

private def checkP384Differential (n seed : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    let (ra, s1) := genLimbs seed 6 64
    let (rb, s2) := genLimbs s1 6 64
    let va := P384Curve448Math.evalSat ra % P384Curve448Math.p384
    let vb := P384Curve448Math.evalSat rb % P384Curve448Math.p384
    let a := natToLimbs va 6 64
    let b := natToLimbs vb 6 64
    let am := P384Curve448Math.p384_to_mont a
    let bm := P384Curve448Math.p384_to_mont b
    let prodM := P384Curve448Math.p384_mul am bm
    let sqrM := P384Curve448Math.p384_sqr am
    let okMul :=
      P384Curve448Math.evalSat (P384Curve448Math.p384_from_mont prodM) ==
        (va * vb) % P384Curve448Math.p384
    let okSep := prodM == P384Curve448Math.p384_mont_reduce (P384Curve448Math.mul6x6 am bm)
    let okSqr := sqrM == P384Curve448Math.p384_mul am am
    let okAdd :=
      P384Curve448Math.evalSat (P384Curve448Math.p384_add a b) ==
        (va + vb) % P384Curve448Math.p384
    let okSub :=
      P384Curve448Math.evalSat (P384Curve448Math.p384_sub a b) ==
        (va + P384Curve448Math.p384 - vb) % P384Curve448Math.p384
    let okRt := P384Curve448Math.p384_from_mont am == a
    okMul && okSep && okSqr && okAdd && okSub && okRt && checkP384Differential k s2

#guard checkP384Differential 32 0x384f1a7

-- Curve448 Goldilocks edge checks: `(p448 - 1)^2 ≡ 1 (mod p448)`, `0 - 1 ≡ p448 - 1`
#guard
  let pm1 := natToLimbs (P384Curve448Math.p448 - 1) 8 56
  P384Curve448Math.c448_freeze (P384Curve448Math.c448_mul pm1 pm1) == [1, 0, 0, 0, 0, 0, 0, 0]

#guard
  P384Curve448Math.eval56 (P384Curve448Math.c448_freeze
    (P384Curve448Math.c448_sub [0, 0, 0, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 0])) ==
    P384Curve448Math.p448 - 1

private def checkC448Differential (n seed : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    -- Generate loose `< 2^57` inputs (exercising non-canonical `LimbsBound 8 (2^57)` headroom!)
    let (a, s1) := genLimbs seed 8 57
    let (b, s2) := genLimbs s1 8 57
    let va := P384Curve448Math.eval56 a
    let vb := P384Curve448Math.eval56 b
    let prodK := P384Curve448Math.c448_mul a b
    let prodS := P384Curve448Math.c448_solinas_mul a b
    let sqrK := P384Curve448Math.c448_sqr a
    let sum := P384Curve448Math.c448_add a b
    let diff := P384Curve448Math.c448_sub a b
    let frzProd := P384Curve448Math.c448_freeze prodK
    let okKS := prodK == prodS
    let okSqr := sqrK == P384Curve448Math.c448_mul a a
    let okMul := P384Curve448Math.eval56 frzProd == (va * vb) % P384Curve448Math.p448 &&
      P384Curve448Math.eval56 frzProd < P384Curve448Math.p448
    let okAdd :=
      P384Curve448Math.eval56 (P384Curve448Math.c448_freeze sum) ==
        (va + vb) % P384Curve448Math.p448
    let okSub :=
      (P384Curve448Math.eval56 (P384Curve448Math.c448_freeze diff) + vb) %
        P384Curve448Math.p448 == va % P384Curve448Math.p448
    okKS && okSqr && okMul && okAdd && okSub && checkC448Differential k s2

#guard checkC448Differential 32 0x448601d

/-! ## 5. Strict `<= std3` Axiom Assertions on Every Headline Theorem -/

-- Curve25519 Saturated `4×64` Solinas (`Fe64Math`)
#assert_std3 Fe64Math.mul4x4_spec
#assert_std3 Fe64Math.sqr4_spec
#assert_std3 Fe64Math.solinasFold8_spec
#assert_std3 Fe64Math.fe64_mul_correct
#assert_std3 Fe64Math.fe64_sqr_eq_mul
#assert_std3 Fe64Math.fe64_sqr_correct
#assert_std3 Fe64Math.fe64_add_correct
#assert_std3 Fe64Math.fe64_sub_correct
#assert_std3 Fe64Math.fe64_freeze_correct
#assert_std3 Fe64Math.fe64_add_canon_correct
#assert_std3 Fe64Math.fe64_sub_canon_correct
#assert_std3 Fe64Math.fe64_opp_canon_correct

-- NIST P-256 Constant-Time `add` / `sub` / `opp` / `to_mont` / `from_mont` (`P256AddSubMath`)
#assert_std3 P256AddSubMath.p256CondSub5_spec
#assert_std3 P256AddSubMath.p256_add_correct
#assert_std3 P256AddSubMath.p256_sub_correct
#assert_std3 P256AddSubMath.p256_opp_correct
#assert_std3 P256AddSubMath.p256_opp_masked_eq
#assert_std3 P256AddSubMath.p256_from_mont_correct
#assert_std3 P256AddSubMath.p256_wbw_mul_correct
#assert_std3 P256AddSubMath.p256_to_mont_correct
#assert_std3 P256AddSubMath.p256_from_to_mont_roundtrip
#assert_std3 P256AddSubMath.p256_to_from_mont_roundtrip
#assert_std3 P256AddSubMath.p256_to_mont_eq_of_mul_spec
#assert_std3 P256AddSubMath.p256_from_mont_eq_of_mul_spec

-- NIST P-384 `6×64` Montgomery & Curve448 `8×56` Goldilocks (`P384Curve448Math`)
#assert_std3 P384Curve448Math.p384_mont_quot_spec
#assert_std3 P384Curve448Math.p384_mont_reduce_correct
#assert_std3 P384Curve448Math.p384_mul_correct
#assert_std3 P384Curve448Math.p384_sqr_correct
#assert_std3 P384Curve448Math.p384_add_correct
#assert_std3 P384Curve448Math.p384_sub_correct
#assert_std3 P384Curve448Math.p384_opp_correct
#assert_std3 P384Curve448Math.p384_from_mont_correct
#assert_std3 P384Curve448Math.p384_to_mont_correct
#assert_std3 P384Curve448Math.p384_from_to_mont_roundtrip
#assert_std3 P384Curve448Math.c448_phi_sq_mod
#assert_std3 P384Curve448Math.c448_phi_cube_mod
#assert_std3 P384Curve448Math.c448_goldilocks_karatsuba_mod
#assert_std3 P384Curve448Math.c448_karatsuba_cols_eq_solinas_cols
#assert_std3 P384Curve448Math.c448_mul_eq_solinas_mul
#assert_std3 P384Curve448Math.c448_sqr_eq_mul
#assert_std3 P384Curve448Math.c448_cols_lt_pow128
#assert_std3 P384Curve448Math.c448_mul_correct
#assert_std3 P384Curve448Math.c448_sqr_correct
#assert_std3 P384Curve448Math.c448_add_correct
#assert_std3 P384Curve448Math.c448_sub_correct
#assert_std3 P384Curve448Math.c448_freeze_correct

end LeanQbeTest.T.FiatCrypto.Fe64P256WideMathTest
