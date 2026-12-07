module

/-!
# Pure Mathematical NIST P-256 Curve & Jacobian Arithmetic (`FiatCrypto.P256Ecc.CurveMath`)

Pure `Init`-only (zero external imports, `<= std3`, `0` `sorry`, no Mathlib) mathematical
specification and algebraic correctness proofs for NIST P-256 (`secp256r1` / `prime256v1`):
- Prime $p = 2^{256} - 2^{224} + 2^{192} + 2^{96} - 1$, curve $y^2 = x^3 - 3x + b$, group order $n$,
  official generator $G = (G_x, G_y)$, and Montgomery constants $R = 2^{256}$, $R \bmod p$,
  $R^2 \bmod p$, $R^{-1} \bmod p$.
- Field operations (`fpAdd`, `fpSub`, `fpOpp`, `fpMul`, `fpSqr`, `fpPow`, `fpInv`, `fpInvChain`)
  and Montgomery-domain isomorphism (`toMont`, `fromMont`, `montMul`, `montSqr`, `montSqrN`,
  `montInvChain`), proving the 255-squaring / 13-multiplication addition chain equals
  $z^{p-2} \bmod p$ in both standard and Montgomery domains.
- Jacobian point representation (`JacPt`), curve invariant (`onJacCurve`), negation (`jacNeg`),
  complete branch-free $a = -3$ doubling (`jacDouble`, `dbl-2001-b`), complete branch-free
  addition (`jacAdd`), constant-time 256-bit double-and-add scalar multiplication (`jacScalarMul`),
  and Montgomery-domain counterparts (`jacNegMont`, `jacDoubleMont`, `jacAddMont`,
  `jacScalarMulMont`, `p256ScalarMulMont`, `p256ScalarMul`).
- Unconditional polynomial curve-preservation identities (`jacDouble_onCurve`, `jacAdd_onCurve`,
  `jacNeg_onCurve`), complete edge-case laws (infinity, 2-torsion, doubling, inverse), exact
  Jacobian-to-affine correspondence (`jacDouble_affine`, `jacAdd_affine`), and Montgomery
  isomorphism (`p256ScalarMulMont_eq_p256ScalarMul`).
- Official NIST P-256 generator multiples (`1G`, `2G`, `3G`, `4G`), RFC 5903 §8.1 Group 19 ECDH,
  and Wycheproof `ecdh_secp256r1` tcId 1 test vectors.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

@[expose] public section

/-! ## 1. NIST P-256 Curve Parameters & Montgomery Constants -/

/-- NIST P-256 field prime `p256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def p256 : Nat :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- Weierstrass coefficient `a = -3 mod p256`. -/
def a256 : Nat := p256 - 3

/-- Weierstrass coefficient `b` (FIPS 186-4 / SEC 2 `secp256r1`). -/
def b256 : Nat :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- Subgroup order `n` of NIST P-256. -/
def n256 : Nat :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- NIST P-256 base point `G` x-coordinate. -/
def Gx : Nat :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- NIST P-256 base point `G` y-coordinate. -/
def Gy : Nat :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- Montgomery radix `R = 2^256`. -/
def p256R : Nat := 2 ^ 256

/-- Montgomery representation of `1`: `R mod p256`. -/
def p256RMod : Nat :=
  0x00000000fffffffeffffffffffffffffffffffff000000000000000000000001

/-- Montgomery conversion factor `R^2 mod p256`. -/
def p256R2 : Nat :=
  0x00000004fffffffdfffffffffffffffefffffffbffffffff0000000000000003

/-- Modular inverse `R⁻¹ mod p256`. -/
def p256RInv : Nat :=
  0xfffffffe00000003fffffffd0000000200000001fffffffe0000000300000000

/-- 64-bit little-endian limbs of `R mod p256`. -/
def rMod_0 : BitVec 64 := 0x0000000000000001#64
def rMod_1 : BitVec 64 := 0xffffffff00000000#64
def rMod_2 : BitVec 64 := 0xffffffffffffffff#64
def rMod_3 : BitVec 64 := 0x00000000fffffffe#64

/-- 64-bit little-endian limbs of `R^2 mod p256`. -/
def r2Mod_0 : BitVec 64 := 0x0000000000000003#64
def r2Mod_1 : BitVec 64 := 0xfffffffbffffffff#64
def r2Mod_2 : BitVec 64 := 0xfffffffffffffffe#64
def r2Mod_3 : BitVec 64 := 0x00000004fffffffd#64

/-! ## 2. Standard & Montgomery Field Arithmetic Modulo `p256` -/

/-- Canonical field addition `(a + b) mod p256`. -/
def fpAdd (a b : Nat) : Nat := (a + b) % p256

/-- Canonical field subtraction `(a - b) mod p256`. -/
def fpSub (a b : Nat) : Nat := (a % p256 + (p256 - b % p256)) % p256

/-- Canonical field negation `(-a) mod p256`. -/
def fpOpp (a : Nat) : Nat := (p256 - a % p256) % p256

/-- Canonical field multiplication `(a * b) mod p256`. -/
def fpMul (a b : Nat) : Nat := (a * b) % p256

/-- Canonical field squaring `(a * a) mod p256`. -/
def fpSqr (a : Nat) : Nat := (a * a) % p256

/-- Iterated field squaring `a^(2^k) mod p256`. -/
def fpSqrN : Nat → Nat → Nat
  | a, 0 => a % p256
  | a, k + 1 => fpSqrN (fpSqr a) k

/-- Fermat inversion `a^(p256 - 2) mod p256` (`0 ↦ 0`). -/
def fpInv (a : Nat) : Nat := (a ^ (p256 - 2)) % p256

/-- 255-squaring + 13-multiplication addition chain for `a^(p256 - 2) mod p256`. -/
def fpInvChain (a : Nat) : Nat :=
  let e2  := fpMul (fpSqr a) a
  let e4  := fpMul (fpSqrN e2 2) e2
  let e8  := fpMul (fpSqrN e4 4) e4
  let e16 := fpMul (fpSqrN e8 8) e8
  let e32 := fpMul (fpSqrN e16 16) e16
  let r   := fpMul (fpSqrN e32 32) a
  let r   := fpSqrN r 96
  let r   := fpMul (fpSqrN r 32) e32
  let r   := fpMul (fpSqrN r 32) e32
  let r   := fpMul (fpSqrN r 16) e16
  let r   := fpMul (fpSqrN r 8) e8
  let r   := fpMul (fpSqrN r 4) e4
  let r   := fpMul (fpSqrN r 2) e2
  fpMul (fpSqrN r 2) a

/-- Canonical Montgomery multiplication `(a * b * R⁻¹) mod p256` (matches `P256ADX.p256MontMul`). -/
def montMul (a b : Nat) : Nat := (a * b * p256RInv) % p256

/-- Canonical Montgomery squaring `(a * a * R⁻¹) mod p256` (matches `P256ADX.p256MontSqr`). -/
def montSqr (a : Nat) : Nat := (a * a * p256RInv) % p256

/-- Map standard field element into Montgomery domain: `(a * R) mod p256`. -/
def toMont (a : Nat) : Nat := (a * p256R) % p256

/-- Map Montgomery element back to standard domain: `(a * R⁻¹) mod p256`. -/
def fromMont (a : Nat) : Nat := (a * p256RInv) % p256

/-- Iterated Montgomery squaring `a^(2^k)` in Montgomery domain. -/
def montSqrN : Nat → Nat → Nat
  | a, 0 => a % p256
  | a, k + 1 => montSqrN (montSqr a) k

/-- 255-squaring + 13-multiplication Montgomery addition chain for `toMont (fromMont a)^(p-2)`.
Matches `p256_fe_inv` step-for-step. -/
def montInvChain (a : Nat) : Nat :=
  let e2  := montMul (montSqr a) a
  let e4  := montMul (montSqrN e2 2) e2
  let e8  := montMul (montSqrN e4 4) e4
  let e16 := montMul (montSqrN e8 8) e8
  let e32 := montMul (montSqrN e16 16) e16
  let r   := montMul (montSqrN e32 32) a
  let r   := montSqrN r 96
  let r   := montMul (montSqrN r 32) e32
  let r   := montMul (montSqrN r 32) e32
  let r   := montMul (montSqrN r 16) e16
  let r   := montMul (montSqrN r 8) e8
  let r   := montMul (montSqrN r 4) e4
  let r   := montMul (montSqrN r 2) e2
  montMul (montSqrN r 2) a

/-! ## 3. Affine & Jacobian Points, Complete Doubling / Addition, & Scalar Multiplication -/

/-- Affine point on NIST P-256 (`inf` encodes the point at infinity `O`). -/
inductive AffPt where
  | inf
  | pt (x y : Nat)
  deriving DecidableEq, Repr

/-- Curve membership predicate `y^2 ≡ x^3 - 3x + b (mod p256)` with canonical coordinates. -/
def AffPt.onCurve : AffPt → Prop
  | .inf => True
  | .pt x y =>
      x < p256 ∧ y < p256 ∧
      fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256

/-- Official NIST P-256 generator `G`. -/
def G_aff : AffPt := .pt Gx Gy

/-- Encode an affine point as `(x, y)` with `inf ↦ (0, 0)` (note `(0, 0)` is not on P-256). -/
def AffPt.toPair : AffPt → Nat × Nat
  | .inf => (0, 0)
  | .pt x y => (x % p256, y % p256)

/-- Decode a pair `(x, y)` with `(0, 0) ↦ inf`. -/
def AffPt.ofPair (x y : Nat) : AffPt :=
  if x % p256 = 0 ∧ y % p256 = 0 then .inf else .pt (x % p256) (y % p256)

/-- Jacobian point `(X, Y, Z)` representing `(X / Z^2, Y / Z^3)` (`Z ≠ 0`) or `O` (`Z = 0`). -/
structure JacPt where
  X : Nat
  Y : Nat
  Z : Nat
  deriving DecidableEq, Repr

/-- Point at infinity in Jacobian coordinates. -/
def JacPt.inf : JacPt := ⟨0, 0, 0⟩

/-- Canonical `< p256` coordinate bound for a Jacobian point. -/
def JacPt.canonical (P : JacPt) : Prop :=
  P.X < p256 ∧ P.Y < p256 ∧ P.Z < p256

/-- Jacobian Weierstrass curve equation `Y^2 ≡ X^3 - 3 X Z^4 + b Z^6 (mod p256)` (or `Z = 0`). -/
def JacPt.onCurve (P : JacPt) : Prop :=
  P.canonical ∧
  (P.Z = 0 ∨
    let Z2 := fpSqr P.Z
    let Z4 := fpSqr Z2
    let Z6 := fpMul Z4 Z2
    fpSqr P.Y = fpAdd (fpAdd (fpMul (fpSqr P.X) P.X) (fpMul a256 (fpMul P.X Z4))) (fpMul b256 Z6))

/-- Convert a standard-domain Jacobian point into Montgomery domain. -/
def jacToMont (P : JacPt) : JacPt :=
  ⟨toMont P.X, toMont P.Y, toMont P.Z⟩

/-- Convert a Montgomery-domain Jacobian point back into standard domain. -/
def jacFromMont (P : JacPt) : JacPt :=
  ⟨fromMont P.X, fromMont P.Y, fromMont P.Z⟩

/-- Jacobian negation `(X, Y, Z) ↦ (X, -Y mod p256, Z)`. -/
def jacNeg (P : JacPt) : JacPt :=
  ⟨P.X % p256, fpOpp P.Y, P.Z % p256⟩

/-- Complete branch-free Jacobian point doubling (`dbl-2001-b`, `a = -3`, 3M + 5S) in standard
domain. Automatically maps `Z = 0` and `Y = 0` to `Z_3 = 0` (`O`). -/
def jacDouble (P : JacPt) : JacPt :=
  let s0 := fpSqr P.Z
  let s1 := fpSqr P.Y
  let s2 := fpMul P.X s1
  let s3 := fpSub P.X s0
  let s4 := fpAdd P.X s0
  let s5 := fpMul s3 s4
  let s3 := fpAdd (fpAdd s5 s5) s5
  let s4 := fpAdd s2 s2
  let s4 := fpAdd s4 s4
  let s5 := fpAdd s4 s4
  let s2 := fpSqr s3
  let X3 := fpSub s2 s5
  let s5 := fpAdd P.Y P.Z
  let s5 := fpSqr s5
  let s5 := fpSub s5 s1
  let Z3 := fpSub s5 s0
  let s0 := fpSqr s1
  let s0 := fpAdd s0 s0
  let s0 := fpAdd s0 s0
  let s0 := fpAdd s0 s0
  let s4 := fpSub s4 X3
  let s4 := fpMul s3 s4
  let Y3 := fpSub s4 s0
  ⟨X3, Y3, Z3⟩

/-- Raw (incomplete) Jacobian addition core (`add-2007-bl`) computing `(Xa, Ya, Za)` together with
discriminants `(H, R)` where `H = U2 - U1` and `R = S2 - S1`. -/
def jacAddCore (P Q : JacPt) : JacPt × Nat × Nat :=
  let s0 := fpSqr P.Z
  let s1 := fpSqr Q.Z
  let s2 := fpMul P.X s1
  let s3 := fpMul Q.X s0
  let s1 := fpMul s1 Q.Z
  let s4 := fpMul P.Y s1
  let s0 := fpMul s0 P.Z
  let s5 := fpMul Q.Y s0
  let H  := fpSub s3 s2
  let R  := fpSub s5 s4
  let s3 := fpSqr H
  let s5 := fpMul H s3
  let V  := fpMul s2 s3
  let s3 := fpSqr R
  let Xa := fpSub (fpSub (fpSub s3 s5) V) V
  let Ya := fpSub (fpMul R (fpSub V Xa)) (fpMul s4 s5)
  let Za := fpMul (fpMul P.Z Q.Z) H
  (⟨Xa, Ya, Za⟩, H, R)

/-- Complete branch-free Jacobian point addition handling `O + Q`, `P + O`, `P + P`, and
`P + (-P)` uniformly. -/
def jacAdd (P Q : JacPt) : JacPt :=
  let dbl := jacDouble P
  let (addRes, H, R) := jacAddCore P Q
  let res1 := if H = 0 ∧ R = 0 then dbl else addRes
  let res2 := if Q.Z % p256 = 0 then ⟨P.X % p256, P.Y % p256, P.Z % p256⟩ else res1
  if P.Z % p256 = 0 then ⟨Q.X % p256, Q.Y % p256, Q.Z % p256⟩ else res2

/-- Montgomery-domain Jacobian doubling (`3M + 5S`, matches `p256_point_double` step-for-step). -/
def jacDoubleMont (P : JacPt) : JacPt :=
  let s0 := montSqr P.Z
  let s1 := montSqr P.Y
  let s2 := montMul P.X s1
  let s3 := fpSub P.X s0
  let s4 := fpAdd P.X s0
  let s5 := montMul s3 s4
  let s3 := fpAdd (fpAdd s5 s5) s5
  let s4 := fpAdd s2 s2
  let s4 := fpAdd s4 s4
  let s5 := fpAdd s4 s4
  let s2 := montSqr s3
  let X3 := fpSub s2 s5
  let s5 := fpAdd P.Y P.Z
  let s5 := montSqr s5
  let s5 := fpSub s5 s1
  let Z3 := fpSub s5 s0
  let s0 := montSqr s1
  let s0 := fpAdd s0 s0
  let s0 := fpAdd s0 s0
  let s0 := fpAdd s0 s0
  let s4 := fpSub s4 X3
  let s4 := montMul s3 s4
  let Y3 := fpSub s4 s0
  ⟨X3, Y3, Z3⟩

/-- Montgomery-domain raw Jacobian addition core. -/
def jacAddCoreMont (P Q : JacPt) : JacPt × Nat × Nat :=
  let s0 := montSqr P.Z
  let s1 := montSqr Q.Z
  let s2 := montMul P.X s1
  let s3 := montMul Q.X s0
  let s1 := montMul s1 Q.Z
  let s4 := montMul P.Y s1
  let s0 := montMul s0 P.Z
  let s5 := montMul Q.Y s0
  let H  := fpSub s3 s2
  let R  := fpSub s5 s4
  let s3 := montSqr H
  let s5 := montMul H s3
  let V  := montMul s2 s3
  let s3 := montSqr R
  let Xa := fpSub (fpSub (fpSub s3 s5) V) V
  let Ya := fpSub (montMul R (fpSub V Xa)) (montMul s4 s5)
  let Za := montMul (montMul P.Z Q.Z) H
  (⟨Xa, Ya, Za⟩, H, R)

/-- Montgomery-domain complete Jacobian point addition (matches `p256_point_add` step-for-step). -/
def jacAddMont (P Q : JacPt) : JacPt :=
  let dbl := jacDoubleMont P
  let (addRes, H, R) := jacAddCoreMont P Q
  let res1 := if H = 0 ∧ R = 0 then dbl else addRes
  let res2 := if Q.Z % p256 = 0 then ⟨P.X % p256, P.Y % p256, P.Z % p256⟩ else res1
  if P.Z % p256 = 0 then ⟨Q.X % p256, Q.Y % p256, Q.Z % p256⟩ else res2

/-- Single constant-time double-and-add step in standard domain. -/
def jacScalarStep (bit : Nat) (P acc : JacPt) : JacPt :=
  if bit = 0 then jacDouble acc else jacAdd (jacDouble acc) P

/-- Single constant-time double-and-add step in Montgomery domain. -/
def jacScalarStepMont (bit : Nat) (P acc : JacPt) : JacPt :=
  if bit = 0 then jacDoubleMont acc else jacAddMont (jacDoubleMont acc) P

/-- Constant-time MSB-first binary double-and-add loop (`rem` bits remaining) in standard domain. -/
def jacScalarMulLoop (k : Nat) (P : JacPt) : Nat → JacPt → JacPt
  | 0, acc => acc
  | rem + 1, acc =>
      jacScalarMulLoop k P rem (jacScalarStep ((k / 2 ^ rem) % 2) P acc)

/-- Constant-time MSB-first binary double-and-add loop in Montgomery domain (matches
`p256_scalarmult` step-for-step). -/
def jacScalarMulLoopMont (k : Nat) (P : JacPt) : Nat → JacPt → JacPt
  | 0, acc => acc
  | rem + 1, acc =>
      jacScalarMulLoopMont k P rem (jacScalarStepMont ((k / 2 ^ rem) % 2) P acc)

/-- Convert a standard-domain Jacobian point to affine `(x, y)` via Fermat inversion
(`fpInvChain`, proved equal to `z^(p256 - 2) mod p256`, with `Z = 0 ↦ (0, 0)`). -/
def jacToAffPair (P : JacPt) : Nat × Nat :=
  let zinv := fpInvChain P.Z
  let z2 := fpSqr zinv
  let z3 := fpMul z2 zinv
  (fpMul P.X z2, fpMul P.Y z3)

/-- Convert a Montgomery-domain Jacobian point to standard-domain affine `(x, y)` via
`montInvChain` and `fromMont` (matches `p256_scalarmult` epilogue step-for-step). -/
def jacToAffPairMont (P : JacPt) : Nat × Nat :=
  let zinv := montInvChain P.Z
  let z2 := montSqr zinv
  let z3 := montMul z2 zinv
  (fromMont (montMul P.X z2), fromMont (montMul P.Y z3))

/-- Pure standard-domain NIST P-256 scalar multiplication `(k, x, y) ↦ (ox, oy)`. -/
def p256ScalarMul (k x y : Nat) : Nat × Nat :=
  let xm := x % p256
  let ym := y % p256
  let P : JacPt := ⟨xm, ym, if xm = 0 ∧ ym = 0 then 0 else 1⟩
  jacToAffPair (jacScalarMulLoop k P 256 JacPt.inf)

/-- Check that Jacobian point `Q` represents affine `(x, y)` (`Z ≠ 0`, `X = x*Z^2`, `Y = y*Z^3`). -/
def jacRepresentsAff (Q : JacPt) (x y : Nat) : Prop :=
  Q.Z % p256 ≠ 0 ∧
  Q.X % p256 = fpMul x (fpSqr Q.Z) ∧
  Q.Y % p256 = fpMul y (fpMul (fpSqr Q.Z) Q.Z)

/-- Pure Montgomery-domain NIST P-256 scalar multiplication matching `p256_scalarmult` IR. -/
def p256ScalarMulMont (k x y : Nat) : Nat × Nat :=
  let xm := montMul (x % p256) p256R2
  let ym := montMul (y % p256) p256R2
  let zm := if x % p256 = 0 ∧ y % p256 = 0 then 0 else p256RMod
  jacToAffPairMont (jacScalarMulLoopMont k ⟨xm, ym, zm⟩ 256 JacPt.inf)

/-! ## 4. Official NIST P-256, RFC 5903 Group 19, & Wycheproof KAT Constants -/

/-- Official `2 * G` coordinates on NIST P-256. -/
def G2x : Nat := 0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978
def G2y : Nat := 0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1

/-- Official `3 * G` coordinates on NIST P-256. -/
def G3x : Nat := 0x5ecbe4d1a6330a44c8f7ef951d4bf165e6c6b721efada985fb41661bc6e7fd6c
def G3y : Nat := 0x8734640c4998ff7e374b06ce1a64a2ecd82ab036384fb83d9a79b127a27d5032

/-- Official `4 * G` coordinates on NIST P-256. -/
def G4x : Nat := 0xe2534a3532d08fbba02dde659ee62bd0031fe2db785596ef509302446b030852
def G4y : Nat := 0xe0f1575a4c633cc719dfee5fda862d764efc96c3f30ee0055c42c23f184ed8c6

/-- Official RFC 5903 §8.1 (Group 19: 256-bit Random ECP Group) test vectors. -/
def rfc5903_i_priv : Nat :=
  0xc88f01f510d9ac3f70a292daa2316de544e9aab8afe84049c62a9c57862d1433
def rfc5903_i_pubx : Nat :=
  0xdad0b65394221cf9b051e1feca5787d098dfe637fc90b9ef945d0c3772581180
def rfc5903_i_puby : Nat :=
  0x5271a0461cdb8252d61f1c456fa3e59ab1f45b33accf5f58389e0577b8990bb3
def rfc5903_r_priv : Nat :=
  0xc6ef9c5d78ae012a011164acb397ce2088685d8f06bf9be0b283ab46476bee53
def rfc5903_r_pubx : Nat :=
  0xd12dfb5289c8d4f81208b70270398c342296970a0bccb74c736fc7554494bf63
def rfc5903_r_puby : Nat :=
  0x56fbf3ca366cc23e8157854c13c58d6aac23f046ada30f8353e74f33039872ab
def rfc5903_shared_x : Nat :=
  0xd6840f6b42f6edafd13116e0e12565202fef8e9ece7dce03812464d04b9442de
def rfc5903_shared_y : Nat :=
  0x522bde0af0d8585b8def9c183b5ae38f50235206a8674ecb5d98edb20eb153a2

/-- Official Google Wycheproof `ecdh_secp256r1_test.json` tcId 1 vector. -/
def wycheproof1_priv : Nat :=
  0x0612465c89a023ab17855b0a6bcebfd3febb53aef84138647b5352e02c10c346
def wycheproof1_pubx : Nat :=
  0x62d5bd3372af75fe85a040715d0f502428e07046868b0bfdfa61d731afe44f26
def wycheproof1_puby : Nat :=
  0xac333a93a9e70a81cd5a95b5bf8d13990eb741c8c38872b4a07d275a014e30cf
def wycheproof1_shared_x : Nat :=
  0x53020d908b0219328b658b525f26780e3ae12bcd952bb25a93bc0895e1714285
def wycheproof1_shared_y : Nat :=
  0xb2ba871dd1652c3f467df15c6b70647efbcbbab5cbf7f55e6ff336f843d628a1

end

/-! ## 5. Field, Montgomery Isomorphism, & Addition-Chain Proofs (`<= std3`) -/

public section

theorem p256_pos : 0 < p256 := by decide
theorem p256_ne_zero : p256 ≠ 0 := by decide
theorem p256R_mod_eq : p256R % p256 = p256RMod := by decide
theorem p256R2_mod_eq : (p256R * p256R) % p256 = p256R2 := by decide
theorem p256R_mul_RInv : (p256R * p256RInv) % p256 = 1 := by decide
theorem p256RMod_lt : p256RMod < p256 := by decide
theorem p256R2_lt : p256R2 < p256 := by decide
theorem G_onCurve : G_aff.onCurve := by
  unfold G_aff AffPt.onCurve; decide

theorem rMod_limbs_val :
    rMod_0.toNat + 2 ^ 64 * (rMod_1.toNat + 2 ^ 64 * (rMod_2.toNat + 2 ^ 64 * rMod_3.toNat)) =
      p256RMod := by decide

theorem r2Mod_limbs_val :
    r2Mod_0.toNat + 2 ^ 64 * (r2Mod_1.toNat + 2 ^ 64 * (r2Mod_2.toNat + 2 ^ 64 * r2Mod_3.toNat)) =
      p256R2 := by decide

theorem fpAdd_lt (a b : Nat) : fpAdd a b < p256 := Nat.mod_lt _ p256_pos
theorem fpSub_lt (a b : Nat) : fpSub a b < p256 := Nat.mod_lt _ p256_pos
theorem fpOpp_lt (a : Nat) : fpOpp a < p256 := Nat.mod_lt _ p256_pos
theorem fpMul_lt (a b : Nat) : fpMul a b < p256 := Nat.mod_lt _ p256_pos
theorem fpSqr_lt (a : Nat) : fpSqr a < p256 := Nat.mod_lt _ p256_pos
theorem montMul_lt (a b : Nat) : montMul a b < p256 := Nat.mod_lt _ p256_pos
theorem montSqr_lt (a : Nat) : montSqr a < p256 := Nat.mod_lt _ p256_pos
theorem toMont_lt (a : Nat) : toMont a < p256 := Nat.mod_lt _ p256_pos
theorem fromMont_lt (a : Nat) : fromMont a < p256 := Nat.mod_lt _ p256_pos

theorem fpSub_eq_int_mod {a b : Nat} (ha : a < p256) (hb : b < p256) :
    (fpSub a b : Int) = ((a : Int) - (b : Int)) % (p256 : Int) := by
  unfold fpSub
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hle : b ≤ a
  · have h1 : a + (p256 - b) = (a - b) + p256 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
  · have h1 : a + (p256 - b) < p256 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : ((a : Int) - (b : Int)) % (p256 : Int) =
        (((a : Int) - (b : Int)) + (p256 : Int)) % (p256 : Int) := by
      rw [Int.add_emod_right]
    rw [h2]
    have h3 : (a : Int) - (b : Int) + (p256 : Int) = ((a + (p256 - b) : Nat) : Int) := by omega
    rw [h3, Int.emod_eq_of_lt (by omega) (by omega)]

theorem fpOpp_eq_of_lt {a : Nat} (ha : a < p256) :
    fpOpp a = (p256 - a) % p256 := by
  unfold fpOpp
  rw [Nat.mod_eq_of_lt ha]

theorem fpSub_int_cast (a b : Nat) :
    ((fpSub a b : Nat) : Int) % (p256 : Int) = ((a : Int) - (b : Int)) % (p256 : Int) := by
  have ha : a % p256 < p256 := Nat.mod_lt _ p256_pos
  have hb : b % p256 < p256 := Nat.mod_lt _ p256_pos
  have hs := fpSub_eq_int_mod ha hb
  have h1 : fpSub (a % p256) (b % p256) = fpSub a b := by
    simp only [fpSub, Nat.mod_mod]
  rw [h1] at hs
  rw [hs, Int.emod_emod]
  have ham : ((a % p256 : Nat) : Int) = (a : Int) % (p256 : Int) := by simp
  have hbm : ((b % p256 : Nat) : Int) = (b : Int) % (p256 : Int) := by simp
  rw [ham, hbm, Int.sub_emod]
  simp only [Int.emod_emod, ← Int.sub_emod]

theorem fpAdd_int_cast (a b : Nat) :
    ((fpAdd a b : Nat) : Int) % (p256 : Int) = ((a : Int) + (b : Int)) % (p256 : Int) := by
  simp [fpAdd]

theorem fpMul_int_cast (a b : Nat) :
    ((fpMul a b : Nat) : Int) % (p256 : Int) = ((a : Int) * (b : Int)) % (p256 : Int) := by
  simp [fpMul]

theorem fpSqr_int_cast (a : Nat) :
    ((fpSqr a : Nat) : Int) % (p256 : Int) = ((a : Int) * (a : Int)) % (p256 : Int) := by
  simp [fpSqr]

theorem fpOpp_int_cast (a : Nat) :
    ((fpOpp a : Nat) : Int) % (p256 : Int) = (-(a : Int)) % (p256 : Int) := by
  have h := fpSub_int_cast 0 a
  have h0 : fpSub 0 a = fpOpp a := by
    simp only [fpSub, fpOpp, Nat.zero_mod, Nat.zero_add]
  simpa [h0] using h

private theorem nat_eq_of_int_mod_eq {x y : Nat} (hx : x < p256) (hy : y < p256)
    (h : (x : Int) % (p256 : Int) = (y : Int) % (p256 : Int)) : x = y := by
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Int.ofNat.inj h

/-! ### Montgomery Ring Isomorphism Theorems -/

theorem toMont_mod (a : Nat) : toMont (a % p256) = toMont a := by
  unfold toMont; rw [Nat.mod_mul_mod]

theorem fromMont_mod (a : Nat) : fromMont (a % p256) = fromMont a := by
  unfold fromMont; rw [Nat.mod_mul_mod]

theorem fromMont_toMont (a : Nat) : fromMont (toMont a) = a % p256 := by
  unfold fromMont toMont
  calc ((a * p256R) % p256 * p256RInv) % p256
      = (a * p256R * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = (a * (p256R * p256RInv)) % p256 := by rw [Nat.mul_assoc]
    _ = (a * ((p256R * p256RInv) % p256)) % p256 := by rw [Nat.mul_mod_mod]
    _ = a % p256 := by rw [p256R_mul_RInv, Nat.mul_one]

theorem toMont_fromMont (a : Nat) : toMont (fromMont a) = a % p256 := by
  unfold toMont fromMont
  calc ((a * p256RInv) % p256 * p256R) % p256
      = (a * p256RInv * p256R) % p256 := by rw [Nat.mod_mul_mod]
    _ = (a * (p256R * p256RInv)) % p256 := by rw [Nat.mul_assoc, Nat.mul_comm p256RInv p256R]
    _ = (a * ((p256R * p256RInv) % p256)) % p256 := by rw [Nat.mul_mod_mod]
    _ = a % p256 := by rw [p256R_mul_RInv, Nat.mul_one]

theorem fromMont_zero : fromMont 0 = 0 := by decide
theorem toMont_zero : toMont 0 = 0 := by decide
theorem toMont_one : toMont 1 = p256RMod := by decide
theorem fromMont_RMod : fromMont p256RMod = 1 := by decide

theorem fromMont_eq_zero_iff (a : Nat) : fromMont a = 0 ↔ a % p256 = 0 := by
  constructor
  · intro h
    have h1 := congrArg toMont h
    rw [toMont_fromMont, toMont_zero] at h1
    exact h1
  · intro h
    rw [← fromMont_mod, h, fromMont_zero]

theorem montMul_R2 (a : Nat) : montMul a p256R2 = toMont a := by
  unfold montMul toMont
  have hrearr : a * (p256R * p256R) * p256RInv = a * p256R * (p256R * p256RInv) := by
    rw [← Nat.mul_assoc a p256R p256R, Nat.mul_assoc (a * p256R) p256R p256RInv]
  calc (a * p256R2 * p256RInv) % p256
      = (a * ((p256R * p256R) % p256) * p256RInv) % p256 := by rw [p256R2_mod_eq]
    _ = ((a * ((p256R * p256R) % p256)) % p256 * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = ((a * (p256R * p256R)) % p256 * p256RInv) % p256 := by rw [Nat.mul_mod_mod]
    _ = (a * (p256R * p256R) * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = (a * p256R * (p256R * p256RInv)) % p256 := by rw [hrearr]
    _ = (a * p256R * ((p256R * p256RInv) % p256)) % p256 := by rw [Nat.mul_mod_mod]
    _ = (a * p256R) % p256 := by rw [p256R_mul_RInv, Nat.mul_one]

theorem montMul_one (a : Nat) : montMul a 1 = fromMont a := by
  unfold montMul fromMont; simp

theorem fromMont_fpAdd (a b : Nat) :
    fromMont (fpAdd a b) = fpAdd (fromMont a) (fromMont b) := by
  unfold fromMont fpAdd
  calc ((a + b) % p256 * p256RInv) % p256
      = ((a + b) * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = (a * p256RInv + b * p256RInv) % p256 := by rw [Nat.add_mul]
    _ = ((a * p256RInv) % p256 + (b * p256RInv) % p256) % p256 := by rw [Nat.add_mod]

theorem fromMont_fpSub (a b : Nat) :
    fromMont (fpSub a b) = fpSub (fromMont a) (fromMont b) := by
  refine nat_eq_of_int_mod_eq (fromMont_lt _) (fpSub_lt _ _) ?_
  rw [fpSub_int_cast]
  have hf : ∀ x : Nat, ((fromMont x : Nat) : Int) % (p256 : Int) =
      ((x : Int) * (p256RInv : Int)) % (p256 : Int) := fun x => by
    simp [fromMont]
  have hsub := fpSub_int_cast a b
  have hmul_mod : ∀ x y : Int, (x % (p256 : Int) * y) % (p256 : Int) = (x * y) % (p256 : Int) :=
    fun x y => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  calc ((fromMont (fpSub a b) : Nat) : Int) % (p256 : Int)
      = (((fpSub a b : Nat) : Int) * (p256RInv : Int)) % (p256 : Int) := hf _
    _ = ((((fpSub a b : Nat) : Int) % (p256 : Int)) * (p256RInv : Int)) % (p256 : Int) :=
          (hmul_mod _ _).symm
    _ = ((((a : Int) - (b : Int)) % (p256 : Int)) * (p256RInv : Int)) % (p256 : Int) := by
          rw [hsub]
    _ = (((a : Int) - (b : Int)) * (p256RInv : Int)) % (p256 : Int) := hmul_mod _ _
    _ = ((a : Int) * (p256RInv : Int) - (b : Int) * (p256RInv : Int)) % (p256 : Int) := by
          rw [Int.sub_mul]
    _ = ((((a : Int) * (p256RInv : Int)) % (p256 : Int)) -
          (((b : Int) * (p256RInv : Int)) % (p256 : Int))) % (p256 : Int) := by
          rw [Int.sub_emod]
    _ = ((((fromMont a : Nat) : Int) % (p256 : Int)) -
          (((fromMont b : Nat) : Int) % (p256 : Int))) % (p256 : Int) := by
          rw [← hf a, ← hf b]
    _ = ((fromMont a : Nat) - (fromMont b : Nat)) % (p256 : Int) := by
          rw [← Int.sub_emod]

theorem fromMont_fpOpp (a : Nat) : fromMont (fpOpp a) = fpOpp (fromMont a) := by
  have h := fromMont_fpSub 0 a
  have h0 : ∀ x, fpSub 0 x = fpOpp x := fun x => by
    simp only [fpSub, fpOpp, Nat.zero_mod, Nat.zero_add]
  simpa [h0, fromMont_zero] using h

theorem fromMont_montMul (a b : Nat) :
    fromMont (montMul a b) = fpMul (fromMont a) (fromMont b) := by
  unfold fromMont montMul fpMul
  have hrearr : a * b * p256RInv * p256RInv = (a * p256RInv) * (b * p256RInv) := by
    rw [Nat.mul_assoc a b, Nat.mul_comm b p256RInv, ← Nat.mul_assoc a p256RInv,
      Nat.mul_assoc (a * p256RInv), Nat.mul_comm p256RInv b]
  calc ((a * b * p256RInv) % p256 * p256RInv) % p256
      = (a * b * p256RInv * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = ((a * p256RInv) * (b * p256RInv)) % p256 := by rw [hrearr]
    _ = (((a * p256RInv) % p256) * ((b * p256RInv) % p256)) % p256 := by rw [Nat.mul_mod]

theorem fromMont_montSqr (a : Nat) :
    fromMont (montSqr a) = fpSqr (fromMont a) :=
  fromMont_montMul a a

theorem fromMont_montSqrN (a : Nat) :
    ∀ k, fromMont (montSqrN a k) = fpSqrN (fromMont a) k
  | 0 => by simp [montSqrN, fpSqrN, fromMont_mod, Nat.mod_eq_of_lt (fromMont_lt a)]
  | k + 1 => by
      simp only [montSqrN, fpSqrN]
      rw [fromMont_montSqrN _ k, fromMont_montSqr]

theorem fromMont_montInvChain (a : Nat) :
    fromMont (montInvChain a) = fpInvChain (fromMont a) := by
  unfold montInvChain fpInvChain
  simp only [fromMont_montMul, fromMont_montSqr, fromMont_montSqrN]

/-! ### Fermat Addition-Chain Exactness (`fpInvChain a = a^(p256 - 2) mod p256`) -/

private theorem fpMul_pow (a e1 e2 : Nat) :
    fpMul (a ^ e1 % p256) (a ^ e2 % p256) = a ^ (e1 + e2) % p256 := by
  unfold fpMul
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]

private theorem fpSqr_pow (a e : Nat) :
    fpSqr (a ^ e % p256) = a ^ (2 * e) % p256 := by
  have h := fpMul_pow a e e
  simpa [fpSqr, fpMul, Nat.two_mul] using h

private theorem fpSqrN_pow (a : Nat) :
    ∀ k e, fpSqrN (a ^ e % p256) k = a ^ (2 ^ k * e) % p256
  | 0, e => by simp [fpSqrN]
  | k + 1, e => by
      simp only [fpSqrN]
      rw [fpSqr_pow, fpSqrN_pow a k (2 * e)]
      congr 2
      rw [Nat.pow_succ, Nat.mul_assoc]

private theorem fpSqrN_mul_pow (a : Nat) {e1 k e2 e3 : Nat}
    (he : 2 ^ k * e1 + e2 = e3) :
    fpMul (fpSqrN (a ^ e1 % p256) k) (a ^ e2 % p256) = a ^ e3 % p256 := by
  rw [fpSqrN_pow, fpMul_pow, he]

private theorem fpSqrN_mul_a (a : Nat) {e1 k e3 : Nat}
    (he : 2 ^ k * e1 + 1 = e3) :
    fpMul (fpSqrN (a ^ e1 % p256) k) a = a ^ e3 % p256 := by
  rw [fpSqrN_pow]
  unfold fpMul
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, ← Nat.add_one, he]

private theorem fpSqrN_only (a : Nat) {e1 k e3 : Nat}
    (he : 2 ^ k * e1 = e3) :
    fpSqrN (a ^ e1 % p256) k = a ^ e3 % p256 := by
  rw [fpSqrN_pow, he]

theorem fpInvChain_eq_fpInv (a : Nat) : fpInvChain a = fpInv a := by
  unfold fpInvChain fpInv
  dsimp only
  have he2 : fpMul (fpSqr a) a = a ^ 3 % p256 := by
    unfold fpMul fpSqr
    rw [Nat.mod_mul_mod, show a * a * a = a ^ 3 by simp [Nat.pow_succ]]
  rw [he2]
  rw [fpSqrN_mul_pow a (e1 := 3) (k := 2) (e2 := 3) (e3 := 0xf) (by decide)]
  rw [fpSqrN_mul_pow a (e1 := 0xf) (k := 4) (e2 := 0xf) (e3 := 0xff) (by decide)]
  rw [fpSqrN_mul_pow a (e1 := 0xff) (k := 8) (e2 := 0xff) (e3 := 0xffff) (by decide)]
  rw [fpSqrN_mul_pow a (e1 := 0xffff) (k := 16) (e2 := 0xffff) (e3 := 0xffffffff) (by decide)]
  rw [fpSqrN_mul_a a (e1 := 0xffffffff) (k := 32) (e3 := 0xffffffff00000001) (by decide)]
  rw [fpSqrN_only a (e1 := 0xffffffff00000001) (k := 96)
    (e3 := 0xffffffff00000001000000000000000000000000) (by decide)]
  rw [fpSqrN_mul_pow a (e1 := 0xffffffff00000001000000000000000000000000) (k := 32)
    (e2 := 0xffffffff) (e3 := 0xffffffff00000001000000000000000000000000ffffffff) (by decide)]
  rw [fpSqrN_mul_pow a (e1 := 0xffffffff00000001000000000000000000000000ffffffff) (k := 32)
    (e2 := 0xffffffff) (e3 := 0xffffffff00000001000000000000000000000000ffffffffffffffff)
    (by decide)]
  rw [fpSqrN_mul_pow a
    (e1 := 0xffffffff00000001000000000000000000000000ffffffffffffffff) (k := 16)
    (e2 := 0xffff) (e3 := 0xffffffff00000001000000000000000000000000ffffffffffffffffffff)
    (by decide)]
  rw [fpSqrN_mul_pow a
    (e1 := 0xffffffff00000001000000000000000000000000ffffffffffffffffffff) (k := 8)
    (e2 := 0xff) (e3 := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffff)
    (by decide)]
  rw [fpSqrN_mul_pow a
    (e1 := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffff) (k := 4)
    (e2 := 0xf) (e3 := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffff)
    (by decide)]
  rw [fpSqrN_mul_pow a
    (e1 := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffff) (k := 2)
    (e2 := 3) (e3 := 0x3fffffffc00000004000000000000000000000003fffffffffffffffffffffff)
    (by decide)]
  rw [fpSqrN_mul_a a
    (e1 := 0x3fffffffc00000004000000000000000000000003fffffffffffffffffffffff) (k := 2)
    (e3 := p256 - 2) (by decide)]

theorem fromMont_montInvChain_eq_fpInv (a : Nat) :
    fromMont (montInvChain a) = fpInv (fromMont a) := by
  rw [fromMont_montInvChain, fpInvChain_eq_fpInv]

/-! ## 6. Complete Jacobian Doubling, Addition, & Curve-Preservation Proofs -/

theorem jacDouble_canonical (P : JacPt) : (jacDouble P).canonical :=
  ⟨fpSub_lt _ _, fpSub_lt _ _, fpSub_lt _ _⟩

theorem jacDoubleMont_canonical (P : JacPt) : (jacDoubleMont P).canonical :=
  ⟨fpSub_lt _ _, fpSub_lt _ _, fpSub_lt _ _⟩

theorem jacAdd_canonical (P Q : JacPt) : (jacAdd P Q).canonical := by
  unfold jacAdd jacAddCore
  dsimp only
  split
  · exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
  · split
    · exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
    · split
      · exact jacDouble_canonical P
      · exact ⟨fpSub_lt _ _, fpSub_lt _ _, fpMul_lt _ _⟩

theorem jacAddMont_canonical (P Q : JacPt) : (jacAddMont P Q).canonical := by
  unfold jacAddMont jacAddCoreMont
  dsimp only
  split
  · exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
  · split
    · exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
    · split
      · exact jacDoubleMont_canonical P
      · exact ⟨fpSub_lt _ _, fpSub_lt _ _, montMul_lt _ _⟩

theorem jacNeg_canonical (P : JacPt) : (jacNeg P).canonical :=
  ⟨Nat.mod_lt _ p256_pos, fpOpp_lt _, Nat.mod_lt _ p256_pos⟩

theorem jacFromMont_double (P : JacPt) :
    jacFromMont (jacDoubleMont P) = jacDouble (jacFromMont P) := by
  unfold jacFromMont jacDoubleMont jacDouble
  dsimp only
  simp only [fromMont_fpAdd, fromMont_fpSub, fromMont_montMul, fromMont_montSqr]

theorem jacFromMont_add (P Q : JacPt) :
    jacFromMont (jacAddMont P Q) = jacAdd (jacFromMont P) (jacFromMont Q) := by
  unfold jacAddMont jacAdd jacAddCoreMont jacAddCore
  dsimp only
  have hH : fromMont (fpSub (montMul Q.X (montSqr P.Z)) (montMul P.X (montSqr Q.Z))) =
      fpSub (fpMul (fromMont Q.X) (fpSqr (fromMont P.Z)))
        (fpMul (fromMont P.X) (fpSqr (fromMont Q.Z))) := by
    simp only [fromMont_fpSub, fromMont_montMul, fromMont_montSqr]
  have hR : fromMont (fpSub (montMul Q.Y (montMul (montSqr P.Z) P.Z))
        (montMul P.Y (montMul (montSqr Q.Z) Q.Z))) =
      fpSub (fpMul (fromMont Q.Y) (fpMul (fpSqr (fromMont P.Z)) (fromMont P.Z)))
        (fpMul (fromMont P.Y) (fpMul (fpSqr (fromMont Q.Z)) (fromMont Q.Z))) := by
    simp only [fromMont_fpSub, fromMont_montMul, fromMont_montSqr]
  have hZ1 : P.Z % p256 = 0 ↔ fromMont P.Z % p256 = 0 := by
    rw [Nat.mod_eq_of_lt (fromMont_lt _), fromMont_eq_zero_iff]
  have hZ2 : Q.Z % p256 = 0 ↔ fromMont Q.Z % p256 = 0 := by
    rw [Nat.mod_eq_of_lt (fromMont_lt _), fromMont_eq_zero_iff]
  have hHz : fpSub (montMul Q.X (montSqr P.Z)) (montMul P.X (montSqr Q.Z)) = 0 ↔
      fpSub (fpMul (fromMont Q.X) (fpSqr (fromMont P.Z)))
        (fpMul (fromMont P.X) (fpSqr (fromMont Q.Z))) = 0 := by
    rw [← hH, fromMont_eq_zero_iff, Nat.mod_eq_of_lt (fpSub_lt _ _)]
  have hRz : fpSub (montMul Q.Y (montMul (montSqr P.Z) P.Z))
        (montMul P.Y (montMul (montSqr Q.Z) Q.Z)) = 0 ↔
      fpSub (fpMul (fromMont Q.Y) (fpMul (fpSqr (fromMont P.Z)) (fromMont P.Z)))
        (fpMul (fromMont P.Y) (fpMul (fpSqr (fromMont Q.Z)) (fromMont Q.Z))) = 0 := by
    rw [← hR, fromMont_eq_zero_iff, Nat.mod_eq_of_lt (fpSub_lt _ _)]
  by_cases hz1 : P.Z % p256 = 0
  · have hz1' := hZ1.mp hz1
    simp only [hz1, ↓reduceIte, jacFromMont, hz1', fromMont_mod,
      Nat.mod_eq_of_lt (fromMont_lt _)]
  · have hz1' : fromMont P.Z ≠ 0 := by
      have h := mt hZ1.mpr hz1
      rwa [Nat.mod_eq_of_lt (fromMont_lt _)] at h
    by_cases hz2 : Q.Z % p256 = 0
    · have hz2' : fromMont Q.Z = 0 := (fromMont_eq_zero_iff Q.Z).mpr hz2
      simp only [hz1, hz2, ↓reduceIte, jacFromMont, fromMont_mod,
        Nat.mod_eq_of_lt (fromMont_lt _), hz1', hz2', Nat.zero_mod]
    · have hz2' : fromMont Q.Z ≠ 0 := by
        have h := mt hZ2.mpr hz2
        rwa [Nat.mod_eq_of_lt (fromMont_lt _)] at h
      by_cases hhr : fpSub (montMul Q.X (montSqr P.Z)) (montMul P.X (montSqr Q.Z)) = 0 ∧
          fpSub (montMul Q.Y (montMul (montSqr P.Z) P.Z))
            (montMul P.Y (montMul (montSqr Q.Z) Q.Z)) = 0
      · have hhr' : _ ∧ _ := ⟨hHz.mp hhr.1, hRz.mp hhr.2⟩
        simp only [hz1, hz2, hhr, and_self, ↓reduceIte]
        have hz1m : (jacFromMont P).Z % p256 ≠ 0 := by
          simpa [jacFromMont, Nat.mod_eq_of_lt (fromMont_lt _)] using hz1'
        have hz2m : (jacFromMont Q).Z % p256 ≠ 0 := by
          simpa [jacFromMont, Nat.mod_eq_of_lt (fromMont_lt _)] using hz2'
        have hhrm : fpSub (fpMul (jacFromMont Q).X (fpSqr (jacFromMont P).Z))
            (fpMul (jacFromMont P).X (fpSqr (jacFromMont Q).Z)) = 0 ∧
          fpSub (fpMul (jacFromMont Q).Y (fpMul (fpSqr (jacFromMont P).Z) (jacFromMont P).Z))
            (fpMul (jacFromMont P).Y (fpMul (fpSqr (jacFromMont Q).Z) (jacFromMont Q).Z)) = 0 :=
          hhr'
        have hif_goal : jacFromMont (jacDoubleMont P) = jacDouble (jacFromMont P) :=
          jacFromMont_double P
        simpa only [jacAddCore, hz1m, hz2m, hhrm, and_self, ↓reduceIte] using hif_goal
      · have hhr' : ¬ (_ ∧ _) := fun h => hhr ⟨hHz.mpr h.1, hRz.mpr h.2⟩
        simp only [hz1, hz2, hhr, ↓reduceIte, jacFromMont, Nat.mod_eq_of_lt (fromMont_lt _),
          hz1', hz2', hhr', fromMont_fpSub, fromMont_montMul, fromMont_montSqr]

theorem jacFromMont_neg (P : JacPt) :
    jacFromMont (jacNeg P) = jacNeg (jacFromMont P) := by
  simp only [jacFromMont, jacNeg, fromMont_mod, fromMont_fpOpp,
    Nat.mod_eq_of_lt (fromMont_lt _)]

theorem jacFromMont_scalarStep (bit : Nat) (P acc : JacPt) :
    jacFromMont (jacScalarStepMont bit P acc) =
      jacScalarStep bit (jacFromMont P) (jacFromMont acc) := by
  unfold jacScalarStepMont jacScalarStep
  by_cases hb : bit = 0
  · simp only [hb, ↓reduceIte, jacFromMont_double]
  · simp only [hb, ↓reduceIte, jacFromMont_add, jacFromMont_double]

theorem jacScalarMulLoopMont_succ (k : Nat) (P : JacPt) (rem : Nat) (acc : JacPt) :
    jacScalarMulLoopMont k P (rem + 1) acc =
      jacScalarMulLoopMont k P rem (jacScalarStepMont ((k / 2 ^ rem) % 2) P acc) := rfl

theorem jacScalarMulLoop_succ (k : Nat) (P : JacPt) (rem : Nat) (acc : JacPt) :
    jacScalarMulLoop k P (rem + 1) acc =
      jacScalarMulLoop k P rem (jacScalarStep ((k / 2 ^ rem) % 2) P acc) := rfl

theorem jacFromMont_scalarMulLoop (k : Nat) (P : JacPt) (rem : Nat) :
    ∀ acc,
      jacFromMont (jacScalarMulLoopMont k P rem acc) =
        jacScalarMulLoop k (jacFromMont P) rem (jacFromMont acc) := by
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro acc
    rw [jacScalarMulLoopMont_succ, jacScalarMulLoop_succ, ih, jacFromMont_scalarStep]

theorem jacToAffPair_eq_fpInv (P : JacPt) :
    jacToAffPair P =
      (fpMul P.X (fpSqr (fpInv P.Z)), fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) := by
  unfold jacToAffPair
  rw [fpInvChain_eq_fpInv]

theorem jacToAffPairMont_eq (P : JacPt) :
    jacToAffPairMont P = jacToAffPair (jacFromMont P) := by
  unfold jacToAffPairMont jacToAffPair jacFromMont
  simp only [fromMont_montMul, fromMont_montSqr, fromMont_montInvChain]

/-- Exact equivalence between Montgomery-domain `p256ScalarMulMont` and standard-domain
`p256ScalarMul` for all scalars `k` and affine coordinates `(x, y)`. -/
theorem p256ScalarMulMont_eq_p256ScalarMul (k x y : Nat) :
    p256ScalarMulMont k x y = p256ScalarMul k x y := by
  unfold p256ScalarMulMont p256ScalarMul
  rw [jacToAffPairMont_eq, jacFromMont_scalarMulLoop]
  have hinf : jacFromMont JacPt.inf = JacPt.inf := by
    simp [jacFromMont, JacPt.inf, fromMont_zero]
  have hP : jacFromMont
      ⟨montMul (x % p256) p256R2, montMul (y % p256) p256R2,
        if x % p256 = 0 ∧ y % p256 = 0 then 0 else p256RMod⟩ =
      ⟨x % p256, y % p256, if x % p256 = 0 ∧ y % p256 = 0 then 0 else 1⟩ := by
    unfold jacFromMont
    rw [montMul_R2, montMul_R2, fromMont_toMont, fromMont_toMont, Nat.mod_mod, Nat.mod_mod]
    split <;> simp [fromMont_zero, fromMont_RMod]
  rw [hinf, hP]

/-! ### Congruence Mod `p256` Helpers & Complete Edge-Case Laws -/

/-- Congruence modulo `p256` on `Int`. -/
private def Cong (a b : Int) : Prop := a % (p256 : Int) = b % (p256 : Int)

private theorem cong_refl (a : Int) : Cong a a := rfl
private theorem cong_symm {a b : Int} (h : Cong a b) : Cong b a := h.symm
private theorem cong_trans {a b c : Int} (h1 : Cong a b) (h2 : Cong b c) : Cong a c := h1.trans h2

private theorem cong_add {a a' b b' : Int} (ha : Cong a a') (hb : Cong b b') :
    Cong (a + b) (a' + b') := by
  unfold Cong at *; rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem cong_sub {a a' b b' : Int} (ha : Cong a a') (hb : Cong b b') :
    Cong (a - b) (a' - b') := by
  unfold Cong at *; rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem cong_mul {a a' b b' : Int} (ha : Cong a a') (hb : Cong b b') :
    Cong (a * b) (a' * b') := by
  unfold Cong at *; rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem cong_neg {a a' : Int} (ha : Cong a a') : Cong (-a) (-a') := by
  have h := cong_sub (cong_refl 0) ha
  simpa [Cong] using h

private theorem cong_fpAdd {a b : Nat} {a' b' : Int}
    (ha : Cong (a : Int) a') (hb : Cong (b : Int) b') :
    Cong ((fpAdd a b : Nat) : Int) (a' + b') :=
  cong_trans (fpAdd_int_cast a b) (cong_add ha hb)

private theorem cong_fpSub {a b : Nat} {a' b' : Int}
    (ha : Cong (a : Int) a') (hb : Cong (b : Int) b') :
    Cong ((fpSub a b : Nat) : Int) (a' - b') :=
  cong_trans (fpSub_int_cast a b) (cong_sub ha hb)

private theorem cong_fpOpp {a : Nat} {a' : Int} (ha : Cong (a : Int) a') :
    Cong ((fpOpp a : Nat) : Int) (-a') :=
  cong_trans (fpOpp_int_cast a) (cong_neg ha)

private theorem cong_fpMul {a b : Nat} {a' b' : Int}
    (ha : Cong (a : Int) a') (hb : Cong (b : Int) b') :
    Cong ((fpMul a b : Nat) : Int) (a' * b') :=
  cong_trans (fpMul_int_cast a b) (cong_mul ha hb)

private theorem cong_fpSqr {a : Nat} {a' : Int} (ha : Cong (a : Int) a') :
    Cong ((fpSqr a : Nat) : Int) (a' * a') :=
  cong_trans (fpSqr_int_cast a) (cong_mul ha ha)

private theorem cong_of_eq {a b : Int} (h : a = b) : Cong a b := congrArg (· % (p256 : Int)) h

private theorem cong_zero_iff (a b : Int) : Cong a b ↔ Cong (a - b) 0 := by
  unfold Cong
  constructor
  · intro h; rw [Int.sub_emod, h, Int.sub_self]
  · intro h
    have h1 : a = (a - b) + b := by omega
    rw [h1, Int.add_emod, h, Int.zero_emod, Int.zero_add, Int.emod_emod]

private theorem a256_cong : Cong (a256 : Int) (-3 : Int) := by unfold Cong; decide

private theorem jacDouble_coords_cong (P : JacPt) :
    let X1 : Int := P.X
    let Y1 : Int := P.Y
    let Z1 : Int := P.Z
    let delta := Z1 * Z1
    let gamma := Y1 * Y1
    let beta := X1 * gamma
    let alpha := 3 * ((X1 - delta) * (X1 + delta))
    let X3 := alpha * alpha - 8 * beta
    let Z3 := (Y1 + Z1) * (Y1 + Z1) - gamma - delta
    let Y3 := alpha * (4 * beta - X3) - 8 * (gamma * gamma)
    Cong ((jacDouble P).X : Int) X3 ∧
    Cong ((jacDouble P).Y : Int) Y3 ∧
    Cong ((jacDouble P).Z : Int) Z3 := by
  dsimp only [jacDouble]
  have h0 := cong_fpSqr (cong_refl (P.Z : Int))
  have h1 := cong_fpSqr (cong_refl (P.Y : Int))
  have h2 := cong_fpMul (cong_refl (P.X : Int)) h1
  have h3 := cong_fpSub (cong_refl (P.X : Int)) h0
  have h4 := cong_fpAdd (cong_refl (P.X : Int)) h0
  have h5 := cong_fpMul h3 h4
  have ha0 := cong_fpAdd (cong_fpAdd h5 h5) h5
  have ha : Cong _ (3 * (((P.X : Int) - P.Z * P.Z) * (P.X + P.Z * P.Z))) :=
    cong_trans ha0 (cong_of_eq (by omega))
  have hb2 := cong_fpAdd h2 h2
  have hb4 := cong_fpAdd hb2 hb2
  have hb4' : Cong _ (4 * ((P.X : Int) * (P.Y * P.Y))) :=
    cong_trans hb4 (cong_of_eq (by omega))
  have hb8 := cong_fpAdd hb4' hb4'
  have hb8' : Cong _ (8 * ((P.X : Int) * (P.Y * P.Y))) :=
    cong_trans hb8 (cong_of_eq (by omega))
  have hX3 := cong_fpSub (cong_fpSqr ha) hb8'
  have hZ3 := cong_fpSub (cong_fpSub (cong_fpSqr (cong_fpAdd (cong_refl (P.Y : Int))
    (cong_refl (P.Z : Int)))) h1) h0
  have hg2 := cong_fpSqr h1
  have hg4 := cong_fpAdd hg2 hg2
  have hg8 := cong_fpAdd hg4 hg4
  have hg16 := cong_fpAdd hg8 hg8
  have hg8' : Cong _ (8 * (((P.Y : Int) * P.Y) * (P.Y * P.Y))) :=
    cong_trans hg16 (cong_of_eq (by omega))
  have hY3 := cong_fpSub (cong_fpMul ha (cong_fpSub hb4' hX3)) hg8'
  exact ⟨hX3, hY3, hZ3⟩

private theorem jacAddCore_coords_cong (P Q : JacPt) :
    let U1 : Int := (P.X : Int) * (Q.Z * Q.Z)
    let S1 : Int := (P.Y : Int) * (Q.Z * Q.Z * Q.Z)
    let U2 : Int := (Q.X : Int) * (P.Z * P.Z)
    let S2 : Int := (Q.Y : Int) * (P.Z * P.Z * P.Z)
    let Z12 : Int := (P.Z : Int) * Q.Z
    let H := U2 - U1
    let R := S2 - S1
    let H2 := H * H
    let H3 := H * H2
    let V := U1 * H2
    let Xa := R * R - H3 - V - V
    let Ya := R * (V - Xa) - S1 * H3
    let Za := Z12 * H
    Cong ((jacAddCore P Q).1.X : Int) Xa ∧
    Cong ((jacAddCore P Q).1.Y : Int) Ya ∧
    Cong ((jacAddCore P Q).1.Z : Int) Za := by
  dsimp only [jacAddCore]
  have hs0 := cong_fpSqr (cong_refl (P.Z : Int))
  have hs1 := cong_fpSqr (cong_refl (Q.Z : Int))
  have hU1 := cong_fpMul (cong_refl (P.X : Int)) hs1
  have hU2 := cong_fpMul (cong_refl (Q.X : Int)) hs0
  have hZ2c := cong_fpMul hs1 (cong_refl (Q.Z : Int))
  have hS1 := cong_fpMul (cong_refl (P.Y : Int)) hZ2c
  have hZ1c := cong_fpMul hs0 (cong_refl (P.Z : Int))
  have hS2 := cong_fpMul (cong_refl (Q.Y : Int)) hZ1c
  have hH := cong_fpSub hU2 hU1
  have hR := cong_fpSub hS2 hS1
  have hH2 := cong_fpSqr hH
  have hH3 := cong_fpMul hH hH2
  have hV := cong_fpMul hU1 hH2
  have hXa := cong_fpSub (cong_fpSub (cong_fpSub (cong_fpSqr hR) hH3) hV) hV
  have hYa := cong_fpSub (cong_fpMul hR (cong_fpSub hV hXa)) (cong_fpMul hS1 hH3)
  have hZa := cong_fpMul (cong_fpMul (cong_refl (P.Z : Int)) (cong_refl (Q.Z : Int))) hH
  exact ⟨hXa, hYa, hZa⟩

theorem jacDouble_inf {P : JacPt} (hZ : P.Z % p256 = 0) : (jacDouble P).Z = 0 := by
  refine nat_eq_of_int_mod_eq (fpSub_lt _ _) p256_pos ?_
  have hZ3 := (jacDouble_coords_cong P).2.2
  have hZi : Cong (P.Z : Int) 0 := by unfold Cong; exact_mod_cast hZ
  have h1 : Cong (((P.Y : Int) + P.Z) * (P.Y + P.Z) - P.Y * P.Y - P.Z * P.Z)
      (((P.Y : Int) + 0) * (P.Y + 0) - P.Y * P.Y - 0 * 0) :=
    cong_sub (cong_sub (cong_mul (cong_add (cong_refl _) hZi) (cong_add (cong_refl _) hZi))
      (cong_refl _)) (cong_mul hZi hZi)
  exact cong_trans hZ3 (cong_trans h1 (cong_of_eq (by grind)))

theorem jacDouble_two_torsion {P : JacPt} (hY : P.Y % p256 = 0) : (jacDouble P).Z = 0 := by
  refine nat_eq_of_int_mod_eq (fpSub_lt _ _) p256_pos ?_
  have hZ3 := (jacDouble_coords_cong P).2.2
  have hYi : Cong (P.Y : Int) 0 := by unfold Cong; exact_mod_cast hY
  have h1 : Cong (((P.Y : Int) + P.Z) * (P.Y + P.Z) - P.Y * P.Y - P.Z * P.Z)
      ((0 + (P.Z : Int)) * (0 + P.Z) - 0 * 0 - P.Z * P.Z) :=
    cong_sub (cong_sub (cong_mul (cong_add hYi (cong_refl _)) (cong_add hYi (cong_refl _)))
      (cong_mul hYi hYi)) (cong_refl _)
  exact cong_trans hZ3 (cong_trans h1 (cong_of_eq (by grind)))

theorem jacAdd_left_inf {P Q : JacPt} (hP : P.Z % p256 = 0) (hQ : Q.canonical) :
    jacAdd P Q = Q := by
  unfold jacAdd
  simp only [hP, ↓reduceIte, Nat.mod_eq_of_lt hQ.1, Nat.mod_eq_of_lt hQ.2.1,
    Nat.mod_eq_of_lt hQ.2.2]

theorem jacAdd_right_inf {P Q : JacPt} (hP : P.Z % p256 ≠ 0) (hPc : P.canonical)
    (hQ : Q.Z % p256 = 0) :
    jacAdd P Q = P := by
  unfold jacAdd
  have hP0 : P.Z ≠ 0 := fun h => hP (by simp [h])
  simp only [hP0, hQ, ↓reduceIte, Nat.mod_eq_of_lt hPc.1, Nat.mod_eq_of_lt hPc.2.1,
    Nat.mod_eq_of_lt hPc.2.2]

theorem jacAdd_self_of_Z_ne {P : JacPt} (hZ : P.Z % p256 ≠ 0) :
    jacAdd P P = jacDouble P := by
  unfold jacAdd jacAddCore
  dsimp only
  have hsub0 : ∀ x : Nat, fpSub x x = 0 := fun x => by
    refine nat_eq_of_int_mod_eq (fpSub_lt _ _) p256_pos ?_
    rw [fpSub_int_cast]; simp
  simp only [hZ, ↓reduceIte, hsub0, and_self]

theorem jacAdd_neg_inf {P : JacPt} (hZ : P.Z % p256 ≠ 0)
    (hnondeg : P.Y % p256 = 0 ∨ (2 * P.Y * (P.Z * P.Z * P.Z)) % p256 ≠ 0) :
    (jacAdd P (jacNeg P)).Z = 0 := by
  unfold jacAdd jacAddCore jacNeg
  dsimp only
  have hZ' : (P.Z % p256) % p256 ≠ 0 := by rwa [Nat.mod_mod]
  have hUeq : fpMul (P.X % p256) (fpSqr P.Z) = fpMul P.X (fpSqr (P.Z % p256)) := by
    unfold fpMul fpSqr; simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  have hH0 : fpSub (fpMul (P.X % p256) (fpSqr P.Z)) (fpMul P.X (fpSqr (P.Z % p256))) = 0 := by
    rw [hUeq]
    refine nat_eq_of_int_mod_eq (fpSub_lt _ _) p256_pos ?_
    rw [fpSub_int_cast]; simp
  simp only [hZ, hZ', ↓reduceIte, hH0]
  split
  · rename_i hR
    rcases hnondeg with hY0 | h2YZ
    · exact jacDouble_two_torsion hY0
    · exfalso
      have hZm : Cong ((P.Z % p256 : Nat) : Int) (P.Z : Int) := by
        unfold Cong; simp
      have hZ3 : Cong ((fpMul (fpSqr P.Z) P.Z : Nat) : Int) ((P.Z : Int) * P.Z * P.Z) :=
        cong_fpMul (cong_fpSqr (cong_refl _)) (cong_refl _)
      have hZ3' : Cong ((fpMul (fpSqr (P.Z % p256)) (P.Z % p256) : Nat) : Int)
          ((P.Z : Int) * P.Z * P.Z) :=
        cong_fpMul (cong_fpSqr hZm) hZm
      have hRcong : Cong ((fpSub (fpMul (fpOpp P.Y) (fpMul (fpSqr P.Z) P.Z))
          (fpMul P.Y (fpMul (fpSqr (P.Z % p256)) (P.Z % p256))) : Nat) : Int)
          (-(P.Y : Int) * ((P.Z : Int) * P.Z * P.Z) - (P.Y : Int) * ((P.Z : Int) * P.Z * P.Z)) :=
        cong_fpSub (cong_fpMul (cong_fpOpp (cong_refl _)) hZ3)
          (cong_fpMul (cong_refl _) hZ3')
      rw [hR.2] at hRcong
      have hneg := cong_neg hRcong
      have h2i : Cong ((2 * P.Y * (P.Z * P.Z * P.Z) : Nat) : Int) 0 :=
        cong_trans (cong_of_eq (by push_cast; grind)) (cong_symm hneg)
      unfold Cong at h2i
      exact h2YZ (by exact_mod_cast h2i)
  · simp [fpMul]

/-! ### Unconditional Polynomial Identities: Curve Preservation & Affine Correspondence -/

/-- Low-degree core identity for Jacobian doubling (`Y2 = Y1^2`, `Z2 = Z1^2`). -/
private theorem jacDouble_poly_core (X1 Y2 Z2 b : Int) :
    let beta := X1 * Y2
    let alpha := 3 * ((X1 - Z2) * (X1 + Z2))
    let X3 := alpha * alpha - 8 * beta
    let Y3 := alpha * (4 * beta - X3) - 8 * (Y2 * Y2)
    Y3 * Y3 - (X3 * X3 * X3 - 3 * X3 * (16 * (Y2 * Y2) * (Z2 * Z2)) +
      b * (64 * (Y2 * Y2 * Y2) * (Z2 * Z2 * Z2))) =
      64 * (Y2 * Y2 * Y2) * (Y2 - (X1 * X1 * X1 - 3 * X1 * (Z2 * Z2) + b * (Z2 * Z2 * Z2))) := by
  dsimp only
  let A := 3 * ((X1 - Z2) * (X1 + Z2))
  let B := X1 * Y2
  let X3 := A * A - 8 * B
  let Y3 := A * (4 * B - X3) - 8 * (Y2 * Y2)
  have h1 : Y3 * Y3 - X3 * X3 * X3 =
      64 * (Y2 * Y2 * Y2 * Y2) + 512 * (B * B * B) - 48 * (A * A) * (B * B) +
      16 * (A * A * A) * (Y2 * Y2) - 192 * A * B * (Y2 * Y2) := by
    dsimp only [Y3, X3]; grind
  have hA : A + 3 * (Z2 * Z2) - 3 * (X1 * X1) = 0 := by dsimp only [A]; grind
  have hA2 : 8 * (X1 * X1 * X1) - 3 * A * X1 - 6 * X1 * (Z2 * Z2) =
      3 * X1 * (Z2 * Z2) - X1 * X1 * X1 := by dsimp only [A]; grind
  have h2 : 512 * (B * B * B) - 48 * (A * A) * (B * B) + 16 * (A * A * A) * (Y2 * Y2) -
      192 * A * B * (Y2 * Y2) + 3 * X3 * (16 * (Y2 * Y2) * (Z2 * Z2)) =
      16 * (A * A) * (Y2 * Y2) * (A + 3 * (Z2 * Z2) - 3 * (X1 * X1)) +
      64 * (Y2 * Y2 * Y2) * (8 * (X1 * X1 * X1) - 3 * A * X1 - 6 * X1 * (Z2 * Z2)) := by
    dsimp only [X3, B]; grind
  rw [hA, hA2] at h2
  change Y3 * Y3 - (X3 * X3 * X3 - 3 * X3 * (16 * (Y2 * Y2) * (Z2 * Z2)) +
      b * (64 * (Y2 * Y2 * Y2) * (Z2 * Z2 * Z2))) =
    64 * (Y2 * Y2 * Y2) * (Y2 - (X1 * X1 * X1 - 3 * X1 * (Z2 * Z2) + b * (Z2 * Z2 * Z2)))
  grind

/-- Pure `Int` polynomial identity for Jacobian doubling (`dbl-2001-b`). -/
private theorem jacDouble_poly_int (X1 Y1 Z1 b : Int) :
    let delta := Z1 * Z1
    let gamma := Y1 * Y1
    let beta := X1 * gamma
    let alpha := 3 * ((X1 - delta) * (X1 + delta))
    let X3 := alpha * alpha - 8 * beta
    let Z3 := (Y1 + Z1) * (Y1 + Z1) - gamma - delta
    let Y3 := alpha * (4 * beta - X3) - 8 * (gamma * gamma)
    Y3 * Y3 - (X3 * X3 * X3 - 3 * X3 * (Z3 * Z3 * Z3 * Z3) + b * (Z3 * Z3 * Z3 * Z3 * Z3 * Z3)) =
      64 * (Y1 * Y1 * Y1 * Y1 * Y1 * Y1) *
        (Y1 * Y1 - (X1 * X1 * X1 - 3 * X1 * (Z1 * Z1 * Z1 * Z1) +
          b * (Z1 * Z1 * Z1 * Z1 * Z1 * Z1))) := by
  dsimp only
  have hZ3 : (Y1 + Z1) * (Y1 + Z1) - Y1 * Y1 - Z1 * Z1 = 2 * Y1 * Z1 := by grind
  rw [hZ3]
  have hZ3_4 : 2 * Y1 * Z1 * (2 * Y1 * Z1) * (2 * Y1 * Z1) * (2 * Y1 * Z1) =
      16 * ((Y1 * Y1) * (Y1 * Y1)) * ((Z1 * Z1) * (Z1 * Z1)) := by grind
  have hZ3_6 : 2 * Y1 * Z1 * (2 * Y1 * Z1) * (2 * Y1 * Z1) * (2 * Y1 * Z1) *
      (2 * Y1 * Z1) * (2 * Y1 * Z1) =
      64 * ((Y1 * Y1) * (Y1 * Y1) * (Y1 * Y1)) * ((Z1 * Z1) * (Z1 * Z1) * (Z1 * Z1)) := by grind
  have hY6 : Y1 * Y1 * Y1 * Y1 * Y1 * Y1 = (Y1 * Y1) * (Y1 * Y1) * (Y1 * Y1) := by grind
  have hZ4 : Z1 * Z1 * Z1 * Z1 = (Z1 * Z1) * (Z1 * Z1) := by grind
  have hZ6 : Z1 * Z1 * Z1 * Z1 * Z1 * Z1 = (Z1 * Z1) * (Z1 * Z1) * (Z1 * Z1) := by grind
  rw [hZ3_6, hZ3_4, hY6, hZ6, hZ4]
  exact jacDouble_poly_core X1 (Y1 * Y1) (Z1 * Z1) b

/-- Pure `Int` polynomial identity for Jacobian addition core (`add-2007-bl`). -/
private theorem jacAdd_poly_int (U1 S1 U2 S2 Z12 b : Int) :
    let H := U2 - U1
    let R := S2 - S1
    let H2 := H * H
    let H3 := H * H2
    let V := U1 * H2
    let Xa := R * R - H3 - V - V
    let Ya := R * (V - Xa) - S1 * H3
    let Za := Z12 * H
    let e1 := S1 * S1 - (U1 * U1 * U1 - 3 * U1 * (Z12 * Z12 * Z12 * Z12) +
      b * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12))
    let e2 := S2 * S2 - (U2 * U2 * U2 - 3 * U2 * (Z12 * Z12 * Z12 * Z12) +
      b * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12))
    let W := H3 * (3 * V + H3 - R * R)
    Ya * Ya - (Xa * Xa * Xa - 3 * Xa * (Za * Za * Za * Za) + b * (Za * Za * Za * Za * Za * Za)) =
      (H3 * H3 + W) * e1 - W * e2 := by
  dsimp only
  let H := U2 - U1
  let R := S2 - S1
  let H2 := H * H
  let H3 := H * H2
  let V := U1 * H2
  let Z4 := Z12 * Z12 * Z12 * Z12
  let Z6 := Z12 * Z12 * Z12 * Z12 * Z12 * Z12
  let Q := 3 * V + H3 - R * R
  let Xa := R * R - H3 - V - V
  let Ya := R * (V - Xa) - S1 * H3
  have hZa4 : (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) = H2 * H2 * Z4 := by
    dsimp only [H2, Z4]; grind
  have hZa6 : (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) =
      H3 * H3 * Z6 := by
    dsimp only [H3, H2, Z6]; grind
  have hU2 : U2 = U1 + H := by dsimp only [H]; grind
  have hS2 : S2 = S1 + R := by dsimp only [R]; grind
  have hYa : Ya = R * Q - S1 * H3 := by dsimp only [Ya, Q, Xa]; grind
  have hdiff :
      (S1 + R) * (S1 + R) - ((U1 + H) * (U1 + H) * (U1 + H) - 3 * (U1 + H) * Z4 + b * Z6) -
      (S1 * S1 - (U1 * U1 * U1 - 3 * U1 * Z4 + b * Z6)) =
      2 * S1 * R + R * R - (3 * U1 * U1 * H + 3 * U1 * H2 + H3 - 3 * H * Z4) := by
    dsimp only [H2, H3]; grind
  -- Rewrite in terms of (U1, H, R, S1, Z4, Z6, b) where U2 = U1 + H, S2 = S1 + R:
  change Ya * Ya - (Xa * Xa * Xa - 3 * Xa * ((Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H)) +
      b * ((Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H) * (Z12 * H))) =
    (H3 * H3 + H3 * Q) * (S1 * S1 - (U1 * U1 * U1 - 3 * U1 * Z4 + b * Z6)) -
    H3 * Q * (S2 * S2 - (U2 * U2 * U2 - 3 * U2 * Z4 + b * Z6))
  rw [hZa6, hZa4, hU2, hS2, hYa]
  -- Eliminate S1 and b*Z6 directly:
  have hcore :
      (R * Q - S1 * H3) * (R * Q - S1 * H3) - (Xa * Xa * Xa - 3 * Xa * (H2 * H2 * Z4) +
        b * (H3 * H3 * Z6)) -
      ((H3 * H3 + H3 * Q) * (S1 * S1 - (U1 * U1 * U1 - 3 * U1 * Z4 + b * Z6)) -
        H3 * Q * ((S1 + R) * (S1 + R) - ((U1 + H) * (U1 + H) * (U1 + H) -
          3 * (U1 + H) * Z4 + b * Z6))) =
      R * R * Q * Q - Xa * Xa * Xa + 3 * Xa * H2 * H2 * Z4 +
        (H3 * H3 + H3 * Q) * (U1 * U1 * U1 - 3 * U1 * Z4) +
        H3 * Q * (R * R - ((U1 + H) * (U1 + H) * (U1 + H) - 3 * (U1 + H) * Z4)) := by
    grind
  have hzero :
      R * R * Q * Q - Xa * Xa * Xa + 3 * Xa * H2 * H2 * Z4 +
        (H3 * H3 + H3 * Q) * (U1 * U1 * U1 - 3 * U1 * Z4) +
        H3 * Q * (R * R - ((U1 + H) * (U1 + H) * (U1 + H) - 3 * (U1 + H) * Z4)) = 0 := by
    have hZ4c : 3 * Xa * H2 * H2 - (H3 * H3 + H3 * Q) * (3 * U1) + H3 * Q * (3 * (U1 + H)) = 0 := by
      dsimp only [Xa, Q, V, H3, H2]; grind
    have hrest : R * R * Q * Q - Xa * Xa * Xa + (H3 * H3 + H3 * Q) * (U1 * U1 * U1) +
        H3 * Q * (R * R - (U1 + H) * (U1 + H) * (U1 + H)) = 0 := by
      -- Substitute Xa = R^2 - H3 - 2V, Q = 3V + H3 - R^2 = V - Xa!
      have hQeq : Q = V - Xa := by dsimp only [Q, Xa]; grind
      have hH3U : (U1 + H) * (U1 + H) * (U1 + H) - U1 * U1 * U1 =
          3 * U1 * U1 * H + 3 * U1 * H2 + H3 := by dsimp only [H2, H3]; grind
      have hstep : (H3 * H3 + H3 * Q) * (U1 * U1 * U1) +
          H3 * Q * (R * R - (U1 + H) * (U1 + H) * (U1 + H)) =
          V * V * V + H3 * Q * (R * R - 3 * U1 * U1 * H - 3 * U1 * H2 - H3) := by
        have hV3 : V * V * V = H3 * H3 * (U1 * U1 * U1) := by dsimp only [V, H3, H2]; grind
        rw [hV3]; grind
      have hfactor : H3 * (3 * U1 * U1 * H + 3 * U1 * H2 + H3) =
          3 * V * V + 3 * V * H3 + H3 * H3 := by
        dsimp only [V, H3, H2]; grind
      have hmain_gen : ∀ R2 V0 H30 : Int,
          R2 * (3 * V0 + H30 - R2) * (3 * V0 + H30 - R2) -
          (R2 - H30 - V0 - V0) * (R2 - H30 - V0 - V0) * (R2 - H30 - V0 - V0) +
          V0 * V0 * V0 +
          (3 * V0 + H30 - R2) * (H30 * R2 - (3 * V0 * V0 + 3 * V0 * H30 + H30 * H30)) = 0 := by
        intros; grind
      have hmain := hmain_gen (R * R) V H3
      have hmain' : R * R * Q * Q - Xa * Xa * Xa + V * V * V +
          Q * (H3 * R * R - (3 * V * V + 3 * V * H3 + H3 * H3)) = 0 := by
        rw [Int.mul_assoc H3 R R]
        simpa only [Q, Xa] using hmain
      rw [← hfactor] at hmain'
      grind
    grind
  grind

private theorem curveRhs_cong (P : JacPt) :
    Cong ((fpAdd (fpAdd (fpMul (fpSqr P.X) P.X)
        (fpMul a256 (fpMul P.X (fpSqr (fpSqr P.Z)))))
        (fpMul b256 (fpMul (fpSqr (fpSqr P.Z)) (fpSqr P.Z))) : Nat) : Int)
      ((P.X : Int) * P.X * P.X - 3 * P.X * (P.Z * P.Z * P.Z * P.Z) +
        (b256 : Int) * (P.Z * P.Z * P.Z * P.Z * P.Z * P.Z)) := by
  have hZ2 := cong_fpSqr (cong_refl (P.Z : Int))
  have hZ4 := cong_fpSqr hZ2
  have hZ6 := cong_fpMul hZ4 hZ2
  have hX3 := cong_fpMul (cong_fpSqr (cong_refl (P.X : Int))) (cong_refl (P.X : Int))
  have haX := cong_fpMul a256_cong (cong_fpMul (cong_refl (P.X : Int)) hZ4)
  have hbZ := cong_fpMul (cong_refl (b256 : Int)) hZ6
  refine cong_trans (cong_fpAdd (cong_fpAdd hX3 haX) hbZ) (cong_of_eq ?_)
  grind

private theorem jacOnCurve_iff_cong {P : JacPt} (hc : P.canonical) :
    P.onCurve ↔
      P.Z = 0 ∨
      Cong ((P.Y : Int) * P.Y - ((P.X : Int) * P.X * P.X -
        3 * P.X * (P.Z * P.Z * P.Z * P.Z) +
        (b256 : Int) * (P.Z * P.Z * P.Z * P.Z * P.Z * P.Z))) 0 := by
  unfold JacPt.onCurve
  have hL := cong_fpSqr (cong_refl (P.Y : Int))
  have hR := curveRhs_cong P
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hc, ?_⟩⟩
  · rcases h with hZ | hEq
    · exact Or.inl hZ
    · right
      rw [← cong_zero_iff]
      exact cong_trans (cong_symm hL)
        (cong_trans (congrArg (fun n : Nat => (n : Int) % (p256 : Int)) hEq) hR)
  · rcases h with hZ | hEq
    · exact Or.inl hZ
    · right
      rw [← cong_zero_iff] at hEq
      exact nat_eq_of_int_mod_eq (fpSqr_lt _) (fpAdd_lt _ _)
        (cong_trans hL (cong_trans hEq (cong_symm hR)))

private theorem curveEval_cong {X X' Y Y' Z Z' : Int}
    (hX : Cong X X') (hY : Cong Y Y') (hZ : Cong Z Z') :
    Cong (Y * Y - (X * X * X - 3 * X * (Z * Z * Z * Z) +
      (b256 : Int) * (Z * Z * Z * Z * Z * Z)))
      (Y' * Y' - (X' * X' * X' - 3 * X' * (Z' * Z' * Z' * Z') +
        (b256 : Int) * (Z' * Z' * Z' * Z' * Z' * Z'))) := by
  have hZ2 := cong_mul hZ hZ
  have hZ4 := cong_mul hZ2 hZ2
  have hZ4' : Cong (Z * Z * Z * Z) (Z' * Z' * Z' * Z') := by
    have ha : Z * Z * Z * Z = (Z * Z) * (Z * Z) := by grind
    have hb : Z' * Z' * Z' * Z' = (Z' * Z') * (Z' * Z') := by grind
    rw [ha, hb]; exact hZ4
  have hZ6' : Cong (Z * Z * Z * Z * Z * Z) (Z' * Z' * Z' * Z' * Z' * Z') := by
    have ha : Z * Z * Z * Z * Z * Z = (Z * Z * Z * Z) * (Z * Z) := by grind
    have hb : Z' * Z' * Z' * Z' * Z' * Z' = (Z' * Z' * Z' * Z') * (Z' * Z') := by grind
    rw [ha, hb]; exact cong_mul hZ4' hZ2
  exact cong_sub (cong_mul hY hY)
    (cong_add (cong_sub (cong_mul (cong_mul hX hX) hX)
      (cong_mul (cong_mul (cong_refl 3) hX) hZ4'))
      (cong_mul (cong_refl _) hZ6'))

/-- Jacobian negation preserves curve membership unconditionally. -/
theorem jacNeg_onCurve {P : JacPt} (hP : P.onCurve) : (jacNeg P).onCurve := by
  have hc := jacNeg_canonical P
  rw [jacOnCurve_iff_cong hc]
  have hP' := (jacOnCurve_iff_cong hP.1).mp hP
  rcases hP' with hZ | hEq
  · left; simp [jacNeg, hZ]
  · right
    have hX : Cong ((jacNeg P).X : Int) (P.X : Int) := by
      simp [jacNeg, Nat.mod_eq_of_lt hP.1.1, Cong]
    have hZ' : Cong ((jacNeg P).Z : Int) (P.Z : Int) := by
      simp [jacNeg, Nat.mod_eq_of_lt hP.1.2.2, Cong]
    have hY : Cong ((jacNeg P).Y : Int) (-(P.Y : Int)) := cong_fpOpp (cong_refl _)
    have hE := curveEval_cong hX hY hZ'
    have hnegSq : (-(P.Y : Int)) * (-(P.Y : Int)) = (P.Y : Int) * P.Y := by grind
    rw [hnegSq] at hE
    exact cong_trans hE hEq

/-- Complete Jacobian doubling preserves curve membership unconditionally. -/
theorem jacDouble_onCurve {P : JacPt} (hP : P.onCurve) : (jacDouble P).onCurve := by
  have hc := jacDouble_canonical P
  rw [jacOnCurve_iff_cong hc]
  have hP' := (jacOnCurve_iff_cong hP.1).mp hP
  rcases hP' with hZ | hEq
  · left; exact jacDouble_inf (by simp [hZ])
  · right
    obtain ⟨hX3, hY3, hZ3⟩ := jacDouble_coords_cong P
    have hE := curveEval_cong hX3 hY3 hZ3
    have hpoly := jacDouble_poly_int (P.X : Int) (P.Y : Int) (P.Z : Int) (b256 : Int)
    dsimp only at hpoly
    have hmul : Cong (64 * ((P.Y : Int) * P.Y * P.Y * P.Y * P.Y * P.Y) *
        ((P.Y : Int) * P.Y - ((P.X : Int) * P.X * P.X - 3 * P.X * (P.Z * P.Z * P.Z * P.Z) +
          (b256 : Int) * (P.Z * P.Z * P.Z * P.Z * P.Z * P.Z)))) 0 := by
      simpa [Cong] using cong_mul (cong_refl (64 * ((P.Y : Int) * P.Y * P.Y * P.Y * P.Y * P.Y))) hEq
    exact cong_trans hE (cong_trans (cong_of_eq hpoly) hmul)

/-- Complete Jacobian addition preserves curve membership unconditionally. -/
theorem jacAdd_onCurve {P Q : JacPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (jacAdd P Q).onCurve := by
  by_cases hPZ : P.Z % p256 = 0
  · rw [jacAdd_left_inf hPZ hQ.1]; exact hQ
  · by_cases hQZ : Q.Z % p256 = 0
    · rw [jacAdd_right_inf hPZ hP.1 hQZ]; exact hP
    · have hPZ0 : P.Z ≠ 0 := fun h => hPZ (by simp [h])
      have hQZ0 : Q.Z ≠ 0 := fun h => hQZ (by simp [h])
      unfold jacAdd
      simp only [hPZ, hQZ, ↓reduceIte]
      split
      · exact jacDouble_onCurve hP
      · have hc : (jacAddCore P Q).1.canonical := by
          unfold jacAddCore; exact ⟨fpSub_lt _ _, fpSub_lt _ _, fpMul_lt _ _⟩
        rw [jacOnCurve_iff_cong hc]
        right
        have hPe := ((jacOnCurve_iff_cong hP.1).mp hP).resolve_left hPZ0
        have hQe := ((jacOnCurve_iff_cong hQ.1).mp hQ).resolve_left hQZ0
        obtain ⟨hXa, hYa, hZa⟩ := jacAddCore_coords_cong P Q
        have hE := curveEval_cong hXa hYa hZa
        let U1 : Int := (P.X : Int) * (Q.Z * Q.Z)
        let S1 : Int := (P.Y : Int) * (Q.Z * Q.Z * Q.Z)
        let U2 : Int := (Q.X : Int) * (P.Z * P.Z)
        let S2 : Int := (Q.Y : Int) * (P.Z * P.Z * P.Z)
        let Z12 : Int := (P.Z : Int) * Q.Z
        have hpoly := jacAdd_poly_int U1 S1 U2 S2 Z12 (b256 : Int)
        dsimp only at hpoly
        have he1 : Cong (S1 * S1 - (U1 * U1 * U1 - 3 * U1 * (Z12 * Z12 * Z12 * Z12) +
            (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12))) 0 := by
          have hid : S1 * S1 - (U1 * U1 * U1 - 3 * U1 * (Z12 * Z12 * Z12 * Z12) +
              (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12)) =
              ((Q.Z : Int) * Q.Z * Q.Z * Q.Z * Q.Z * Q.Z) *
              ((P.Y : Int) * P.Y - ((P.X : Int) * P.X * P.X -
                3 * P.X * (P.Z * P.Z * P.Z * P.Z) +
                (b256 : Int) * (P.Z * P.Z * P.Z * P.Z * P.Z * P.Z))) := by
            dsimp only [U1, S1, Z12]; grind
          exact cong_trans (cong_of_eq hid)
            (by simpa [Cong] using cong_mul (cong_refl _) hPe)
        have he2 : Cong (S2 * S2 - (U2 * U2 * U2 - 3 * U2 * (Z12 * Z12 * Z12 * Z12) +
            (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12))) 0 := by
          have hid : S2 * S2 - (U2 * U2 * U2 - 3 * U2 * (Z12 * Z12 * Z12 * Z12) +
              (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12)) =
              ((P.Z : Int) * P.Z * P.Z * P.Z * P.Z * P.Z) *
              ((Q.Y : Int) * Q.Y - ((Q.X : Int) * Q.X * Q.X -
                3 * Q.X * (Q.Z * Q.Z * Q.Z * Q.Z) +
                (b256 : Int) * (Q.Z * Q.Z * Q.Z * Q.Z * Q.Z * Q.Z))) := by
            dsimp only [U2, S2, Z12]; grind
          exact cong_trans (cong_of_eq hid)
            (by simpa [Cong] using cong_mul (cong_refl _) hQe)
        let H := U2 - U1
        let R := S2 - S1
        let H2 := H * H
        let H3 := H * H2
        let V := U1 * H2
        let W := H3 * (3 * V + H3 - R * R)
        have hcomb : Cong ((H3 * H3 + W) *
            (S1 * S1 - (U1 * U1 * U1 - 3 * U1 * (Z12 * Z12 * Z12 * Z12) +
              (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12))) -
            W * (S2 * S2 - (U2 * U2 * U2 - 3 * U2 * (Z12 * Z12 * Z12 * Z12) +
              (b256 : Int) * (Z12 * Z12 * Z12 * Z12 * Z12 * Z12)))) 0 := by
          have h1 := cong_sub (cong_mul (cong_refl (H3 * H3 + W)) he1) (cong_mul (cong_refl W) he2)
          simpa [Cong] using h1
        exact cong_trans hE (cong_trans (cong_of_eq hpoly) hcomb)

/-- Exact Jacobian-to-affine correspondence for `jacDouble`: whenever `P = (X1, Y1, Z1)`
represents affine `(x1, y1)` and `lam` is the tangent slope `2 * y1 * lam ≡ 3 * x1^2 - 3 (mod p)`,
`jacDouble P` represents `(lam^2 - 2*x1, lam*(x1 - x3) - y1)` with `Z3 ≡ 2 * y1 * Z1^4`. -/
theorem jacDouble_affine (P : JacPt) (x1 y1 lam : Int)
    (hX1 : (P.X : Int) % (p256 : Int) = (x1 * P.Z * P.Z) % (p256 : Int))
    (hY1 : (P.Y : Int) % (p256 : Int) = (y1 * P.Z * P.Z * P.Z) % (p256 : Int))
    (hlam : (2 * y1 * lam) % (p256 : Int) = (3 * x1 * x1 - 3) % (p256 : Int)) :
    let x3 := lam * lam - 2 * x1
    let y3 := lam * (x1 - x3) - y1
    let Q := jacDouble P
    (Q.Z : Int) % (p256 : Int) = (2 * y1 * P.Z * P.Z * P.Z * P.Z) % (p256 : Int) ∧
    (Q.X : Int) % (p256 : Int) = (x3 * Q.Z * Q.Z) % (p256 : Int) ∧
    (Q.Y : Int) % (p256 : Int) = (y3 * Q.Z * Q.Z * Q.Z) % (p256 : Int) := by
  dsimp only
  obtain ⟨hX3, hY3, hZ3⟩ := jacDouble_coords_cong P
  change Cong (P.X : Int) _ at hX1
  change Cong (P.Y : Int) _ at hY1
  change Cong (2 * y1 * lam) _ at hlam
  let Z : Int := P.Z
  have hZ3' : Cong ((jacDouble P).Z : Int) (2 * y1 * Z * Z * Z * Z) := by
    have hsub := cong_sub (cong_sub (cong_mul (cong_add hY1 (cong_refl Z))
      (cong_add hY1 (cong_refl Z))) (cong_mul hY1 hY1)) (cong_refl (Z * Z))
    exact cong_trans hZ3 (cong_trans hsub (cong_of_eq (by dsimp only [Z]; grind)))
  have halpha : Cong (3 * (((P.X : Int) - Z * Z) * (P.X + Z * Z)))
      (lam * (2 * y1 * Z * Z * Z * Z)) := by
    have h1 := cong_mul (cong_refl 3) (cong_mul (cong_sub hX1 (cong_refl (Z * Z)))
      (cong_add hX1 (cong_refl (Z * Z))))
    have h2 : 3 * ((x1 * Z * Z - Z * Z) * (x1 * Z * Z + Z * Z)) =
        (3 * x1 * x1 - 3) * (Z * Z * Z * Z) := by grind
    have h3 := cong_mul (cong_symm hlam) (cong_refl (Z * Z * Z * Z))
    have h4 : 2 * y1 * lam * (Z * Z * Z * Z) = lam * (2 * y1 * Z * Z * Z * Z) := by grind
    exact cong_trans h1 (cong_trans (cong_of_eq h2) (cong_trans h3 (cong_of_eq h4)))
  have hbeta : Cong ((P.X : Int) * ((P.Y : Int) * P.Y))
      (x1 * (y1 * y1) * (Z * Z * Z * Z * Z * Z * Z * Z)) := by
    have h1 := cong_mul hX1 (cong_mul hY1 hY1)
    exact cong_trans h1 (cong_of_eq (by dsimp only [Z]; grind))
  have hX3' : Cong ((jacDouble P).X : Int)
      ((lam * lam - 2 * x1) * (2 * y1 * Z * Z * Z * Z) * (2 * y1 * Z * Z * Z * Z)) := by
    have h1 := cong_sub (cong_mul halpha halpha) (cong_mul (cong_refl 8) hbeta)
    exact cong_trans hX3 (cong_trans h1 (cong_of_eq (by grind)))
  have hX3_fin : Cong ((jacDouble P).X : Int)
      ((lam * lam - 2 * x1) * (jacDouble P).Z * (jacDouble P).Z) := by
    have h2 := cong_mul (cong_mul (cong_refl (lam * lam - 2 * x1)) (cong_symm hZ3'))
      (cong_symm hZ3')
    exact cong_trans hX3' h2
  have hgamma2 : Cong (((P.Y : Int) * P.Y) * (P.Y * P.Y))
      (y1 * y1 * y1 * y1 * (Z * Z * Z * Z * Z * Z * Z * Z * Z * Z * Z * Z)) := by
    have h1 := cong_mul (cong_mul hY1 hY1) (cong_mul hY1 hY1)
    exact cong_trans h1 (cong_of_eq (by dsimp only [Z]; grind))
  have hY3' : Cong ((jacDouble P).Y : Int)
      ((lam * (x1 - (lam * lam - 2 * x1)) - y1) *
        (2 * y1 * Z * Z * Z * Z) * (2 * y1 * Z * Z * Z * Z) * (2 * y1 * Z * Z * Z * Z)) := by
    have h1 := cong_sub
      (cong_mul halpha (cong_sub (cong_mul (cong_refl 4) hbeta)
        (cong_trans (cong_symm hX3) hX3')))
      (cong_mul (cong_refl 8) hgamma2)
    exact cong_trans hY3 (cong_trans h1 (cong_of_eq (by grind)))
  have hY3_fin : Cong ((jacDouble P).Y : Int)
      ((lam * (x1 - (lam * lam - 2 * x1)) - y1) *
        (jacDouble P).Z * (jacDouble P).Z * (jacDouble P).Z) := by
    have h2 := cong_mul
      (cong_mul (cong_mul (cong_refl (lam * (x1 - (lam * lam - 2 * x1)) - y1))
        (cong_symm hZ3')) (cong_symm hZ3')) (cong_symm hZ3')
    exact cong_trans hY3' h2
  exact ⟨hZ3', hX3_fin, hY3_fin⟩

/-- Exact Jacobian-to-affine correspondence for `jacAddCore`: whenever `P, Q` represent
`(x1, y1)` and `(x2, y2)` and `lam` is the secant slope `(x2 - x1) * lam ≡ y2 - y1 (mod p)`,
`jacAddCore P Q` represents `(lam^2 - x1 - x2, lam*(x1 - x3) - y1)` with
`Za ≡ (x2 - x1) * Z1^3 * Z2^3`. -/
theorem jacAddCore_affine (P Q : JacPt) (x1 y1 x2 y2 lam : Int)
    (hX1 : (P.X : Int) % (p256 : Int) = (x1 * P.Z * P.Z) % (p256 : Int))
    (hY1 : (P.Y : Int) % (p256 : Int) = (y1 * P.Z * P.Z * P.Z) % (p256 : Int))
    (hX2 : (Q.X : Int) % (p256 : Int) = (x2 * Q.Z * Q.Z) % (p256 : Int))
    (hY2 : (Q.Y : Int) % (p256 : Int) = (y2 * Q.Z * Q.Z * Q.Z) % (p256 : Int))
    (hlam : ((x2 - x1) * lam) % (p256 : Int) = (y2 - y1) % (p256 : Int)) :
    let x3 := lam * lam - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let R := (jacAddCore P Q).1
    (R.Z : Int) % (p256 : Int) =
      ((x2 - x1) * P.Z * P.Z * P.Z * Q.Z * Q.Z * Q.Z) % (p256 : Int) ∧
    (R.X : Int) % (p256 : Int) = (x3 * R.Z * R.Z) % (p256 : Int) ∧
    (R.Y : Int) % (p256 : Int) = (y3 * R.Z * R.Z * R.Z) % (p256 : Int) := by
  dsimp only
  obtain ⟨hXa, hYa, hZa⟩ := jacAddCore_coords_cong P Q
  change Cong (P.X : Int) _ at hX1
  change Cong (P.Y : Int) _ at hY1
  change Cong (Q.X : Int) _ at hX2
  change Cong (Q.Y : Int) _ at hY2
  change Cong ((x2 - x1) * lam) _ at hlam
  let Z1 : Int := P.Z
  let Z2 : Int := Q.Z
  let Z12 : Int := Z1 * Z2
  have hU1 : Cong ((P.X : Int) * (Z2 * Z2)) (x1 * Z12 * Z12) :=
    cong_trans (cong_mul hX1 (cong_refl _)) (cong_of_eq (by dsimp only [Z1, Z2, Z12]; grind))
  have hU2 : Cong ((Q.X : Int) * (Z1 * Z1)) (x2 * Z12 * Z12) :=
    cong_trans (cong_mul hX2 (cong_refl _)) (cong_of_eq (by dsimp only [Z1, Z2, Z12]; grind))
  have hS1 : Cong ((P.Y : Int) * (Z2 * Z2 * Z2)) (y1 * Z12 * Z12 * Z12) :=
    cong_trans (cong_mul hY1 (cong_refl _)) (cong_of_eq (by dsimp only [Z1, Z2, Z12]; grind))
  have hS2 : Cong ((Q.Y : Int) * (Z1 * Z1 * Z1)) (y2 * Z12 * Z12 * Z12) :=
    cong_trans (cong_mul hY2 (cong_refl _)) (cong_of_eq (by dsimp only [Z1, Z2, Z12]; grind))
  have hH : Cong ((Q.X : Int) * (Z1 * Z1) - (P.X : Int) * (Z2 * Z2))
      ((x2 - x1) * Z12 * Z12) :=
    cong_trans (cong_sub hU2 hU1) (cong_of_eq (by grind))
  have hR : Cong ((Q.Y : Int) * (Z1 * Z1 * Z1) - (P.Y : Int) * (Z2 * Z2 * Z2))
      (lam * ((x2 - x1) * Z12 * Z12 * Z12)) := by
    have h1 := cong_trans (cong_sub hS2 hS1) (cong_of_eq (by
      show y2 * Z12 * Z12 * Z12 - y1 * Z12 * Z12 * Z12 = (y2 - y1) * (Z12 * Z12 * Z12); grind))
    have h2 := cong_mul (cong_symm hlam) (cong_refl (Z12 * Z12 * Z12))
    exact cong_trans h1 (cong_trans h2 (cong_of_eq (by grind)))
  let Za0 : Int := (x2 - x1) * Z12 * Z12 * Z12
  have hZa0_eq : Za0 = (x2 - x1) * Z1 * Z1 * Z1 * Z2 * Z2 * Z2 := by
    dsimp only [Za0, Z12]; grind
  have hZa' : Cong ((jacAddCore P Q).1.Z : Int) Za0 :=
    cong_trans hZa
      (cong_trans (cong_mul (cong_refl Z12) hH) (cong_of_eq (by dsimp only [Za0]; grind)))
  have hH2 := cong_mul hH hH
  have hH3 := cong_mul hH hH2
  have hV := cong_mul hU1 hH2
  have hXa' : Cong ((jacAddCore P Q).1.X : Int) ((lam * lam - x1 - x2) * Za0 * Za0) := by
    have h1 := cong_sub (cong_sub (cong_sub (cong_mul hR hR) hH3) hV) hV
    exact cong_trans hXa (cong_trans h1 (cong_of_eq (by dsimp only [Za0]; grind)))
  have hXa_fin : Cong ((jacAddCore P Q).1.X : Int)
      ((lam * lam - x1 - x2) * (jacAddCore P Q).1.Z * (jacAddCore P Q).1.Z) :=
    cong_trans hXa' (cong_mul (cong_mul (cong_refl _) (cong_symm hZa')) (cong_symm hZa'))
  have hYa' : Cong ((jacAddCore P Q).1.Y : Int)
      ((lam * (x1 - (lam * lam - x1 - x2)) - y1) * Za0 * Za0 * Za0) := by
    have h1 := cong_sub
      (cong_mul hR (cong_sub hV (cong_trans (cong_symm hXa) hXa')))
      (cong_mul hS1 hH3)
    exact cong_trans hYa (cong_trans h1 (cong_of_eq (by dsimp only [Za0]; grind)))
  have hYa_fin : Cong ((jacAddCore P Q).1.Y : Int)
      ((lam * (x1 - (lam * lam - x1 - x2)) - y1) *
        (jacAddCore P Q).1.Z * (jacAddCore P Q).1.Z * (jacAddCore P Q).1.Z) :=
    cong_trans hYa'
      (cong_mul (cong_mul (cong_mul (cong_refl _) (cong_symm hZa')) (cong_symm hZa'))
        (cong_symm hZa'))
  exact ⟨cong_trans hZa' (cong_of_eq hZa0_eq), hXa_fin, hYa_fin⟩

/-! ## 7. Kernel-Verified NIST P-256 Point Arithmetic Witnesses -/

theorem G_jac_double_eq_G2 :
    jacRepresentsAff (jacDouble ⟨Gx, Gy, 1⟩) G2x G2y := by
  unfold jacRepresentsAff; decide

theorem G_jac_add_G2_eq_G3 :
    jacRepresentsAff (jacAdd (jacDouble ⟨Gx, Gy, 1⟩) ⟨Gx, Gy, 1⟩) G3x G3y := by
  unfold jacRepresentsAff; decide

theorem G_jac_double_G2_eq_G4 :
    jacRepresentsAff (jacDouble (jacDouble ⟨Gx, Gy, 1⟩)) G4x G4y := by
  unfold jacRepresentsAff; decide

theorem G_jac_add_neg_inf :
    (jacAdd ⟨Gx, Gy, 1⟩ (jacNeg ⟨Gx, Gy, 1⟩)).Z = 0 := by decide

end

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
