module

/-!
# Wide-Limb Field Arithmetic: NIST P-384 `6×64` Montgomery & Curve448 `8×56` Goldilocks

Pure `Nat`/`Int`/`BitVec` wide-limb cryptographic field foundations (`<= std3`, zero Mathlib,
zero IR imports):
1. **NIST P-384 `6×64` Saturated Word-by-Word Montgomery**
   (`p384 = 2^384 - 2^128 - 2^96 + 2^32 - 1`, `R384 = 2^384`, `-p384^{-1} mod 2^64 = 2^32 + 1`),
   plugging directly into `PR-FC-2`'s `SatK` / `WeightStream`:
   - `p384Quot64` (`0`-`mulx` shift-and-add Montgomery quotient `(u0 + (u0 % 2^32) * 2^32) % 2^64`)
   - `p384_mont_reduce` (`12 -> 7 -> 6`-limb Montgomery reduction with `< p384` output bounds for
     both `< R384 * p384` products and `<= (R384 - 2^128)^2` squares)
   - `p384_mul`, `p384_sqr`, `p384_add`, `p384_sub`, `p384_opp`, `p384_to_mont`, `p384_from_mont`
2. **Ed448 / Curve448 `8×56` Unsaturated Goldilocks Karatsuba / Solinas**
   (`p448 = 2^448 - 2^224 - 1`, golden-ratio $\phi = 2^{224}, \phi^2 \equiv \phi + 1$),
   plugging directly into `PR-FC-1`'s `Core/LowerK` interval checker:
   - `c448_phi_sq_mod`, `c448_phi_cube_mod`, `c448_goldilocks_karatsuba_mod`
   - `c448_mul` (`48`-mul Karatsuba) & `c448_solinas_mul` (`64`-mul subtraction-free Solinas),
     proved limb-for-limb identical (`c448_mul_eq_solinas_mul`) with `< 2^128` column bounds and
     `< 2^64` `shr 56` carry bounds (`LowerK` interval contract)
   - `c448_sqr`, `c448_add`, `c448_sub` (with `4 * p448` balance), and canonical `< p448`
     `c448_freeze`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math

@[expose] public section

/-! ## 1. Shared Saturated `64`-Bit Limb & Multi-Limb Chain Primitives -/

/-- `64`-bit word radix `2^64`. -/
def W64 : Nat := 2 ^ 64

/-- `(2^64)^n` computed recursively without exponents `> 64`. -/
def W64Pow : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ 64 * W64Pow n

/-- Little-endian positional evaluation of `64`-bit saturated `Nat` limbs. -/
def evalSat : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * evalSat xs

/-- Predicate stating `xs` has `n` limbs, each strictly `< 2^64`. -/
def Limbs64 (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ 64

/-- Safe `0`-default limb lookup. -/
def limb (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Pure `64×64 -> 128` widening unsigned multiply (`(lo, hi)`). -/
def mulSplit64 (a b : Nat) : Nat × Nat :=
  ((a * b) % (2 ^ 64), (a * b) / (2 ^ 64))

/-- Pure `64`-bit addition with carry (`(sum, carryOut)`). -/
def addCarry64 (c a b : Nat) : Nat × Nat :=
  ((c + a + b) % (2 ^ 64), (c + a + b) / (2 ^ 64))

/-- Pure `64`-bit subtraction with borrow (`(diff, borrowOut)`). -/
def subBorrow64 (b a y : Nat) : Nat × Nat :=
  if y + b ≤ a then (a - (y + b), 0) else (a + 2 ^ 64 - (y + b), 1)

/-- Constant-time word select (`if cond = 0 then ifZero else ifNonzero`). -/
def select64 (cond ifZero ifNonzero : Nat) : Nat :=
  if cond = 0 then ifZero else ifNonzero

/-- Generic `n`-limb addition chain with carry-in and carry-out. -/
def addChain64 (cin : Nat) : List Nat → List Nat → List Nat × Nat
  | a :: as, b :: bs =>
    let (s, c1) := addCarry64 cin a b
    let (ss, cout) := addChain64 c1 as bs
    (s :: ss, cout)
  | _, _ => ([], cin)

/-- Generic `n`-limb subtraction chain with borrow-in and borrow-out. -/
def subChain64 (bin : Nat) : List Nat → List Nat → List Nat × Nat
  | a :: as, y :: ys =>
    let (d, w1) := subBorrow64 bin a y
    let (ds, wout) := subChain64 w1 as ys
    (d :: ds, wout)
  | _, _ => ([], bin)

/-- Generic `n`-limb constant-time conditional select. -/
def selectChain64 (cond : Nat) : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => select64 cond x y :: selectChain64 cond xs ys
  | _, _ => []

/-- Dual-carry scalar multiply-accumulate chain (`acc + x * ys`, matching `WS.productScan'`). -/
def macChain64 (h c o x : Nat) : List Nat → List Nat → List Nat × (Nat × Nat × Nat)
  | a :: acc, y :: ys =>
    let (p, h') := mulSplit64 x y
    let (z1, c') := addCarry64 c a h
    let (z, o') := addCarry64 o z1 p
    let (zs, carries) := macChain64 h' c' o' x acc ys
    (z :: zs, carries)
  | _, _ => ([], (h, c, o))

/-- Multiply-accumulate `acc + x * ys` (`n` limbs -> `n + 1` limbs). -/
def macRow64 (acc : List Nat) (x : Nat) (ys : List Nat) : List Nat :=
  let (lo, (h', c', o')) := macChain64 0 0 0 x acc ys
  let (t1, _) := addCarry64 c' h' 0
  let (top, _) := addCarry64 o' t1 0
  lo ++ [top]

/-- Schoolbook `k × n -> k + n`-limb multiplication (`acc + xs * ys` with `n`-limb `acc`). -/
def mulAcc64 : List Nat → List Nat → List Nat → List Nat
  | acc, [], _ => acc
  | acc, x :: xs, ys =>
    let row := macRow64 acc x ys
    limb row 0 :: mulAcc64 row.tail xs ys

/-- `6×6 -> 12`-limb schoolbook multiplication (`36` `mulSplit64`s). -/
def mul6x6 (a b : List Nat) : List Nat :=
  mulAcc64 [0, 0, 0, 0, 0, 0] (a.take 6) (b.take 6)

/-! ## 2. NIST P-384 (`6×64` Montgomery) Constants & Operations -/

/-- Montgomery radix `R384 = 2^384` (written `2^192 * 2^192` so all exponents `<= 256`). -/
def R384 : Nat := 2 ^ 192 * 2 ^ 192

/-- NIST P-384 prime modulus `2^384 - 2^128 - 2^96 + 2^32 - 1`. -/
def p384 : Nat := R384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

/-- Canonical little-endian `6×64` limbs of `p384`. -/
def p384Limbs : List Nat :=
  [0x00000000ffffffff, 0xffffffff00000000, 0xfffffffffffffffe,
   0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-- Montgomery word inverse `-p384^{-1} mod 2^64 = 2^32 + 1 = 0x0000000100000001`. -/
def p384MontInv : Nat := 0x0000000100000001

/-- Little-endian `6×64` limbs of `1`. -/
def p384OneLimbs : List Nat := [1, 0, 0, 0, 0, 0]

/-- Little-endian `6×64` limbs of Montgomery `1` (`2^384 mod p384`). -/
def p384MontOneLimbs : List Nat :=
  [0xffffffff00000001, 0x00000000ffffffff, 0x0000000000000001, 0, 0, 0]

/-- Little-endian `6×64` limbs of `R384^2 mod p384 = 2^768 mod p384`. -/
def p384R2Limbs : List Nat :=
  [0xfffffffe00000001, 0x0000000200000000, 0xfffffffe00000000,
   0x0000000200000000, 0x0000000000000001, 0x0000000000000000]

/-- Little-endian `6×64` limbs of `R384^{-1} mod p384`. -/
def p384RInvLimbs : List Nat :=
  [0xffffffe100000006, 0xffffffebffffffd8, 0xfffffffbfffffffd,
   0xfffffffcfffffffa, 0x0000000c00000002, 0x0000001400000014]

/-- Exact modular inverse `2^{-384} mod p384`. -/
def p384RInv : Nat := evalSat p384RInvLimbs

/-- Zero-`mulx` shift-and-add P-384 Montgomery quotient `(u0 * (2^32 + 1)) mod 2^64`. -/
def p384Quot64 (u0 : Nat) : Nat :=
  (u0 + (u0 % (2 ^ 32)) * (2 ^ 32)) % (2 ^ 64)

/-- `7 -> 6`-limb constant-time conditional subtraction of `p384`. -/
def p384CondSub7 (u : List Nat) : List Nat :=
  let uLo := u.take 6
  let u6 := limb u 6
  let (d, w5) := subChain64 0 uLo p384Limbs
  let (_, w6) := subBorrow64 w5 u6 0
  selectChain64 w6 d uLo

/-- Single `64`-bit P-384 Montgomery reduction step on a `7`-limb accumulator `u`:
computes `(u + p384Quot64 u[0] * p384) / 2^64` in `7` limbs (with top limb `<= 2`). -/
def p384MontStep7 (u : List Nat) : List Nat :=
  let q := p384Quot64 (limb u 0)
  let (lo6, (h', c', o')) := macChain64 0 0 0 q (u.take 6) p384Limbs
  let (t1, k1) := addCarry64 c' (limb u 6) h'
  let (r5, k2) := addCarry64 o' t1 0
  let (r6, _) := addCarry64 0 k1 k2
  lo6.tail ++ [r5, r6]

/-- Add a single high product limb `hi` (`< 2^64`) at limb index `5` of a `7`-limb `p384MontStep7`
output (`u[6] <= 2`, so `u[6] + c5 <= 3 < 2^64` with zero overflow). -/
def p384AddHiLimb7 (u : List Nat) (hi : Nat) : List Nat :=
  let (r5, c5) := addCarry64 0 (limb u 5) hi
  let (r6, _) := addCarry64 c5 (limb u 6) 0
  u.take 5 ++ [r5, r6]

/-- Separated Montgomery reduction loop over high product limbs `his`. -/
def p384MontLoop (s : List Nat) : List Nat → List Nat
  | [] => s
  | hi :: his => p384MontLoop (p384AddHiLimb7 (p384MontStep7 s) hi) his

/-- `12 -> 6`-limb P-384 Montgomery reduction (`6` steps + `p384CondSub7`). -/
def p384_mont_reduce (t : List Nat) : List Nat :=
  p384CondSub7 (p384MontLoop (t.take 6 ++ [0]) ((t.drop 6).take 6))

/-- `7`-limb + carry-out `acc + ai * b` for interleaved `6×64` word-by-word P-384 multiply. -/
def p384AddMulLimb (acc : List Nat) (ai : Nat) (b : List Nat) : List Nat × Nat :=
  let (lo6, (h', c', o')) := macChain64 0 0 0 ai (acc.take 6) (b.take 6)
  let (t1, k1) := addCarry64 c' (limb acc 6) h'
  let (v6, k2) := addCarry64 o' t1 0
  let (v7, _) := addCarry64 0 k1 k2
  (lo6 ++ [v6], v7)

/-- Single interleaved word-by-word P-384 step `((acc + ai * b) + q * p384) / 2^64` (`7` limbs). -/
def p384WbwStep7 (acc : List Nat) (ai : Nat) (b : List Nat) : List Nat :=
  let (u, u7) := p384AddMulLimb acc ai b
  let step := p384MontStep7 u
  let (r6, _) := addCarry64 0 (limb step 6) u7
  step.take 6 ++ [r6]

/-- Interleaved word-by-word Montgomery multiply-and-reduce loop over `as`. -/
def p384WbwLoop (acc : List Nat) (b : List Nat) : List Nat → List Nat
  | [] => acc
  | ai :: as => p384WbwLoop (p384WbwStep7 acc ai b) b as

/-- Interleaved `6×64` word-by-word P-384 Montgomery multiplication (`fiat_p384_mul`). -/
def p384_mul (a b : List Nat) : List Nat :=
  p384CondSub7 (p384WbwLoop [0, 0, 0, 0, 0, 0, 0] (b.take 6) (a.take 6))

/-- P-384 `6×64` Montgomery squaring (`p384_mont_reduce (mul6x6 a a)`). -/
def p384_sqr (a : List Nat) : List Nat :=
  p384_mont_reduce (mul6x6 a a)

/-- Constant-time P-384 modular addition (`< p384` in, `< p384` out). -/
def p384_add (a b : List Nat) : List Nat :=
  let (s, c) := addChain64 0 (a.take 6) (b.take 6)
  p384CondSub7 (s ++ [c])

/-- Constant-time P-384 modular subtraction (`< p384` in, `< p384` out). -/
def p384_sub (a b : List Nat) : List Nat :=
  let (d, bw) := subChain64 0 (a.take 6) (b.take 6)
  let (s, _) := addChain64 0 d p384Limbs
  selectChain64 bw d s

/-- Constant-time P-384 modular negation (`(-a) mod p384`, `< p384` in, `< p384` out). -/
def p384_opp (a : List Nat) : List Nat :=
  p384_sub [0, 0, 0, 0, 0, 0] a

/-- Constant-time P-384 conversion out of Montgomery domain (`a * 2^{-384} mod p384`). -/
def p384_from_mont (a : List Nat) : List Nat :=
  p384_mont_reduce (a.take 6 ++ [0, 0, 0, 0, 0, 0])

/-- Constant-time P-384 conversion into Montgomery domain (`(a * 2^384) mod p384`). -/
def p384_to_mont (a : List Nat) : List Nat :=
  p384_mul a p384R2Limbs

/-! ## 3. Curve448 `8×56` Goldilocks ($\phi = 2^{224}, \phi^2 \equiv \phi + 1$) Operations -/

/-- `56`-bit unsaturated limb radix `2^56`. -/
def W56 : Nat := 2 ^ 56

/-- Goldilocks golden-ratio base $\phi = 2^{224} = (2^{56})^4$. -/
def phi448 : Nat := 2 ^ 224

/-- `2^448 = \phi^2` (written `phi448 * phi448` so all exponents `<= 256`). -/
def R448 : Nat := phi448 * phi448

/-- Ed448-Goldilocks / Curve448 prime modulus `p448 = 2^448 - 2^224 - 1 = \phi^2 - \phi - 1`. -/
def p448 : Nat := R448 - phi448 - 1

/-- Canonical little-endian `8×56` limbs of `p448`. -/
def p448Limbs56 : List Nat :=
  [0xffffffffffffff, 0xffffffffffffff, 0xffffffffffffff, 0xffffffffffffff,
   0xfffffffffffffe, 0xffffffffffffff, 0xffffffffffffff, 0xffffffffffffff]

/-- `4 * p448` balance in `8×56` limbs (each limb `>= 2^58 - 8 > 2^57` for underflow-free `sub`). -/
def c448Balance4p : List Nat :=
  [0x3fffffffffffffc, 0x3fffffffffffffc, 0x3fffffffffffffc, 0x3fffffffffffffc,
   0x3fffffffffffff8, 0x3fffffffffffffc, 0x3fffffffffffffc, 0x3fffffffffffffc]

/-- Little-endian positional evaluation of `56`-bit unsaturated `Nat` limbs. -/
def eval56 : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 56 * eval56 xs

/-- Predicate stating `xs` has `n` limbs, each strictly `< B`. -/
def LimbsBound (n B : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < B

/-- `4×4` polynomial convolution `[x0..x3] * [y0..y3]` (`16` products -> `7` degree sums). -/
def conv4 (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (x0 * y0,
   x0 * y1 + x1 * y0,
   x0 * y2 + x1 * y1 + x2 * y0,
   x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0,
   x1 * y3 + x2 * y2 + x3 * y1,
   x2 * y3 + x3 * y2,
   x3 * y3)

/-- `48`-multiply Goldilocks Karatsuba `8`-column accumulator exploiting $\phi^2 \equiv \phi + 1$:
$(A_{\text{lo}} + \phi A_{\text{hi}})(B_{\text{lo}} + \phi B_{\text{hi}}) \equiv
 (L + H) + \phi ((A_{\text{lo}} + A_{\text{hi}})(B_{\text{lo}} + B_{\text{hi}}) - L)$. -/
def c448KaratsubaCols (a b : List Nat) : List Nat :=
  let a0 := limb a 0; let a1 := limb a 1; let a2 := limb a 2; let a3 := limb a 3
  let a4 := limb a 4; let a5 := limb a 5; let a6 := limb a 6; let a7 := limb a 7
  let b0 := limb b 0; let b1 := limb b 1; let b2 := limb b 2; let b3 := limb b 3
  let b4 := limb b 4; let b5 := limb b 5; let b6 := limb b 6; let b7 := limb b 7
  let (l0, l1, l2, l3, l4, l5, l6) := conv4 a0 a1 a2 a3 b0 b1 b2 b3
  let (h0, h1, h2, h3, h4, h5, h6) := conv4 a4 a5 a6 a7 b4 b5 b6 b7
  let (m0, m1, m2, m3, m4, m5, m6) :=
    conv4 (a0 + a4) (a1 + a5) (a2 + a6) (a3 + a7) (b0 + b4) (b1 + b5) (b2 + b6) (b3 + b7)
  let d0 := m0 - l0; let d1 := m1 - l1; let d2 := m2 - l2; let d3 := m3 - l3
  let d4 := m4 - l4; let d5 := m5 - l5; let d6 := m6 - l6
  [(l0 + h0) + d4,
   (l1 + h1) + d5,
   (l2 + h2) + d6,
   l3 + h3,
   (l4 + h4) + d0 + d4,
   (l5 + h5) + d1 + d5,
   (l6 + h6) + d2 + d6,
   d3]

/-- `64`-multiply subtraction-free Goldilocks Solinas `8`-column accumulator
($\phi^2 \equiv \phi + 1, \phi^3 \equiv 2\phi + 1$), directly lowerable via `PR-FC-1` `LowerK`. -/
def c448SolinasCols (a b : List Nat) : List Nat :=
  let a0 := limb a 0; let a1 := limb a 1; let a2 := limb a 2; let a3 := limb a 3
  let a4 := limb a 4; let a5 := limb a 5; let a6 := limb a 6; let a7 := limb a 7
  let b0 := limb b 0; let b1 := limb b 1; let b2 := limb b 2; let b3 := limb b 3
  let b4 := limb b 4; let b5 := limb b 5; let b6 := limb b 6; let b7 := limb b 7
  let p0  := a0*b0
  let p1  := a0*b1 + a1*b0
  let p2  := a0*b2 + a1*b1 + a2*b0
  let p3  := a0*b3 + a1*b2 + a2*b1 + a3*b0
  let p4  := a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0
  let p5  := a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0
  let p6  := a0*b6 + a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1 + a6*b0
  let p7  := a0*b7 + a1*b6 + a2*b5 + a3*b4 + a4*b3 + a5*b2 + a6*b1 + a7*b0
  let p8  := a1*b7 + a2*b6 + a3*b5 + a4*b4 + a5*b3 + a6*b2 + a7*b1
  let p9  := a2*b7 + a3*b6 + a4*b5 + a5*b4 + a6*b3 + a7*b2
  let p10 := a3*b7 + a4*b6 + a5*b5 + a6*b4 + a7*b3
  let p11 := a4*b7 + a5*b6 + a6*b5 + a7*b4
  let p12 := a5*b7 + a6*b6 + a7*b5
  let p13 := a6*b7 + a7*b6
  let p14 := a7*b7
  [p0 + p8 + p12,
   p1 + p9 + p13,
   p2 + p10 + p14,
   p3 + p11,
   p4 + p8 + 2 * p12,
   p5 + p9 + 2 * p13,
   p6 + p10 + 2 * p14,
   p7 + p11]

/-- Symmetric `4`-limb squaring convolution (`10` products -> `7` degree sums). -/
def sqrConv4 (x0 x1 x2 x3 : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (x0 * x0,
   2 * (x0 * x1),
   2 * (x0 * x2) + x1 * x1,
   2 * (x0 * x3 + x1 * x2),
   2 * (x1 * x3) + x2 * x2,
   2 * (x2 * x3),
   x3 * x3)

/-- `30`-multiply symmetric Goldilocks Karatsuba squaring columns (`3 × 10` products). -/
def c448SqrCols (a : List Nat) : List Nat :=
  let a0 := limb a 0; let a1 := limb a 1; let a2 := limb a 2; let a3 := limb a 3
  let a4 := limb a 4; let a5 := limb a 5; let a6 := limb a 6; let a7 := limb a 7
  let (l0, l1, l2, l3, l4, l5, l6) := sqrConv4 a0 a1 a2 a3
  let (h0, h1, h2, h3, h4, h5, h6) := sqrConv4 a4 a5 a6 a7
  let (m0, m1, m2, m3, m4, m5, m6) := sqrConv4 (a0 + a4) (a1 + a5) (a2 + a6) (a3 + a7)
  let d0 := m0 - l0; let d1 := m1 - l1; let d2 := m2 - l2; let d3 := m3 - l3
  let d4 := m4 - l4; let d5 := m5 - l5; let d6 := m6 - l6
  [(l0 + h0) + d4,
   (l1 + h1) + d5,
   (l2 + h2) + d6,
   l3 + h3,
   (l4 + h4) + d0 + d4,
   (l5 + h5) + d1 + d5,
   (l6 + h6) + d2 + d6,
   d3]

/-- Non-wrapping linear `56`-bit carry pass (`n` limbs -> `n` limbs `< 2^56` + carry out). -/
def linearCarry56 (cin : Nat) : List Nat → List Nat × Nat
  | [] => ([], cin)
  | x :: xs =>
    let s := x + cin
    let (rest, cout) := linearCarry56 (s / W56) xs
    ((s % W56) :: rest, cout)

/-- Goldilocks `8×56` carry propagation `[0, 1, 2, 3, 4, 5, 6, 7, 0, 4]` wrapping top carry `q7`
into BOTH limb `0` and limb `4` via $2^{448} \equiv 2^{224} + 1 \pmod{p_{448}}$. -/
def c448CarryChain (cols : List Nat) : List Nat :=
  let (t, q7) := linearCarry56 0 (cols.take 8)
  let w0 := limb t 0 + q7
  let r0 := w0 % W56; let c0 := w0 / W56
  let r1 := limb t 1 + c0
  let w4 := limb t 4 + q7
  let r4 := w4 % W56; let c4 := w4 / W56
  let r5 := limb t 5 + c4
  [r0, r1, limb t 2, limb t 3, r4, r5, limb t 6, limb t 7]

/-- Curve448 `8×56` Goldilocks Karatsuba multiplication (`48` muls, `< 2^57` in -> `< 2^57` out). -/
def c448_mul (a b : List Nat) : List Nat :=
  c448CarryChain (c448KaratsubaCols a b)

/-- Curve448 `8×56` subtraction-free Solinas multiplication (`64` muls, `LowerK`-ready). -/
def c448_solinas_mul (a b : List Nat) : List Nat :=
  c448CarryChain (c448SolinasCols a b)

/-- Curve448 `8×56` symmetric Goldilocks squaring (`30` muls, `< 2^57` in -> `< 2^57` out). -/
def c448_sqr (a : List Nat) : List Nat :=
  c448CarryChain (c448SqrCols a)

/-- Curve448 `8×56` carried modular addition (`< 2^57` in -> `< 2^57` out). -/
def c448_add (a b : List Nat) : List Nat :=
  c448CarryChain
    [limb a 0 + limb b 0, limb a 1 + limb b 1, limb a 2 + limb b 2, limb a 3 + limb b 3,
     limb a 4 + limb b 4, limb a 5 + limb b 5, limb a 6 + limb b 6, limb a 7 + limb b 7]

/-- Curve448 `8×56` balanced modular subtraction (`a + 4*p448 - b`, `< 2^57` in -> `< 2^57` out). -/
def c448_sub (a b : List Nat) : List Nat :=
  c448CarryChain
    [limb a 0 + limb c448Balance4p 0 - limb b 0,
     limb a 1 + limb c448Balance4p 1 - limb b 1,
     limb a 2 + limb c448Balance4p 2 - limb b 2,
     limb a 3 + limb c448Balance4p 3 - limb b 3,
     limb a 4 + limb c448Balance4p 4 - limb b 4,
     limb a 5 + limb c448Balance4p 5 - limb b 5,
     limb a 6 + limb c448Balance4p 6 - limb b 6,
     limb a 7 + limb c448Balance4p 7 - limb b 7]

/-- `56`-bit subtraction with borrow (`(diff, borrowOut)` in `[0, 2^56) × {0, 1}`). -/
def subBorrow56 (b a y : Nat) : Nat × Nat :=
  if y + b ≤ a then (a - (y + b), 0) else (a + W56 - (y + b), 1)

/-- Generic `n`-limb `56`-bit subtraction chain. -/
def subChain56 (bin : Nat) : List Nat → List Nat → List Nat × Nat
  | a :: as, y :: ys =>
    let (d, w1) := subBorrow56 bin a y
    let (ds, wout) := subChain56 w1 as ys
    (d :: ds, wout)
  | _, _ => ([], bin)

/-- Canonicalize any `LimbsBound 8 (2^57)` Curve448 element to `< p448` (`8×56` `< 2^56`). -/
def c448_freeze (a : List Nat) : List Nat :=
  let r := c448CarryChain a
  let (u, u8) := linearCarry56 0 r
  let (d, w7) := subChain56 0 u p448Limbs56
  let (_, w8) := subBorrow56 w7 u8 0
  selectChain64 w8 d u

end

/-! ## 4. Generic `64`-Bit Chain & Schoolbook Proofs (`<= std3`) -/

public section

@[simp] theorem evalSat_nil : evalSat [] = 0 := rfl
@[simp] theorem evalSat_cons (x : Nat) (xs : List Nat) :
    evalSat (x :: xs) = x + 2 ^ 64 * evalSat xs := rfl

private theorem digit_pack_lt {d B hi R : Nat} (hd : d < B) (hhi : hi < R) :
    d + B * hi < B * R := by
  have h1 : d + B * hi < B + B * hi := Nat.add_lt_add_right hd _
  have h2 : B + B * hi ≤ B * R := by
    rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left B hhi
  exact Nat.lt_of_lt_of_le h1 h2

theorem evalSat_append :
    ∀ (xs ys : List Nat), evalSat (xs ++ ys) = evalSat xs + W64Pow xs.length * evalSat ys
  | [], ys => by simp [W64Pow]
  | x :: xs, ys => by
    simp only [List.cons_append, List.length_cons, evalSat_cons, W64Pow, evalSat_append xs ys]
    generalize (2 : Nat) ^ 64 = B; grind

theorem limbs64_append {m n : Nat} {xs ys : List Nat}
    (hx : Limbs64 m xs) (hy : Limbs64 n ys) : Limbs64 (m + n) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, hx.1, hy.1], fun z hz => ?_⟩
  rcases List.mem_append.mp hz with h1 | h2
  · exact hx.2 z h1
  · exact hy.2 z h2

theorem limbs64_take {m : Nat} (k : Nat) {xs : List Nat} (h : Limbs64 m xs) (hk : k ≤ m) :
    Limbs64 k (xs.take k) :=
  ⟨by rw [List.length_take, h.1]; omega, fun z hz => h.2 z (List.mem_of_mem_take hz)⟩

theorem limbs64_drop :
    ∀ (k : Nat) {m : Nat} {xs : List Nat}, Limbs64 m xs → k ≤ m → Limbs64 (m - k) (xs.drop k)
  | 0, _, _, h, _ => h
  | _ + 1, 0, _, _, hk => by omega
  | _ + 1, _ + 1, [], ⟨hlen, _⟩, _ => by simp at hlen
  | k + 1, m + 1, _ :: xs, ⟨hlen, hb⟩, hk => by
    dsimp only [List.drop]
    have hxs : Limbs64 m xs := ⟨Nat.succ.inj hlen, fun z hz => hb z (.tail _ hz)⟩
    simpa [Nat.succ_sub_succ_eq_sub] using limbs64_drop k hxs (by omega)

private theorem take_append_drop : ∀ (k : Nat) (xs : List Nat), xs.take k ++ xs.drop k = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (x :: ·) (take_append_drop k xs)

theorem take_of_limbs64 {n : Nat} {xs : List Nat} (h : Limbs64 n xs) : xs.take n = xs :=
  List.take_of_length_le (Nat.le_of_eq h.1)

theorem evalSat_lt_W64Pow :
    ∀ {n : Nat} {xs : List Nat}, Limbs64 n xs → evalSat xs < W64Pow n
  | 0, [], _ => by decide
  | 0, _ :: _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, [], ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, x :: xs, ⟨hlen, hb⟩ =>
    digit_pack_lt (hb x (.head _))
      (evalSat_lt_W64Pow ⟨Nat.succ.inj hlen, fun y hy => hb y (.tail _ hy)⟩)

theorem eq_of_limbs64_evalSat_eq :
    ∀ {n : Nat} {xs ys : List Nat},
      Limbs64 n xs → Limbs64 n ys → evalSat xs = evalSat ys → xs = ys
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | 0, [], _ :: _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, [], _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | _ + 1, _ :: _, [], _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, x :: xs, y :: ys, ⟨hlenx, hbx⟩, ⟨hleny, hby⟩, hev => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    dsimp only [evalSat] at hev
    have hlo : x = y := by
      have h1 : (x + 2 ^ 64 * evalSat xs) % 2 ^ 64 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have h2 : (y + 2 ^ 64 * evalSat ys) % 2 ^ 64 = y := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hev] at h1; exact h1.symm.trans h2
    subst hlo
    have hhi : evalSat xs = evalSat ys :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 64) (Nat.add_left_cancel hev)
    exact congrArg (x :: ·) (eq_of_limbs64_evalSat_eq
      ⟨Nat.succ.inj hlenx, fun z hz => hbx z (.tail _ hz)⟩
      ⟨Nat.succ.inj hleny, fun z hz => hby z (.tail _ hz)⟩ hhi)

theorem mulSplit64_spec (a b : Nat) :
    (mulSplit64 a b).1 < 2 ^ 64 ∧
    (mulSplit64 a b).1 + 2 ^ 64 * (mulSplit64 a b).2 = a * b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (a * b) (2 ^ 64)⟩

theorem mulSplit64_hi_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (mulSplit64 a b).2 < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)

theorem addCarry64_spec (c a b : Nat) :
    (addCarry64 c a b).1 < 2 ^ 64 ∧
    (addCarry64 c a b).1 + 2 ^ 64 * (addCarry64 c a b).2 = c + a + b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (c + a + b) (2 ^ 64)⟩

theorem addCarry64_carry_le_one (c a b : Nat) (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (addCarry64 c a b).2 ≤ 1 := by
  dsimp only [addCarry64]; omega

theorem subBorrow64_spec (b a y : Nat) (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    (subBorrow64 b a y).1 < 2 ^ 64 ∧
    (subBorrow64 b a y).2 ≤ 1 ∧
    (subBorrow64 b a y).1 + y + b = a + (subBorrow64 b a y).2 * 2 ^ 64 := by
  dsimp only [subBorrow64]; split <;> omega

theorem addChain64_spec :
    ∀ {n : Nat} {cin : Nat} {xs ys : List Nat},
      cin ≤ 1 → Limbs64 n xs → Limbs64 n ys →
      Limbs64 n (addChain64 cin xs ys).1 ∧
      (addChain64 cin xs ys).2 ≤ 1 ∧
      evalSat (addChain64 cin xs ys).1 + W64Pow n * (addChain64 cin xs ys).2 =
        cin + evalSat xs + evalSat ys
  | 0, cin, [], [], hcin, _, _ => by simp [addChain64, Limbs64, W64Pow, hcin]
  | 0, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, [], _ :: _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, cin, x :: xs, y :: ys, hcin, ⟨hlx, hbx⟩, ⟨hly, hby⟩ => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hxs : Limbs64 n xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [addChain64]
    rcases h0 : addCarry64 cin x y with ⟨s, c1⟩
    have hs_spec := addCarry64_spec cin x y
    have hc1_le := addCarry64_carry_le_one cin x y hcin hx hy
    rw [h0] at hs_spec hc1_le; rcases hs_spec with ⟨hs_lt, hs_eq⟩
    dsimp only at hs_lt hs_eq hc1_le
    rcases hrec : addChain64 c1 xs ys with ⟨ss, cout⟩
    have ih := addChain64_spec hc1_le hxs hys
    rw [hrec] at ih; rcases ih with ⟨hss_limbs, hcout_le, hss_eq⟩
    dsimp only at hss_limbs hcout_le hss_eq ⊢
    refine ⟨⟨by simp [hss_limbs.1], fun z hz => ?_⟩, hcout_le, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hs_lt
      · exact hss_limbs.2 z hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hs_eq ⊢
      generalize W64Pow n = Wn at hss_eq ⊢
      clear hbx hby hxs hys h0 hrec hss_limbs hs_lt hc1_le hcout_le hcin hx hy hlx hly
      grind

theorem subChain64_spec :
    ∀ {n : Nat} {bin : Nat} {xs ys : List Nat},
      bin ≤ 1 → Limbs64 n xs → Limbs64 n ys →
      Limbs64 n (subChain64 bin xs ys).1 ∧
      (subChain64 bin xs ys).2 ≤ 1 ∧
      evalSat (subChain64 bin xs ys).1 + evalSat ys + bin =
        evalSat xs + (subChain64 bin xs ys).2 * W64Pow n
  | 0, bin, [], [], hbin, _, _ => by simp [subChain64, Limbs64, W64Pow, hbin]
  | 0, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, [], _ :: _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, bin, x :: xs, y :: ys, hbin, ⟨hlx, hbx⟩, ⟨hly, hby⟩ => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hxs : Limbs64 n xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [subChain64]
    rcases h0 : subBorrow64 bin x y with ⟨d, w1⟩
    have hd_spec := subBorrow64_spec bin x y hbin hx hy
    rw [h0] at hd_spec; rcases hd_spec with ⟨hd_lt, hw1_le, hd_eq⟩
    dsimp only at hd_lt hw1_le hd_eq
    rcases hrec : subChain64 w1 xs ys with ⟨ds, wout⟩
    have ih := subChain64_spec hw1_le hxs hys
    rw [hrec] at ih; rcases ih with ⟨hds_limbs, hwout_le, hds_eq⟩
    dsimp only at hds_limbs hwout_le hds_eq ⊢
    refine ⟨⟨by simp [hds_limbs.1], fun z hz => ?_⟩, hwout_le, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hd_lt
      · exact hds_limbs.2 z hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hd_eq ⊢
      generalize W64Pow n = Wn at hds_eq ⊢
      clear hbx hby hxs hys h0 hrec hds_limbs hd_lt hw1_le hwout_le hbin hx hy hlx hly
      grind

theorem subChain64_borrow_iff {n : Nat} {xs ys : List Nat}
    (hx : Limbs64 n xs) (hy : Limbs64 n ys) :
    (subChain64 0 xs ys).2 = 0 ↔ evalSat ys ≤ evalSat xs := by
  have ⟨hd_limbs, hw_le, heq⟩ := subChain64_spec (Nat.zero_le 1) hx hy
  rw [Nat.add_zero] at heq
  have hd_lt : evalSat (subChain64 0 xs ys).1 < W64Pow n := evalSat_lt_W64Pow hd_limbs
  generalize evalSat (subChain64 0 xs ys).1 = D at hd_lt heq
  generalize evalSat xs = X at heq ⊢
  generalize evalSat ys = Y at heq ⊢
  generalize (subChain64 0 xs ys).2 = W at hw_le heq ⊢
  generalize W64Pow n = R at hd_lt heq
  clear hx hy hd_limbs
  refine ⟨fun h0 => ?_, fun hle => ?_⟩
  · rw [h0, Nat.zero_mul, Nat.add_zero] at heq; omega
  · rcases W with _ | w'
    · rfl
    · have hw' : w' = 0 := by omega
      subst hw'; rw [Nat.one_mul] at heq; omega

theorem selectChain64_eq :
    ∀ {n : Nat} (cond : Nat) {xs ys : List Nat},
      xs.length = n → ys.length = n →
      selectChain64 cond xs ys = if cond = 0 then xs else ys
  | 0, cond, [], [], _, _ => by by_cases h : cond = 0 <;> simp [selectChain64, h]
  | 0, _, _ :: _, _, hlen, _ => by simp at hlen
  | 0, _, [], _ :: _, _, hlen => by simp at hlen
  | _ + 1, _, [], _, hlen, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, hlen => by simp at hlen
  | _ + 1, cond, x :: xs, y :: ys, hlx, hly => by
    have ih := selectChain64_eq cond (Nat.succ.inj hlx) (Nat.succ.inj hly)
    dsimp only [selectChain64, select64]; rw [ih]
    by_cases h : cond = 0 <;> simp [h]

theorem macChain64_spec :
    ∀ {n : Nat} {h c o x : Nat} {acc ys : List Nat},
      h < 2 ^ 64 → c ≤ 1 → o ≤ 1 → x < 2 ^ 64 →
      Limbs64 n acc → Limbs64 n ys →
      Limbs64 n (macChain64 h c o x acc ys).1 ∧
      (macChain64 h c o x acc ys).2.1 < 2 ^ 64 ∧
      (macChain64 h c o x acc ys).2.2.1 ≤ 1 ∧
      (macChain64 h c o x acc ys).2.2.2 ≤ 1 ∧
      evalSat (macChain64 h c o x acc ys).1 +
          W64Pow n * ((macChain64 h c o x acc ys).2.1 +
            (macChain64 h c o x acc ys).2.2.1 + (macChain64 h c o x acc ys).2.2.2) =
        evalSat acc + h + c + o + x * evalSat ys
  | 0, h, c, o, _, [], [], hh, hc, ho, _, _, _ => by
    simp only [macChain64, Limbs64, List.length_nil, List.not_mem_nil, false_implies,
      implies_true, and_self, W64Pow, Nat.one_mul, evalSat_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, hh, hc, ho, by omega⟩
  | 0, _, _, _, _, _ :: _, _, _, _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, _, _, _, [], _ :: _, _, _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, _, _, _, [], _, _, _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _, _, _, _ :: _, [], _, _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, h, c, o, x, a :: acc, y :: ys, hh, hc, ho, hx, ⟨hla, hba⟩, ⟨hly, hby⟩ => by
    have ha : a < 2 ^ 64 := hba a (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hacc : Limbs64 n acc := ⟨Nat.succ.inj hla, fun z hz => hba z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [macChain64]
    rcases hm : mulSplit64 x y with ⟨p, h'⟩
    have hp_spec := mulSplit64_spec x y
    have hh'_lt := mulSplit64_hi_lt hx hy
    rw [hm] at hp_spec hh'_lt; rcases hp_spec with ⟨hp_lt, hp_eq⟩
    dsimp only at hp_lt hp_eq hh'_lt
    rcases fa1 : addCarry64 c a h with ⟨z1, c'⟩
    have hz1_spec := addCarry64_spec c a h
    have hc'_le := addCarry64_carry_le_one c a h hc ha hh
    rw [fa1] at hz1_spec hc'_le; rcases hz1_spec with ⟨hz1_lt, hz1_eq⟩
    dsimp only at hz1_lt hz1_eq hc'_le
    rcases fa2 : addCarry64 o z1 p with ⟨z, o'⟩
    have hz_spec := addCarry64_spec o z1 p
    have ho'_le := addCarry64_carry_le_one o z1 p ho hz1_lt hp_lt
    rw [fa2] at hz_spec ho'_le; rcases hz_spec with ⟨hz_lt, hz_eq⟩
    dsimp only at hz_lt hz_eq ho'_le
    rcases frec : macChain64 h' c' o' x acc ys with ⟨zs, ⟨hf, cf, of_⟩⟩
    have ih := macChain64_spec hh'_lt hc'_le ho'_le hx hacc hys
    rw [frec] at ih; rcases ih with ⟨hzs_limbs, hhf, hcf, hof, hzs_eq⟩
    dsimp only at hzs_limbs hhf hcf hof hzs_eq ⊢
    refine ⟨⟨by simp [hzs_limbs.1], fun w hw => ?_⟩, hhf, hcf, hof, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact hz_lt
      · exact hzs_limbs.2 w hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hp_eq hz1_eq hz_eq ⊢
      generalize W64Pow n = Wn at hzs_eq ⊢
      clear hba hby hacc hys hm fa1 fa2 frec hzs_limbs
        hh hc ho hx ha hy hp_lt hh'_lt hz1_lt hc'_le hz_lt ho'_le hhf hcf hof hla hly
      grind

private theorem drop_carry_lt {c B lo rhs : Nat} (heq : lo + B * c = rhs) (hlt : rhs < B) :
    lo = rhs := by
  cases c with
  | zero => simpa using heq
  | succ c' =>
    have hge : B ≤ B * (c' + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos c')
    omega

theorem macRow64_spec {n : Nat} {acc ys : List Nat} {x : Nat}
    (hacc : Limbs64 n acc) (hx : x < 2 ^ 64) (hys : Limbs64 n ys) :
    Limbs64 (n + 1) (macRow64 acc x ys) ∧
    evalSat (macRow64 acc x ys) = evalSat acc + x * evalSat ys := by
  dsimp only [macRow64]
  have hm := macChain64_spec (by decide : 0 < 2 ^ 64) (Nat.zero_le 1) (Nat.zero_le 1) hx hacc hys
  rcases hmc : macChain64 0 0 0 x acc ys with ⟨lo, ⟨h', c', o'⟩⟩
  rw [hmc] at hm; rcases hm with ⟨hlo_limbs, hh'_lt, hc'_le, ho'_le, hlo_eq⟩
  dsimp only at hlo_limbs hh'_lt hc'_le ho'_le hlo_eq ⊢
  rcases fa1 : addCarry64 c' h' 0 with ⟨t1, k1⟩
  have ht1_spec := addCarry64_spec c' h' 0
  rw [fa1] at ht1_spec; rcases ht1_spec with ⟨ht1_lt, ht1_eq⟩
  rcases fa2 : addCarry64 o' t1 0 with ⟨top, k2⟩
  have htop_spec := addCarry64_spec o' t1 0
  rw [fa2] at htop_spec; rcases htop_spec with ⟨htop_lt, htop_eq⟩
  dsimp only at ht1_lt ht1_eq htop_lt htop_eq ⊢
  have htop_limbs : Limbs64 1 [top] := ⟨rfl, fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact htop_lt⟩
  refine ⟨limbs64_append hlo_limbs htop_limbs, ?_⟩
  rw [evalSat_append, hlo_limbs.1]; dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]
  have hrhs_lt : evalSat acc + x * evalSat ys < 2 ^ 64 * W64Pow n := by
    rw [Nat.mul_comm x (evalSat ys), Nat.mul_comm (2 ^ 64) (W64Pow n)]
    have h1 : evalSat acc + evalSat ys * x < W64Pow n + W64Pow n * x :=
      Nat.add_lt_add_of_lt_of_le (evalSat_lt_W64Pow hacc)
        (Nat.mul_le_mul_right x (Nat.le_of_lt (evalSat_lt_W64Pow hys)))
    have h2 : W64Pow n + W64Pow n * x ≤ W64Pow n * 2 ^ 64 := by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
    exact Nat.lt_of_lt_of_le h1 h2
  have halg : (evalSat lo + W64Pow n * top) + (2 ^ 64 * W64Pow n) * (k1 + k2) =
      evalSat acc + x * evalSat ys := by
    generalize (2 : Nat) ^ 64 = B at ht1_eq htop_eq ⊢
    generalize W64Pow n = Wn at hlo_eq ⊢
    clear hacc hx hys hmc hlo_limbs hh'_lt hc'_le ho'_le fa1 ht1_lt fa2 htop_lt
      htop_limbs hrhs_lt
    grind
  exact drop_carry_lt halg hrhs_lt

theorem mulAcc64_spec :
    ∀ {k n : Nat} {acc xs ys : List Nat},
      Limbs64 n acc → Limbs64 k xs → Limbs64 n ys →
      Limbs64 (k + n) (mulAcc64 acc xs ys) ∧
      evalSat (mulAcc64 acc xs ys) = evalSat acc + evalSat xs * evalSat ys
  | 0, _, acc, [], _, hacc, _, _ => by
    dsimp only [mulAcc64, evalSat]
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact ⟨hacc, rfl⟩
  | 0, _, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | k + 1, n, acc, x :: xs, ys, hacc, ⟨hlx, hbx⟩, hys => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hxs : Limbs64 k xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    dsimp only [mulAcc64]
    have ⟨hrow_limbs, hrow_eq⟩ := macRow64_spec hacc hx hys
    rcases hrow_cases : macRow64 acc x ys with _ | ⟨r0, rtail⟩
    · rw [hrow_cases] at hrow_limbs; exact absurd hrow_limbs.1 (by simp)
    · rw [hrow_cases] at hrow_limbs hrow_eq
      have hr0 : r0 < 2 ^ 64 := hrow_limbs.2 r0 (.head _)
      have hrtail_limbs : Limbs64 n rtail :=
        ⟨by have := hrow_limbs.1; simp at this; omega, fun z hz => hrow_limbs.2 z (.tail _ hz)⟩
      have ⟨hrec_limbs, hrec_eq⟩ := mulAcc64_spec hrtail_limbs hxs hys
      dsimp only [limb, List.getD, List.getElem?_cons_zero, Option.getD, List.tail_cons]
      refine ⟨⟨by simp [hrec_limbs.1]; omega, fun z hz => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hr0
        · exact hrec_limbs.2 z hmem
      · dsimp only [evalSat] at hrow_eq ⊢
        rw [hrec_eq]
        generalize (2 : Nat) ^ 64 = B at hrow_eq ⊢
        clear hacc hlx hbx hys hx hxs hrow_cases hr0 hrow_limbs hrtail_limbs hrec_limbs hrec_eq
        grind

theorem mul6x6_spec {a b : List Nat} (ha : Limbs64 6 a) (hb : Limbs64 6 b) :
    Limbs64 12 (mul6x6 a b) ∧ evalSat (mul6x6 a b) = evalSat a * evalSat b := by
  dsimp only [mul6x6]; rw [take_of_limbs64 ha, take_of_limbs64 hb]
  have hz : Limbs64 6 [0, 0, 0, 0, 0, 0] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have ⟨hl, heq⟩ := mulAcc64_spec hz ha hb
  have hz_ev : evalSat [0, 0, 0, 0, 0, 0] = 0 := by decide
  rw [hz_ev, Nat.zero_add] at heq
  exact ⟨hl, heq⟩

/-! ## 5. NIST P-384 `6×64` Montgomery Reduction & Field Theorems (`<= std3`) -/

theorem W64Pow_6_eq_R384 : W64Pow 6 = R384 := by decide
theorem evalSat_p384Limbs : evalSat p384Limbs = p384 := by decide
theorem evalSat_p384OneLimbs : evalSat p384OneLimbs = 1 := by decide
theorem evalSat_p384MontOneLimbs : evalSat p384MontOneLimbs = R384 % p384 := by decide
theorem evalSat_p384R2Limbs : evalSat p384R2Limbs = (R384 * R384) % p384 := by decide
theorem p384R2_lt_p384 : evalSat p384R2Limbs < p384 := by decide
theorem p384_pos : 0 < p384 := by decide
theorem p384_lt_R384 : p384 < R384 := by decide
theorem R384_lt_two_p384 : R384 < 2 * p384 := by decide
theorem p384_lt_sqr_bound : p384 < R384 - 2 ^ 128 := by decide
theorem p384_mul_rInv_mod : (R384 * p384RInv) % p384 = 1 := by decide

theorem limbs64_p384Limbs : Limbs64 6 p384Limbs := ⟨rfl, fun x hx => by
  simp only [p384Limbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem limbs64_p384R2Limbs : Limbs64 6 p384R2Limbs := ⟨rfl, fun x hx => by
  simp only [p384R2Limbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

private theorem mul_mod_idemp_r (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_idemp_l (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Headline theorem: zero-`mulx` shift-and-add P-384 Montgomery quotient clears low `64` bits. -/
theorem p384_mont_quot_spec {u0 : Nat} (_hu0 : u0 < 2 ^ 64) :
    p384Quot64 u0 < 2 ^ 64 ∧
    p384Quot64 u0 = (u0 * p384MontInv) % 2 ^ 64 ∧
    (u0 + p384Quot64 u0 * p384) % 2 ^ 64 = 0 := by
  have hlt : p384Quot64 u0 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have heq_inv : p384Quot64 u0 = (u0 * p384MontInv) % 2 ^ 64 := by
    dsimp only [p384Quot64]
    have hinv : p384MontInv = 1 + 2 ^ 32 := by decide
    have hu0_div : u0 % 2 ^ 32 + 2 ^ 32 * (u0 / 2 ^ 32) = u0 := Nat.mod_add_div u0 (2 ^ 32)
    have hprod :
        u0 * p384MontInv = (u0 + (u0 % 2 ^ 32) * 2 ^ 32) + 2 ^ 64 * (u0 / 2 ^ 32) := by
      rw [hinv]
      have h32_64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      generalize u0 % 2 ^ 32 = lo at hu0_div ⊢
      generalize u0 / 2 ^ 32 = hi at hu0_div ⊢
      rw [← hu0_div, ← h32_64]; generalize (2 : Nat) ^ 32 = H
      clear _hu0 hlt hinv; grind
    rw [hprod, Nat.add_mul_mod_self_left]
  have hzero : (u0 + p384Quot64 u0 * p384) % 2 ^ 64 = 0 := by
    have hp_mod : p384 % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    have hinv_p : (p384MontInv * (2 ^ 32 - 1)) % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have h1 : (p384Quot64 u0 * p384) % 2 ^ 64 = (u0 * (2 ^ 64 - 1)) % 2 ^ 64 := by
      rw [heq_inv, mul_mod_idemp_l, ← mul_mod_idemp_r (u0 * p384MontInv), hp_mod,
        Nat.mul_assoc, ← mul_mod_idemp_r u0, hinv_p]
    rw [Nat.add_mod u0, h1, ← Nat.add_mod]
    have hsum : u0 + u0 * (2 ^ 64 - 1) = 2 ^ 64 * u0 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm u0 (2 ^ 64), Nat.add_comm]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left u0 (by decide : 0 < 2 ^ 64))
    rw [hsum, Nat.mul_mod_right]
  exact ⟨hlt, heq_inv, hzero⟩

private theorem split_limbs64_7 {u : List Nat} (hu : Limbs64 7 u) :
    limb u 0 < 2 ^ 64 ∧
    evalSat (u.take 6) % 2 ^ 64 = limb u 0 ∧
    limb u 6 < 2 ^ 64 ∧
    evalSat u = evalSat (u.take 6) + R384 * limb u 6 := by
  rcases hu with ⟨hlen, hb⟩
  rcases u with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  have hx0 : x0 < 2 ^ 64 := hb x0 (by simp)
  have hx6 : x6 < 2 ^ 64 := hb x6 (by simp)
  dsimp only [List.take, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  refine ⟨hx0, ?_, hx6, ?_⟩
  · dsimp only [evalSat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  · have hR : 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)))) = R384 := by decide
    dsimp only [evalSat]; rw [← hR]
    generalize (2 : Nat) ^ 64 = B; clear hlen hb hx0 hx6 hR; grind

theorem p384CondSub7_gen_spec {u : List Nat} (hu : Limbs64 7 u)
    (hlt_Rp : evalSat u < R384 + p384) :
    Limbs64 6 (p384CondSub7 u) ∧
    evalSat (p384CondSub7 u) % p384 = evalSat u % p384 ∧
    (evalSat u < 2 * p384 →
      evalSat (p384CondSub7 u) = evalSat u % p384 ∧ evalSat (p384CondSub7 u) < p384) := by
  dsimp only [p384CondSub7]
  have huLo_limbs : Limbs64 6 (u.take 6) := limbs64_take 6 hu (by decide)
  have ⟨_, _, hu6_lt, hu_split⟩ := split_limbs64_7 hu
  rcases hsub : subChain64 0 (u.take 6) p384Limbs with ⟨d, w5⟩
  have hs := subChain64_spec (Nat.zero_le 1) huLo_limbs limbs64_p384Limbs
  have hw5_iff := subChain64_borrow_iff huLo_limbs limbs64_p384Limbs
  rw [hsub, evalSat_p384Limbs, Nat.add_zero, W64Pow_6_eq_R384] at hs
  rw [hsub, evalSat_p384Limbs] at hw5_iff
  rcases hs with ⟨hd_limbs, hw5_le, hd_eq⟩
  dsimp only at hd_limbs hw5_le hd_eq hw5_iff
  rcases hsb6 : subBorrow64 w5 (limb u 6) 0 with ⟨d6, w6⟩
  have hsb := subBorrow64_spec w5 (limb u 6) 0 hw5_le hu6_lt (by decide)
  rw [hsb6] at hsb; rcases hsb with ⟨hd6_lt, hw6_le, hd6_eq⟩
  dsimp only at hd6_lt hw6_le hd6_eq ⊢
  rw [selectChain64_eq w6 hd_limbs.1 huLo_limbs.1]
  have hd_lt : evalSat d < R384 := W64Pow_6_eq_R384 ▸ evalSat_lt_W64Pow hd_limbs
  have hp_pos : 0 < p384 := p384_pos
  have hsub7 : (evalSat d + R384 * d6) + p384 = evalSat u + w6 * (R384 * 2 ^ 64) := by
    rw [hu_split]
    generalize evalSat d = D at hd_eq ⊢; generalize evalSat (u.take 6) = Ulo at hd_eq ⊢
    generalize limb u 6 = u6 at hd6_eq ⊢; generalize p384 = P at hd_eq ⊢
    generalize R384 = R at hd_eq ⊢; generalize (2 : Nat) ^ 64 = B at hd6_eq ⊢
    clear hu hlt_Rp huLo_limbs hu6_lt hu_split hsub hd_limbs hw5_le hw5_iff
      hsb6 hd6_lt hw6_le hd_lt hp_pos
    grind
  by_cases hw6_0 : w6 = 0
  · simp only [hw6_0, ↓reduceIte]
    rw [hw6_0, Nat.zero_mul, Nat.add_zero] at hsub7
    have hd6_0 : d6 = 0 := by
      rcases d6 with _ | d6'
      · rfl
      · exfalso
        have h1 : R384 ≤ R384 * (d6' + 1) := Nat.le_mul_of_pos_right R384 (Nat.succ_pos d6')
        have hge : R384 + p384 ≤ (evalSat d + R384 * (d6' + 1)) + p384 := by
          generalize R384 * (d6' + 1) = RD at h1 ⊢; generalize evalSat d = D
          generalize R384 = R at h1 ⊢; generalize p384 = P
          clear hu hlt_Rp huLo_limbs hu6_lt hu_split hsub hd_limbs hw5_le hd_eq hw5_iff
            hsb6 hd6_lt hw6_le hd6_eq hd_lt hp_pos hsub7 hw6_0; omega
        rw [hsub7] at hge; exact Nat.not_le_of_lt hlt_Rp hge
    rw [hd6_0, Nat.mul_zero, Nat.add_zero] at hsub7
    refine ⟨hd_limbs, by rw [← hsub7, Nat.add_mod_right], fun hlt2 => ?_⟩
    generalize evalSat d = D at hsub7 ⊢; generalize evalSat u = U at hlt2 hsub7 ⊢
    generalize p384 = P at hlt2 hp_pos hsub7 ⊢
    clear hu hlt_Rp huLo_limbs hu6_lt hu_split hsub hd_limbs hw5_le hd_eq hw5_iff
      hsb6 hd6_lt hw6_le hd6_eq hd_lt hw6_0 hd6_0
    have hD : D = U - P := by omega
    have hlt : U - P < P := by omega
    refine ⟨?_, by omega⟩
    rw [hD]
    have hdecomp : U = (U - P) + P * 1 := by omega
    conv => rhs; rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · simp only [hw6_0, ↓reduceIte]
    have ⟨hu6_0, hw5_1⟩ : limb u 6 = 0 ∧ w5 = 1 := by
      generalize limb u 6 = u6 at hd6_eq ⊢
      clear hu hlt_Rp huLo_limbs hu6_lt hu_split hsub hd_limbs hd_eq hw5_iff
        hsb6 hd_lt hp_pos hsub7; omega
    have hUlo_lt : evalSat (u.take 6) < p384 := by
      rcases Nat.lt_or_ge (evalSat (u.take 6)) p384 with h | h
      · exact h
      · have hw5_0 := hw5_iff.mpr h; rw [hw5_0] at hw5_1; cases hw5_1
    have hU_eq : evalSat u = evalSat (u.take 6) := by
      rw [hu_split, hu6_0, Nat.mul_zero, Nat.add_zero]
    rw [hU_eq]
    exact ⟨huLo_limbs, rfl, fun _ => ⟨(Nat.mod_eq_of_lt hUlo_lt).symm, hUlo_lt⟩⟩

theorem p384CondSub7_spec {u : List Nat} (hu : Limbs64 7 u) (hlt2 : evalSat u < 2 * p384) :
    Limbs64 6 (p384CondSub7 u) ∧
    evalSat (p384CondSub7 u) = evalSat u % p384 ∧
    evalSat (p384CondSub7 u) < p384 := by
  have h2p_Rp : 2 * p384 < R384 + p384 := by decide
  have ⟨hl, _, hfn⟩ := p384CondSub7_gen_spec hu (Nat.lt_trans hlt2 h2p_Rp)
  exact ⟨hl, (hfn hlt2).1, (hfn hlt2).2⟩

theorem p384MontStep7_spec {u : List Nat} (hu : Limbs64 7 u) :
    Limbs64 7 (p384MontStep7 u) ∧
    limb (p384MontStep7 u) 6 ≤ 2 ∧
    2 ^ 64 * evalSat (p384MontStep7 u) = evalSat u + p384Quot64 (limb u 0) * p384 := by
  have huLo : Limbs64 6 (u.take 6) := limbs64_take 6 hu (by decide)
  have ⟨hu0, huLo_mod, hu6, hu_split⟩ := split_limbs64_7 hu
  dsimp only [p384MontStep7]
  have ⟨hq_lt, _, hq_zero⟩ := p384_mont_quot_spec hu0
  have hm := macChain64_spec (by decide : 0 < 2 ^ 64) (Nat.zero_le 1) (Nat.zero_le 1)
    hq_lt huLo limbs64_p384Limbs
  rcases hmc : macChain64 0 0 0 (p384Quot64 (limb u 0)) (u.take 6) p384Limbs
    with ⟨lo6, ⟨h', c', o'⟩⟩
  rw [hmc, evalSat_p384Limbs, W64Pow_6_eq_R384] at hm
  rcases hm with ⟨hlo6_limbs, hh'_lt, hc'_le, ho'_le, hlo6_eq⟩
  dsimp only at hlo6_limbs hh'_lt hc'_le ho'_le hlo6_eq
  rcases hlo6_cases : lo6 with _ | ⟨z0, mid5⟩
  · rw [hlo6_cases] at hlo6_limbs; exact absurd hlo6_limbs.1 (by simp)
  · rw [hlo6_cases] at hlo6_limbs hlo6_eq
    have hz0_lt : z0 < 2 ^ 64 := hlo6_limbs.2 z0 (.head _)
    have hmid5_limbs : Limbs64 5 mid5 :=
      ⟨by have := hlo6_limbs.1; simp at this; omega, fun w hw => hlo6_limbs.2 w (.tail _ hw)⟩
    rcases fa1 : addCarry64 c' (limb u 6) h' with ⟨t1, k1⟩
    have ht1_spec := addCarry64_spec c' (limb u 6) h'
    have hk1_le := addCarry64_carry_le_one c' (limb u 6) h' hc'_le hu6 hh'_lt
    rw [fa1] at ht1_spec hk1_le; rcases ht1_spec with ⟨ht1_lt, ht1_eq⟩
    rcases fa2 : addCarry64 o' t1 0 with ⟨r5, k2⟩
    have hr5_spec := addCarry64_spec o' t1 0
    have hk2_le := addCarry64_carry_le_one o' t1 0 ho'_le ht1_lt (by decide)
    rw [fa2] at hr5_spec hk2_le; rcases hr5_spec with ⟨hr5_lt, hr5_eq⟩
    dsimp only at ht1_lt ht1_eq hk1_le hr5_lt hr5_eq hk2_le
    rcases fa3 : addCarry64 0 k1 k2 with ⟨r6, _⟩
    have hr6_eq : r6 = k1 + k2 := by
      dsimp only [addCarry64] at fa3; rw [← (Prod.mk.inj fa3).1, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega : k1 + k2 < 2 ^ 64)
    subst hr6_eq; dsimp only [List.tail_cons]
    have htail2 : Limbs64 2 [r5, k1 + k2] := by
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hr5_lt
      · omega
    have hout_limbs := limbs64_append hmid5_limbs htail2
    have hlimb6 : limb (mid5 ++ [r5, k1 + k2]) 6 ≤ 2 := by
      have hlen5 : mid5.length = 5 := hmid5_limbs.1
      rcases mid5 with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | _⟩⟩⟩⟩⟩
      all_goals try (simp at hlen5)
      dsimp only [List.cons_append, List.nil_append, limb, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      omega
    have hz0_zero : z0 = 0 := by
      have hlhs_mod : (evalSat (z0 :: mid5) + R384 * (h' + c' + o')) % 2 ^ 64 = z0 := by
        dsimp only [evalSat]
        have hR_mul : R384 = 2 ^ 64 * W64Pow 5 := by rw [← W64Pow_6_eq_R384]; rfl
        rw [hR_mul, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz0_lt]
      have hrhs_mod :
          (evalSat (u.take 6) + 0 + 0 + 0 + p384Quot64 (limb u 0) * p384) % 2 ^ 64 = 0 := by
        simp only [Nat.add_zero]
        rw [Nat.add_mod, huLo_mod]
        conv => lhs; arg 1; arg 1; rw [← Nat.mod_eq_of_lt hu0]
        rw [← Nat.add_mod]
        exact hq_zero
      rw [← hlhs_mod, hlo6_eq, hrhs_mod]
    have halg : 2 ^ 64 * evalSat (mid5 ++ [r5, k1 + k2]) =
        evalSat u + p384Quot64 (limb u 0) * p384 := by
      rw [hz0_zero] at hlo6_eq
      rw [hu_split, evalSat_append, hmid5_limbs.1]
      dsimp only [evalSat] at hlo6_eq ⊢
      simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] at hlo6_eq ⊢
      have hR_mul : R384 = 2 ^ 64 * W64Pow 5 := by rw [← W64Pow_6_eq_R384]; rfl
      rw [hR_mul] at hlo6_eq ⊢
      generalize p384Quot64 (limb u 0) = Q at hlo6_eq ⊢
      generalize evalSat mid5 = M5 at hlo6_eq ⊢
      generalize evalSat (u.take 6) = Ulo at hlo6_eq ⊢
      generalize limb u 6 = u6 at ht1_eq ⊢
      generalize W64Pow 5 = W5 at hlo6_eq ⊢
      generalize (2 : Nat) ^ 64 = B at hlo6_eq ht1_eq hr5_eq ⊢
      generalize p384 = P at hlo6_eq ⊢
      clear hu hu0 huLo_mod hu6 huLo hq_lt hq_zero hmc hh'_lt hc'_le ho'_le hlo6_cases
        hz0_lt hmid5_limbs fa1 ht1_lt hk1_le fa2 hr5_lt hk2_le fa3
        htail2 hout_limbs hlimb6 hz0_zero hu_split hR_mul
      grind
    exact ⟨hout_limbs, hlimb6, halg⟩

theorem p384AddHiLimb7_spec {u : List Nat} {hi : Nat}
    (hu : Limbs64 7 u) (hu6_le : limb u 6 ≤ 2) (hhi : hi < 2 ^ 64) :
    Limbs64 7 (p384AddHiLimb7 u hi) ∧
    evalSat (p384AddHiLimb7 u hi) = evalSat u + W64Pow 5 * hi := by
  have hlen7 : u.length = 7 := hu.1
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen7)
  dsimp only [p384AddHiLimb7, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, List.take] at hu6_le ⊢
  have hu5 : u5 < 2 ^ 64 := hu.2 u5 (by simp)
  have huLo5 : Limbs64 5 [u0, u1, u2, u3, u4] := limbs64_take 5 hu (by decide)
  rcases fa5 : addCarry64 0 u5 hi with ⟨r5, c5⟩
  have hr5_spec := addCarry64_spec 0 u5 hi
  have hc5_le := addCarry64_carry_le_one 0 u5 hi (Nat.zero_le 1) hu5 hhi
  rw [fa5] at hr5_spec hc5_le; rcases hr5_spec with ⟨hr5_lt, hr5_eq⟩
  dsimp only at hr5_lt hr5_eq hc5_le
  rcases fa6 : addCarry64 c5 u6 0 with ⟨r6, _⟩
  have hr6_eq : r6 = c5 + u6 := by
    dsimp only [addCarry64] at fa6; rw [← (Prod.mk.inj fa6).1, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega : c5 + u6 < 2 ^ 64)
  subst hr6_eq; dsimp only [List.cons_append, List.nil_append]
  have hr6_lt : c5 + u6 < 2 ^ 64 := by omega
  have htail2 : Limbs64 2 [r5, c5 + u6] := ⟨rfl, fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption⟩
  refine ⟨limbs64_append huLo5 htail2, ?_⟩
  have h1 : [u0, u1, u2, u3, u4, r5, c5 + u6] = [u0, u1, u2, u3, u4] ++ [r5, c5 + u6] := rfl
  have h2 : [u0, u1, u2, u3, u4, u5, u6] = [u0, u1, u2, u3, u4] ++ [u5, u6] := rfl
  rw [h1, h2, evalSat_append, evalSat_append, huLo5.1]
  dsimp only [evalSat]; simp only [Nat.mul_zero, Nat.add_zero]
  generalize evalSat [u0, u1, u2, u3, u4] = U5; generalize W64Pow 5 = W5
  generalize (2 : Nat) ^ 64 = B at hr5_eq ⊢
  clear hu hu6_le hhi hu5 huLo5 fa5 hr5_lt hc5_le fa6 hr6_lt htail2 h1 h2
  grind

private theorem mont_loop_alg {B Wk Out S1 S q0 P R hi His qr : Nat}
    (h1 : B * S1 = (S + q0 * P) + R * hi)
    (h2 : Wk * Out = S1 + R * His + P * qr) :
    (B * Wk) * Out = S + R * (hi + B * His) + P * (q0 + B * qr) := by
  have hm : B * (Wk * Out) = B * (S1 + R * His + P * qr) := congrArg (B * ·) h2
  clear h2; grind

theorem p384MontLoop_spec :
    ∀ {k : Nat} {s his : List Nat},
      Limbs64 7 s → Limbs64 k his →
      Limbs64 7 (p384MontLoop s his) ∧
      ∃ q, q < W64Pow k ∧
        W64Pow k * evalSat (p384MontLoop s his) =
          evalSat s + R384 * evalSat his + p384 * q
  | 0, s, [], hs, _ => by
    refine ⟨hs, 0, by decide, ?_⟩
    simp [p384MontLoop, W64Pow]
  | 0, _, _ :: _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, ⟨hlen, _⟩ => by simp at hlen
  | k + 1, s, hi :: his, hs, ⟨hlh, hbh⟩ => by
    have hhi : hi < 2 ^ 64 := hbh hi (.head _)
    have hhis : Limbs64 k his := ⟨Nat.succ.inj hlh, fun z hz => hbh z (.tail _ hz)⟩
    dsimp only [p384MontLoop]
    have ⟨hu_l, hu6, hu_eq⟩ := p384MontStep7_spec hs
    have ⟨hs1_l, hs1_eq⟩ := p384AddHiLimb7_spec hu_l hu6 hhi
    have hs1_step :
        2 ^ 64 * evalSat (p384AddHiLimb7 (p384MontStep7 s) hi) =
        (evalSat s + p384Quot64 (limb s 0) * p384) + R384 * hi := by
      rw [hs1_eq, Nat.mul_add, hu_eq, ← Nat.mul_assoc]; congr 2
    have hq0_lt : p384Quot64 (limb s 0) < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have ⟨hout_l, qr, hqr_lt, hout_eq⟩ := p384MontLoop_spec hs1_l hhis
    refine ⟨hout_l, p384Quot64 (limb s 0) + 2 ^ 64 * qr, digit_pack_lt hq0_lt hqr_lt, ?_⟩
    dsimp only [W64Pow, evalSat]
    exact mont_loop_alg hs1_step hout_eq

/-- Headline theorem: `p384_mont_reduce` reduces any `12×64` product modulo `p384`, with canonical
`< p384` output for both `< R384 * p384` products and `<= (R384 - 2^128)^2` squares! -/
theorem p384_mont_reduce_correct {t : List Nat} (ht : Limbs64 12 t) :
    Limbs64 6 (p384_mont_reduce t) ∧
    (R384 * evalSat (p384_mont_reduce t)) % p384 = evalSat t % p384 ∧
    (evalSat t < R384 * p384 → evalSat (p384_mont_reduce t) < p384) ∧
    (evalSat t ≤ (R384 - 2 ^ 128) * (R384 - 2 ^ 128) → evalSat (p384_mont_reduce t) < p384) := by
  dsimp only [p384_mont_reduce]
  have htLo6 : Limbs64 6 (t.take 6) := limbs64_take 6 ht (by decide)
  have htHi6 : Limbs64 6 (t.drop 6) := limbs64_drop 6 ht (by decide)
  rw [take_of_limbs64 htHi6]
  have hz1 : Limbs64 1 [0] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; decide⟩
  have hs0_l : Limbs64 7 (t.take 6 ++ [0]) := limbs64_append htLo6 hz1
  have hs0_ev : evalSat (t.take 6 ++ [0]) = evalSat (t.take 6) := by
    rw [evalSat_append, htLo6.1]; simp [evalSat]
  have ⟨hs6_l, q, hq_lt, hs6_eq⟩ := p384MontLoop_spec hs0_l htHi6
  rw [W64Pow_6_eq_R384] at hq_lt hs6_eq
  have ht_split : evalSat t = evalSat (t.take 6) + R384 * evalSat (t.drop 6) := by
    conv => lhs; rw [← take_append_drop 6 t]
    rw [evalSat_append, htLo6.1, W64Pow_6_eq_R384]
  rw [hs0_ev, ← ht_split] at hs6_eq
  generalize p384MontLoop (t.take 6 ++ [0]) (t.drop 6) = s6 at hs6_l hs6_eq ⊢
  have hs6_lt_Rp : evalSat s6 < R384 + p384 := by
    have ht_lt : evalSat t < R384 * R384 := by
      have h12 : W64Pow 12 = R384 * R384 := by decide
      exact h12 ▸ evalSat_lt_W64Pow ht
    have hmul : R384 * evalSat s6 < R384 * (R384 + p384) := by
      rw [hs6_eq, Nat.mul_add, Nat.mul_comm R384 p384]
      exact Nat.add_lt_add_of_lt_of_le ht_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hq_lt))
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ⟨hl6, hm6, hfn6⟩ := p384CondSub7_gen_spec hs6_l hs6_lt_Rp
  have hmod_main : (R384 * evalSat (p384CondSub7 s6)) % p384 = evalSat t % p384 := by
    rw [Nat.mul_mod, hm6, ← Nat.mul_mod, hs6_eq, Nat.add_mul_mod_self_left]
  have h2rp : R384 * p384 + p384 * R384 = R384 * (2 * p384) := by decide
  refine ⟨hl6, hmod_main, fun ht_rp => ?_, fun ht_sq => ?_⟩
  · refine (hfn6 (Nat.lt_of_mul_lt_mul_left (a := R384) ?_)).2
    rw [hs6_eq, ← h2rp]
    exact Nat.add_lt_add_of_lt_of_le ht_rp (Nat.mul_le_mul_left _ (Nat.le_of_lt hq_lt))
  · refine (hfn6 (Nat.lt_of_mul_lt_mul_left (a := R384) ?_)).2
    rw [hs6_eq]
    have hqp : p384 * q ≤ p384 * (R384 - 1) := Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hq_lt)
    have hcap : (R384 - 2 ^ 128) * (R384 - 2 ^ 128) + p384 * (R384 - 1) <
        R384 * (2 * p384) := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add ht_sq hqp) hcap

private theorem wbw_combined_bound {acc ai b q P B : Nat}
    (hacc : acc < 2 * P) (hai : ai < B) (hb : b < P) (hq : q < B) (hB : 2 ≤ B) :
    (acc + ai * b) + q * P < B * (2 * P) := by
  have hP : 0 < P := Nat.zero_lt_of_lt hb
  have h1 : ai * b ≤ (B - 1) * (P - 1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_pred_of_lt hb)
  have h2 : q * P ≤ (B - 1) * P := Nat.mul_le_mul_right P (Nat.le_pred_of_lt hq)
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 2 := ⟨B - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hsum : (acc + ai * b) + q * (m + 1) ≤
      (2 * (m + 1) - 1) + (k + 1) * m + (k + 1) * (m + 1) :=
    Nat.add_le_add (Nat.add_le_add (Nat.le_pred_of_lt hacc) h1) h2
  have hlt : (2 * (m + 1) - 1) + (k + 1) * m + (k + 1) * (m + 1) <
      (k + 2) * (2 * (m + 1)) := by
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    have heq : (2 * m + 1) + (k + 1) * m + (k + 1) * (m + 1) + (k + 2) =
        (k + 2) * (2 * (m + 1)) := by
      clear hacc hai hb hq hB hP h1 h2 hsum hsub; grind
    omega
  exact Nat.lt_of_le_of_lt hsum hlt

theorem p384AddMulLimb_spec {acc b : List Nat} {ai : Nat}
    (hacc : Limbs64 7 acc) (hai : ai < 2 ^ 64) (hb : Limbs64 6 b) :
    Limbs64 7 (p384AddMulLimb acc ai b).1 ∧
    (p384AddMulLimb acc ai b).2 ≤ 2 ∧
    evalSat (p384AddMulLimb acc ai b).1 + (2 ^ 64 * R384) * (p384AddMulLimb acc ai b).2 =
      evalSat acc + ai * evalSat b := by
  dsimp only [p384AddMulLimb]; rw [take_of_limbs64 hb]
  have haccLo : Limbs64 6 (acc.take 6) := limbs64_take 6 hacc (by decide)
  have ⟨_, _, hacc6_lt, hacc_split⟩ := split_limbs64_7 hacc
  have hm := macChain64_spec (by decide : 0 < 2 ^ 64) (Nat.zero_le 1) (Nat.zero_le 1)
    hai haccLo hb
  rcases hmc : macChain64 0 0 0 ai (acc.take 6) b with ⟨lo6, ⟨h', c', o'⟩⟩
  rw [hmc, W64Pow_6_eq_R384] at hm
  rcases hm with ⟨hlo6_l, hh'_lt, hc'_le, ho'_le, hlo6_eq⟩
  dsimp only at hlo6_l hh'_lt hc'_le ho'_le hlo6_eq ⊢
  rcases fa1 : addCarry64 c' (limb acc 6) h' with ⟨t1, k1⟩
  have ht1_spec := addCarry64_spec c' (limb acc 6) h'
  have hk1_le := addCarry64_carry_le_one c' (limb acc 6) h' hc'_le hacc6_lt hh'_lt
  rw [fa1] at ht1_spec hk1_le; rcases ht1_spec with ⟨ht1_lt, ht1_eq⟩
  rcases fa2 : addCarry64 o' t1 0 with ⟨v6, k2⟩
  have hv6_spec := addCarry64_spec o' t1 0
  have hk2_le := addCarry64_carry_le_one o' t1 0 ho'_le ht1_lt (by decide)
  rw [fa2] at hv6_spec hk2_le; rcases hv6_spec with ⟨hv6_lt, hv6_eq⟩
  dsimp only at ht1_lt ht1_eq hk1_le hv6_lt hv6_eq hk2_le
  rcases fa3 : addCarry64 0 k1 k2 with ⟨v7, _⟩
  have hv7_eq : v7 = k1 + k2 := by
    dsimp only [addCarry64] at fa3; rw [← (Prod.mk.inj fa3).1, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega : k1 + k2 < 2 ^ 64)
  subst hv7_eq; dsimp only
  have hv6_l1 : Limbs64 1 [v6] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hv6_lt⟩
  refine ⟨limbs64_append hlo6_l hv6_l1, by omega, ?_⟩
  rw [evalSat_append, hlo6_l.1, W64Pow_6_eq_R384]
  dsimp only [evalSat]; simp only [Nat.mul_zero, Nat.add_zero] at hlo6_eq ⊢
  rw [hacc_split]
  generalize evalSat lo6 = L6 at hlo6_eq ⊢; generalize evalSat (acc.take 6) = Alo at hlo6_eq ⊢
  generalize limb acc 6 = a6 at ht1_eq ⊢; generalize evalSat b = Bv at hlo6_eq ⊢
  generalize R384 = R at hlo6_eq ⊢; generalize (2 : Nat) ^ 64 = B at ht1_eq hv6_eq ⊢
  clear hacc hai hb haccLo hacc6_lt hacc_split hmc hlo6_l
    hh'_lt hc'_le ho'_le fa1 ht1_lt hk1_le fa2 hv6_lt hk2_le fa3 hv6_l1
  grind

theorem p384WbwStep7_spec {acc b : List Nat} {ai : Nat}
    (hacc : Limbs64 7 acc) (hacc_lt : evalSat acc < 2 * p384)
    (hai : ai < 2 ^ 64) (hb : Limbs64 6 b) (hb_lt : evalSat b < p384) :
    Limbs64 7 (p384WbwStep7 acc ai b) ∧
    evalSat (p384WbwStep7 acc ai b) < 2 * p384 ∧
    ∃ q0, q0 < 2 ^ 64 ∧
      2 ^ 64 * evalSat (p384WbwStep7 acc ai b) = (evalSat acc + ai * evalSat b) + q0 * p384 := by
  dsimp only [p384WbwStep7]
  have ham := p384AddMulLimb_spec hacc hai hb
  rcases hpair : p384AddMulLimb acc ai b with ⟨u, u7⟩
  rw [hpair] at ham; rcases ham with ⟨hu_l, hu7_le, hu_eq⟩
  dsimp only at hu_l hu7_le hu_eq ⊢
  have ⟨hs_l, hs6_le, hs_eq⟩ := p384MontStep7_spec hu_l
  have hsLo : Limbs64 6 (p384MontStep7 u |>.take 6) := limbs64_take 6 hs_l (by decide)
  have ⟨_, _, _, hs_split⟩ := split_limbs64_7 hs_l
  rcases fa6 : addCarry64 0 (limb (p384MontStep7 u) 6) u7 with ⟨r6, _⟩
  have hr6_eq : r6 = limb (p384MontStep7 u) 6 + u7 := by
    dsimp only [addCarry64] at fa6; rw [← (Prod.mk.inj fa6).1, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega : limb (p384MontStep7 u) 6 + u7 < 2 ^ 64)
  subst hr6_eq; dsimp only
  have hr6_l1 : Limbs64 1 [limb (p384MontStep7 u) 6 + u7] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; omega⟩
  have hout_l := limbs64_append hsLo hr6_l1
  have hout_ev :
      evalSat ((p384MontStep7 u).take 6 ++ [limb (p384MontStep7 u) 6 + u7]) =
      evalSat (p384MontStep7 u) + R384 * u7 := by
    rw [evalSat_append, hsLo.1, W64Pow_6_eq_R384, hs_split]
    dsimp only [evalSat]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.add_assoc]
  have hstep_eq :
      2 ^ 64 * evalSat ((p384MontStep7 u).take 6 ++ [limb (p384MontStep7 u) 6 + u7]) =
      (evalSat acc + ai * evalSat b) + p384Quot64 (limb u 0) * p384 := by
    rw [hout_ev, Nat.mul_add, hs_eq, ← Nat.mul_assoc, ← hu_eq]
    generalize evalSat u = U; generalize p384Quot64 (limb u 0) * p384 = QP
    generalize (2 ^ 64 * R384) * u7 = HI; omega
  have hq0_lt : p384Quot64 (limb u 0) < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hout_lt :
      evalSat ((p384MontStep7 u).take 6 ++ [limb (p384MontStep7 u) 6 + u7]) < 2 * p384 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ 64) ?_
    rw [hstep_eq]; exact wbw_combined_bound hacc_lt hai hb_lt hq0_lt (by decide)
  exact ⟨hout_l, hout_lt, p384Quot64 (limb u 0), hq0_lt, hstep_eq⟩

private theorem wbw_loop_alg {B Wk Out Acc1 Acc ai Bv q0 P As qr : Nat}
    (h1 : B * Acc1 = (Acc + ai * Bv) + q0 * P)
    (h2 : Wk * Out = Acc1 + As * Bv + P * qr) :
    (B * Wk) * Out = Acc + (ai + B * As) * Bv + P * (q0 + B * qr) := by
  have hm : B * (Wk * Out) = B * (Acc1 + As * Bv + P * qr) := congrArg (B * ·) h2
  clear h2; grind

theorem p384WbwLoop_spec :
    ∀ {k : Nat} {acc b as : List Nat},
      Limbs64 7 acc → evalSat acc < 2 * p384 →
      Limbs64 6 b → evalSat b < p384 → Limbs64 k as →
      Limbs64 7 (p384WbwLoop acc b as) ∧
      evalSat (p384WbwLoop acc b as) < 2 * p384 ∧
      ∃ q, W64Pow k * evalSat (p384WbwLoop acc b as) =
        evalSat acc + evalSat as * evalSat b + p384 * q
  | 0, acc, _, [], hacc, hacc_lt, _, _, _ => by
    refine ⟨hacc, hacc_lt, 0, ?_⟩
    simp [p384WbwLoop, W64Pow]
  | 0, _, _, _ :: _, _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, _, [], _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | k + 1, acc, b, ai :: as, hacc, hacc_lt, hb, hb_lt, ⟨hlas, hbas⟩ => by
    have hai : ai < 2 ^ 64 := hbas ai (.head _)
    have has : Limbs64 k as := ⟨Nat.succ.inj hlas, fun z hz => hbas z (.tail _ hz)⟩
    dsimp only [p384WbwLoop]
    have ⟨h1_l, h1_lt, q0, _, h1_eq⟩ := p384WbwStep7_spec hacc hacc_lt hai hb hb_lt
    have ⟨hout_l, hout_lt, qr, hout_eq⟩ := p384WbwLoop_spec h1_l h1_lt hb hb_lt has
    refine ⟨hout_l, hout_lt, q0 + 2 ^ 64 * qr, ?_⟩
    dsimp only [W64Pow, evalSat]
    exact wbw_loop_alg h1_eq hout_eq

private theorem cancel_p384_mont {x rhs : Nat}
    (hmont : (R384 * x) % p384 = rhs % p384) (hx : x < p384) :
    x = (rhs * p384RInv) % p384 := by
  have h1 : ((R384 * x) * p384RInv) % p384 = (rhs * p384RInv) % p384 := by
    rw [← mul_mod_idemp_l (R384 * x), hmont, mul_mod_idemp_l]
  have h2 : ((R384 * x) * p384RInv) % p384 = x := by
    rw [Nat.mul_right_comm, ← mul_mod_idemp_l (R384 * p384RInv),
      p384_mul_rInv_mod, Nat.one_mul, Nat.mod_eq_of_lt hx]
  exact h2.symm.trans h1

/-- Headline theorem: interleaved `6×64` P-384 Montgomery multiplication `p384_mul` (`< p384` out),
plus limb-for-limb equivalence with `p384_mont_reduce (mul6x6 a b)`. -/
theorem p384_mul_correct {a b : List Nat} (ha : Limbs64 6 a) (hb : Limbs64 6 b)
    (hb_lt : evalSat b < p384) :
    Limbs64 6 (p384_mul a b) ∧
    (R384 * evalSat (p384_mul a b)) % p384 = (evalSat a * evalSat b) % p384 ∧
    evalSat (p384_mul a b) < p384 ∧
    p384_mul a b = p384_mont_reduce (mul6x6 a b) := by
  have hmul_core :
      Limbs64 6 (p384_mul a b) ∧
      (R384 * evalSat (p384_mul a b)) % p384 = (evalSat a * evalSat b) % p384 ∧
      evalSat (p384_mul a b) < p384 := by
    dsimp only [p384_mul]; rw [take_of_limbs64 ha, take_of_limbs64 hb]
    have hz7 : Limbs64 7 [0, 0, 0, 0, 0, 0, 0] := ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    have hz7_ev : evalSat [0, 0, 0, 0, 0, 0, 0] = 0 := by decide
    have hz7_lt : evalSat [0, 0, 0, 0, 0, 0, 0] < 2 * p384 := by decide
    have ⟨h6_l, h6_lt, q, h6_eq⟩ := p384WbwLoop_spec hz7 hz7_lt hb hb_lt ha
    rw [W64Pow_6_eq_R384, hz7_ev, Nat.zero_add] at h6_eq
    have ⟨hout_l, hout_mod, hout_lt⟩ := p384CondSub7_spec h6_l h6_lt
    have hmont_mod :
        (R384 * evalSat (p384CondSub7 (p384WbwLoop [0, 0, 0, 0, 0, 0, 0] b a))) % p384 =
        (evalSat a * evalSat b) % p384 := by
      rw [hout_mod, mul_mod_idemp_r, h6_eq, Nat.add_mul_mod_self_left]
    exact ⟨hout_l, hmont_mod, hout_lt⟩
  rcases hmul_core with ⟨hout_l, hmont_mod, hout_lt⟩
  have ⟨hm6_l, hm6_eq⟩ := mul6x6_spec ha hb
  have hm6_lt : evalSat (mul6x6 a b) < R384 * p384 := by
    rw [hm6_eq]
    exact Nat.mul_lt_mul_of_lt_of_lt (W64Pow_6_eq_R384 ▸ evalSat_lt_W64Pow ha) hb_lt
  have ⟨hred_l, hred_mod, hred_lt_fn, _⟩ := p384_mont_reduce_correct hm6_l
  have hred_lt := hred_lt_fn hm6_lt
  rw [hm6_eq] at hred_mod
  have heq_val :=
    (cancel_p384_mont hmont_mod hout_lt).trans (cancel_p384_mont hred_mod hred_lt).symm
  exact ⟨hout_l, hmont_mod, hout_lt, eq_of_limbs64_evalSat_eq hout_l hred_l heq_val⟩

/-- Headline theorem: `p384_sqr` preserves `6×64` limb bounds and outputs `< p384` for all
`evalSat a <= R384 - 2^128` (which includes all `evalSat a < p384`). -/
theorem p384_sqr_correct {a : List Nat} (ha : Limbs64 6 a)
    (ha_bound : evalSat a ≤ R384 - 2 ^ 128) :
    Limbs64 6 (p384_sqr a) ∧
    (R384 * evalSat (p384_sqr a)) % p384 = (evalSat a * evalSat a) % p384 ∧
    evalSat (p384_sqr a) < p384 := by
  dsimp only [p384_sqr]
  have ⟨hm_l, hm_eq⟩ := mul6x6_spec ha ha
  have ⟨hred_l, hred_mod, _, hred_sq⟩ := p384_mont_reduce_correct hm_l
  rw [hm_eq] at hred_mod hred_sq
  exact ⟨hred_l, hred_mod, hred_sq (Nat.mul_le_mul ha_bound ha_bound)⟩

/-- Headline theorem: constant-time P-384 addition `p384_add` (`< p384` canonical output). -/
theorem p384_add_correct {a b : List Nat} (ha : Limbs64 6 a) (hb : Limbs64 6 b)
    (ha_lt : evalSat a < p384) (hb_lt : evalSat b < p384) :
    Limbs64 6 (p384_add a b) ∧
    evalSat (p384_add a b) = (evalSat a + evalSat b) % p384 ∧
    evalSat (p384_add a b) < p384 := by
  dsimp only [p384_add]; rw [take_of_limbs64 ha, take_of_limbs64 hb]
  rcases hadd : addChain64 0 a b with ⟨s, c⟩
  have hs_spec := addChain64_spec (Nat.zero_le 1) ha hb
  rw [hadd, Nat.zero_add] at hs_spec; rcases hs_spec with ⟨hs_l, hc_le, hs_eq⟩
  dsimp only at hs_l hc_le hs_eq ⊢
  have hc_l1 : Limbs64 1 [c] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; omega⟩
  have hu7 : Limbs64 7 (s ++ [c]) := limbs64_append hs_l hc_l1
  have hu7_ev : evalSat (s ++ [c]) = evalSat a + evalSat b := by
    rw [evalSat_append, hs_l.1]; dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]
    exact hs_eq
  have hu7_lt : evalSat (s ++ [c]) < 2 * p384 := by
    rw [hu7_ev]
    generalize evalSat a = A at ha_lt ⊢; generalize evalSat b = Bv at hb_lt ⊢
    generalize p384 = P at ha_lt hb_lt ⊢
    clear ha hb hadd hs_l hc_le hs_eq hc_l1 hu7 hu7_ev; omega
  have ⟨hcl, hcm, hclt⟩ := p384CondSub7_spec hu7 hu7_lt
  rw [hu7_ev] at hcm; exact ⟨hcl, hcm, hclt⟩

/-- Headline theorem: constant-time P-384 subtraction `p384_sub` (`< p384` canonical output). -/
theorem p384_sub_correct {a b : List Nat} (ha : Limbs64 6 a) (hb : Limbs64 6 b)
    (ha_lt : evalSat a < p384) (hb_lt : evalSat b < p384) :
    Limbs64 6 (p384_sub a b) ∧
    evalSat (p384_sub a b) =
      (if evalSat b ≤ evalSat a then evalSat a - evalSat b
       else evalSat a + p384 - evalSat b) ∧
    (evalSat (p384_sub a b) : Int) = ((evalSat a : Int) - (evalSat b : Int)) % (p384 : Int) ∧
    evalSat (p384_sub a b) < p384 := by
  dsimp only [p384_sub]; rw [take_of_limbs64 ha, take_of_limbs64 hb]
  rcases hsub : subChain64 0 a b with ⟨d, bw⟩
  have hd_spec := subChain64_spec (Nat.zero_le 1) ha hb
  have hbw_iff := subChain64_borrow_iff ha hb
  rw [hsub, Nat.add_zero, W64Pow_6_eq_R384] at hd_spec; rw [hsub] at hbw_iff
  rcases hd_spec with ⟨hd_l, hbw_le, hd_eq⟩
  dsimp only at hd_l hbw_le hd_eq hbw_iff
  rcases hadd : addChain64 0 d p384Limbs with ⟨s, c⟩
  have hs_spec := addChain64_spec (Nat.zero_le 1) hd_l limbs64_p384Limbs
  rw [hadd, Nat.zero_add, evalSat_p384Limbs, W64Pow_6_eq_R384] at hs_spec
  rcases hs_spec with ⟨hs_l, hc_le, hs_eq⟩
  dsimp only at hs_l hc_le hs_eq ⊢
  rw [selectChain64_eq bw hd_l.1 hs_l.1]
  by_cases h0 : bw = 0
  · simp only [h0, ↓reduceIte]
    have hle : evalSat b ≤ evalSat a := hbw_iff.mp h0
    simp only [hle, ↓reduceIte]; rw [h0, Nat.zero_mul, Nat.add_zero] at hd_eq
    refine ⟨hd_l, ?_, ?_, ?_⟩
    all_goals (
      generalize evalSat d = D at hd_eq ⊢
      generalize evalSat a = A at ha_lt hle hd_eq ⊢
      generalize evalSat b = Bv at hb_lt hle hd_eq ⊢
      generalize p384 = P at ha_lt hb_lt ⊢
      clear ha hb hsub hd_l hbw_le hbw_iff hadd hs_l hc_le hs_eq h0
    )
    · omega
    · have hd_val : D = A - Bv := by omega
      rw [hd_val, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · omega
  · simp only [h0, ↓reduceIte]
    have hlt : evalSat a < evalSat b := by
      rcases Nat.lt_or_ge (evalSat a) (evalSat b) with h | h
      · exact h
      · exact absurd (hbw_iff.mpr h) h0
    have hnot_le : ¬ evalSat b ≤ evalSat a := Nat.not_le_of_lt hlt
    simp only [hnot_le, ↓reduceIte]
    have hs_lt : evalSat s < R384 := W64Pow_6_eq_R384 ▸ evalSat_lt_W64Pow hs_l
    have hp_lt_R : p384 < R384 := p384_lt_R384
    refine ⟨hs_l, ?_, ?_, ?_⟩
    all_goals (
      generalize evalSat s = S at hs_lt hs_eq ⊢; generalize evalSat d = D at hd_eq hs_eq
      generalize evalSat a = A at ha_lt hlt hnot_le hd_eq ⊢
      generalize evalSat b = Bv at hb_lt hlt hnot_le hd_eq ⊢
      generalize p384 = P at ha_lt hb_lt hp_lt_R hs_eq ⊢
      generalize R384 = R at hp_lt_R hs_lt hd_eq hs_eq
      clear ha hb hsub hd_l hbw_iff hadd hs_l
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

/-- Headline theorem: constant-time P-384 negation `p384_opp` (`< p384` canonical output). -/
theorem p384_opp_correct {a : List Nat} (ha : Limbs64 6 a) (ha_lt : evalSat a < p384) :
    Limbs64 6 (p384_opp a) ∧
    evalSat (p384_opp a) = (p384 - evalSat a) % p384 ∧
    (evalSat (p384_opp a) : Int) = (-(evalSat a : Int)) % (p384 : Int) ∧
    evalSat (p384_opp a) < p384 := by
  dsimp only [p384_opp]
  have hz : Limbs64 6 [0, 0, 0, 0, 0, 0] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have hev0 : evalSat [0, 0, 0, 0, 0, 0] = 0 := by decide
  have ⟨hl, hv, hi, hlt⟩ := p384_sub_correct hz ha (by rw [hev0]; exact p384_pos) ha_lt
  rw [hev0] at hv hi
  have hmod : evalSat (p384_sub [0, 0, 0, 0, 0, 0] a) = (p384 - evalSat a) % p384 := by
    rw [hv]; have hp := p384_pos
    generalize evalSat a = A at ha_lt ⊢; generalize p384 = P at ha_lt hp ⊢
    clear ha hz hev0 hl hv hi hlt
    by_cases h0 : A ≤ 0
    · have ha0 : A = 0 := by omega
      subst ha0; simp
    · simp only [h0, ↓reduceIte, Nat.zero_add]; exact (Nat.mod_eq_of_lt (by omega)).symm
  exact ⟨hl, hmod, by simpa using hi, hlt⟩

/-- Headline theorem: `p384_from_mont` maps any `Limbs64 6` input to canonical `< p384` output. -/
theorem p384_from_mont_correct {a : List Nat} (ha : Limbs64 6 a) :
    Limbs64 6 (p384_from_mont a) ∧
    (R384 * evalSat (p384_from_mont a)) % p384 = evalSat a % p384 ∧
    evalSat (p384_from_mont a) = (evalSat a * p384RInv) % p384 ∧
    evalSat (p384_from_mont a) < p384 := by
  dsimp only [p384_from_mont]; rw [take_of_limbs64 ha]
  have hz6 : Limbs64 6 [0, 0, 0, 0, 0, 0] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have h12 : Limbs64 12 (a ++ [0, 0, 0, 0, 0, 0]) := limbs64_append ha hz6
  have hev : evalSat (a ++ [0, 0, 0, 0, 0, 0]) = evalSat a := by
    rw [evalSat_append, ha.1]
    have hz_ev : evalSat [0, 0, 0, 0, 0, 0] = 0 := by decide
    rw [hz_ev, Nat.mul_zero, Nat.add_zero]
  have hlt_rp : evalSat (a ++ [0, 0, 0, 0, 0, 0]) < R384 * p384 := by
    rw [hev]
    exact Nat.lt_of_lt_of_le (W64Pow_6_eq_R384 ▸ evalSat_lt_W64Pow ha)
      (Nat.le_mul_of_pos_right R384 p384_pos)
  have ⟨hl, hmont, hlt_fn, _⟩ := p384_mont_reduce_correct h12
  have hlt := hlt_fn hlt_rp
  rw [hev] at hmont
  exact ⟨hl, hmont, cancel_p384_mont hmont hlt, hlt⟩

/-- Headline theorem: `p384_to_mont` maps any `Limbs64 6` input to `(2^384 * a) mod p384 < p384`. -/
theorem p384_to_mont_correct {a : List Nat} (ha : Limbs64 6 a) :
    Limbs64 6 (p384_to_mont a) ∧
    evalSat (p384_to_mont a) = (R384 * evalSat a) % p384 ∧
    evalSat (p384_to_mont a) < p384 := by
  dsimp only [p384_to_mont]
  have ⟨hl, hmont, hlt, _⟩ := p384_mul_correct ha limbs64_p384R2Limbs p384R2_lt_p384
  rw [evalSat_p384R2Limbs, mul_mod_idemp_r] at hmont
  have heval := cancel_p384_mont hmont hlt
  have hrhs : ((evalSat a * (R384 * R384)) * p384RInv) % p384 = (R384 * evalSat a) % p384 := by
    have hassoc : (evalSat a * (R384 * R384)) * p384RInv =
        (R384 * p384RInv) * (R384 * evalSat a) := by
      generalize evalSat a = A; generalize R384 = R; generalize p384RInv = I
      clear ha hl hmont hlt heval; grind
    rw [hassoc, ← mul_mod_idemp_l (R384 * p384RInv), p384_mul_rInv_mod, Nat.one_mul]
  exact ⟨hl, heval.trans hrhs, hlt⟩

/-- Round-trip theorem: `p384_from_mont (p384_to_mont a) = a` for canonical `< p384` inputs. -/
theorem p384_from_to_mont_roundtrip {a : List Nat} (ha : Limbs64 6 a) (ha_lt : evalSat a < p384) :
    p384_from_mont (p384_to_mont a) = a := by
  have ⟨hto_l, hto_eq, _⟩ := p384_to_mont_correct ha
  have ⟨hfr_l, _, hfr_eq, _⟩ := p384_from_mont_correct hto_l
  have hval : evalSat (p384_from_mont (p384_to_mont a)) = evalSat a := by
    rw [hfr_eq, hto_eq, mul_mod_idemp_l, Nat.mul_right_comm,
      ← mul_mod_idemp_l (R384 * p384RInv), p384_mul_rInv_mod, Nat.one_mul]
    exact Nat.mod_eq_of_lt ha_lt
  exact eq_of_limbs64_evalSat_eq hfr_l ha hval

/-! ## 6. Curve448 `8×56` Goldilocks ($\phi = 2^{224}, \phi^2 \equiv \phi + 1$) (`<= std3`) -/

@[simp] theorem eval56_nil : eval56 [] = 0 := rfl
@[simp] theorem eval56_cons (x : Nat) (xs : List Nat) :
    eval56 (x :: xs) = x + 2 ^ 56 * eval56 xs := rfl

theorem eval56_p448Limbs56 : eval56 p448Limbs56 = p448 := by decide
theorem eval56_c448Balance4p : eval56 c448Balance4p = 4 * p448 := by decide
theorem p448_pos : 0 < p448 := by decide
theorem p448_lt_R448 : p448 < R448 := by decide

/-- Exact Golden-Ratio square identity: $\phi^2 = p_{448} + \phi + 1$. -/
theorem c448_phi_sq_eq : phi448 * phi448 = p448 + phi448 + 1 := by decide

/-- Headline theorem: $\phi^2 \equiv \phi + 1 \pmod{p_{448}}$. -/
theorem c448_phi_sq_mod : (phi448 * phi448) % p448 = (phi448 + 1) % p448 := by
  have heq : p448 + phi448 + 1 = (phi448 + 1) + p448 * 1 := by
    generalize p448 = P; generalize phi448 = F; omega
  rw [c448_phi_sq_eq, heq, Nat.add_mul_mod_self_left]

/-- Exact Golden-Ratio cube identity: $\phi^3 = (\phi + 1) p_{448} + 2\phi + 1$. -/
theorem c448_phi_cube_eq :
    phi448 * phi448 * phi448 = p448 * (phi448 + 1) + (2 * phi448 + 1) := by
  decide

/-- Headline theorem: $\phi^3 \equiv 2\phi + 1 \pmod{p_{448}}$. -/
theorem c448_phi_cube_mod : (phi448 * phi448 * phi448) % p448 = (2 * phi448 + 1) % p448 := by
  rw [c448_phi_cube_eq, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Headline theorem: abstract Goldilocks Karatsuba split identity over `Nat` (zero underflow). -/
theorem c448_goldilocks_karatsuba_mod (aLo aHi bLo bHi : Nat) :
    aLo * bLo ≤ (aLo + aHi) * (bLo + bHi) ∧
    ((aLo + phi448 * aHi) * (bLo + phi448 * bHi)) % p448 =
      ((aLo * bLo + aHi * bHi) + phi448 * ((aLo + aHi) * (bLo + bHi) - aLo * bLo)) % p448 := by
  have hcross : (aLo + aHi) * (bLo + bHi) =
      aLo * bLo + (aLo * bHi + aHi * bLo + aHi * bHi) := by grind
  refine ⟨by rw [hcross]; exact Nat.le_add_right _ _, ?_⟩
  rw [hcross, Nat.add_sub_cancel_left]
  have hphi := c448_phi_sq_eq
  have hexact :
      (aLo + phi448 * aHi) * (bLo + phi448 * bHi) =
      ((aLo * bLo + aHi * bHi) + phi448 * (aLo * bHi + aHi * bLo + aHi * bHi)) +
      p448 * (aHi * bHi) := by
    generalize phi448 = F at hphi ⊢; generalize p448 = P at hphi ⊢
    clear hcross; grind
  rw [hexact, Nat.add_mul_mod_self_left]

theorem limbsBound_8_unpack {B : Nat} {xs : List Nat} (h : LimbsBound 8 B xs) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
      x0 < B ∧ x1 < B ∧ x2 < B ∧ x3 < B ∧ x4 < B ∧ x5 < B ∧ x6 < B ∧ x7 < B := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
    _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp),
    hb x4 (by simp), hb x5 (by simp), hb x6 (by simp), hb x7 (by simp)⟩

private theorem conv4_sub_cross (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    let (l0, l1, l2, l3, l4, l5, l6) := conv4 a0 a1 a2 a3 b0 b1 b2 b3
    let (m0, m1, m2, m3, m4, m5, m6) :=
      conv4 (a0 + a4) (a1 + a5) (a2 + a6) (a3 + a7) (b0 + b4) (b1 + b5) (b2 + b6) (b3 + b7)
    m0 - l0 = a0*b4 + a4*b0 + a4*b4 ∧
    m1 - l1 = (a0*b5 + a1*b4) + (a4*b1 + a5*b0) + (a4*b5 + a5*b4) ∧
    m2 - l2 = (a0*b6 + a1*b5 + a2*b4) + (a4*b2 + a5*b1 + a6*b0) + (a4*b6 + a5*b5 + a6*b4) ∧
    m3 - l3 = (a0*b7 + a1*b6 + a2*b5 + a3*b4) + (a4*b3 + a5*b2 + a6*b1 + a7*b0) +
              (a4*b7 + a5*b6 + a6*b5 + a7*b4) ∧
    m4 - l4 = (a1*b7 + a2*b6 + a3*b5) + (a5*b3 + a6*b2 + a7*b1) + (a5*b7 + a6*b6 + a7*b5) ∧
    m5 - l5 = (a2*b7 + a3*b6) + (a6*b3 + a7*b2) + (a6*b7 + a7*b6) ∧
    m6 - l6 = a3*b7 + a7*b3 + a7*b7 := by
  dsimp only [conv4]
  have e0 : (a0 + a4) * (b0 + b4) = a0 * b0 + (a0*b4 + a4*b0 + a4*b4) := by grind
  have e1 : (a0 + a4) * (b1 + b5) + (a1 + a5) * (b0 + b4) =
      (a0 * b1 + a1 * b0) + ((a0*b5 + a1*b4) + (a4*b1 + a5*b0) + (a4*b5 + a5*b4)) := by grind
  have e2 : (a0 + a4) * (b2 + b6) + (a1 + a5) * (b1 + b5) + (a2 + a6) * (b0 + b4) =
      (a0 * b2 + a1 * b1 + a2 * b0) +
      ((a0*b6 + a1*b5 + a2*b4) + (a4*b2 + a5*b1 + a6*b0) + (a4*b6 + a5*b5 + a6*b4)) := by grind
  have e3 : (a0 + a4) * (b3 + b7) + (a1 + a5) * (b2 + b6) +
        (a2 + a6) * (b1 + b5) + (a3 + a7) * (b0 + b4) =
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
      ((a0*b7 + a1*b6 + a2*b5 + a3*b4) + (a4*b3 + a5*b2 + a6*b1 + a7*b0) +
       (a4*b7 + a5*b6 + a6*b5 + a7*b4)) := by grind
  have e4 : (a1 + a5) * (b3 + b7) + (a2 + a6) * (b2 + b6) + (a3 + a7) * (b1 + b5) =
      (a1 * b3 + a2 * b2 + a3 * b1) +
      ((a1*b7 + a2*b6 + a3*b5) + (a5*b3 + a6*b2 + a7*b1) + (a5*b7 + a6*b6 + a7*b5)) := by grind
  have e5 : (a2 + a6) * (b3 + b7) + (a3 + a7) * (b2 + b6) =
      (a2 * b3 + a3 * b2) + ((a2*b7 + a3*b6) + (a6*b3 + a7*b2) + (a6*b7 + a7*b6)) := by grind
  have e6 : (a3 + a7) * (b3 + b7) = a3 * b3 + (a3*b7 + a7*b3 + a7*b7) := by grind
  rw [e0, e1, e2, e3, e4, e5, e6]
  refine ⟨Nat.add_sub_cancel_left _ _, Nat.add_sub_cancel_left _ _,
    Nat.add_sub_cancel_left _ _, Nat.add_sub_cancel_left _ _,
    Nat.add_sub_cancel_left _ _, Nat.add_sub_cancel_left _ _,
    Nat.add_sub_cancel_left _ _⟩

/-- Headline theorem: `48`-multiply Karatsuba columns and `64`-multiply subtraction-free Solinas
columns are **identically equal limb-for-limb** for all `a, b`! -/
theorem c448_karatsuba_cols_eq_solinas_cols (a b : List Nat) :
    c448KaratsubaCols a b = c448SolinasCols a b := by
  dsimp only [c448KaratsubaCols, c448SolinasCols]
  generalize limb a 0 = a0; generalize limb a 1 = a1
  generalize limb a 2 = a2; generalize limb a 3 = a3
  generalize limb a 4 = a4; generalize limb a 5 = a5
  generalize limb a 6 = a6; generalize limb a 7 = a7
  generalize limb b 0 = b0; generalize limb b 1 = b1
  generalize limb b 2 = b2; generalize limb b 3 = b3
  generalize limb b 4 = b4; generalize limb b 5 = b5
  generalize limb b 6 = b6; generalize limb b 7 = b7
  have ⟨d0, d1, d2, d3, d4, d5, d6⟩ :=
    conv4_sub_cross a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  dsimp only [conv4] at d0 d1 d2 d3 d4 d5 d6 ⊢
  rw [d0, d1, d2, d3, d4, d5, d6]; clear d0 d1 d2 d3 d4 d5 d6
  simp only [List.cons.injEq, and_true]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Headline theorem: `c448_mul` (`48` muls) equals `c448_solinas_mul` (`64` muls) limb-for-limb. -/
theorem c448_mul_eq_solinas_mul (a b : List Nat) :
    c448_mul a b = c448_solinas_mul a b :=
  congrArg c448CarryChain (c448_karatsuba_cols_eq_solinas_cols a b)

theorem c448_sqr_cols_eq_karatsuba_cols (a : List Nat) :
    c448SqrCols a = c448KaratsubaCols a a := by
  dsimp only [c448SqrCols, c448KaratsubaCols]
  have sq_eq : ∀ x0 x1 x2 x3 : Nat, sqrConv4 x0 x1 x2 x3 = conv4 x0 x1 x2 x3 x0 x1 x2 x3 := by
    intro x0 x1 x2 x3; dsimp only [sqrConv4, conv4]
    congr 1; congr 1; · grind
    congr 1; · grind
    congr 1; · grind
    congr 1; · grind
    congr 1; · grind
  rw [sq_eq, sq_eq, sq_eq]

/-- Headline theorem: `c448_sqr a` (`30` muls) equals `c448_mul a a` (`48` muls) limb-for-limb. -/
theorem c448_sqr_eq_mul (a : List Nat) :
    c448_sqr a = c448_mul a a :=
  congrArg c448CarryChain (c448_sqr_cols_eq_karatsuba_cols a)

/-- `PR-FC-1` `LowerK` interval contract: for `< 2^57` inputs, all `8` Goldilocks column
accumulators are `< 2^119 < 2^128` (`Slot.d`), so `shr 56` carries fit in `< 2^64` (`Slot.w`). -/
theorem c448_cols_lt_pow128 {a b : List Nat}
    (ha : LimbsBound 8 (2 ^ 57) a) (hb : LimbsBound 8 (2 ^ 57) b) :
    LimbsBound 8 (2 ^ 119) (c448KaratsubaCols a b) ∧
    LimbsBound 8 (2 ^ 128) (c448SolinasCols a b) := by
  rw [c448_karatsuba_cols_eq_solinas_cols]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl,
    ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := limbsBound_8_unpack ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := limbsBound_8_unpack hb
  have hcap : 18 * ((2 ^ 57 - 1) * (2 ^ 57 - 1)) < 2 ^ 119 := by decide
  have h119_128 : (2 : Nat) ^ 119 < 2 ^ 128 := by decide
  have pm : ∀ {x y : Nat}, x < 2 ^ 57 → y < 2 ^ 57 → x * y ≤ (2 ^ 57 - 1) * (2 ^ 57 - 1) :=
    fun hx hy => Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)
  generalize (2 ^ 57 - 1) * (2 ^ 57 - 1) = M at hcap pm
  have h0 : a0*b0 ≤ M := pm ha0 hb0
  have h1 : a0*b1 + a1*b0 ≤ M + M := Nat.add_le_add (pm ha0 hb1) (pm ha1 hb0)
  have h2 : a0*b2 + a1*b1 + a2*b0 ≤ M + M + M :=
    Nat.add_le_add (Nat.add_le_add (pm ha0 hb2) (pm ha1 hb1)) (pm ha2 hb0)
  have h3 : a0*b3 + a1*b2 + a2*b1 + a3*b0 ≤ M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pm ha0 hb3) (pm ha1 hb2)) (pm ha2 hb1))
      (pm ha3 hb0)
  have h4 : a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 ≤ M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pm ha0 hb4) (pm ha1 hb3))
      (pm ha2 hb2)) (pm ha3 hb1)) (pm ha4 hb0)
  have h5 : a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0 ≤ M + M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (pm ha0 hb5) (pm ha1 hb4)) (pm ha2 hb3)) (pm ha3 hb2)) (pm ha4 hb1)) (pm ha5 hb0)
  have h6 : a0*b6 + a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1 + a6*b0 ≤ M + M + M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (pm ha0 hb6) (pm ha1 hb5)) (pm ha2 hb4)) (pm ha3 hb3)) (pm ha4 hb2)) (pm ha5 hb1))
      (pm ha6 hb0)
  have h7 : a0*b7 + a1*b6 + a2*b5 + a3*b4 + a4*b3 + a5*b2 + a6*b1 + a7*b0 ≤
      M + M + M + M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (pm ha0 hb7) (pm ha1 hb6)) (pm ha2 hb5)) (pm ha3 hb4)) (pm ha4 hb3))
      (pm ha5 hb2)) (pm ha6 hb1)) (pm ha7 hb0)
  have h8 : a1*b7 + a2*b6 + a3*b5 + a4*b4 + a5*b3 + a6*b2 + a7*b1 ≤ M + M + M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (pm ha1 hb7) (pm ha2 hb6)) (pm ha3 hb5)) (pm ha4 hb4)) (pm ha5 hb3)) (pm ha6 hb2))
      (pm ha7 hb1)
  have h9 : a2*b7 + a3*b6 + a4*b5 + a5*b4 + a6*b3 + a7*b2 ≤ M + M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (pm ha2 hb7) (pm ha3 hb6)) (pm ha4 hb5)) (pm ha5 hb4)) (pm ha6 hb3)) (pm ha7 hb2)
  have h10 : a3*b7 + a4*b6 + a5*b5 + a6*b4 + a7*b3 ≤ M + M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pm ha3 hb7) (pm ha4 hb6))
      (pm ha5 hb5)) (pm ha6 hb4)) (pm ha7 hb3)
  have h11 : a4*b7 + a5*b6 + a6*b5 + a7*b4 ≤ M + M + M + M :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pm ha4 hb7) (pm ha5 hb6)) (pm ha6 hb5))
      (pm ha7 hb4)
  have h12 : a5*b7 + a6*b6 + a7*b5 ≤ M + M + M :=
    Nat.add_le_add (Nat.add_le_add (pm ha5 hb7) (pm ha6 hb6)) (pm ha7 hb5)
  have h13 : a6*b7 + a7*b6 ≤ M + M := Nat.add_le_add (pm ha6 hb7) (pm ha7 hb6)
  have h14 : a7*b7 ≤ M := pm ha7 hb7
  have h119 : LimbsBound 8 (2 ^ 119)
      (c448SolinasCols [a0, a1, a2, a3, a4, a5, a6, a7]
                       [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    dsimp only [c448SolinasCols, limb, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    generalize a0*b0 = P0 at h0 ⊢; generalize a0*b1 + a1*b0 = P1 at h1 ⊢
    generalize a0*b2 + a1*b1 + a2*b0 = P2 at h2 ⊢
    generalize a0*b3 + a1*b2 + a2*b1 + a3*b0 = P3 at h3 ⊢
    generalize a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 = P4 at h4 ⊢
    generalize a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0 = P5 at h5 ⊢
    generalize a0*b6 + a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1 + a6*b0 = P6 at h6 ⊢
    generalize a0*b7 + a1*b6 + a2*b5 + a3*b4 + a4*b3 + a5*b2 + a6*b1 + a7*b0 = P7 at h7 ⊢
    generalize a1*b7 + a2*b6 + a3*b5 + a4*b4 + a5*b3 + a6*b2 + a7*b1 = P8 at h8 ⊢
    generalize a2*b7 + a3*b6 + a4*b5 + a5*b4 + a6*b3 + a7*b2 = P9 at h9 ⊢
    generalize a3*b7 + a4*b6 + a5*b5 + a6*b4 + a7*b3 = P10 at h10 ⊢
    generalize a4*b7 + a5*b6 + a6*b5 + a7*b4 = P11 at h11 ⊢
    generalize a5*b7 + a6*b6 + a7*b5 = P12 at h12 ⊢
    generalize a6*b7 + a7*b6 = P13 at h13 ⊢
    generalize a7*b7 = P14 at h14 ⊢
    generalize (2 : Nat) ^ 119 = B119 at hcap ⊢
    clear ha hb ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 pm h119_128
    omega
  exact ⟨h119, ⟨h119.1, fun z hz => Nat.lt_trans (h119.2 z hz) h119_128⟩⟩

private theorem conv4_eval (B x0 x1 x2 x3 y0 y1 y2 y3 : Nat) :
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).1 +
      B * ((conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.1 +
      B * ((conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.1 +
      B * (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.1)) +
    (B * (B * (B * B))) *
      ((conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.1 +
      B * ((conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.2.1 +
      B * (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.2.2)) =
    (x0 + B * (x1 + B * (x2 + B * x3))) * (y0 + B * (y1 + B * (y2 + B * y3))) := by
  dsimp only [conv4]; grind

private theorem conv4_le
    {x0 x1 x2 x3 y0 y1 y2 y3 x0' x1' x2' x3' y0' y1' y2' y3' : Nat}
    (hx0 : x0 ≤ x0') (hx1 : x1 ≤ x1') (hx2 : x2 ≤ x2') (hx3 : x3 ≤ x3')
    (hy0 : y0 ≤ y0') (hy1 : y1 ≤ y1') (hy2 : y2 ≤ y2') (hy3 : y3 ≤ y3') :
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).1 ≤ (conv4 x0' x1' x2' x3' y0' y1' y2' y3').1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.1 ≤ (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.1 ≤ (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.2.1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.1 ≤ (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.2.2.1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.1 ≤
      (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.2.2.2.1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.2.1 ≤
      (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.2.2.2.2.1 ∧
    (conv4 x0 x1 x2 x3 y0 y1 y2 y3).2.2.2.2.2.2 ≤
      (conv4 x0' x1' x2' x3' y0' y1' y2' y3').2.2.2.2.2.2 := by
  dsimp only [conv4]
  refine ⟨Nat.mul_le_mul hx0 hy0,
    Nat.add_le_add (Nat.mul_le_mul hx0 hy1) (Nat.mul_le_mul hx1 hy0),
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx0 hy2) (Nat.mul_le_mul hx1 hy1))
      (Nat.mul_le_mul hx2 hy0),
    Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul hx0 hy3) (Nat.mul_le_mul hx1 hy2))
      (Nat.mul_le_mul hx2 hy1)) (Nat.mul_le_mul hx3 hy0),
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx1 hy3) (Nat.mul_le_mul hx2 hy2))
      (Nat.mul_le_mul hx3 hy1),
    Nat.add_le_add (Nat.mul_le_mul hx2 hy3) (Nat.mul_le_mul hx3 hy2),
    Nat.mul_le_mul hx3 hy3⟩

private theorem karatsuba_linear_group
    (h0 h1 h2 h3 h4 h5 h6 : Nat)
    {B F l0 l1 l2 l3 l4 l5 l6 d0 d1 d2 d3 d4 d5 d6 m0 m1 m2 m3 m4 m5 m6 : Nat}
    (hF : B * (B * (B * B)) = F)
    (e0 : l0 + d0 = m0) (e1 : l1 + d1 = m1) (e2 : l2 + d2 = m2) (e3 : l3 + d3 = m3)
    (e4 : l4 + d4 = m4) (e5 : l5 + d5 = m5) (e6 : l6 + d6 = m6) :
    ((l0 + h0) + d4) + B * (((l1 + h1) + d5) + B * (((l2 + h2) + d6) +
      B * ((l3 + h3) + B * (((l4 + h4) + d0 + d4) + B * (((l5 + h5) + d1 + d5) +
      B * (((l6 + h6) + d2 + d6) + B * d3)))))) =
      ((l0 + B * (l1 + B * (l2 + B * l3))) +
       (h0 + B * (h1 + B * (h2 + B * h3))) +
       (d4 + B * (d5 + B * d6))) +
      F * ((l4 + B * (l5 + B * l6)) +
           (h4 + B * (h5 + B * h6)) +
           (d0 + B * (d1 + B * (d2 + B * d3))) +
           (d4 + B * (d5 + B * d6))) ∧
    (m0 + B * (m1 + B * (m2 + B * m3))) + F * (m4 + B * (m5 + B * m6)) =
      ((l0 + B * (l1 + B * (l2 + B * l3))) + F * (l4 + B * (l5 + B * l6))) +
      ((d0 + B * (d1 + B * (d2 + B * d3))) + F * (d4 + B * (d5 + B * d6))) := by
  subst hF e0 e1 e2 e3 e4 e5 e6; constructor <;> grind

private theorem split8_poly (B F x0 x1 x2 x3 x4 x5 x6 x7 : Nat)
    (hF : B * (B * (B * B)) = F) :
    x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7)))))) =
      (x0 + B * (x1 + B * (x2 + B * x3))) + F * (x4 + B * (x5 + B * (x6 + B * x7))) := by
  subst hF; grind

private theorem add4_poly (B x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    (x0 + x4) + B * ((x1 + x5) + B * ((x2 + x6) + B * (x3 + x7))) =
      (x0 + B * (x1 + B * (x2 + B * x3))) + (x4 + B * (x5 + B * (x6 + B * x7))) := by
  grind

private theorem karatsuba_mod_alg
    {F P Alo Ahi Blo Bhi Llo Lhi Hlo Hhi Dlo Dhi : Nat}
    (hF : F * F = P + F + 1)
    (hL : Llo + F * Lhi = Alo * Blo)
    (hH : Hlo + F * Hhi = Ahi * Bhi)
    (hM : (Llo + F * Lhi) + (Dlo + F * Dhi) = (Alo + Ahi) * (Blo + Bhi)) :
    (Alo + F * Ahi) * (Blo + F * Bhi) =
      ((Llo + Hlo + Dhi) + F * (Lhi + Hhi + Dlo + Dhi)) +
      P * (Hlo + F * Hhi + Dhi) := by
  have hprod_sum : (Alo + Ahi) * (Blo + Bhi) =
      Alo * Blo + (Alo * Bhi + Ahi * Blo + Ahi * Bhi) := by
    clear hF hL hH hM; grind
  rw [hprod_sum, ← hL] at hM
  have hcross : Dlo + F * Dhi = Alo * Bhi + Ahi * Blo + Ahi * Bhi :=
    Nat.add_left_cancel hM
  have hexp : (Alo + F * Ahi) * (Blo + F * Bhi) + F * (Ahi * Bhi) =
      Alo * Blo + F * (Alo * Bhi + Ahi * Blo + Ahi * Bhi) + (F * F) * (Ahi * Bhi) := by
    clear hF hL hH hM hprod_sum hcross; grind
  rw [← hL, ← hcross, ← hH, hF] at hexp
  have hlin :
      (Llo + F * Lhi) + F * (Dlo + F * Dhi) + (P + F + 1) * (Hlo + F * Hhi) =
      (((Llo + Hlo + Dhi) + F * (Lhi + Hhi + Dlo + Dhi)) + P * (Hlo + F * Hhi + Dhi)) +
      F * (Hlo + F * Hhi) := by
    have hFD : F * (Dlo + F * Dhi) = F * Dlo + (F * F) * Dhi := by
      clear hF hL hH hM hprod_sum hcross hexp; grind
    rw [hFD, hF]
    clear hF hL hH hM hprod_sum hcross hexp hFD; grind
  exact Nat.add_right_cancel (hexp.trans hlin)

theorem eval56_karatsuba_cols_mod {a b : List Nat}
    (ha : a.length = 8) (hb : b.length = 8) :
    eval56 (c448KaratsubaCols a b) % p448 = (eval56 a * eval56 b) % p448 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3,
    _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at ha)
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hb)
  dsimp only [c448KaratsubaCols, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hphi4 : 2 ^ 56 * (2 ^ 56 * (2 ^ 56 * 2 ^ 56)) = phi448 := by decide
  have hL := conv4_eval (2 ^ 56) a0 a1 a2 a3 b0 b1 b2 b3
  have hH := conv4_eval (2 ^ 56) a4 a5 a6 a7 b4 b5 b6 b7
  have hM := conv4_eval (2 ^ 56) (a0 + a4) (a1 + a5) (a2 + a6) (a3 + a7)
    (b0 + b4) (b1 + b5) (b2 + b6) (b3 + b7)
  have hle := conv4_le
    (Nat.le_add_right a0 a4) (Nat.le_add_right a1 a5)
    (Nat.le_add_right a2 a6) (Nat.le_add_right a3 a7)
    (Nat.le_add_right b0 b4) (Nat.le_add_right b1 b5)
    (Nat.le_add_right b2 b6) (Nat.le_add_right b3 b7)
  rcases hl : conv4 a0 a1 a2 a3 b0 b1 b2 b3 with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases hh : conv4 a4 a5 a6 a7 b4 b5 b6 b7 with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rcases hm : conv4 (a0 + a4) (a1 + a5) (a2 + a6) (a3 + a7)
    (b0 + b4) (b1 + b5) (b2 + b6) (b3 + b7) with ⟨m0, m1, m2, m3, m4, m5, m6⟩
  rw [hl, hphi4] at hL; rw [hh, hphi4] at hH; rw [hm, hphi4] at hM
  rw [hl, hm] at hle
  dsimp only at hL hH hM hle ⊢
  rcases hle with ⟨le0, le1, le2, le3, le4, le5, le6⟩
  have ⟨hcols_eq, hM_split⟩ := karatsuba_linear_group h0 h1 h2 h3 h4 h5 h6 hphi4
    (Nat.add_sub_of_le le0) (Nat.add_sub_of_le le1) (Nat.add_sub_of_le le2)
    (Nat.add_sub_of_le le3) (Nat.add_sub_of_le le4) (Nat.add_sub_of_le le5)
    (Nat.add_sub_of_le le6)
  rw [add4_poly, add4_poly, hM_split] at hM
  dsimp only [eval56]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [hcols_eq, split8_poly (2 ^ 56) phi448 a0 a1 a2 a3 a4 a5 a6 a7 hphi4,
    split8_poly (2 ^ 56) phi448 b0 b1 b2 b3 b4 b5 b6 b7 hphi4]
  rw [karatsuba_mod_alg c448_phi_sq_eq hL hH hM, Nat.add_mul_mod_self_left]

/-- `(2^56)^n` computed recursively without exponents `> 56`. -/
private def W56Pow : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ 56 * W56Pow n

private theorem W56Pow_8_eq_R448 : W56Pow 8 = R448 := by decide

private theorem eval56_lt_W56Pow :
    ∀ {n : Nat} {xs : List Nat}, LimbsBound n (2 ^ 56) xs → eval56 xs < W56Pow n
  | 0, [], _ => by decide
  | 0, _ :: _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, [], ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, x :: xs, ⟨hlen, hb⟩ =>
    digit_pack_lt (hb x (.head _))
      (eval56_lt_W56Pow ⟨Nat.succ.inj hlen, fun y hy => hb y (.tail _ hy)⟩)

private theorem eval56_le_rep8 {B : Nat} {xs : List Nat} (h : LimbsBound 8 B xs) :
    eval56 xs ≤ eval56 [B - 1, B - 1, B - 1, B - 1, B - 1, B - 1, B - 1, B - 1] := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl,
    h0, h1, h2, h3, h4, h5, h6, h7⟩ := limbsBound_8_unpack h
  dsimp only [eval56]
  exact Nat.add_le_add (Nat.le_pred_of_lt h0) (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.le_pred_of_lt h1) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.le_pred_of_lt h2) (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.le_pred_of_lt h3) (Nat.mul_le_mul_left _
          (Nat.add_le_add (Nat.le_pred_of_lt h4) (Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.le_pred_of_lt h5) (Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.le_pred_of_lt h6) (Nat.mul_le_mul_left _
                (Nat.add_le_add (Nat.le_pred_of_lt h7) (Nat.le_refl _)))))))))))))))

private theorem linearCarry56_spec :
    ∀ {n : Nat} (cin : Nat) {xs : List Nat},
      xs.length = n →
      LimbsBound n (2 ^ 56) (linearCarry56 cin xs).1 ∧
      eval56 (linearCarry56 cin xs).1 + W56Pow n * (linearCarry56 cin xs).2 =
        eval56 xs + cin
  | 0, cin, [], _ => by simp [linearCarry56, LimbsBound, W56Pow]
  | 0, _, _ :: _, hlen => by simp at hlen
  | _ + 1, _, [], hlen => by simp at hlen
  | n + 1, cin, x :: xs, hlen => by
    dsimp only [linearCarry56]
    rcases hrec : linearCarry56 ((x + cin) / W56) xs with ⟨rest, cout⟩
    have ih := linearCarry56_spec ((x + cin) / W56) (Nat.succ.inj hlen)
    rw [hrec] at ih; rcases ih with ⟨hrest_b, hrest_eq⟩
    dsimp only at hrest_b hrest_eq ⊢
    have hmod_lt : (x + cin) % W56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
    have hdiv : (x + cin) % W56 + 2 ^ 56 * ((x + cin) / W56) = x + cin :=
      Nat.mod_add_div (x + cin) (2 ^ 56)
    refine ⟨⟨by simp [hrest_b.1], fun z hz => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hmod_lt
      · exact hrest_b.2 z hmem
    · dsimp only [eval56, W56Pow]
      generalize (x + cin) % W56 = lo at hdiv ⊢
      generalize (x + cin) / W56 = hi at hdiv hrest_eq
      generalize (2 : Nat) ^ 56 = B at hdiv ⊢
      generalize W56Pow n = Wn at hrest_eq ⊢
      clear hlen hrec hrest_b hmod_lt; grind

private theorem c448CarryChain_wrap_eq
    (t0 t1 t2 t3 t4 t5 t6 t7 q7 : Nat) :
    eval56 [(t0 + q7) % W56, t1 + (t0 + q7) / W56, t2, t3,
            (t4 + q7) % W56, t5 + (t4 + q7) / W56, t6, t7] =
      eval56 [t0, t1, t2, t3, t4, t5, t6, t7] + (phi448 + 1) * q7 := by
  have ew0 : (t0 + q7) % W56 + 2 ^ 56 * ((t0 + q7) / W56) = t0 + q7 :=
    Nat.mod_add_div (t0 + q7) (2 ^ 56)
  have ew4 : (t4 + q7) % W56 + 2 ^ 56 * ((t4 + q7) / W56) = t4 + q7 :=
    Nat.mod_add_div (t4 + q7) (2 ^ 56)
  have hphi4 : 2 ^ 56 * (2 ^ 56 * (2 ^ 56 * 2 ^ 56)) = phi448 := by decide
  dsimp only [eval56]
  simp only [Nat.mul_zero, Nat.add_zero]
  generalize (t0 + q7) % W56 = r0 at ew0 ⊢; generalize (t0 + q7) / W56 = k0 at ew0 ⊢
  generalize (t4 + q7) % W56 = r4 at ew4 ⊢; generalize (t4 + q7) / W56 = k4 at ew4 ⊢
  generalize (2 : Nat) ^ 56 = B at ew0 ew4 hphi4 ⊢; generalize phi448 = F at hphi4 ⊢
  subst hphi4; grind

theorem c448CarryChain_spec_aux {cols : List Nat} {Qmax : Nat}
    (hlen : cols.length = 8)
    (heval_lt : eval56 cols < R448 * Qmax)
    (hQmax : Qmax ≤ 2 ^ 64) :
    LimbsBound 8 (2 ^ 57) (c448CarryChain cols) ∧
    eval56 (c448CarryChain cols) % p448 = eval56 cols % p448 ∧
    eval56 (c448CarryChain cols) < R448 + (phi448 + 1) * Qmax := by
  dsimp only [c448CarryChain]
  rw [List.take_of_length_le (by omega : cols.length ≤ 8)]
  rcases hlc : linearCarry56 0 cols with ⟨t, q7⟩
  have hlc_s := linearCarry56_spec 0 hlen
  rw [hlc, W56Pow_8_eq_R448, Nat.add_zero] at hlc_s
  rcases hlc_s with ⟨ht_b56, ht_eq⟩
  dsimp only at ht_b56 ht_eq ⊢
  have hq7_lt : q7 < Qmax :=
    Nat.lt_of_mul_lt_mul_left (a := R448)
      (Nat.lt_of_le_of_lt (by rw [← ht_eq]; exact Nat.le_add_left _ _) heval_lt)
  have hq7_64 : q7 < 2 ^ 64 := Nat.lt_of_lt_of_le hq7_lt hQmax
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ := limbsBound_8_unpack ht_b56
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hr0 : (t0 + q7) % W56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
  have hr4 : (t4 + q7) % W56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
  have h56_57 : (2 : Nat) ^ 56 < 2 ^ 57 := by decide
  have hr1 : t1 + (t0 + q7) / W56 < 2 ^ 57 := by
    dsimp only [W56]; clear ht_eq heval_lt hlc ht_b56; omega
  have hr5 : t5 + (t4 + q7) / W56 < 2 ^ 57 := by
    dsimp only [W56]; clear ht_eq heval_lt hlc ht_b56; omega
  have hbounds : LimbsBound 8 (2 ^ 57)
      [(t0 + q7) % W56, t1 + (t0 + q7) / W56, t2, t3,
       (t4 + q7) % W56, t5 + (t4 + q7) / W56, t6, t7] := ⟨rfl, fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.lt_trans hr0 h56_57
    · exact hr1
    · exact Nat.lt_trans ht2 h56_57
    · exact Nat.lt_trans ht3 h56_57
    · exact Nat.lt_trans hr4 h56_57
    · exact hr5
    · exact Nat.lt_trans ht6 h56_57
    · exact Nat.lt_trans ht7 h56_57⟩
  have hwrap := c448CarryChain_wrap_eq t0 t1 t2 t3 t4 t5 t6 t7 q7
  have ht_lt_R : eval56 [t0, t1, t2, t3, t4, t5, t6, t7] < R448 :=
    W56Pow_8_eq_R448 ▸ eval56_lt_W56Pow ht_b56
  have hout_lt :
      eval56 [(t0 + q7) % W56, t1 + (t0 + q7) / W56, t2, t3,
              (t4 + q7) % W56, t5 + (t4 + q7) / W56, t6, t7] <
      R448 + (phi448 + 1) * Qmax := by
    rw [hwrap]
    exact Nat.add_lt_add_of_lt_of_le ht_lt_R (Nat.mul_le_mul_left _ (Nat.le_of_lt hq7_lt))
  have hexact : eval56 cols =
      eval56 [(t0 + q7) % W56, t1 + (t0 + q7) / W56, t2, t3,
              (t4 + q7) % W56, t5 + (t4 + q7) / W56, t6, t7] + p448 * q7 := by
    rw [← ht_eq, hwrap]
    have hR_eq : R448 = p448 + (phi448 + 1) := by
      have := c448_phi_sq_eq; change R448 = p448 + phi448 + 1 at this
      rw [this, Nat.add_assoc]
    rw [hR_eq, Nat.add_mul, ← Nat.add_assoc,
      Nat.add_right_comm _ (p448 * q7) ((phi448 + 1) * q7)]
  refine ⟨hbounds, ?_, hout_lt⟩
  rw [hexact, Nat.add_mul_mod_self_left]

theorem c448CarryChain_spec {cols : List Nat} (hcols : LimbsBound 8 (2 ^ 119) cols) :
    LimbsBound 8 (2 ^ 57) (c448CarryChain cols) ∧
    eval56 (c448CarryChain cols) % p448 = eval56 cols % p448 := by
  have hle := eval56_le_rep8 hcols
  have hcap : eval56 [2 ^ 119 - 1, 2 ^ 119 - 1, 2 ^ 119 - 1, 2 ^ 119 - 1,
      2 ^ 119 - 1, 2 ^ 119 - 1, 2 ^ 119 - 1, 2 ^ 119 - 1] < R448 * 2 ^ 64 := by decide
  have ⟨hb, hm, _⟩ := c448CarryChain_spec_aux hcols.1 (Nat.lt_of_le_of_lt hle hcap) (Nat.le_refl _)
  exact ⟨hb, hm⟩

/-- Headline theorem: Curve448 `8×56` Goldilocks multiplication `c448_mul` preserves `< 2^57`
limb bounds and computes `(a * b) mod p448`. -/
theorem c448_mul_correct {a b : List Nat}
    (ha : LimbsBound 8 (2 ^ 57) a) (hb : LimbsBound 8 (2 ^ 57) b) :
    LimbsBound 8 (2 ^ 57) (c448_mul a b) ∧
    eval56 (c448_mul a b) % p448 = (eval56 a * eval56 b) % p448 := by
  dsimp only [c448_mul]
  have ⟨hcols_119, _⟩ := c448_cols_lt_pow128 ha hb
  have ⟨hout_b, hout_mod⟩ := c448CarryChain_spec hcols_119
  exact ⟨hout_b, hout_mod.trans (eval56_karatsuba_cols_mod ha.1 hb.1)⟩

/-- Headline theorem: Curve448 `8×56` symmetric Goldilocks squaring `c448_sqr`. -/
theorem c448_sqr_correct {a : List Nat} (ha : LimbsBound 8 (2 ^ 57) a) :
    LimbsBound 8 (2 ^ 57) (c448_sqr a) ∧
    eval56 (c448_sqr a) % p448 = (eval56 a * eval56 a) % p448 := by
  rw [c448_sqr_eq_mul]; exact c448_mul_correct ha ha

private theorem eval56_add8_eq (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    eval56 [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7] =
      eval56 [a0, a1, a2, a3, a4, a5, a6, a7] + eval56 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [eval56]; generalize (2 : Nat) ^ 56 = B; grind

/-- Headline theorem: Curve448 `8×56` modular addition `c448_add` (`< 2^57` in -> `< 2^57` out). -/
theorem c448_add_correct {a b : List Nat}
    (ha : LimbsBound 8 (2 ^ 57) a) (hb : LimbsBound 8 (2 ^ 57) b) :
    LimbsBound 8 (2 ^ 57) (c448_add a b) ∧
    eval56 (c448_add a b) % p448 = (eval56 a + eval56 b) % p448 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl,
    ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := limbsBound_8_unpack ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := limbsBound_8_unpack hb
  dsimp only [c448_add, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hcols : LimbsBound 8 (2 ^ 119)
      [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7] :=
    ⟨rfl, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  have ⟨hl, hmod⟩ := c448CarryChain_spec hcols
  rw [eval56_add8_eq] at hmod
  exact ⟨hl, hmod⟩

private theorem eval56_sub8_bal_eq
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
     k0 k1 k2 k3 k4 k5 k6 k7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (d0 : s0 + b0 = a0 + k0) (d1 : s1 + b1 = a1 + k1)
    (d2 : s2 + b2 = a2 + k2) (d3 : s3 + b3 = a3 + k3)
    (d4 : s4 + b4 = a4 + k4) (d5 : s5 + b5 = a5 + k5)
    (d6 : s6 + b6 = a6 + k6) (d7 : s7 + b7 = a7 + k7) :
    eval56 [s0, s1, s2, s3, s4, s5, s6, s7] + eval56 [b0, b1, b2, b3, b4, b5, b6, b7] =
      eval56 [a0, a1, a2, a3, a4, a5, a6, a7] + eval56 [k0, k1, k2, k3, k4, k5, k6, k7] := by
  dsimp only [eval56]; generalize (2 : Nat) ^ 56 = B; grind

/-- Headline theorem: Curve448 `8×56` balanced `c448_sub` (`< 2^57` in -> `< 2^57` out). -/
theorem c448_sub_correct {a b : List Nat}
    (ha : LimbsBound 8 (2 ^ 57) a) (hb : LimbsBound 8 (2 ^ 57) b) :
    LimbsBound 8 (2 ^ 57) (c448_sub a b) ∧
    (eval56 (c448_sub a b) + eval56 b) % p448 = eval56 a % p448 ∧
    (eval56 (c448_sub a b) : Int) % (p448 : Int) =
      ((eval56 a : Int) - (eval56 b : Int)) % (p448 : Int) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl,
    ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := limbsBound_8_unpack ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := limbsBound_8_unpack hb
  dsimp only [c448_sub, c448Balance4p, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hcols : LimbsBound 8 (2 ^ 119)
      [a0 + 0x3fffffffffffffc - b0, a1 + 0x3fffffffffffffc - b1,
       a2 + 0x3fffffffffffffc - b2, a3 + 0x3fffffffffffffc - b3,
       a4 + 0x3fffffffffffff8 - b4, a5 + 0x3fffffffffffffc - b5,
       a6 + 0x3fffffffffffffc - b6, a7 + 0x3fffffffffffffc - b7] :=
    ⟨rfl, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  have ⟨hl, hmod⟩ := c448CarryChain_spec hcols
  have hcols_ev :
      eval56 [a0 + 0x3fffffffffffffc - b0, a1 + 0x3fffffffffffffc - b1,
              a2 + 0x3fffffffffffffc - b2, a3 + 0x3fffffffffffffc - b3,
              a4 + 0x3fffffffffffff8 - b4, a5 + 0x3fffffffffffffc - b5,
              a6 + 0x3fffffffffffffc - b6, a7 + 0x3fffffffffffffc - b7] +
        eval56 [b0, b1, b2, b3, b4, b5, b6, b7] =
      eval56 [a0, a1, a2, a3, a4, a5, a6, a7] + p448 * 4 := by
    have heq := eval56_sub8_bal_eq
      (by omega : (a0 + 0x3fffffffffffffc - b0) + b0 = a0 + 0x3fffffffffffffc)
      (by omega : (a1 + 0x3fffffffffffffc - b1) + b1 = a1 + 0x3fffffffffffffc)
      (by omega : (a2 + 0x3fffffffffffffc - b2) + b2 = a2 + 0x3fffffffffffffc)
      (by omega : (a3 + 0x3fffffffffffffc - b3) + b3 = a3 + 0x3fffffffffffffc)
      (by omega : (a4 + 0x3fffffffffffff8 - b4) + b4 = a4 + 0x3fffffffffffff8)
      (by omega : (a5 + 0x3fffffffffffffc - b5) + b5 = a5 + 0x3fffffffffffffc)
      (by omega : (a6 + 0x3fffffffffffffc - b6) + b6 = a6 + 0x3fffffffffffffc)
      (by omega : (a7 + 0x3fffffffffffffc - b7) + b7 = a7 + 0x3fffffffffffffc)
    have hbal : eval56 c448Balance4p = p448 * 4 := by
      rw [eval56_c448Balance4p, Nat.mul_comm]
    exact heq.trans (congrArg (eval56 [a0, a1, a2, a3, a4, a5, a6, a7] + ·) hbal)
  generalize eval56 (c448CarryChain _) = R at hmod ⊢
  generalize eval56 [a0, a1, a2, a3, a4, a5, a6, a7] = A at hcols_ev ⊢
  generalize eval56 [b0, b1, b2, b3, b4, b5, b6, b7] = Bv at hcols_ev ⊢
  have hnat : (R + Bv) % p448 = A % p448 := by
    rw [Nat.add_mod, hmod, ← Nat.add_mod, hcols_ev, Nat.add_mul_mod_self_left]
  have hint : (R : Int) % (p448 : Int) = ((A : Int) - (Bv : Int)) % (p448 : Int) := by
    have h1 : ((R + Bv : Nat) : Int) % (p448 : Int) = (A : Int) % (p448 : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, hnat]
    rw [Int.natCast_add] at h1
    have hsub_mod : (((R : Int) + (Bv : Int)) - (Bv : Int)) % (p448 : Int) =
        ((A : Int) - (Bv : Int)) % (p448 : Int) := by
      rw [Int.sub_emod, h1, ← Int.sub_emod]
    rwa [Int.add_sub_cancel] at hsub_mod
  exact ⟨hl, hnat, hint⟩

private theorem subBorrow56_spec (b a y : Nat) (hb : b ≤ 1) (ha : a < 2 ^ 56) (hy : y < 2 ^ 56) :
    (subBorrow56 b a y).1 < 2 ^ 56 ∧
    (subBorrow56 b a y).2 ≤ 1 ∧
    (subBorrow56 b a y).1 + y + b = a + (subBorrow56 b a y).2 * 2 ^ 56 := by
  dsimp only [subBorrow56, W56]; split <;> omega

private theorem subChain56_spec :
    ∀ {n : Nat} {bin : Nat} {xs ys : List Nat},
      bin ≤ 1 → LimbsBound n (2 ^ 56) xs → LimbsBound n (2 ^ 56) ys →
      LimbsBound n (2 ^ 56) (subChain56 bin xs ys).1 ∧
      (subChain56 bin xs ys).2 ≤ 1 ∧
      eval56 (subChain56 bin xs ys).1 + eval56 ys + bin =
        eval56 xs + (subChain56 bin xs ys).2 * W56Pow n
  | 0, bin, [], [], hbin, _, _ => by simp [subChain56, LimbsBound, W56Pow, hbin]
  | 0, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, [], _ :: _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, bin, x :: xs, y :: ys, hbin, ⟨hlx, hbx⟩, ⟨hly, hby⟩ => by
    have hx : x < 2 ^ 56 := hbx x (.head _)
    have hy : y < 2 ^ 56 := hby y (.head _)
    have hxs : LimbsBound n (2 ^ 56) xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    have hys : LimbsBound n (2 ^ 56) ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [subChain56]
    rcases h0 : subBorrow56 bin x y with ⟨d, w1⟩
    have hd_spec := subBorrow56_spec bin x y hbin hx hy
    rw [h0] at hd_spec; rcases hd_spec with ⟨hd_lt, hw1_le, hd_eq⟩
    dsimp only at hd_lt hw1_le hd_eq
    rcases hrec : subChain56 w1 xs ys with ⟨ds, wout⟩
    have ih := subChain56_spec hw1_le hxs hys
    rw [hrec] at ih; rcases ih with ⟨hds_b, hwout_le, hds_eq⟩
    dsimp only at hds_b hwout_le hds_eq ⊢
    refine ⟨⟨by simp [hds_b.1], fun z hz => ?_⟩, hwout_le, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hd_lt
      · exact hds_b.2 z hmem
    · dsimp only [eval56, W56Pow]
      generalize (2 : Nat) ^ 56 = B at hd_eq ⊢
      generalize W56Pow n = Wn at hds_eq ⊢
      clear hbx hby hxs hys h0 hrec hds_b hd_lt hw1_le hwout_le hbin hx hy hlx hly
      grind

private theorem limbs56_p448Limbs56 : LimbsBound 8 (2 ^ 56) p448Limbs56 := ⟨rfl, fun x hx => by
  simp only [p448Limbs56, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- Headline theorem: `c448_freeze` canonicalizes any `< 2^57`-bounded `8×56` limb list to
canonical `8×56` limbs strictly `< 2^56` with value `eval56 a % p448 < p448`. -/
theorem c448_freeze_correct {a : List Nat} (ha : LimbsBound 8 (2 ^ 57) a) :
    LimbsBound 8 (2 ^ 56) (c448_freeze a) ∧
    eval56 (c448_freeze a) = eval56 a % p448 ∧
    eval56 (c448_freeze a) < p448 := by
  dsimp only [c448_freeze]
  have hle_a := eval56_le_rep8 ha
  have hcap_a : eval56 [2 ^ 57 - 1, 2 ^ 57 - 1, 2 ^ 57 - 1, 2 ^ 57 - 1,
      2 ^ 57 - 1, 2 ^ 57 - 1, 2 ^ 57 - 1, 2 ^ 57 - 1] < R448 * 3 := by decide
  have ⟨hr_b57, hr_mod, hr_lt3⟩ :=
    c448CarryChain_spec_aux ha.1 (Nat.lt_of_le_of_lt hle_a hcap_a) (by decide : 3 ≤ 2 ^ 64)
  have h3_2p : R448 + (phi448 + 1) * 3 < 2 * p448 := by decide
  have hr_lt2p : eval56 (c448CarryChain a) < 2 * p448 := Nat.lt_trans hr_lt3 h3_2p
  rcases hlc : linearCarry56 0 (c448CarryChain a) with ⟨u, u8⟩
  have hlc_spec := linearCarry56_spec 0 hr_b57.1
  rw [hlc, W56Pow_8_eq_R448, Nat.add_zero] at hlc_spec
  rcases hlc_spec with ⟨hu_b56, hu_eq⟩
  dsimp only at hu_b56 hu_eq ⊢
  have hu8_le1 : u8 ≤ 1 := by
    have h2R : 2 * p448 < 2 * R448 := by decide
    have hlt2R : eval56 u + R448 * u8 < R448 * 2 := by
      rw [hu_eq, Nat.mul_comm R448 2]; exact Nat.lt_trans hr_lt2p h2R
    have : u8 < 2 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt2R)
    omega
  have hu8_lt56 : u8 < 2 ^ 56 := Nat.lt_of_le_of_lt hu8_le1 (by decide)
  rcases hsub : subChain56 0 u p448Limbs56 with ⟨d, w7⟩
  have hs := subChain56_spec (Nat.zero_le 1) hu_b56 limbs56_p448Limbs56
  rw [hsub, eval56_p448Limbs56, Nat.add_zero, W56Pow_8_eq_R448] at hs
  rcases hs with ⟨hd_b56, hw7_le, hd_eq⟩
  dsimp only at hd_b56 hw7_le hd_eq
  rcases hsb8 : subBorrow56 w7 u8 0 with ⟨d8, w8⟩
  have hsb := subBorrow56_spec w7 u8 0 hw7_le hu8_lt56 (by decide)
  rw [hsb8] at hsb; rcases hsb with ⟨hd8_lt, hw8_le, hd8_eq⟩
  dsimp only at hd8_lt hw8_le hd8_eq ⊢
  rw [selectChain64_eq w8 hd_b56.1 hu_b56.1]
  have hd_lt : eval56 d < R448 := W56Pow_8_eq_R448 ▸ eval56_lt_W56Pow hd_b56
  have hp_lt_R : p448 < R448 := p448_lt_R448
  have hp_pos : 0 < p448 := p448_pos
  have hsub9 :
      (eval56 d + R448 * d8) + p448 = eval56 (c448CarryChain a) + w8 * (R448 * 2 ^ 56) := by
    rw [← hu_eq]
    generalize eval56 d = D at hd_eq ⊢; generalize eval56 u = Ulo at hd_eq ⊢
    generalize p448 = P at hd_eq ⊢; generalize R448 = R at hd_eq ⊢
    generalize (2 : Nat) ^ 56 = B at hd8_eq ⊢
    clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hr_lt2p hlc hu_b56 hu8_le1 hu8_lt56
      hsub hd_b56 hw7_le hsb8 hd8_lt hw8_le hd_lt hp_lt_R hp_pos
    grind
  by_cases hw8_0 : w8 = 0
  · simp only [hw8_0, ↓reduceIte]
    rw [hw8_0, Nat.zero_mul, Nat.add_zero] at hsub9
    have hd8_0 : d8 = 0 := by
      rcases d8 with _ | d8'
      · rfl
      · exfalso
        have h1 : R448 ≤ R448 * (d8' + 1) := Nat.le_mul_of_pos_right R448 (Nat.succ_pos d8')
        have hge : 2 * p448 ≤ (eval56 d + R448 * (d8' + 1)) + p448 := by
          generalize R448 * (d8' + 1) = RD at h1 ⊢; generalize eval56 d = D
          generalize R448 = R at h1 hp_lt_R; generalize p448 = P at hp_lt_R ⊢
          clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hr_lt2p hlc hu_b56 hu_eq
            hu8_le1 hu8_lt56 hsub hd_b56 hw7_le hd_eq hsb8 hd8_lt hw8_le hd8_eq
            hd_lt hp_pos hsub9 hw8_0; omega
        rw [hsub9] at hge; exact Nat.not_le_of_lt hr_lt2p hge
    rw [hd8_0, Nat.mul_zero, Nat.add_zero] at hsub9
    refine ⟨hd_b56, ?_, ?_⟩
    · rw [← hr_mod]
      generalize eval56 d = D at hd_lt hsub9 ⊢
      generalize eval56 (c448CarryChain a) = V at hr_lt2p hsub9 ⊢
      generalize p448 = P at hr_lt2p hp_lt_R hp_pos hsub9 ⊢
      clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hlc hu_b56 hu_eq hu8_le1 hu8_lt56
        hsub hd_b56 hw7_le hd_eq hsb8 hd8_lt hw8_le hd8_eq hd_lt hp_lt_R hw8_0 hd8_0
      have hD : D = V - P := by omega
      have hlt : V - P < P := by omega
      rw [hD]
      have hdecomp : V = (V - P) + P * 1 := by omega
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · generalize eval56 d = D at hd_lt hsub9 ⊢
      generalize eval56 (c448CarryChain a) = V at hr_lt2p hsub9 ⊢
      generalize p448 = P at hr_lt2p hp_lt_R hp_pos hsub9 ⊢
      clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hlc hu_b56 hu_eq hu8_le1 hu8_lt56
        hsub hd_b56 hw7_le hd_eq hsb8 hd8_lt hw8_le hd8_eq hd_lt hp_lt_R hw8_0 hd8_0
      omega
  · simp only [hw8_0, ↓reduceIte]
    have ⟨hu8_0, hw7_1⟩ : u8 = 0 ∧ w7 = 1 := by
      clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hr_lt2p hlc hu_b56 hu_eq
        hsub hd_b56 hd_eq hsb8 hd_lt hp_lt_R hp_pos hsub9; omega
    rw [hu8_0, Nat.mul_zero, Nat.add_zero] at hu_eq
    have hu_lt : eval56 u < p448 := by
      rw [hw7_1, Nat.one_mul] at hd_eq
      generalize eval56 d = D at hd_lt hd_eq; generalize eval56 u = Ulo at hd_eq ⊢
      generalize p448 = P at hd_eq ⊢; generalize R448 = R at hd_lt hd_eq
      clear ha hle_a hcap_a hr_b57 hr_mod hr_lt3 h3_2p hr_lt2p hlc hu_b56 hu_eq hu8_le1 hu8_lt56
        hsub hd_b56 hw7_le hsb8 hd8_lt hw8_le hd8_eq hp_lt_R hp_pos hsub9 hw8_0 hu8_0 hw7_1
      omega
    refine ⟨hu_b56, ?_, hu_lt⟩
    rw [← hr_mod, ← hu_eq]; exact (Nat.mod_eq_of_lt hu_lt).symm

end
end LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math
