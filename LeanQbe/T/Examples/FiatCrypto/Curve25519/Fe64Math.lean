module

/-!
# Curve25519 Saturated `4×64` Solinas Pure Arithmetic (`Fe64Math`)

Pure `Nat`/`Int`/`BitVec` saturated `4×64` Solinas field arithmetic modulo `p25519 = 2^255 - 19`,
matching `fiat_curve25519_solinas_mul` limb-for-limb (`<= std3`, zero Mathlib, zero IR imports).
Plugs directly into `PR-FC-2` / `PR-FC-2b` (`SatK` / `WeightStream`) word-level combinators:
- `fe64_mul` (`21` `mulSplit64`: `16` schoolbook + `4` first fold by `38` + `1` second fold by `38`
  + final conditional `+ 38` correction on limb `0`, matching `fiat_curve25519_solinas_mul.asm`)
- `fe64_sqr` (`15` `mulSplit64`: `10` symmetric `sqr4` + `5` Solinas fold, proved equal to
  `fe64_mul a a` limb-for-limb)
- `fe64_add`, `fe64_sub` (saturated `4×64` Solinas add/sub for all `< 2^256` inputs)
- `fe64_freeze`, `fe64_add_canon`, `fe64_sub_canon`, `fe64_opp_canon` (canonical `< p25519` outputs)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math

@[expose] public section

/-- `64`-bit word radix `2^64`. -/
def W64 : Nat := 2 ^ 64

/-- Curve25519 prime modulus `2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Solinas folding factor `2^256 mod (2^255 - 19) = 38` (`0x26`). -/
def c25519Fold : Nat := 38

/-- Canonical little-endian `4×64` limbs of `p25519 = 2^255 - 19`. -/
def p25519Limbs : List Nat :=
  [0xffffffffffffffed, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]

/-- Little-endian positional evaluation of `64`-bit saturated `Nat` limbs. -/
def evalSat : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * evalSat xs

/-- Little-endian positional evaluation of `BitVec 64` limbs. -/
def evalBv64 : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * evalBv64 xs

/-- Convert `BitVec 64` limbs to `Nat` limbs. -/
def bvToLimbs64 (xs : List (BitVec 64)) : List Nat :=
  xs.map BitVec.toNat

/-- Convert `Nat` limbs to `BitVec 64` limbs. -/
def limbs64ToBv (xs : List Nat) : List (BitVec 64) :=
  xs.map (BitVec.ofNat 64)

/-- Predicate stating `xs` has `n` limbs, each strictly `< 2^64`. -/
def Limbs64 (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ 64

/-- Safe `0`-default limb lookup. -/
def limb (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Pure `64×64 -> 128` widening unsigned multiply (`(lo, hi)`, `umulw` / `Z.mul_split`). -/
def mulSplit64 (a b : Nat) : Nat × Nat :=
  ((a * b) % (2 ^ 64), (a * b) / (2 ^ 64))

/-- Pure `64`-bit addition with carry (`(sum, carryOut)`, matching `addc`). -/
def addCarry64 (c a b : Nat) : Nat × Nat :=
  ((c + a + b) % (2 ^ 64), (c + a + b) / (2 ^ 64))

/-- Pure `64`-bit subtraction with borrow (`(diff, borrowOut)`, matching `subb`). -/
def subBorrow64 (b a y : Nat) : Nat × Nat :=
  if y + b ≤ a then (a - (y + b), 0) else (a + 2 ^ 64 - (y + b), 1)

/-- Constant-time word select (`if cond = 0 then ifZero else ifNonzero`, matching `Z.zselect`). -/
def select64 (cond ifZero ifNonzero : Nat) : Nat :=
  if cond = 0 then ifZero else ifNonzero

/-- Constant-time `4`-limb conditional select. -/
def select4 (cond : Nat) (xs ys : List Nat) : List Nat :=
  [select64 cond (limb xs 0) (limb ys 0),
   select64 cond (limb xs 1) (limb ys 1),
   select64 cond (limb xs 2) (limb ys 2),
   select64 cond (limb xs 3) (limb ys 3)]

/-- `4`-limb addition with carry-out (`([s0, s1, s2, s3], c3)`). -/
def add4 (a b : List Nat) : List Nat × Nat :=
  let (s0, c0) := addCarry64 0 (limb a 0) (limb b 0)
  let (s1, c1) := addCarry64 c0 (limb a 1) (limb b 1)
  let (s2, c2) := addCarry64 c1 (limb a 2) (limb b 2)
  let (s3, c3) := addCarry64 c2 (limb a 3) (limb b 3)
  ([s0, s1, s2, s3], c3)

/-- `4`-limb subtraction with borrow-out (`([d0, d1, d2, d3], w3)`). -/
def sub4 (a b : List Nat) : List Nat × Nat :=
  let (d0, w0) := subBorrow64 0 (limb a 0) (limb b 0)
  let (d1, w1) := subBorrow64 w0 (limb a 1) (limb b 1)
  let (d2, w2) := subBorrow64 w1 (limb a 2) (limb b 2)
  let (d3, w3) := subBorrow64 w2 (limb a 3) (limb b 3)
  ([d0, d1, d2, d3], w3)

/-- Add a single `64`-bit scalar `k` into limb `0` of a `4`-limb value, propagating carry. -/
def addScalar4 (a : List Nat) (k : Nat) : List Nat × Nat :=
  let (s0, c0) := addCarry64 0 (limb a 0) k
  let (s1, c1) := addCarry64 c0 (limb a 1) 0
  let (s2, c2) := addCarry64 c1 (limb a 2) 0
  let (s3, c3) := addCarry64 c2 (limb a 3) 0
  ([s0, s1, s2, s3], c3)

/-- Subtract a single `64`-bit scalar `k` from limb `0` of a `4`-limb value, propagating borrow. -/
def subScalar4 (a : List Nat) (k : Nat) : List Nat × Nat :=
  let (d0, w0) := subBorrow64 0 (limb a 0) k
  let (d1, w1) := subBorrow64 w0 (limb a 1) 0
  let (d2, w2) := subBorrow64 w1 (limb a 2) 0
  let (d3, w3) := subBorrow64 w2 (limb a 3) 0
  ([d0, d1, d2, d3], w3)

/-- `4`-limb conditional subtraction of modulus `m`: returns `a - m` if `m ≤ a`, else `a`. -/
def condSub4 (a m : List Nat) : List Nat :=
  let (d, bw) := sub4 a m
  select4 bw d a

/-- Row 0 of `4×4` schoolbook multiply (`a[0..3] * b0`, `4` `mulSplit64`s -> `5` limbs). -/
def mulRow0 (a0 a1 a2 a3 b0 : Nat) : List Nat :=
  let (r0, h0) := mulSplit64 a0 b0
  let (l1, h1) := mulSplit64 a1 b0
  let (r1, c0) := addCarry64 0 h0 l1
  let (l2, h2) := mulSplit64 a2 b0
  let (r2, c1) := addCarry64 c0 h1 l2
  let (l3, h3) := mulSplit64 a3 b0
  let (r3, c2) := addCarry64 c1 h2 l3
  let (r4, _)  := addCarry64 c2 h3 0
  [r0, r1, r2, r3, r4]

/-- Accumulating row of `4×4` schoolbook multiply (`a[0..3] * bj + acc`, dual carry chains). -/
def mulRowAcc (a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : Nat) : List Nat :=
  let (l0, h0) := mulSplit64 a0 bj
  let (o0, cx0) := addCarry64 0 acc0 l0
  let (l1, h1) := mulSplit64 a1 bj
  let (u1, ox0) := addCarry64 0 acc1 h0
  let (o1, cx1) := addCarry64 cx0 u1 l1
  let (l2, h2) := mulSplit64 a2 bj
  let (u2, ox1) := addCarry64 ox0 acc2 h1
  let (o2, cx2) := addCarry64 cx1 u2 l2
  let (l3, h3) := mulSplit64 a3 bj
  let (u3, ox2) := addCarry64 ox1 acc3 h2
  let (o3, cx3) := addCarry64 cx2 u3 l3
  let (u4, _)   := addCarry64 ox2 h3 0
  let (o4, _)   := addCarry64 cx3 u4 0
  [o0, o1, o2, o3, o4]

/-- `4×4 -> 8`-limb saturated schoolbook multiplication (`16` `mulSplit64`s). -/
def mul4x4 (a b : List Nat) : List Nat :=
  let a0 := limb a 0; let a1 := limb a 1; let a2 := limb a 2; let a3 := limb a 3
  let b0 := limb b 0; let b1 := limb b 1; let b2 := limb b 2; let b3 := limb b 3
  let row0 := mulRow0 a0 a1 a2 a3 b0
  let r0 := limb row0 0
  let row1 := mulRowAcc a0 a1 a2 a3 b1 (limb row0 1) (limb row0 2) (limb row0 3) (limb row0 4)
  let r1 := limb row1 0
  let row2 := mulRowAcc a0 a1 a2 a3 b2 (limb row1 1) (limb row1 2) (limb row1 3) (limb row1 4)
  let r2 := limb row2 0
  let row3 := mulRowAcc a0 a1 a2 a3 b3 (limb row2 1) (limb row2 2) (limb row2 3) (limb row2 4)
  [r0, r1, r2, limb row3 0, limb row3 1, limb row3 2, limb row3 3, limb row3 4]

/-- `4 -> 8`-limb symmetric squaring (`10` `mulSplit64`s: `6` off-diagonal + `4` diagonal). -/
def sqr4 (a : List Nat) : List Nat :=
  let a0 := limb a 0; let a1 := limb a 1; let a2 := limb a 2; let a3 := limb a 3
  let (p01, h01) := mulSplit64 a0 a1
  let (p02, h02) := mulSplit64 a0 a2
  let (p03, h03) := mulSplit64 a0 a3
  let (p12, h12) := mulSplit64 a1 a2
  let (p13, h13) := mulSplit64 a1 a3
  let (p23, h23) := mulSplit64 a2 a3
  let m1 := p01
  let (m2, c2)  := addCarry64 0 h01 p02
  let (t3, c3a) := addCarry64 c2 h02 p03
  let (m3, o3)  := addCarry64 0 t3 p12
  let (t4, c4a) := addCarry64 c3a h03 h12
  let (m4, o4)  := addCarry64 o3 t4 p13
  let (t5, c5a) := addCarry64 c4a h13 p23
  let (m5, o5)  := addCarry64 o4 t5 0
  let (m6, _)   := addCarry64 c5a h23 o5
  let (d1, dc1) := addCarry64 0 m1 m1
  let (d2, dc2) := addCarry64 dc1 m2 m2
  let (d3, dc3) := addCarry64 dc2 m3 m3
  let (d4, dc4) := addCarry64 dc3 m4 m4
  let (d5, dc5) := addCarry64 dc4 m5 m5
  let (d6, d7)  := addCarry64 dc5 m6 m6
  let (q0, q1) := mulSplit64 a0 a0
  let (q2, q3) := mulSplit64 a1 a1
  let (q4, q5) := mulSplit64 a2 a2
  let (q6, q7) := mulSplit64 a3 a3
  let (s1, sc1) := addCarry64 0 d1 q1
  let (s2, sc2) := addCarry64 sc1 d2 q2
  let (s3, sc3) := addCarry64 sc2 d3 q3
  let (s4, sc4) := addCarry64 sc3 d4 q4
  let (s5, sc5) := addCarry64 sc4 d5 q5
  let (s6, sc6) := addCarry64 sc5 d6 q6
  let (s7, _)   := addCarry64 sc6 d7 q7
  [q0, s1, s2, s3, s4, s5, s6, s7]

/-- First Solinas fold (`t[0..3] + 38 * t[4..7]`, `4` `mulSplit64`s -> `([u0..u3], u4)`). -/
def solinasFold8Step1 (t : List Nat) : List Nat × Nat :=
  let t0 := limb t 0; let t1 := limb t 1; let t2 := limb t 2; let t3 := limb t 3
  let t4 := limb t 4; let t5 := limb t 5; let t6 := limb t 6; let t7 := limb t 7
  let (l4, h4) := mulSplit64 c25519Fold t4
  let (l5, h5) := mulSplit64 c25519Fold t5
  let (l6, h6) := mulSplit64 c25519Fold t6
  let (l7, h7) := mulSplit64 c25519Fold t7
  let (u0, cf0) := addCarry64 0 t0 l4
  let (v1, of0) := addCarry64 0 t1 l5
  let (u1, cf1) := addCarry64 cf0 v1 h4
  let (v2, of1) := addCarry64 of0 t2 l6
  let (u2, cf2) := addCarry64 cf1 v2 h5
  let (v3, of2) := addCarry64 of1 t3 l7
  let (u3, cf3) := addCarry64 cf2 v3 h6
  let (v4, _)   := addCarry64 of2 h7 0
  let (u4, _)   := addCarry64 cf3 v4 0
  ([u0, u1, u2, u3], u4)

/-- Second Solinas fold (`u[0..3] + 38 * u4`, `1` `mulSplit64` -> `([v0..v3], c3)`). -/
def solinasFold8Step2 (u : List Nat) (u4 : Nat) : List Nat × Nat :=
  let (f0, _) := mulSplit64 c25519Fold u4
  addScalar4 u f0

/-- Full `8 -> 4`-limb Solinas fold matching `fiat_curve25519_solinas_mul.asm` lines `99–130`. -/
def solinasFold8 (t : List Nat) : List Nat :=
  let (u, u4) := solinasFold8Step1 t
  let (v, c3) := solinasFold8Step2 u u4
  let corr := select64 c3 0 c25519Fold
  let (w0, _) := addCarry64 0 (limb v 0) corr
  [w0, limb v 1, limb v 2, limb v 3]

/-- Saturated `4×64` Curve25519 Solinas multiplication (`21` `mulSplit64`s). -/
def fe64_mul (a b : List Nat) : List Nat :=
  solinasFold8 (mul4x4 a b)

/-- Saturated `4×64` Curve25519 Solinas squaring (`15` `mulSplit64`s). -/
def fe64_sqr (a : List Nat) : List Nat :=
  solinasFold8 (sqr4 a)

/-- Saturated `4×64` Curve25519 Solinas addition (valid for all `Limbs64 4` inputs `< 2^256`). -/
def fe64_add (a b : List Nat) : List Nat :=
  let (s, c) := add4 a b
  let (t, c') := addScalar4 s (select64 c 0 c25519Fold)
  let (r0, _) := addCarry64 0 (limb t 0) (select64 c' 0 c25519Fold)
  [r0, limb t 1, limb t 2, limb t 3]

/-- Saturated `4×64` Curve25519 Solinas subtraction (valid for all `Limbs64 4` inputs `< 2^256`). -/
def fe64_sub (a b : List Nat) : List Nat :=
  let (d, bw) := sub4 a b
  let (e, bw') := subScalar4 d (select64 bw 0 c25519Fold)
  let (r0, _) := subBorrow64 0 (limb e 0) (select64 bw' 0 c25519Fold)
  [r0, limb e 1, limb e 2, limb e 3]

/-- Canonicalize any `Limbs64 4` saturated element (`< 2^256`) to canonical `< p25519` (`4×64`). -/
def fe64_freeze (a : List Nat) : List Nat :=
  let a3 := limb a 3
  let top := a3 / (2 ^ 63)
  let a3Lo := a3 % (2 ^ 63)
  let (u, _) := addScalar4 [limb a 0, limb a 1, limb a 2, a3Lo] (select64 top 0 19)
  condSub4 u p25519Limbs

/-- Canonical `4×64` addition modulo `p25519` (`< p25519` in, `< p25519` out). -/
def fe64_add_canon (a b : List Nat) : List Nat :=
  let (s, _) := add4 a b
  condSub4 s p25519Limbs

/-- Canonical `4×64` subtraction modulo `p25519` (`< p25519` in, `< p25519` out). -/
def fe64_sub_canon (a b : List Nat) : List Nat :=
  let (d, bw) := sub4 a b
  let (s, _) := add4 d p25519Limbs
  select4 bw d s

/-- Canonical `4×64` negation modulo `p25519` (`< p25519` in, `< p25519` out). -/
def fe64_opp_canon (a : List Nat) : List Nat :=
  fe64_sub_canon [0, 0, 0, 0] a

end

/-! ## Factored Multi-Limb Ring Identities over Abstract Base `B` (`0` Large Exponents) -/

public section

private theorem B2_eq : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
private theorem B3_eq : (2 : Nat) ^ 64 * (2 ^ 64 * 2 ^ 64) = 2 ^ 192 := by
  rw [← Nat.pow_add, ← Nat.pow_add]
private theorem B4_eq : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

private theorem evalSat4_def (x0 x1 x2 x3 : Nat) :
    evalSat [x0, x1, x2, x3] = x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * x3)) := by
  dsimp only [evalSat]
  rw [Nat.mul_zero, Nat.add_zero]

private theorem evalSat5_def (x0 x1 x2 x3 x4 : Nat) :
    evalSat [x0, x1, x2, x3, x4] =
      x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * (x3 + 2 ^ 64 * x4))) := by
  dsimp only [evalSat]
  rw [Nat.mul_zero, Nat.add_zero]

private theorem evalSat8_def (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    evalSat [x0, x1, x2, x3, x4, x5, x6, x7] =
      x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * (x3 +
        2 ^ 64 * (x4 + 2 ^ 64 * (x5 + 2 ^ 64 * (x6 + 2 ^ 64 * x7)))))) := by
  dsimp only [evalSat]
  rw [Nat.mul_zero, Nat.add_zero]

private theorem add_step_alg {B W cin s0 S c0 cN a0 A b0 Bv : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (htail : S + W * cN = c0 + A + Bv) :
    (s0 + B * S) + (B * W) * cN = cin + (a0 + B * A) + (b0 + B * Bv) := by
  grind

private theorem add2_alg {B cin a0 a1 b0 b1 s0 s1 c0 c1 : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1) :
    (s0 + B * s1) + (B * B) * c1 = cin + (a0 + B * a1) + (b0 + B * b1) :=
  add_step_alg h0 h1

private theorem add3_alg {B cin a0 a1 a2 b0 b1 b2 s0 s1 s2 c0 c1 c2 : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2) :
    (s0 + B * (s1 + B * s2)) + (B * (B * B)) * c2 =
      cin + (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) :=
  add_step_alg h0 (add2_alg h1 h2)

private theorem add4_alg {B a0 a1 a2 a3 b0 b1 b2 b3 s0 s1 s2 s3 c0 c1 c2 c3 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3) :
    (s0 + B * (s1 + B * (s2 + B * s3))) + (B * (B * (B * B))) * c3 =
      (a0 + B * (a1 + B * (a2 + B * a3))) + (b0 + B * (b1 + B * (b2 + B * b3))) := by
  simpa only [Nat.zero_add] using add_step_alg h0 (add3_alg h1 h2 h3)

private theorem add5_alg' {B a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 s0 s1 s2 s3 s4 c0 c1 c2 c3 c4 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3)
    (h4 : s4 + B * c4 = c3 + a4 + b4) :
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * s4)))) + (B * (B * (B * (B * B)))) * c4 =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * a4)))) +
      (b0 + B * (b1 + B * (b2 + B * (b3 + B * b4)))) := by
  simpa only [Nat.zero_add] using add_step_alg h0 (add_step_alg h1 (add3_alg h2 h3 h4))

private theorem sub4_alg {B a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 w0 w1 w2 w3 : Nat}
    (h0 : d0 + b0 + 0 = a0 + w0 * B)
    (h1 : d1 + b1 + w0 = a1 + w1 * B)
    (h2 : d2 + b2 + w1 = a2 + w2 * B)
    (h3 : d3 + b3 + w2 = a3 + w3 * B) :
    (d0 + B * (d1 + B * (d2 + B * d3))) + (b0 + B * (b1 + B * (b2 + B * b3))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) + w3 * (B * (B * (B * B))) := by
  grind

private theorem mulRow0_alg {B a0 a1 a2 a3 b0 r0 h0 l1 h1 l2 h2 l3 h3 r1 r2 r3 r4 c0 c1 c2 c3 : Nat}
    (hm0 : r0 + B * h0 = a0 * b0)
    (hm1 : l1 + B * h1 = a1 * b0)
    (hm2 : l2 + B * h2 = a2 * b0)
    (hm3 : l3 + B * h3 = a3 * b0)
    (hc0 : r1 + B * c0 = 0 + h0 + l1)
    (hc1 : r2 + B * c1 = c0 + h1 + l2)
    (hc2 : r3 + B * c2 = c1 + h2 + l3)
    (hc3 : r4 + B * c3 = c2 + h3 + 0) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * r4)))) + (B * (B * (B * (B * B)))) * c3 =
      (a0 + B * (a1 + B * (a2 + B * a3))) * b0 := by
  have hadd := add4_alg hc0 hc1 hc2 hc3
  calc (r0 + B * (r1 + B * (r2 + B * (r3 + B * r4)))) + (B * (B * (B * (B * B)))) * c3
      = r0 + B * ((r1 + B * (r2 + B * (r3 + B * r4))) + (B * (B * (B * B))) * c3) := by
          clear hm0 hm1 hm2 hm3 hc0 hc1 hc2 hc3 hadd
          grind
    _ = r0 + B * ((h0 + B * (h1 + B * (h2 + B * h3))) + (l1 + B * (l2 + B * (l3 + B * 0)))) := by
          rw [hadd]
    _ = (r0 + B * h0) + B * ((l1 + B * h1) + B * ((l2 + B * h2) + B * (l3 + B * h3))) := by
          clear hm0 hm1 hm2 hm3 hc0 hc1 hc2 hc3 hadd
          grind
    _ = a0 * b0 + B * (a1 * b0 + B * (a2 * b0 + B * (a3 * b0))) := by
          rw [hm0, hm1, hm2, hm3]
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * b0 := by
          clear hm0 hm1 hm2 hm3 hc0 hc1 hc2 hc3 hadd
          grind

private theorem mulRowAcc_alg
    {B a0 a1 a2 a3 bj acc0 acc1 acc2 acc3
     l0 h0 l1 h1 l2 h2 l3 h3 u1 u2 u3 u4 o0 o1 o2 o3 o4
     cx0 cx1 cx2 cx3 cx4 ox0 ox1 ox2 ox3 : Nat}
    (hm0 : l0 + B * h0 = a0 * bj)
    (hm1 : l1 + B * h1 = a1 * bj)
    (hm2 : l2 + B * h2 = a2 * bj)
    (hm3 : l3 + B * h3 = a3 * bj)
    (hcx0 : o0 + B * cx0 = 0 + acc0 + l0)
    (hox0 : u1 + B * ox0 = 0 + acc1 + h0)
    (hcx1 : o1 + B * cx1 = cx0 + u1 + l1)
    (hox1 : u2 + B * ox1 = ox0 + acc2 + h1)
    (hcx2 : o2 + B * cx2 = cx1 + u2 + l2)
    (hox2 : u3 + B * ox2 = ox1 + acc3 + h2)
    (hcx3 : o3 + B * cx3 = cx2 + u3 + l3)
    (hox3 : u4 + B * ox3 = ox2 + h3 + 0)
    (hcx4 : o4 + B * cx4 = cx3 + u4 + 0) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) +
      (B * (B * (B * (B * B)))) * (ox3 + cx4) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * bj +
      (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
  have hox := add4_alg hox0 hox1 hox2 hox3
  have hcx := add5_alg' hcx0 hcx1 hcx2 hcx3 hcx4
  have hU : acc0 + B * (u1 + B * (u2 + B * (u3 + B * u4))) +
      (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) + (B * (B * (B * (B * B)))) * ox3 =
      acc0 + B * ((u1 + B * (u2 + B * (u3 + B * u4))) + (B * (B * (B * B))) * ox3) +
      (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by
    clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx
    grind
  calc (o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) + (B * (B * (B * (B * B)))) * (ox3 + cx4)
      = ((o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) + (B * (B * (B * (B * B)))) * cx4) +
          (B * (B * (B * (B * B)))) * ox3 := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU
          grind
    _ = acc0 + B * ((u1 + B * (u2 + B * (u3 + B * u4))) + (B * (B * (B * B))) * ox3) +
          (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by
          rw [hcx, hU]
    _ = acc0 + B * ((acc1 + B * (acc2 + B * acc3)) + (h0 + B * (h1 + B * (h2 + B * h3)))) +
          (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by
          rw [hox]
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU
          grind
    _ = ((l0 + B * h0) + B * ((l1 + B * h1) + B * ((l2 + B * h2) + B * (l3 + B * h3)))) +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU
          grind
    _ = (a0 * bj + B * (a1 * bj + B * (a2 * bj + B * (a3 * bj)))) +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
          rw [hm0, hm1, hm2, hm3]
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * bj +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU
          grind

/-! ## Basic Limb & Word Lemmas (`<= std3`) -/

theorem evalBv64_eq_evalSat (xs : List (BitVec 64)) :
    evalBv64 xs = evalSat (bvToLimbs64 xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [evalBv64, evalSat, bvToLimbs64, ih]

theorem limbs64_bvToLimbs64 (xs : List (BitVec 64)) :
    Limbs64 xs.length (bvToLimbs64 xs) := by
  refine ⟨by simp [bvToLimbs64], ?_⟩
  intro y hy
  simp only [bvToLimbs64, List.mem_map] at hy
  rcases hy with ⟨b, _, rfl⟩
  exact b.isLt

theorem bvToLimbs64_limbs64ToBv {n : Nat} {xs : List Nat} (h : Limbs64 n xs) :
    bvToLimbs64 (limbs64ToBv xs) = xs := by
  have hb := h.2
  clear h n
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x < 2 ^ 64 := hb x (.head _)
    have hrest : ∀ y ∈ rest, y < 2 ^ 64 := fun y hy => hb y (.tail _ hy)
    have ih' := ih hrest
    dsimp only [bvToLimbs64, limbs64ToBv] at ih' ⊢
    simp only [List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, ih']

theorem evalSat_lt_pow :
    ∀ {n : Nat} {xs : List Nat}, Limbs64 n xs → evalSat xs < 2 ^ (64 * n)
  | 0, [], _ => by decide
  | 0, _ :: _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, [], ⟨hlen, _⟩ => by simp at hlen
  | n + 1, x :: xs, ⟨hlen, hb⟩ => by
    have hx : x < 2 ^ 64 := hb x (.head _)
    have hxs : Limbs64 n xs := ⟨Nat.succ.inj hlen, fun y hy => hb y (.tail _ hy)⟩
    have ih := evalSat_lt_pow hxs
    have hmul : 2 ^ 64 * (evalSat xs + 1) ≤ 2 ^ 64 * 2 ^ (64 * n) :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add,
      show 64 + 64 * n = 64 * (n + 1) by omega] at hmul
    dsimp only [evalSat]
    generalize (2 : Nat) ^ 64 = W at hx hmul ⊢
    generalize (2 : Nat) ^ (64 * (n + 1)) = P at hmul ⊢
    omega

theorem eq_of_limbs64_evalSat_eq :
    ∀ {n : Nat} {xs ys : List Nat},
      Limbs64 n xs → Limbs64 n ys → evalSat xs = evalSat ys → xs = ys
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | 0, [], _ :: _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | n + 1, [], _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | n + 1, _ :: _, [], _, ⟨hlen, _⟩, _ => by simp at hlen
  | n + 1, x :: xs, y :: ys, ⟨hlenx, hbx⟩, ⟨hleny, hby⟩, hev => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    dsimp only [evalSat] at hev
    have hlo : x = y := by
      have h1 : (x + 2 ^ 64 * evalSat xs) % 2 ^ 64 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have h2 : (y + 2 ^ 64 * evalSat ys) % 2 ^ 64 = y := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hev] at h1
      exact h1.symm.trans h2
    subst hlo
    have hhi : evalSat xs = evalSat ys :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 64) (Nat.add_left_cancel hev)
    congr 1
    exact eq_of_limbs64_evalSat_eq
      ⟨Nat.succ.inj hlenx, fun z hz => hbx z (.tail _ hz)⟩
      ⟨Nat.succ.inj hleny, fun z hz => hby z (.tail _ hz)⟩
      hhi

theorem limbs64_4_unpack {xs : List Nat} (h : Limbs64 4 xs) :
    ∃ x0 x1 x2 x3,
      xs = [x0, x1, x2, x3] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp)⟩

theorem limbs64_5_unpack {xs : List Nat} (h : Limbs64 5 xs) :
    ∃ x0 x1 x2 x3 x4,
      xs = [x0, x1, x2, x3, x4] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ x4 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, x4, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp), hb x4 (by simp)⟩

theorem limbs64_8_unpack {xs : List Nat} (h : Limbs64 8 xs) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧
      x4 < 2 ^ 64 ∧ x5 < 2 ^ 64 ∧ x6 < 2 ^ 64 ∧ x7 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
    _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp),
    hb x4 (by simp), hb x5 (by simp), hb x6 (by simp), hb x7 (by simp)⟩

private theorem pow64_tel {k m : Nat} (hk : k ≤ 2 ^ 64) (hm : 1 ≤ 2 ^ m) :
    (2 ^ 64 - k) + 2 ^ 64 * (2 ^ m - 1) = 2 ^ (64 + m) - k := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add]
  have hle : 2 ^ 64 ≤ 2 ^ 64 * 2 ^ m := Nat.le_mul_of_pos_right _ hm
  rw [← Nat.pow_add] at hle
  generalize (2 : Nat) ^ 64 = W at hk hle ⊢
  generalize (2 : Nat) ^ (64 + m) = P at hle ⊢
  omega

theorem evalSat_p25519Limbs : evalSat p25519Limbs = p25519 := by
  rw [p25519Limbs, evalSat4_def]
  have h0 : (0xffffffffffffffed : Nat) = 2 ^ 64 - 19 := by decide
  have h1 : (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 := by decide
  have h3 : (0x7fffffffffffffff : Nat) = 2 ^ 63 - 1 := by decide
  rw [h0, h1, h3,
    pow64_tel (by decide : 1 ≤ 2 ^ 64) (Nat.one_le_pow 63 2 (by decide)),
    pow64_tel (by decide : 1 ≤ 2 ^ 64) (Nat.one_le_pow 127 2 (by decide)),
    pow64_tel (by decide : 19 ≤ 2 ^ 64) (Nat.one_le_pow 191 2 (by decide))]
  rfl

theorem limbs64_p25519Limbs : Limbs64 4 p25519Limbs := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [p25519Limbs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem select64_zero_mul (c k : Nat) (hc : c ≤ 1) : select64 c 0 k = k * c := by
  cases c with
  | zero => simp [select64]
  | succ c' =>
    have h0 : c' = 0 := by omega
    subst h0; simp [select64]

theorem mulSplit64_spec (a b : Nat) :
    (mulSplit64 a b).1 < 2 ^ 64 ∧
    (mulSplit64 a b).1 + 2 ^ 64 * (mulSplit64 a b).2 = a * b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (a * b) (2 ^ 64)⟩

theorem mulSplit64_eq {a b lo hi : Nat} (h : mulSplit64 a b = (lo, hi)) :
    lo < 2 ^ 64 ∧ lo + 2 ^ 64 * hi = a * b := by
  have hs := mulSplit64_spec a b; rw [h] at hs; exact hs

theorem addCarry64_spec (c a b : Nat) :
    (addCarry64 c a b).1 < 2 ^ 64 ∧
    (addCarry64 c a b).1 + 2 ^ 64 * (addCarry64 c a b).2 = c + a + b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (c + a + b) (2 ^ 64)⟩

theorem addCarry64_carry_le_one (c a b : Nat) (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (addCarry64 c a b).2 ≤ 1 := by
  dsimp only [addCarry64]
  omega

theorem addCarry64_eq {c a b s cout : Nat} (h : addCarry64 c a b = (s, cout)) :
    s < 2 ^ 64 ∧ s + 2 ^ 64 * cout = c + a + b := by
  have hs := addCarry64_spec c a b; rw [h] at hs; exact hs

theorem addCarry64_eq_le {c a b s cout : Nat} (h : addCarry64 c a b = (s, cout))
    (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    s < 2 ^ 64 ∧ cout ≤ 1 ∧ s + 2 ^ 64 * cout = c + a + b := by
  have hs := addCarry64_spec c a b
  have hle := addCarry64_carry_le_one c a b hc ha hb
  rw [h] at hs hle
  exact ⟨hs.1, hle, hs.2⟩

theorem subBorrow64_spec (b a y : Nat) (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    (subBorrow64 b a y).1 < 2 ^ 64 ∧
    (subBorrow64 b a y).2 ≤ 1 ∧
    (subBorrow64 b a y).1 + y + b = a + (subBorrow64 b a y).2 * 2 ^ 64 ∧
    ((subBorrow64 b a y).2 = 0 ↔ y + b ≤ a) := by
  dsimp only [subBorrow64]
  split <;> omega

theorem subBorrow64_eq {b a y d w : Nat} (h : subBorrow64 b a y = (d, w))
    (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    d < 2 ^ 64 ∧ w ≤ 1 ∧ d + y + b = a + w * 2 ^ 64 := by
  have hs := subBorrow64_spec b a y hb ha hy
  rw [h] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

theorem add4_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (add4 a b).1 ∧
    (add4 a b).2 ≤ 1 ∧
    evalSat (add4 a b).1 + 2 ^ 256 * (add4 a b).2 = evalSat a + evalSat b := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [add4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases h0 : addCarry64 0 a0 b0 with ⟨s0, c0⟩
  obtain ⟨hs0, hc0, he0⟩ := addCarry64_eq_le h0 (Nat.zero_le 1) ha0 hb0
  rcases h1 : addCarry64 c0 a1 b1 with ⟨s1, c1⟩
  obtain ⟨hs1, hc1, he1⟩ := addCarry64_eq_le h1 hc0 ha1 hb1
  rcases h2 : addCarry64 c1 a2 b2 with ⟨s2, c2⟩
  obtain ⟨hs2, hc2, he2⟩ := addCarry64_eq_le h2 hc1 ha2 hb2
  rcases h3 : addCarry64 c2 a3 b3 with ⟨s3, c3⟩
  obtain ⟨hs3, hc3, he3⟩ := addCarry64_eq_le h3 hc2 ha3 hb3
  dsimp only
  refine ⟨⟨rfl, ?_⟩, hc3, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [evalSat4_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact add4_alg he0 he1 he2 he3

theorem sub4_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (sub4 a b).1 ∧
    (sub4 a b).2 ≤ 1 ∧
    evalSat (sub4 a b).1 + evalSat b = evalSat a + (sub4 a b).2 * 2 ^ 256 ∧
    ((sub4 a b).2 = 0 ↔ evalSat b ≤ evalSat a) := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [sub4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases h0 : subBorrow64 0 a0 b0 with ⟨d0, w0⟩
  obtain ⟨hd0, hw0, he0⟩ := subBorrow64_eq h0 (Nat.zero_le 1) ha0 hb0
  rcases h1 : subBorrow64 w0 a1 b1 with ⟨d1, w1⟩
  obtain ⟨hd1, hw1, he1⟩ := subBorrow64_eq h1 hw0 ha1 hb1
  rcases h2 : subBorrow64 w1 a2 b2 with ⟨d2, w2⟩
  obtain ⟨hd2, hw2, he2⟩ := subBorrow64_eq h2 hw1 ha2 hb2
  rcases h3 : subBorrow64 w2 a3 b3 with ⟨d3, w3⟩
  obtain ⟨hd3, hw3, he3⟩ := subBorrow64_eq h3 hw2 ha3 hb3
  dsimp only
  have hlimbs : Limbs64 4 [d0, d1, d2, d3] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlt : evalSat [d0, d1, d2, d3] < 2 ^ 256 := evalSat_lt_pow hlimbs
  have heq : evalSat [d0, d1, d2, d3] + evalSat [b0, b1, b2, b3] =
      evalSat [a0, a1, a2, a3] + w3 * 2 ^ 256 := by
    rw [evalSat4_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact sub4_alg he0 he1 he2 he3
  refine ⟨hlimbs, hw3, heq, ?_⟩
  generalize evalSat [d0, d1, d2, d3] = D at hlt heq
  generalize evalSat [a0, a1, a2, a3] = A at heq ⊢
  generalize evalSat [b0, b1, b2, b3] = Bv at heq ⊢
  generalize (2 : Nat) ^ 256 = R at hlt heq
  clear ha hb ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 h0 h1 h2 h3 hd0 hd1 hd2 hd3 hw0 hw1 hw2
    he0 he1 he2 he3 hlimbs
  constructor
  · intro hw3_0; rw [hw3_0, Nat.zero_mul, Nat.add_zero] at heq; omega
  · intro hle
    cases w3 with
    | zero => rfl
    | succ w' =>
      have hw' : w' = 0 := by omega
      subst hw'
      rw [Nat.one_mul] at heq
      omega

theorem addScalar4_spec {a : List Nat} {k : Nat} (ha : Limbs64 4 a) (hk : k < 2 ^ 64) :
    Limbs64 4 (addScalar4 a k).1 ∧
    (addScalar4 a k).2 ≤ 1 ∧
    evalSat (addScalar4 a k).1 + 2 ^ 256 * (addScalar4 a k).2 = evalSat a + k := by
  have heq : addScalar4 a k = add4 a [k, 0, 0, 0] := rfl
  rw [heq]
  have hk4 : Limbs64 4 [k, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk
    all_goals decide
  have ⟨hl, hc, hv⟩ := add4_spec ha hk4
  have hevk : evalSat [k, 0, 0, 0] = k := by
    rw [evalSat4_def]; simp
  rw [hevk] at hv
  exact ⟨hl, hc, hv⟩

theorem addScalar4_carry1_limb0_lt {u : List Nat} {k : Nat}
    (hu : Limbs64 4 u) (hk : k < 2 ^ 64) (hc : (addScalar4 u k).2 ≠ 0) :
    limb (addScalar4 u k).1 0 < k := by
  obtain ⟨u0, u1, u2, u3, rfl, hu0, hu1, hu2, hu3⟩ := limbs64_4_unpack hu
  dsimp only [addScalar4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hc ⊢
  by_cases hc0 : (addCarry64 0 u0 k).2 = 0
  · exfalso; apply hc
    rw [hc0]
    have h1 : (addCarry64 0 u1 0).2 = 0 := by dsimp only [addCarry64]; omega
    rw [h1]
    have h2 : (addCarry64 0 u2 0).2 = 0 := by dsimp only [addCarry64]; omega
    rw [h2]
    dsimp only [addCarry64]; omega
  · dsimp only [addCarry64] at hc0 ⊢
    omega

theorem subScalar4_spec {a : List Nat} {k : Nat} (ha : Limbs64 4 a) (hk : k < 2 ^ 64) :
    Limbs64 4 (subScalar4 a k).1 ∧
    (subScalar4 a k).2 ≤ 1 ∧
    evalSat (subScalar4 a k).1 + k = evalSat a + (subScalar4 a k).2 * 2 ^ 256 ∧
    ((subScalar4 a k).2 = 0 ↔ k ≤ evalSat a) := by
  have heq : subScalar4 a k = sub4 a [k, 0, 0, 0] := rfl
  rw [heq]
  have hk4 : Limbs64 4 [k, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk
    all_goals decide
  have ⟨hl, hw, hv, hiff⟩ := sub4_spec ha hk4
  have hevk : evalSat [k, 0, 0, 0] = k := by
    rw [evalSat4_def]; simp
  rw [hevk] at hv hiff
  exact ⟨hl, hw, hv, hiff⟩

theorem subScalar4_borrow1_limb0_ge {d : List Nat} {k : Nat}
    (hd : Limbs64 4 d) (hk : k < 2 ^ 64) (hbw : (subScalar4 d k).2 ≠ 0) :
    2 ^ 64 - k ≤ limb (subScalar4 d k).1 0 := by
  obtain ⟨d0, d1, d2, d3, rfl, hd0, hd1, hd2, hd3⟩ := limbs64_4_unpack hd
  dsimp only [subScalar4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hbw ⊢
  by_cases hw0 : (subBorrow64 0 d0 k).2 = 0
  · exfalso; apply hbw
    rw [hw0]
    have h1 : (subBorrow64 0 d1 0).2 = 0 := by dsimp only [subBorrow64]; split <;> omega
    rw [h1]
    have h2 : (subBorrow64 0 d2 0).2 = 0 := by dsimp only [subBorrow64]; split <;> omega
    rw [h2]
    dsimp only [subBorrow64]; split <;> omega
  · dsimp only [subBorrow64] at hw0 ⊢
    split at hw0
    · exact absurd rfl hw0
    · split <;> omega

theorem select4_eq (cond : Nat) {xs ys : List Nat} (hx : Limbs64 4 xs) (hy : Limbs64 4 ys) :
    select4 cond xs ys = if cond = 0 then xs else ys := by
  obtain ⟨x0, x1, x2, x3, rfl, _⟩ := limbs64_4_unpack hx
  obtain ⟨y0, y1, y2, y3, rfl, _⟩ := limbs64_4_unpack hy
  by_cases h : cond = 0 <;> simp [select4, select64, limb, h]

theorem condSub4_spec {a m : List Nat} (ha : Limbs64 4 a) (hm : Limbs64 4 m)
    (hm_pos : 0 < evalSat m) (hlt2 : evalSat a < 2 * evalSat m) :
    Limbs64 4 (condSub4 a m) ∧
    evalSat (condSub4 a m) = evalSat a % evalSat m ∧
    evalSat (condSub4 a m) < evalSat m := by
  dsimp only [condSub4]
  rcases hsub : sub4 a m with ⟨d, bw⟩
  have hspec := sub4_spec ha hm
  rw [hsub] at hspec
  rcases hspec with ⟨hd, hbw, heq, hiff⟩
  rw [select4_eq bw hd ha]
  by_cases h0 : bw = 0
  · simp only [h0, ↓reduceIte]
    have hle : evalSat m ≤ evalSat a := hiff.mp h0
    rw [h0, Nat.zero_mul, Nat.add_zero] at heq
    refine ⟨hd, ?_, ?_⟩
    all_goals (
      generalize evalSat d = D at heq ⊢
      generalize evalSat a = A at hlt2 hle heq ⊢
      generalize evalSat m = M at hm_pos hlt2 hle heq ⊢
      clear ha hm hd hbw hiff h0 hsub
    )
    · have hdiff : D = A - M := by omega
      have hlt : A - M < M := by omega
      rw [hdiff]
      have hdecomp : A = (A - M) + M * 1 := by omega
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · omega
  · simp only [h0, ↓reduceIte]
    have hlt : evalSat a < evalSat m := by
      rcases Nat.lt_or_ge (evalSat a) (evalSat m) with h | h
      · exact h
      · exact absurd (hiff.mpr h) h0
    have _ := hm_pos
    exact ⟨ha, (Nat.mod_eq_of_lt hlt).symm, hlt⟩

/-! ## `4×4 -> 8` Multiply & Symmetric `sqr4` Proofs -/

private theorem drop_carry_lt {c B lo rhs : Nat} (heq : lo + B * c = rhs) (hlt : rhs < B) :
    lo = rhs := by
  cases c with
  | zero => simpa using heq
  | succ c' =>
    have hge : B ≤ B * (c' + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos c')
    omega

private theorem mul_add_lt_mul {A R b B acc : Nat}
    (hA : A < R) (hb : b < B) (hacc : acc < R) :
    A * b + acc < R * B := by
  have h1 : A * b + acc < R * b + R :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt hA)) hacc
  have h2 : R * b + R ≤ R * B := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left R hb
  exact Nat.lt_of_lt_of_le h1 h2

theorem mulRow0_spec {a0 a1 a2 a3 b0 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64)
    (hb0 : b0 < 2 ^ 64) :
    Limbs64 5 (mulRow0 a0 a1 a2 a3 b0) ∧
    evalSat (mulRow0 a0 a1 a2 a3 b0) = evalSat [a0, a1, a2, a3] * b0 := by
  dsimp only [mulRow0]
  rcases fm0 : mulSplit64 a0 b0 with ⟨r0, h0⟩; obtain ⟨hr0, hm0⟩ := mulSplit64_eq fm0
  rcases fm1 : mulSplit64 a1 b0 with ⟨l1, h1⟩; obtain ⟨hl1, hm1⟩ := mulSplit64_eq fm1
  rcases fa0 : addCarry64 0 h0 l1 with ⟨r1, c0⟩; obtain ⟨hr1, hc0_eq⟩ := addCarry64_eq fa0
  rcases fm2 : mulSplit64 a2 b0 with ⟨l2, h2⟩; obtain ⟨hl2, hm2⟩ := mulSplit64_eq fm2
  rcases fa1 : addCarry64 c0 h1 l2 with ⟨r2, c1⟩; obtain ⟨hr2, hc1_eq⟩ := addCarry64_eq fa1
  rcases fm3 : mulSplit64 a3 b0 with ⟨l3, h3⟩; obtain ⟨hl3, hm3⟩ := mulSplit64_eq fm3
  rcases fa2 : addCarry64 c1 h2 l3 with ⟨r3, c2⟩; obtain ⟨hr3, hc2_eq⟩ := addCarry64_eq fa2
  rcases fa3 : addCarry64 c2 h3 0 with ⟨r4, c3⟩; obtain ⟨hr4, hc3_eq⟩ := addCarry64_eq fa3
  dsimp only
  have hlimbs : Limbs64 5 [r0, r1, r2, r3, r4] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hlimbs, ?_⟩
  have ha_lt : evalSat [a0, a1, a2, a3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hrhs_lt : evalSat [a0, a1, a2, a3] * b0 < 2 ^ 64 * 2 ^ 256 := by
    have h256_pos : 0 < (2 : Nat) ^ 256 := Nat.one_le_pow 256 2 (by decide)
    have h := mul_add_lt_mul ha_lt hb0 h256_pos
    rw [Nat.add_zero, Nat.mul_comm (2 ^ 256) (2 ^ 64)] at h
    exact h
  have halg : evalSat [r0, r1, r2, r3, r4] + (2 ^ 64 * 2 ^ 256) * c3 =
      evalSat [a0, a1, a2, a3] * b0 := by
    rw [evalSat5_def, evalSat4_def, ← B4_eq]
    exact mulRow0_alg hm0 hm1 hm2 hm3 hc0_eq hc1_eq hc2_eq hc3_eq
  exact drop_carry_lt halg hrhs_lt

theorem mulRowAcc_spec {a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64)
    (hbj : bj < 2 ^ 64)
    (hacc0 : acc0 < 2 ^ 64) (hacc1 : acc1 < 2 ^ 64)
    (hacc2 : acc2 < 2 ^ 64) (hacc3 : acc3 < 2 ^ 64) :
    Limbs64 5 (mulRowAcc a0 a1 a2 a3 bj acc0 acc1 acc2 acc3) ∧
    evalSat (mulRowAcc a0 a1 a2 a3 bj acc0 acc1 acc2 acc3) =
      evalSat [a0, a1, a2, a3] * bj + evalSat [acc0, acc1, acc2, acc3] := by
  dsimp only [mulRowAcc]
  rcases fm0 : mulSplit64 a0 bj with ⟨l0, h0⟩; obtain ⟨hl0, hm0⟩ := mulSplit64_eq fm0
  rcases fx0 : addCarry64 0 acc0 l0 with ⟨o0, cx0⟩; obtain ⟨ho0, hcx0⟩ := addCarry64_eq fx0
  rcases fm1 : mulSplit64 a1 bj with ⟨l1, h1⟩; obtain ⟨hl1, hm1⟩ := mulSplit64_eq fm1
  rcases fy0 : addCarry64 0 acc1 h0 with ⟨u1, ox0⟩; obtain ⟨hu1, hox0⟩ := addCarry64_eq fy0
  rcases fx1 : addCarry64 cx0 u1 l1 with ⟨o1, cx1⟩; obtain ⟨ho1, hcx1⟩ := addCarry64_eq fx1
  rcases fm2 : mulSplit64 a2 bj with ⟨l2, h2⟩; obtain ⟨hl2, hm2⟩ := mulSplit64_eq fm2
  rcases fy1 : addCarry64 ox0 acc2 h1 with ⟨u2, ox1⟩; obtain ⟨hu2, hox1⟩ := addCarry64_eq fy1
  rcases fx2 : addCarry64 cx1 u2 l2 with ⟨o2, cx2⟩; obtain ⟨ho2, hcx2⟩ := addCarry64_eq fx2
  rcases fm3 : mulSplit64 a3 bj with ⟨l3, h3⟩; obtain ⟨hl3, hm3⟩ := mulSplit64_eq fm3
  rcases fy2 : addCarry64 ox1 acc3 h2 with ⟨u3, ox2⟩; obtain ⟨hu3, hox2⟩ := addCarry64_eq fy2
  rcases fx3 : addCarry64 cx2 u3 l3 with ⟨o3, cx3⟩; obtain ⟨ho3, hcx3⟩ := addCarry64_eq fx3
  rcases fy3 : addCarry64 ox2 h3 0 with ⟨u4, ox3⟩; obtain ⟨hu4, hox3⟩ := addCarry64_eq fy3
  rcases fx4 : addCarry64 cx3 u4 0 with ⟨o4, cx4⟩; obtain ⟨ho4, hcx4⟩ := addCarry64_eq fx4
  dsimp only
  have hlimbs : Limbs64 5 [o0, o1, o2, o3, o4] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hlimbs, ?_⟩
  have ha_lt : evalSat [a0, a1, a2, a3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hacc_lt : evalSat [acc0, acc1, acc2, acc3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hrhs_lt : evalSat [a0, a1, a2, a3] * bj + evalSat [acc0, acc1, acc2, acc3] <
      2 ^ 64 * 2 ^ 256 := by
    rw [Nat.mul_comm (2 ^ 64) (2 ^ 256)]
    exact mul_add_lt_mul ha_lt hbj hacc_lt
  have halg : evalSat [o0, o1, o2, o3, o4] + (2 ^ 64 * 2 ^ 256) * (ox3 + cx4) =
      evalSat [a0, a1, a2, a3] * bj + evalSat [acc0, acc1, acc2, acc3] := by
    rw [evalSat5_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact mulRowAcc_alg hm0 hm1 hm2 hm3 hcx0 hox0 hcx1 hox1 hcx2 hox2 hcx3 hox3 hcx4
  exact drop_carry_lt halg hrhs_lt

theorem mul4x4_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 8 (mul4x4 a b) ∧ evalSat (mul4x4 a b) = evalSat a * evalSat b := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [mul4x4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have ⟨hl0, hv0⟩ := mulRow0_spec ha0 ha1 ha2 ha3 hb0
  obtain ⟨r0, t1, t2, t3, t4, h0_eq, hr0, ht1, ht2, ht3, ht4⟩ := limbs64_5_unpack hl0
  rw [h0_eq] at hv0 ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have ⟨hl1, hv1⟩ := mulRowAcc_spec ha0 ha1 ha2 ha3 hb1 ht1 ht2 ht3 ht4
  obtain ⟨r1, u2, u3, u4, u5, h1_eq, hr1, hu2, hu3, hu4, hu5⟩ := limbs64_5_unpack hl1
  rw [h1_eq] at hv1 ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have ⟨hl2, hv2⟩ := mulRowAcc_spec ha0 ha1 ha2 ha3 hb2 hu2 hu3 hu4 hu5
  obtain ⟨r2, v3, v4, v5, v6, h2_eq, hr2, hv3, hv4, hv5, hv6⟩ := limbs64_5_unpack hl2
  rw [h2_eq] at hv2 ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have ⟨hl3, hv3_eq⟩ := mulRowAcc_spec ha0 ha1 ha2 ha3 hb3 hv3 hv4 hv5 hv6
  obtain ⟨r3, r4, r5, r6, r7, h3_eq, hr3, hr4, hr5, hr6, hr7⟩ := limbs64_5_unpack hl3
  rw [h3_eq] at hv3_eq ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · change r0 + 2 ^ 64 * evalSat [t1, t2, t3, t4] = evalSat [a0, a1, a2, a3] * b0 at hv0
    change r1 + 2 ^ 64 * evalSat [u2, u3, u4, u5] =
      evalSat [a0, a1, a2, a3] * b1 + evalSat [t1, t2, t3, t4] at hv1
    change r2 + 2 ^ 64 * evalSat [v3, v4, v5, v6] =
      evalSat [a0, a1, a2, a3] * b2 + evalSat [u2, u3, u4, u5] at hv2
    change r3 + 2 ^ 64 * evalSat [r4, r5, r6, r7] =
      evalSat [a0, a1, a2, a3] * b3 + evalSat [v3, v4, v5, v6] at hv3_eq
    change r0 + 2 ^ 64 * (r1 + 2 ^ 64 * (r2 + 2 ^ 64 * (r3 + 2 ^ 64 * evalSat [r4, r5, r6, r7]))) =
      evalSat [a0, a1, a2, a3] * evalSat [b0, b1, b2, b3]
    rw [evalSat4_def b0 b1 b2 b3]
    generalize evalSat [a0, a1, a2, a3] = A at hv0 hv1 hv2 hv3_eq ⊢
    generalize evalSat [t1, t2, t3, t4] = T at hv0 hv1
    generalize evalSat [u2, u3, u4, u5] = U at hv1 hv2
    generalize evalSat [v3, v4, v5, v6] = V at hv2 hv3_eq
    generalize evalSat [r4, r5, r6, r7] = W at hv3_eq ⊢
    generalize (2 : Nat) ^ 64 = B at hv0 hv1 hv2 hv3_eq ⊢
    clear ha hb hl0 hl1 hl2 hl3 h0_eq h1_eq h2_eq h3_eq
      ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hr0 ht1 ht2 ht3 ht4
      hr1 hu2 hu3 hu4 hu5 hr2 hv3 hv4 hv5 hv6 hr3 hr4 hr5 hr6 hr7
    grind

private theorem sqr4_off_alg
    {B a0 a1 a2 a3 p01 h01 p02 h02 p03 h03 p12 h12 p13 h13 p23 h23
     m2 c2 t3 c3a m3 o3 t4 c4a m4 o4 t5 c5a m5 o5 m6 c6a : Nat}
    (hm01 : p01 + B * h01 = a0 * a1)
    (hm02 : p02 + B * h02 = a0 * a2)
    (hm03 : p03 + B * h03 = a0 * a3)
    (hm12 : p12 + B * h12 = a1 * a2)
    (hm13 : p13 + B * h13 = a1 * a3)
    (hm23 : p23 + B * h23 = a2 * a3)
    (he_m2 : m2 + B * c2 = 0 + h01 + p02)
    (he_t3 : t3 + B * c3a = c2 + h02 + p03)
    (he_m3 : m3 + B * o3 = 0 + t3 + p12)
    (he_t4 : t4 + B * c4a = c3a + h03 + h12)
    (he_m4 : m4 + B * o4 = o3 + t4 + p13)
    (he_t5 : t5 + B * c5a = c4a + h13 + p23)
    (he_m5 : m5 + B * o5 = o4 + t5 + 0)
    (he_m6 : m6 + B * c6a = c5a + h23 + o5) :
    (p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6))))) +
      (B * (B * (B * (B * (B * B))))) * c6a =
      a0 * a1 + B * (a0 * a2 + B * ((a0 * a3 + a1 * a2) +
        B * (a1 * a3 + B * (a2 * a3)))) := by
  have hc_chain : m2 + B * (t3 + B * (t4 + B * (t5 + B * c5a))) =
      (h01 + B * (h02 + B * (h03 + B * h13))) + (p02 + B * (p03 + B * (h12 + B * p23))) := by
    have h := add4_alg he_m2 he_t3 he_t4 he_t5
    clear hm01 hm02 hm03 hm12 hm13 hm23 he_m2 he_t3 he_m3 he_t4 he_m4 he_t5 he_m5 he_m6
    grind
  have ho_chain := add4_alg he_m3 he_m4 he_m5 (by omega : m6 + B * c6a = o5 + c5a + h23)
  calc (p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6))))) +
        (B * (B * (B * (B * (B * B))))) * c6a
      = p01 + B * (m2 + B * ((m3 + B * (m4 + B * (m5 + B * m6))) + (B * (B * (B * B))) * c6a)) := by
          clear hm01 hm02 hm03 hm12 hm13 hm23 he_m2 he_t3 he_m3 he_t4 he_m4 he_t5 he_m5 he_m6
            hc_chain ho_chain
          grind
    _ = p01 + B * ((m2 + B * (t3 + B * (t4 + B * (t5 + B * c5a)))) +
          B * (p12 + B * (p13 + B * (0 + B * h23)))) := by
          rw [ho_chain]
          clear hm01 hm02 hm03 hm12 hm13 hm23 he_m2 he_t3 he_m3 he_t4 he_m4 he_t5 he_m5 he_m6
            hc_chain ho_chain
          grind
    _ = p01 + B * (((h01 + B * (h02 + B * (h03 + B * h13))) +
          (p02 + B * (p03 + B * (h12 + B * p23)))) +
          B * (p12 + B * (p13 + B * (0 + B * h23)))) := by
          rw [hc_chain]
    _ = (p01 + B * h01) + B * ((p02 + B * h02) + B * (((p03 + B * h03) + (p12 + B * h12)) +
          B * ((p13 + B * h13) + B * (p23 + B * h23)))) := by
          clear hm01 hm02 hm03 hm12 hm13 hm23 he_m2 he_t3 he_m3 he_t4 he_m4 he_t5 he_m5 he_m6
            hc_chain ho_chain
          grind
    _ = a0 * a1 + B * (a0 * a2 + B * ((a0 * a3 + a1 * a2) +
          B * (a1 * a3 + B * (a2 * a3)))) := by
          rw [hm01, hm02, hm03, hm12, hm13, hm23]

private theorem add6_alg
    {B a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 c0 c1 c2 c3 c4 c5 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3)
    (h4 : s4 + B * c4 = c3 + a4 + b4)
    (h5 : s5 + B * c5 = c4 + a5 + b5) :
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * s5))))) +
      (B * (B * (B * (B * (B * B))))) * c5 =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * a5))))) +
      (b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * b5))))) := by
  simpa only [Nat.zero_add] using
    add_step_alg h0 (add_step_alg h1 (add_step_alg h2 (add3_alg h3 h4 h5)))

private theorem add7_alg
    {B a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6
     s0 s1 s2 s3 s4 s5 s6 c0 c1 c2 c3 c4 c5 c6 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3)
    (h4 : s4 + B * c4 = c3 + a4 + b4)
    (h5 : s5 + B * c5 = c4 + a5 + b5)
    (h6 : s6 + B * c6 = c5 + a6 + b6) :
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * s6)))))) +
      (B * (B * (B * (B * (B * (B * B)))))) * c6 =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * a6)))))) +
      (b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * b6)))))) := by
  simpa only [Nat.zero_add] using
    add_step_alg h0 (add_step_alg h1 (add_step_alg h2 (add_step_alg h3 (add3_alg h4 h5 h6))))

private theorem sqr4_comb_alg
    {B a0 a1 a2 a3 p01 m2 m3 m4 m5 m6
     d1 dc1 d2 dc2 d3 dc3 d4 dc4 d5 dc5 d6 d7
     q0 q1 q2 q3 q4 q5 q6 q7
     s1 sc1 s2 sc2 s3 sc3 s4 sc4 s5 sc5 s6 sc6 s7 sc7 : Nat}
    (hoff : p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6)))) =
      a0 * a1 + B * (a0 * a2 + B * ((a0 * a3 + a1 * a2) +
        B * (a1 * a3 + B * (a2 * a3)))))
    (hd1 : d1 + B * dc1 = 0 + p01 + p01)
    (hd2 : d2 + B * dc2 = dc1 + m2 + m2)
    (hd3 : d3 + B * dc3 = dc2 + m3 + m3)
    (hd4 : d4 + B * dc4 = dc3 + m4 + m4)
    (hd5 : d5 + B * dc5 = dc4 + m5 + m5)
    (hd6 : d6 + B * d7 = dc5 + m6 + m6)
    (hm00 : q0 + B * q1 = a0 * a0)
    (hm11 : q2 + B * q3 = a1 * a1)
    (hm22 : q4 + B * q5 = a2 * a2)
    (hm33 : q6 + B * q7 = a3 * a3)
    (hs1 : s1 + B * sc1 = 0 + d1 + q1)
    (hs2 : s2 + B * sc2 = sc1 + d2 + q2)
    (hs3 : s3 + B * sc3 = sc2 + d3 + q3)
    (hs4 : s4 + B * sc4 = sc3 + d4 + q4)
    (hs5 : s5 + B * sc5 = sc4 + d5 + q5)
    (hs6 : s6 + B * sc6 = sc5 + d6 + q6)
    (hs7 : s7 + B * sc7 = sc6 + d7 + q7) :
    (q0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7))))))) +
      ((B * (B * (B * B))) * (B * (B * (B * B)))) * sc7 =
      (a0 + B * (a1 + B * (a2 + B * a3))) * (a0 + B * (a1 + B * (a2 + B * a3))) := by
  have hdbl : d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7))))) =
      (p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6))))) +
      (p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6))))) := by
    have h6 := add6_alg hd1 hd2 hd3 hd4 hd5 hd6
    clear hoff hd1 hd2 hd3 hd4 hd5 hd6 hm00 hm11 hm22 hm33 hs1 hs2 hs3 hs4 hs5 hs6 hs7
    grind
  have hsum := add7_alg hs1 hs2 hs3 hs4 hs5 hs6 hs7
  calc (q0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7))))))) +
        ((B * (B * (B * B))) * (B * (B * (B * B)))) * sc7
      = q0 + B * ((s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7)))))) +
          (B * (B * (B * (B * (B * (B * B)))))) * sc7) := by
          clear hoff hd1 hd2 hd3 hd4 hd5 hd6 hm00 hm11 hm22 hm33
            hs1 hs2 hs3 hs4 hs5 hs6 hs7 hdbl hsum
          grind
    _ = q0 + B * ((((p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6))))) +
          (p01 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * m6)))))) +
          (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))))))) := by
          rw [hsum, hdbl]
    _ = 2 * B * (a0 * a1 + B * (a0 * a2 + B * ((a0 * a3 + a1 * a2) +
          B * (a1 * a3 + B * (a2 * a3))))) +
          ((q0 + B * q1) + (B * B) * ((q2 + B * q3) + (B * B) * ((q4 + B * q5) +
            (B * B) * (q6 + B * q7)))) := by
          rw [hoff]
          clear hoff hd1 hd2 hd3 hd4 hd5 hd6 hm00 hm11 hm22 hm33
            hs1 hs2 hs3 hs4 hs5 hs6 hs7 hdbl hsum
          grind
    _ = 2 * B * (a0 * a1 + B * (a0 * a2 + B * ((a0 * a3 + a1 * a2) +
          B * (a1 * a3 + B * (a2 * a3))))) +
          (a0 * a0 + (B * B) * (a1 * a1 + (B * B) * (a2 * a2 + (B * B) * (a3 * a3)))) := by
          rw [hm00, hm11, hm22, hm33]
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * (a0 + B * (a1 + B * (a2 + B * a3))) := by
          clear hoff hd1 hd2 hd3 hd4 hd5 hd6 hm00 hm11 hm22 hm33
            hs1 hs2 hs3 hs4 hs5 hs6 hs7 hdbl hsum
          grind

private theorem off_diag4_bound_64 {a0 a1 a2 a3 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64) :
    a0 * a1 + 2 ^ 64 * (a0 * a2 + 2 ^ 64 * ((a0 * a3 + a1 * a2) +
      2 ^ 64 * (a1 * a3 + 2 ^ 64 * (a2 * a3)))) <
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)))) := by
  let M : Nat := (2 ^ 64 - 1) * (2 ^ 64 - 1)
  have p01 : a0 * a1 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha0) (Nat.le_pred_of_lt ha1)
  have p02 : a0 * a2 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha0) (Nat.le_pred_of_lt ha2)
  have p03 : a0 * a3 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha0) (Nat.le_pred_of_lt ha3)
  have p12 : a1 * a2 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha1) (Nat.le_pred_of_lt ha2)
  have p13 : a1 * a3 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha1) (Nat.le_pred_of_lt ha3)
  have p23 : a2 * a3 ≤ M := Nat.mul_le_mul (Nat.le_pred_of_lt ha2) (Nat.le_pred_of_lt ha3)
  have hle :
      a0 * a1 + 2 ^ 64 * (a0 * a2 + 2 ^ 64 * ((a0 * a3 + a1 * a2) +
        2 ^ 64 * (a1 * a3 + 2 ^ 64 * (a2 * a3)))) ≤
      M + 2 ^ 64 * (M + 2 ^ 64 * ((M + M) + 2 ^ 64 * (M + 2 ^ 64 * M))) :=
    Nat.add_le_add p01 (Nat.mul_le_mul_left _ (Nat.add_le_add p02 (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add p03 p12) (Nat.mul_le_mul_left _
        (Nat.add_le_add p13 (Nat.mul_le_mul_left _ p23)))))))
  have hcap :
      M + 2 ^ 64 * (M + 2 ^ 64 * ((M + M) + 2 ^ 64 * (M + 2 ^ 64 * M))) <
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)))) := by decide
  exact Nat.lt_of_le_of_lt hle hcap

theorem sqr4_spec {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 8 (sqr4 a) ∧ evalSat (sqr4 a) = evalSat a * evalSat a ∧ sqr4 a = mul4x4 a a := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [sqr4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases fm01 : mulSplit64 a0 a1 with ⟨p01, h01⟩; obtain ⟨hp01, hm01⟩ := mulSplit64_eq fm01
  rcases fm02 : mulSplit64 a0 a2 with ⟨p02, h02⟩; obtain ⟨hp02, hm02⟩ := mulSplit64_eq fm02
  rcases fm03 : mulSplit64 a0 a3 with ⟨p03, h03⟩; obtain ⟨hp03, hm03⟩ := mulSplit64_eq fm03
  rcases fm12 : mulSplit64 a1 a2 with ⟨p12, h12⟩; obtain ⟨hp12, hm12⟩ := mulSplit64_eq fm12
  rcases fm13 : mulSplit64 a1 a3 with ⟨p13, h13⟩; obtain ⟨hp13, hm13⟩ := mulSplit64_eq fm13
  rcases fm23 : mulSplit64 a2 a3 with ⟨p23, h23⟩; obtain ⟨hp23, hm23⟩ := mulSplit64_eq fm23
  rcases fa_m2 : addCarry64 0 h01 p02 with ⟨m2, c2⟩; obtain ⟨hm2, he_m2⟩ := addCarry64_eq fa_m2
  rcases fa_t3 : addCarry64 c2 h02 p03 with ⟨t3, c3a⟩; obtain ⟨ht3, he_t3⟩ := addCarry64_eq fa_t3
  rcases fa_m3 : addCarry64 0 t3 p12 with ⟨m3, o3⟩; obtain ⟨hm3, he_m3⟩ := addCarry64_eq fa_m3
  rcases fa_t4 : addCarry64 c3a h03 h12 with ⟨t4, c4a⟩; obtain ⟨ht4, he_t4⟩ := addCarry64_eq fa_t4
  rcases fa_m4 : addCarry64 o3 t4 p13 with ⟨m4, o4⟩; obtain ⟨hm4, he_m4⟩ := addCarry64_eq fa_m4
  rcases fa_t5 : addCarry64 c4a h13 p23 with ⟨t5, c5a⟩; obtain ⟨ht5, he_t5⟩ := addCarry64_eq fa_t5
  rcases fa_m5 : addCarry64 o4 t5 0 with ⟨m5, o5⟩; obtain ⟨hm5, he_m5⟩ := addCarry64_eq fa_m5
  rcases fa_m6 : addCarry64 c5a h23 o5 with ⟨m6, c6a⟩; obtain ⟨hm6, he_m6⟩ := addCarry64_eq fa_m6
  rcases fd1 : addCarry64 0 p01 p01 with ⟨d1, dc1⟩; obtain ⟨hd1, he_d1⟩ := addCarry64_eq fd1
  rcases fd2 : addCarry64 dc1 m2 m2 with ⟨d2, dc2⟩; obtain ⟨hd2, he_d2⟩ := addCarry64_eq fd2
  rcases fd3 : addCarry64 dc2 m3 m3 with ⟨d3, dc3⟩; obtain ⟨hd3, he_d3⟩ := addCarry64_eq fd3
  rcases fd4 : addCarry64 dc3 m4 m4 with ⟨d4, dc4⟩; obtain ⟨hd4, he_d4⟩ := addCarry64_eq fd4
  rcases fd5 : addCarry64 dc4 m5 m5 with ⟨d5, dc5⟩; obtain ⟨hd5, he_d5⟩ := addCarry64_eq fd5
  rcases fd6 : addCarry64 dc5 m6 m6 with ⟨d6, d7⟩; obtain ⟨hd6, he_d6⟩ := addCarry64_eq fd6
  rcases fq0 : mulSplit64 a0 a0 with ⟨q0, q1⟩; obtain ⟨hq0, hm00⟩ := mulSplit64_eq fq0
  rcases fq1 : mulSplit64 a1 a1 with ⟨q2, q3⟩; obtain ⟨hq2, hm11⟩ := mulSplit64_eq fq1
  rcases fq2 : mulSplit64 a2 a2 with ⟨q4, q5⟩; obtain ⟨hq4, hm22⟩ := mulSplit64_eq fq2
  rcases fq3 : mulSplit64 a3 a3 with ⟨q6, q7⟩; obtain ⟨hq6, hm33⟩ := mulSplit64_eq fq3
  rcases fs1 : addCarry64 0 d1 q1 with ⟨s1, sc1⟩; obtain ⟨hs1, he_s1⟩ := addCarry64_eq fs1
  rcases fs2 : addCarry64 sc1 d2 q2 with ⟨s2, sc2⟩; obtain ⟨hs2, he_s2⟩ := addCarry64_eq fs2
  rcases fs3 : addCarry64 sc2 d3 q3 with ⟨s3, sc3⟩; obtain ⟨hs3, he_s3⟩ := addCarry64_eq fs3
  rcases fs4 : addCarry64 sc3 d4 q4 with ⟨s4, sc4⟩; obtain ⟨hs4, he_s4⟩ := addCarry64_eq fs4
  rcases fs5 : addCarry64 sc4 d5 q5 with ⟨s5, sc5⟩; obtain ⟨hs5, he_s5⟩ := addCarry64_eq fs5
  rcases fs6 : addCarry64 sc5 d6 q6 with ⟨s6, sc6⟩; obtain ⟨hs6, he_s6⟩ := addCarry64_eq fs6
  rcases fs7 : addCarry64 sc6 d7 q7 with ⟨s7, sc7⟩; obtain ⟨hs7, he_s7⟩ := addCarry64_eq fs7
  dsimp only
  have hoff_alg := sqr4_off_alg hm01 hm02 hm03 hm12 hm13 hm23
    he_m2 he_t3 he_m3 he_t4 he_m4 he_t5 he_m5 he_m6
  have hoff_lt := off_diag4_bound_64 ha0 ha1 ha2 ha3
  have hoff_eq := drop_carry_lt hoff_alg hoff_lt
  have hlimbs : Limbs64 8 [q0, s1, s2, s3, s4, s5, s6, s7] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have ha_lt : evalSat [a0, a1, a2, a3] < 2 ^ 256 := evalSat_lt_pow ha
  have hsq_lt : evalSat [a0, a1, a2, a3] * evalSat [a0, a1, a2, a3] <
      (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) := by
    rw [B4_eq]
    exact Nat.mul_lt_mul_of_lt_of_lt ha_lt ha_lt
  have hsq_alg :
      evalSat [q0, s1, s2, s3, s4, s5, s6, s7] +
        ((2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) *
         (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)))) * sc7 =
      evalSat [a0, a1, a2, a3] * evalSat [a0, a1, a2, a3] := by
    rw [evalSat8_def, evalSat4_def]
    exact sqr4_comb_alg hoff_eq he_d1 he_d2 he_d3 he_d4 he_d5 he_d6
      hm00 hm11 hm22 hm33 he_s1 he_s2 he_s3 he_s4 he_s5 he_s6 he_s7
  have hsq_eq := drop_carry_lt hsq_alg hsq_lt
  have ⟨hm_limbs, hm_eq⟩ := mul4x4_spec ha ha
  exact ⟨hlimbs, hsq_eq, eq_of_limbs64_evalSat_eq hlimbs hm_limbs (hsq_eq.trans hm_eq.symm)⟩

/-! ## Saturated `4×64` Solinas Fold & Headline Theorems (`<= std3`) -/

private theorem pow256_eq_38_add_two_p25519 : 2 ^ 256 = 38 + p25519 * 2 := by decide

private theorem add_pow256_mod_p25519 (a k : Nat) :
    (a + 2 ^ 256 * k) % p25519 = (a + 38 * k) % p25519 := by
  rw [pow256_eq_38_add_two_p25519, Nat.add_mul, ← Nat.add_assoc,
    Nat.mul_assoc p25519 2 k, Nat.add_mul_mod_self_left]

private theorem solinasStep1_alg
    {B t0 t1 t2 t3 t4 t5 t6 t7
     l4 h4 l5 h5 l6 h6 l7 h7
     u0 u1 u2 u3 u4 v1 v2 v3 v4
     cf0 cf1 cf2 cf3 cf4 of0 of1 of2 of3 : Nat}
    (hm4 : l4 + B * h4 = 38 * t4)
    (hm5 : l5 + B * h5 = 38 * t5)
    (hm6 : l6 + B * h6 = 38 * t6)
    (hm7 : l7 + B * h7 = 38 * t7)
    (hcf0 : u0 + B * cf0 = 0 + t0 + l4)
    (hof0 : v1 + B * of0 = 0 + t1 + l5)
    (hcf1 : u1 + B * cf1 = cf0 + v1 + h4)
    (hof1 : v2 + B * of1 = of0 + t2 + l6)
    (hcf2 : u2 + B * cf2 = cf1 + v2 + h5)
    (hof2 : v3 + B * of2 = of1 + t3 + l7)
    (hcf3 : u3 + B * cf3 = cf2 + v3 + h6)
    (hof3 : v4 + B * of3 = of2 + h7 + 0)
    (hcf4 : u4 + B * cf4 = cf3 + v4 + 0) :
    ((u0 + B * (u1 + B * (u2 + B * u3))) + (B * (B * (B * B))) * u4) +
      (B * (B * (B * (B * B)))) * (of3 + cf4) =
      (t0 + B * (t1 + B * (t2 + B * t3))) +
      38 * (t4 + B * (t5 + B * (t6 + B * t7))) := by
  have hof := add4_alg hof0 hof1 hof2 hof3
  have hcf := add5_alg' hcf0 hcf1 hcf2 hcf3 hcf4
  calc ((u0 + B * (u1 + B * (u2 + B * u3))) + (B * (B * (B * B))) * u4) +
        (B * (B * (B * (B * B)))) * (of3 + cf4)
      = ((u0 + B * (u1 + B * (u2 + B * (u3 + B * u4)))) + (B * (B * (B * (B * B)))) * cf4) +
          (B * (B * (B * (B * B)))) * of3 := by
          clear hm4 hm5 hm6 hm7 hcf0 hcf1 hcf2 hcf3 hcf4 hof0 hof1 hof2 hof3 hof hcf
          grind
    _ = t0 + B * ((v1 + B * (v2 + B * (v3 + B * v4))) + (B * (B * (B * B))) * of3) +
          (l4 + B * (h4 + B * (h5 + B * (h6 + B * 0)))) := by
          rw [hcf]
          clear hm4 hm5 hm6 hm7 hcf0 hcf1 hcf2 hcf3 hcf4 hof0 hof1 hof2 hof3 hof hcf
          grind
    _ = t0 + B * ((t1 + B * (t2 + B * t3)) + (l5 + B * (l6 + B * (l7 + B * h7)))) +
          (l4 + B * (h4 + B * (h5 + B * (h6 + B * 0)))) := by
          rw [hof]
          clear hm4 hm5 hm6 hm7 hcf0 hcf1 hcf2 hcf3 hcf4 hof0 hof1 hof2 hof3 hof hcf
          grind
    _ = (t0 + B * (t1 + B * (t2 + B * t3))) +
          ((l4 + B * h4) + B * ((l5 + B * h5) + B * ((l6 + B * h6) + B * (l7 + B * h7)))) := by
          clear hm4 hm5 hm6 hm7 hcf0 hcf1 hcf2 hcf3 hcf4 hof0 hof1 hof2 hof3 hof hcf
          grind
    _ = (t0 + B * (t1 + B * (t2 + B * t3))) +
          (38 * t4 + B * (38 * t5 + B * (38 * t6 + B * (38 * t7)))) := by
          rw [hm4, hm5, hm6, hm7]
    _ = (t0 + B * (t1 + B * (t2 + B * t3))) +
          38 * (t4 + B * (t5 + B * (t6 + B * t7))) := by
          clear hm4 hm5 hm6 hm7 hcf0 hcf1 hcf2 hcf3 hcf4 hof0 hof1 hof2 hof3 hof hcf
          grind

theorem solinasFold8Step1_spec {t : List Nat} (ht : Limbs64 8 t) :
    Limbs64 4 (solinasFold8Step1 t).1 ∧
    (solinasFold8Step1 t).2 ≤ 38 ∧
    evalSat (solinasFold8Step1 t).1 + 2 ^ 256 * (solinasFold8Step1 t).2 =
      evalSat (t.take 4) + 38 * evalSat (t.drop 4) := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ := limbs64_8_unpack ht
  dsimp only [solinasFold8Step1, c25519Fold, limb, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.take, List.drop]
  rcases fm4 : mulSplit64 38 t4 with ⟨l4, h4⟩; obtain ⟨hl4, hm4⟩ := mulSplit64_eq fm4
  rcases fm5 : mulSplit64 38 t5 with ⟨l5, h5⟩; obtain ⟨hl5, hm5⟩ := mulSplit64_eq fm5
  rcases fm6 : mulSplit64 38 t6 with ⟨l6, h6⟩; obtain ⟨hl6, hm6⟩ := mulSplit64_eq fm6
  rcases fm7 : mulSplit64 38 t7 with ⟨l7, h7⟩; obtain ⟨hl7, hm7⟩ := mulSplit64_eq fm7
  rcases fc0 : addCarry64 0 t0 l4 with ⟨u0, cf0⟩; obtain ⟨hu0, hcf0⟩ := addCarry64_eq fc0
  rcases fo0 : addCarry64 0 t1 l5 with ⟨v1, of0⟩; obtain ⟨hv1, hof0⟩ := addCarry64_eq fo0
  rcases fc1 : addCarry64 cf0 v1 h4 with ⟨u1, cf1⟩; obtain ⟨hu1, hcf1⟩ := addCarry64_eq fc1
  rcases fo1 : addCarry64 of0 t2 l6 with ⟨v2, of1⟩; obtain ⟨hv2, hof1⟩ := addCarry64_eq fo1
  rcases fc2 : addCarry64 cf1 v2 h5 with ⟨u2, cf2⟩; obtain ⟨hu2, hcf2⟩ := addCarry64_eq fc2
  rcases fo2 : addCarry64 of1 t3 l7 with ⟨v3, of2⟩; obtain ⟨hv3, hof2⟩ := addCarry64_eq fo2
  rcases fc3 : addCarry64 cf2 v3 h6 with ⟨u3, cf3⟩; obtain ⟨hu3, hcf3⟩ := addCarry64_eq fc3
  rcases fo3 : addCarry64 of2 h7 0 with ⟨v4, of3⟩; obtain ⟨hv4, hof3⟩ := addCarry64_eq fo3
  rcases fc4 : addCarry64 cf3 v4 0 with ⟨u4, cf4⟩; obtain ⟨hu4, hcf4⟩ := addCarry64_eq fc4
  dsimp only
  have hlimbs : Limbs64 4 [u0, u1, u2, u3] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlo_lt : evalSat [t0, t1, t2, t3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hhi_lt : evalSat [t4, t5, t6, t7] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hrhs_lt39 : evalSat [t0, t1, t2, t3] + 38 * evalSat [t4, t5, t6, t7] < 2 ^ 256 * 39 := by
    rw [Nat.mul_comm 38, Nat.add_comm]
    exact mul_add_lt_mul hhi_lt (by decide : 38 < 39) hlo_lt
  have hrhs_lt320 : evalSat [t0, t1, t2, t3] + 38 * evalSat [t4, t5, t6, t7] <
      2 ^ 64 * 2 ^ 256 := by
    rw [Nat.mul_comm (2 ^ 64) (2 ^ 256)]
    exact Nat.lt_of_lt_of_le hrhs_lt39 (Nat.mul_le_mul_left _ (by decide : 39 ≤ 2 ^ 64))
  have halg : (evalSat [u0, u1, u2, u3] + 2 ^ 256 * u4) + (2 ^ 64 * 2 ^ 256) * (of3 + cf4) =
      evalSat [t0, t1, t2, t3] + 38 * evalSat [t4, t5, t6, t7] := by
    rw [evalSat4_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact solinasStep1_alg hm4 hm5 hm6 hm7 hcf0 hof0 hcf1 hof1 hcf2 hof2 hcf3 hof3 hcf4
  have heq := drop_carry_lt halg hrhs_lt320
  have hu4_le : u4 ≤ 38 := by
    rw [← heq] at hrhs_lt39
    have hlt_mul : 2 ^ 256 * u4 < 2 ^ 256 * 39 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hrhs_lt39
    have hu4_lt39 : u4 < 39 := Nat.lt_of_mul_lt_mul_left hlt_mul
    clear fm4 fm5 fm6 fm7 fc0 fo0 fc1 fo1 fc2 fo2 fc3 fo3 fc4
      hlimbs hlo_lt hhi_lt hrhs_lt39 hrhs_lt320 halg heq ht
      ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hl4 hm4 hl5 hm5 hl6 hm6 hl7 hm7
      hu0 hcf0 hv1 hof0 hu1 hcf1 hv2 hof1 hu2 hcf2 hv3 hof2 hu3 hcf3 hv4 hof3 hu4 hcf4
    omega
  exact ⟨hlimbs, hu4_le, heq⟩

theorem solinasFold8_spec {t : List Nat} (ht : Limbs64 8 t) :
    Limbs64 4 (solinasFold8 t) ∧
    evalSat (solinasFold8 t) % p25519 = evalSat t % p25519 := by
  dsimp only [solinasFold8]
  rcases hstep1 : solinasFold8Step1 t with ⟨u, u4⟩
  have hs1 := solinasFold8Step1_spec ht
  rw [hstep1] at hs1
  rcases hs1 with ⟨hu_limbs, hu4_le, hu_eq⟩
  dsimp only [solinasFold8Step2, c25519Fold]
  have hf0_lt : 38 * u4 < 2 ^ 64 := by
    clear hu_eq ht hu_limbs hstep1; omega
  rcases hms : mulSplit64 38 u4 with ⟨f0, fhi⟩
  have hf0_eq : f0 = 38 * u4 := by
    dsimp only [mulSplit64] at hms
    have := Prod.mk.inj hms
    rw [← this.1]
    exact Nat.mod_eq_of_lt hf0_lt
  subst hf0_eq
  dsimp only
  have hstep2_carry := addScalar4_carry1_limb0_lt (u := u) (k := 38 * u4) hu_limbs hf0_lt
  rcases hstep2 : addScalar4 u (38 * u4) with ⟨v, c3⟩
  have hs2 := addScalar4_spec hu_limbs hf0_lt
  rw [hstep2] at hs2 hstep2_carry
  rcases hs2 with ⟨hv_limbs, hc3_le, hv_eq⟩
  dsimp only at hstep2_carry ⊢
  rw [select64_zero_mul c3 38 hc3_le]
  have hw0_no_ovf : limb v 0 + 38 * c3 < 2 ^ 64 := by
    by_cases hc3_0 : c3 = 0
    · rw [hc3_0, Nat.mul_zero, Nat.add_zero]
      obtain ⟨v0, v1, v2, v3, rfl, hv0, _⟩ := limbs64_4_unpack hv_limbs
      exact hv0
    · have hv0_lt := hstep2_carry hc3_0
      generalize limb v 0 = V0 at hv0_lt ⊢
      clear hu_eq hv_eq ht hu_limbs hv_limbs hstep1 hms hstep2 hstep2_carry
      omega
  obtain ⟨v0, v1, v2, v3, rfl, hv0, hv1, hv2, hv3⟩ := limbs64_4_unpack hv_limbs
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hw0_no_ovf ⊢
  rcases hw : addCarry64 0 v0 (38 * c3) with ⟨w0, wc⟩
  have hw0_eq : w0 = v0 + 38 * c3 := by
    dsimp only [addCarry64] at hw
    have := (Prod.mk.inj hw).1
    rw [← this, Nat.zero_add]
    exact Nat.mod_eq_of_lt hw0_no_ovf
  subst hw0_eq
  dsimp only
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hsplit_t : evalSat t = evalSat (t.take 4) + 2 ^ 256 * evalSat (t.drop 4) := by
      obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl, _⟩ := limbs64_8_unpack ht
      dsimp only [List.take, List.drop]
      rw [evalSat8_def, evalSat4_def, evalSat4_def, ← B4_eq]
      clear hu_eq hv_eq ht hu_limbs hstep1 hms hstep2 hstep2_carry hw0_no_ovf hw
        hv0 hv1 hv2 hv3 hf0_lt hu4_le hc3_le
      generalize (2 : Nat) ^ 64 = B
      grind
    have h_out : evalSat [v0 + 38 * c3, v1, v2, v3] = evalSat [v0, v1, v2, v3] + 38 * c3 := by
      rw [evalSat4_def, evalSat4_def]
      exact Nat.add_right_comm v0 (38 * c3) _
    rw [h_out, ← add_pow256_mod_p25519, hv_eq, ← add_pow256_mod_p25519, hu_eq,
      ← add_pow256_mod_p25519, ← hsplit_t]

/-- Headline theorem: `fe64_mul` preserves `4×64` limb bounds and computes `(a * b) mod p25519`. -/
theorem fe64_mul_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (fe64_mul a b) ∧
    evalSat (fe64_mul a b) % p25519 = (evalSat a * evalSat b) % p25519 := by
  dsimp only [fe64_mul]
  have ⟨hm_limbs, hm_eq⟩ := mul4x4_spec ha hb
  have ⟨hf_limbs, hf_eq⟩ := solinasFold8_spec hm_limbs
  exact ⟨hf_limbs, hf_eq.trans (congrArg (· % p25519) hm_eq)⟩

/-- Limb-for-limb equivalence between `fe64_sqr a` (`15` `mulx`) and `fe64_mul a a` (`21`). -/
theorem fe64_sqr_eq_mul {a : List Nat} (ha : Limbs64 4 a) :
    fe64_sqr a = fe64_mul a a := by
  dsimp only [fe64_sqr, fe64_mul]
  exact congrArg solinasFold8 (sqr4_spec ha).2.2

/-- Headline theorem: `fe64_sqr` preserves `4×64` limb bounds and computes `(a * a) mod p25519`. -/
theorem fe64_sqr_correct {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (fe64_sqr a) ∧
    evalSat (fe64_sqr a) % p25519 = (evalSat a * evalSat a) % p25519 := by
  rw [fe64_sqr_eq_mul ha]
  exact fe64_mul_correct ha ha

/-- Headline theorem: saturated `4×64` Solinas addition `fe64_add` for `< 2^256` inputs. -/
theorem fe64_add_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (fe64_add a b) ∧
    evalSat (fe64_add a b) % p25519 = (evalSat a + evalSat b) % p25519 := by
  dsimp only [fe64_add, c25519Fold]
  rcases h_add : add4 a b with ⟨s, c⟩
  have hs_spec := add4_spec ha hb
  rw [h_add] at hs_spec
  rcases hs_spec with ⟨hs_limbs, hc_le, hs_eq⟩
  dsimp only
  rw [select64_zero_mul c 38 hc_le]
  have hk1 : 38 * c < 2 ^ 64 := by clear hs_eq ha hb hs_limbs h_add; omega
  have ht_carry := addScalar4_carry1_limb0_lt hs_limbs hk1
  rcases h_sc : addScalar4 s (38 * c) with ⟨t, c'⟩
  have ht_spec := addScalar4_spec hs_limbs hk1
  rw [h_sc] at ht_spec ht_carry
  rcases ht_spec with ⟨ht_limbs, hc'_le, ht_eq⟩
  dsimp only at ht_carry ⊢
  rw [select64_zero_mul c' 38 hc'_le]
  have hr0_no_ovf : limb t 0 + 38 * c' < 2 ^ 64 := by
    by_cases hc'0 : c' = 0
    · rw [hc'0, Nat.mul_zero, Nat.add_zero]
      obtain ⟨t0, t1, t2, t3, rfl, ht0, _⟩ := limbs64_4_unpack ht_limbs
      exact ht0
    · have ht0_lt := ht_carry hc'0
      generalize limb t 0 = T0 at ht0_lt ⊢
      clear hs_eq ht_eq ha hb hs_limbs ht_limbs h_add h_sc ht_carry
      omega
  obtain ⟨t0, t1, t2, t3, rfl, ht0, ht1, ht2, ht3⟩ := limbs64_4_unpack ht_limbs
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hr0_no_ovf ⊢
  rcases hr : addCarry64 0 t0 (38 * c') with ⟨r0, rc⟩
  have hr0_eq : r0 = t0 + 38 * c' := by
    dsimp only [addCarry64] at hr
    have := (Prod.mk.inj hr).1
    rw [← this, Nat.zero_add]
    exact Nat.mod_eq_of_lt hr0_no_ovf
  subst hr0_eq
  dsimp only
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hout : evalSat [t0 + 38 * c', t1, t2, t3] = evalSat [t0, t1, t2, t3] + 38 * c' := by
      rw [evalSat4_def, evalSat4_def]
      exact Nat.add_right_comm t0 (38 * c') _
    rw [hout, ← add_pow256_mod_p25519, ht_eq, ← add_pow256_mod_p25519, hs_eq]

/-- Headline theorem: saturated `4×64` Solinas subtraction `fe64_sub` for `< 2^256` inputs. -/
theorem fe64_sub_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (fe64_sub a b) ∧
    (evalSat (fe64_sub a b) + evalSat b) % p25519 = evalSat a % p25519 ∧
    (evalSat (fe64_sub a b) : Int) % (p25519 : Int) =
      ((evalSat a : Int) - (evalSat b : Int)) % (p25519 : Int) := by
  dsimp only [fe64_sub, c25519Fold]
  rcases h_sub : sub4 a b with ⟨d, bw⟩
  have hd_spec := sub4_spec ha hb
  rw [h_sub] at hd_spec
  rcases hd_spec with ⟨hd_limbs, hbw_le, hd_eq, _⟩
  dsimp only
  rw [select64_zero_mul bw 38 hbw_le]
  have hk1 : 38 * bw < 2 ^ 64 := by clear hd_eq ha hb hd_limbs h_sub; omega
  have he_bw := subScalar4_borrow1_limb0_ge hd_limbs hk1
  rcases h_sc : subScalar4 d (38 * bw) with ⟨e, bw'⟩
  have he_spec := subScalar4_spec hd_limbs hk1
  rw [h_sc] at he_spec he_bw
  rcases he_spec with ⟨he_limbs, hbw'_le, he_eq, _⟩
  dsimp only at he_bw ⊢
  rw [select64_zero_mul bw' 38 hbw'_le]
  have he0_ge : 38 * bw' ≤ limb e 0 := by
    by_cases h0 : bw' = 0
    · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hge := he_bw h0
      generalize limb e 0 = E0 at hge ⊢
      clear hd_eq he_eq ha hb hd_limbs he_limbs h_sub h_sc he_bw
      omega
  obtain ⟨e0, e1, e2, e3, rfl, he0, he1, he2, he3⟩ := limbs64_4_unpack he_limbs
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at he0_ge ⊢
  rcases hr : subBorrow64 0 e0 (38 * bw') with ⟨r0, rw0⟩
  have hr0_eq : r0 = e0 - 38 * bw' := by
    dsimp only [subBorrow64] at hr
    rw [Nat.add_zero] at hr
    simp only [he0_ge, ↓reduceIte] at hr
    exact (Prod.mk.inj hr).1.symm
  subst hr0_eq
  dsimp only
  have hr0_lt : e0 - 38 * bw' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) he0
  have hout_limbs : Limbs64 4 [e0 - 38 * bw', e1, e2, e3] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hout_val : evalSat [e0 - 38 * bw', e1, e2, e3] + 38 * bw' = evalSat [e0, e1, e2, e3] := by
    rw [evalSat4_def, evalSat4_def, Nat.add_right_comm (e0 - 38 * bw') _ (38 * bw'),
      Nat.sub_add_cancel he0_ge]
  have hp256 : 2 ^ 256 = 38 + p25519 * 2 := pow256_eq_38_add_two_p25519
  have hexact :
      evalSat [e0 - 38 * bw', e1, e2, e3] + evalSat b =
      evalSat a + p25519 * (2 * (bw + bw')) := by
    rw [hp256] at hd_eq he_eq
    generalize evalSat [e0 - 38 * bw', e1, e2, e3] = R0 at hout_val ⊢
    generalize evalSat [e0, e1, e2, e3] = E at hout_val he_eq
    generalize evalSat d = D at hd_eq he_eq
    generalize evalSat a = A at hd_eq ⊢
    generalize evalSat b = Bv at hd_eq ⊢
    generalize p25519 = P at hd_eq he_eq ⊢
    clear ha hb hd_limbs h_sub h_sc he_bw hr hout_limbs hp256
      he0 he1 he2 he3 hr0_lt he0_ge hbw_le hbw'_le hk1
    grind
  have hmod_nat :
      (evalSat [e0 - 38 * bw', e1, e2, e3] + evalSat b) % p25519 = evalSat a % p25519 := by
    rw [hexact, Nat.add_mul_mod_self_left]
  have hmod_int :
      (evalSat [e0 - 38 * bw', e1, e2, e3] : Int) % (p25519 : Int) =
      ((evalSat a : Int) - (evalSat b : Int)) % (p25519 : Int) := by
    have hint :
        (evalSat [e0 - 38 * bw', e1, e2, e3] : Int) =
        ((evalSat a : Int) - (evalSat b : Int)) +
        (p25519 : Int) * ((2 * (bw + bw') : Nat) : Int) := by
      have hcast := congrArg (Nat.cast (R := Int)) hexact
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul] at hcast
      generalize (evalSat [e0 - 38 * bw', e1, e2, e3] : Int) = R0i at hcast ⊢
      generalize (evalSat a : Int) = Ai at hcast ⊢
      generalize (evalSat b : Int) = Bi at hcast ⊢
      generalize (p25519 : Int) * ((2 * (bw + bw') : Nat) : Int) = PKi at hcast ⊢
      clear hd_eq he_eq hexact hmod_nat he0_ge hout_val ha hb hd_limbs hout_limbs
        h_sub h_sc he_bw hr he0 he1 he2 he3 hr0_lt hp256 hbw_le hbw'_le hk1
      omega
    rw [hint, Int.add_mul_emod_self_left]
  exact ⟨hout_limbs, hmod_nat, hmod_int⟩

private theorem pow255_eq_p25519_add_19 : 2 ^ 255 = p25519 + 19 := by decide

private theorem two_p25519_gt : 2 ^ 255 + 19 < 2 * p25519 := by
  have h57 : 57 < (2 : Nat) ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 57 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (by decide))
  dsimp only [p25519]
  generalize (2 : Nat) ^ 255 = K at h57 ⊢
  omega

private theorem two_p25519_lt_pow256 : 2 * p25519 < 2 ^ 256 := by
  rw [pow256_eq_38_add_two_p25519]
  generalize p25519 = P
  omega

private theorem p25519_pos : 0 < p25519 := by
  have h := two_p25519_gt
  generalize (2 : Nat) ^ 255 = K at h
  generalize p25519 = P at h ⊢
  omega

private theorem p25519_lt_pow256 : p25519 < 2 ^ 256 := by
  have h1 : p25519 < 2 * p25519 := by
    have hp := p25519_pos
    generalize p25519 = P at hp ⊢
    omega
  exact Nat.lt_trans h1 two_p25519_lt_pow256

/-- Headline theorem: `fe64_freeze` canonicalizes any `4×64` saturated limb list to `< p25519`. -/
theorem fe64_freeze_correct {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (fe64_freeze a) ∧
    evalSat (fe64_freeze a) = evalSat a % p25519 ∧
    evalSat (fe64_freeze a) < p25519 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [fe64_freeze, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  let top := a3 / 2 ^ 63
  let a3Lo := a3 % 2 ^ 63
  have htop_le : top ≤ 1 := by dsimp only [top]; omega
  have ha3Lo_lt63 : a3Lo < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have ha3Lo_lt64 : a3Lo < 2 ^ 64 := Nat.lt_trans ha3Lo_lt63 (by decide)
  have hlo_limbs : Limbs64 4 [a0, a1, a2, a3Lo] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlo_lt255 : evalSat [a0, a1, a2, a3Lo] < 2 ^ 255 := by
    have htail : evalSat [a0, a1, a2] < 2 ^ 192 :=
      evalSat_lt_pow ⟨rfl, by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption⟩
    have hsplit : evalSat [a0, a1, a2, a3Lo] = evalSat [a0, a1, a2] + 2 ^ 192 * a3Lo := by
      rw [evalSat4_def]
      dsimp only [evalSat]
      rw [Nat.mul_zero, Nat.add_zero, ← B3_eq]
      generalize (2 : Nat) ^ 64 = B
      grind
    rw [hsplit]
    have hmul : 2 ^ 192 * (a3Lo + 1) ≤ 2 ^ 192 * 2 ^ 63 :=
      Nat.mul_le_mul_left _ ha3Lo_lt63
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right htail _) (Nat.add_comm (2 ^ 192) _ ▸ hmul)
  rw [select64_zero_mul top 19 htop_le]
  have hk19 : 19 * top < 2 ^ 64 := by
    clear ha hlo_limbs hlo_lt255; omega
  rcases h_sc : addScalar4 [a0, a1, a2, a3Lo] (19 * top) with ⟨u, uc⟩
  have hu_spec := addScalar4_spec hlo_limbs hk19
  rw [h_sc] at hu_spec
  rcases hu_spec with ⟨hu_limbs, _, hu_eq⟩
  dsimp only
  have hsum_lt2p : evalSat [a0, a1, a2, a3Lo] + 19 * top < 2 * p25519 := by
    have hcap := two_p25519_gt
    generalize evalSat [a0, a1, a2, a3Lo] = L at hlo_lt255 ⊢
    generalize (2 : Nat) ^ 255 = K at hlo_lt255 hcap
    generalize p25519 = P at hcap ⊢
    clear ha ha0 ha1 ha2 ha3 ha3Lo_lt63 ha3Lo_lt64 hlo_limbs hk19 h_sc hu_limbs hu_eq
    omega
  have hsum_lt256 : evalSat [a0, a1, a2, a3Lo] + 19 * top < 2 ^ 256 :=
    Nat.lt_trans hsum_lt2p two_p25519_lt_pow256
  have hu_val : evalSat u = evalSat [a0, a1, a2, a3Lo] + 19 * top :=
    drop_carry_lt hu_eq hsum_lt256
  have ha_decomp : evalSat [a0, a1, a2, a3] =
      evalSat [a0, a1, a2, a3Lo] + 19 * top + p25519 * top := by
    have ha3_div : a3Lo + 2 ^ 63 * top = a3 := Nat.mod_add_div a3 (2 ^ 63)
    have hp : 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) = p25519 + 19 := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      exact pow255_eq_p25519_add_19
    rw [evalSat4_def, evalSat4_def]
    have hmul_top :
        2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * a3)) =
        2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * a3Lo)) +
          (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63))) * top := by
      rw [← ha3_div]
      generalize top = T
      generalize a3Lo = L0
      generalize (2 : Nat) ^ 64 = B
      generalize (2 : Nat) ^ 63 = H
      clear ha ha0 ha1 ha2 ha3 htop_le ha3Lo_lt63 ha3Lo_lt64 hlo_limbs hlo_lt255
        hk19 h_sc hu_limbs hu_eq hsum_lt2p hsum_lt256 hu_val hp
      grind
    rw [hmul_top, hp]
    generalize top = T
    generalize a3Lo = L0
    generalize p25519 = P
    generalize (2 : Nat) ^ 64 = B
    clear ha ha0 ha1 ha2 ha3 htop_le ha3Lo_lt63 ha3Lo_lt64 hlo_limbs hlo_lt255
      hk19 h_sc hu_limbs hu_eq hsum_lt2p hsum_lt256 hu_val ha3_div hp hmul_top
    grind
  have ⟨hcs_limbs, hcs_mod, hcs_lt⟩ := condSub4_spec hu_limbs limbs64_p25519Limbs
    (by rw [evalSat_p25519Limbs]; exact p25519_pos)
    (by rw [evalSat_p25519Limbs, hu_val]; exact hsum_lt2p)
  rw [evalSat_p25519Limbs] at hcs_mod hcs_lt
  refine ⟨hcs_limbs, ?_, hcs_lt⟩
  rw [hcs_mod, hu_val, ha_decomp, Nat.add_mul_mod_self_left]

/-- Canonical `< p25519` addition theorem. -/
theorem fe64_add_canon_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (ha_lt : evalSat a < p25519) (hb_lt : evalSat b < p25519) :
    Limbs64 4 (fe64_add_canon a b) ∧
    evalSat (fe64_add_canon a b) = (evalSat a + evalSat b) % p25519 ∧
    evalSat (fe64_add_canon a b) < p25519 := by
  dsimp only [fe64_add_canon]
  rcases h_add : add4 a b with ⟨s, c⟩
  have hs_spec := add4_spec ha hb
  rw [h_add] at hs_spec
  rcases hs_spec with ⟨hs_limbs, _, hs_eq⟩
  have hsum_lt2p : evalSat a + evalSat b < 2 * p25519 := by
    generalize evalSat a = A at ha_lt ⊢
    generalize evalSat b = Bv at hb_lt ⊢
    generalize p25519 = P at ha_lt hb_lt ⊢
    clear ha hb h_add hs_limbs hs_eq; omega
  have hsum_lt256 : evalSat a + evalSat b < 2 ^ 256 :=
    Nat.lt_trans hsum_lt2p two_p25519_lt_pow256
  have hs_val : evalSat s = evalSat a + evalSat b := drop_carry_lt hs_eq hsum_lt256
  have ⟨hcl, hcm, hclt⟩ := condSub4_spec hs_limbs limbs64_p25519Limbs
    (by rw [evalSat_p25519Limbs]; exact p25519_pos)
    (by rw [evalSat_p25519Limbs, hs_val]; exact hsum_lt2p)
  rw [evalSat_p25519Limbs] at hcm hclt
  rw [hs_val] at hcm
  exact ⟨hcl, hcm, hclt⟩

/-- Canonical `< p25519` subtraction theorem. -/
theorem fe64_sub_canon_correct {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (ha_lt : evalSat a < p25519) (hb_lt : evalSat b < p25519) :
    Limbs64 4 (fe64_sub_canon a b) ∧
    evalSat (fe64_sub_canon a b) =
      (if evalSat b ≤ evalSat a then evalSat a - evalSat b
       else evalSat a + p25519 - evalSat b) ∧
    (evalSat (fe64_sub_canon a b) : Int) = ((evalSat a : Int) - (evalSat b : Int)) % p25519 ∧
    evalSat (fe64_sub_canon a b) < p25519 := by
  dsimp only [fe64_sub_canon]
  rcases h_sub : sub4 a b with ⟨d, bw⟩
  have hd_spec := sub4_spec ha hb
  rw [h_sub] at hd_spec
  rcases hd_spec with ⟨hd_limbs, hbw_le, hd_eq, hbw_iff⟩
  dsimp only at hd_limbs hbw_le hd_eq hbw_iff
  rcases h_add : add4 d p25519Limbs with ⟨s, c⟩
  have hs_spec := add4_spec hd_limbs limbs64_p25519Limbs
  rw [h_add, evalSat_p25519Limbs] at hs_spec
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
      generalize p25519 = P at ha_lt hb_lt ⊢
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
    have hp_lt_R : p25519 < 2 ^ 256 := p25519_lt_pow256
    refine ⟨hs_limbs, ?_, ?_, ?_⟩
    all_goals (
      generalize evalSat s = S at hs_lt hs_eq ⊢
      generalize evalSat d = D at hd_eq hs_eq
      generalize evalSat a = A at ha_lt hlt hnot_le hd_eq ⊢
      generalize evalSat b = Bv at hb_lt hlt hnot_le hd_eq ⊢
      generalize p25519 = P at ha_lt hb_lt hp_lt_R hs_eq ⊢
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

/-- Canonical `< p25519` negation theorem. -/
theorem fe64_opp_canon_correct {a : List Nat} (ha : Limbs64 4 a) (ha_lt : evalSat a < p25519) :
    Limbs64 4 (fe64_opp_canon a) ∧
    evalSat (fe64_opp_canon a) = (p25519 - evalSat a) % p25519 ∧
    (evalSat (fe64_opp_canon a) : Int) = (-(evalSat a : Int)) % (p25519 : Int) ∧
    evalSat (fe64_opp_canon a) < p25519 := by
  dsimp only [fe64_opp_canon]
  have hz : Limbs64 4 [0, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hev0 : evalSat [0, 0, 0, 0] = 0 := by decide
  have ⟨hl, hv, hi, hlt⟩ := fe64_sub_canon_correct hz ha (by rw [hev0]; exact p25519_pos) ha_lt
  rw [hev0] at hv hi
  have hmod : evalSat (fe64_sub_canon [0, 0, 0, 0] a) = (p25519 - evalSat a) % p25519 := by
    rw [hv]
    have hp := p25519_pos
    generalize evalSat a = A at ha_lt ⊢
    generalize p25519 = P at ha_lt hp ⊢
    clear ha hz hev0 hl hv hi hlt
    by_cases h0 : A ≤ 0
    · have ha0 : A = 0 := by omega
      subst ha0; simp
    · simp only [h0, ↓reduceIte, Nat.zero_add]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  have hint :
      (evalSat (fe64_sub_canon [0, 0, 0, 0] a) : Int) =
      (-(evalSat a : Int)) % (p25519 : Int) := by
    simpa using hi
  exact ⟨hl, hmod, hint, hlt⟩

end
end LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math
