module

public import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman
import LeanQbe.T.Logic.LimbGrindSyntax

/-!
# `secp256k1` `5×52` Field Arithmetic & DAG Slot Bounds (`Fe52Math`)

Pure `Nat`/`Int` mathematical specifications, modular correctness proofs, per-limb tight/loose
bound preservation, and intermediate `< 2^64` / `< 2^128` DAG bit-width bounds for `secp256k1`
(`p = 2^256 - 2^32 - 977`, `5×52` with `48`-bit top limb):

- **Reference C & Assembly Citations:**
  * `mit-plv/fiat-crypto` `fiat-c/src/secp256k1_dettman_64.c` (`fiat_secp256k1_dettman_mul`,
    `fiat_secp256k1_dettman_square`, lines 32–209).
  * `$SCRATCH/fiat_crypto_study/refs/fiat_amd64/`
    `fiat_secp256k1_dettman_mul__seed0000000081311827_ratio11348.asm`.
  * `bitcoin-core/secp256k1` `src/field_5x52_impl.h` (magnitude invariants lines 35–44, 445,
    `secp256k1_fe_normalize_weak` lines 111–130, `secp256k1_fe_add` lines 427–441,
    `secp256k1_fe_negate` lines 394–412).
- **Fable §2.3 LowerK Slot Audit (`d × k` / `shr → d`):**
  Every operation in `fe52_mul` (`Fe52MulTrace`), `fe52_sqr` (`Fe52SqrTrace`), `fe52_add`,
  `fe52_sub`, and `fe52_carry` (`Fe52CarryTrace`) fits inside `PR-FC-1`'s 13-row `LowerK` table
  (`w < 2^64`, `d < 2^128`) with **zero `d × k` and zero `shr` with a `d` result** (provided the
  compile-time reduction constants `0x1000003d10` and `0x1000003d10000` are emitted as folded
  `E.const` nodes).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open LeanQbe.T.Examples.FiatCrypto.Dettman
open LeanQbe.T.LimbGrind

/-! ## 1. `Fe52` Representation, Limb Bounds, Operations, and Intermediate DAG Traces -/

@[expose] public section

/-- Unsaturated `5×52` field element for `secp256k1` (limbs at weights `1, 2^52, ..., 2^208`). -/
structure Fe52 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  deriving DecidableEq, Repr

/-- Convert `Fe52` to 5-element `List Nat`. -/
def Fe52.toList (a : Fe52) : List Nat :=
  [a.l0, a.l1, a.l2, a.l3, a.l4]

/-- Evaluate a `5×52` element as a natural number `∑ l_i · 2^(52·i)`. -/
def eval52 (a : Fe52) : Nat :=
  a.l0 + 2 ^ 52 * a.l1 + 2 ^ 104 * a.l2 + 2 ^ 156 * a.l3 + 2 ^ 208 * a.l4

/-- Magnitude-`m` per-limb bound (`bitcoin-core/secp256k1/src/field_5x52_impl.h:35-44`
    and `PushButtonSynthesis/DettmanMultiplication.v:71-101`). -/
def Fe52Mag (m : Nat) (a : Fe52) : Prop :=
  a.l0 ≤ 2 * m * 0xfffffffffffff ∧
  a.l1 ≤ 2 * m * 0xfffffffffffff ∧
  a.l2 ≤ 2 * m * 0xfffffffffffff ∧
  a.l3 ≤ 2 * m * 0xfffffffffffff ∧
  a.l4 ≤ 2 * m * 0xffffffffffff

/-- Tight `5×52` bound (`magnitude = 1`, `secp256k1_dettman_64.c:39-40`:
    `l0..l3 ≤ 0x1ffffffffffffe`, `l4 ≤ 0x1fffffffffffe`). -/
abbrev Fe52Tight (a : Fe52) : Prop :=
  Fe52Mag 1 a

/-- Exact `fiat-c` output bound of `fiat_secp256k1_dettman_mul` and `_square`
    (`secp256k1_dettman_64.c:42,127`: `l0..l3 ≤ 0x1ffffffffffffe`, `l4 ≤ 0x17fffffffffff`). -/
def Fe52FiatOut (a : Fe52) : Prop :=
  a.l0 ≤ 0x1ffffffffffffe ∧
  a.l1 ≤ 0x1ffffffffffffe ∧
  a.l2 ≤ 0x1ffffffffffffe ∧
  a.l3 ≤ 0x1ffffffffffffe ∧
  a.l4 ≤ 0x17fffffffffff

/-- Stronger normalized-carry output bound satisfied by `fe52_mul`, `fe52_sqr`, and `fe52_carry`
    (`l0..l3 < 2^52`, `l4 ≤ 0x17fffffffffff < 2^49`, matching `secp256k1_dettman_64.c:42` and
    `VERIFY_CHECK(t4 >> 49 == 0)` in `field_5x52_impl.h:123`). -/
def Fe52Reduced (a : Fe52) : Prop :=
  a.l0 < 2 ^ 52 ∧
  a.l1 < 2 ^ 52 ∧
  a.l2 < 2 ^ 52 ∧
  a.l3 < 2 ^ 52 ∧
  a.l4 ≤ 0x17fffffffffff

/-- Loose `5×52` bound (`magnitude = 8`, `field_5x52_impl.h:445,462`:
    `l0..l3 ≤ 0xfffffffffffff0`, `l4 ≤ 0xffffffffffff0`). -/
abbrev Fe52Loose (a : Fe52) : Prop :=
  Fe52Mag 8 a

/-- Shared Dettman reduction core from 9 diagonal partial-product sums `d0..d8`
    (`secp256k1_dettman_64.c:78-115`). -/
def fe52ReduceCore (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat) : Fe52 :=
  let x1 := d8
  let x2 := x1 / 2 ^ 64
  let x3 := x1 % 2 ^ 64
  let x4 := d3 + x3 * 0x1000003d10
  let x5 := x4 / 2 ^ 52
  let x6 := x4 % 2 ^ 52
  let x7 := x5 + d4 + x2 * 0x1000003d10000
  let x8 := x7 / 2 ^ 52
  let x9 := x7 % 2 ^ 52
  let x10 := x8 + d5
  let x11 := x10 / 2 ^ 52
  let x12 := x10 % 2 ^ 52
  let x13 := x9 / 2 ^ 48
  let x14 := x9 % 2 ^ 48
  let x15 := d0 + (x13 + x12 * 16) * 0x1000003d1
  let x16 := x15 / 2 ^ 52
  let x17 := x15 % 2 ^ 52
  let x18 := x11 + d6
  let x19 := x18 / 2 ^ 52
  let x20 := x18 % 2 ^ 52
  let x21 := x16 + d1 + x20 * 0x1000003d10
  let x22 := x21 / 2 ^ 52
  let x23 := x21 % 2 ^ 52
  let x24 := x19 + d7
  let x25 := x24 / 2 ^ 64
  let x26 := x24 % 2 ^ 64
  let x27 := x22 + d2 + x26 * 0x1000003d10
  let x28 := x27 / 2 ^ 52
  let x29 := x27 % 2 ^ 52
  let x30 := (x28 + x6) + x25 * 0x1000003d10000
  let x31 := x30 / 2 ^ 52
  let x32 := x30 % 2 ^ 52
  let x33 := x31 + x14
  ⟨x17, x23, x29, x32, x33⟩

/-- `fiat_secp256k1_dettman_mul` (`secp256k1_dettman_64.c:44-116` &
    `fiat_secp256k1_dettman_mul__seed0000000081311827_ratio11348.asm`). -/
def fe52_mul (a b : Fe52) : Fe52 :=
  fe52ReduceCore
    (a.l0 * b.l0)
    (a.l0 * b.l1 + a.l1 * b.l0)
    (a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0)
    (a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0)
    (a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0)
    (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)
    (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2)
    (a.l3 * b.l4 + a.l4 * b.l3)
    (a.l4 * b.l4)

/-- `fiat_secp256k1_dettman_square` (`secp256k1_dettman_64.c:129-209`), using 4 pre-doublings
    `2 * a_i` (`< 2^64`) and 15 `uint128_t` products. -/
def fe52_sqr (a : Fe52) : Fe52 :=
  let x1 := a.l3 * 2
  let x2 := a.l2 * 2
  let x3 := a.l1 * 2
  let x4 := a.l0 * 2
  fe52ReduceCore
    (a.l0 * a.l0)
    (x4 * a.l1)
    (x4 * a.l2 + a.l1 * a.l1)
    (x4 * a.l3 + x3 * a.l2)
    (x4 * a.l4 + x3 * a.l3 + a.l2 * a.l2)
    (x3 * a.l4 + x2 * a.l3)
    (x2 * a.l4 + a.l3 * a.l3)
    (x1 * a.l4)
    (a.l4 * a.l4)

/-- Limb-wise unsaturated addition (`field_5x52_impl.h:427-441`). -/
def fe52_add (a b : Fe52) : Fe52 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4⟩

/-- Subtraction balance `4 * p_secp256k1` in `5×52` limbs (`field_5x52_impl.h:402` at `m = 1`). -/
def fe52Balance : Fe52 :=
  ⟨0x3ffffbfffff0bc, 0x3ffffffffffffc, 0x3ffffffffffffc, 0x3ffffffffffffc, 0x3fffffffffffc⟩

/-- Balanced unsaturated subtraction `(4*p + a) - b` (`Core.v` `Positional.sub` &
    `field_5x52_impl.h:394-412`). -/
def fe52_sub (a b : Fe52) : Fe52 :=
  ⟨fe52Balance.l0 + a.l0 - b.l0,
   fe52Balance.l1 + a.l1 - b.l1,
   fe52Balance.l2 + a.l2 - b.l2,
   fe52Balance.l3 + a.l3 - b.l3,
   fe52Balance.l4 + a.l4 - b.l4⟩

/-- Weak carry / normalization pass (`secp256k1_fe_normalize_weak`, `field_5x52_impl.h:111-130`):
    folds `a.l4 >> 48` by `0x1000003d1` into limb 0 and propagates carries `0 → 1 → 2 → 3 → 4`. -/
def fe52_carry (a : Fe52) : Fe52 :=
  let x := a.l4 / 2 ^ 48
  let t4 := a.l4 % 2 ^ 48
  let t0 := a.l0 + x * 0x1000003d1
  let r0 := t0 % 2 ^ 52
  let t1 := a.l1 + t0 / 2 ^ 52
  let r1 := t1 % 2 ^ 52
  let t2 := a.l2 + t1 / 2 ^ 52
  let r2 := t2 % 2 ^ 52
  let t3 := a.l3 + t2 / 2 ^ 52
  let r3 := t3 % 2 ^ 52
  let r4 := t4 + t3 / 2 ^ 52
  ⟨r0, r1, r2, r3, r4⟩

/-- Complete `w`/`d` slot bit-width predicate for `fe52ReduceCore d0..d8`, proving every
    `uint64_t` (`Slot.w`) node in `secp256k1_dettman_64.c` is `< 2^64` and every `uint128_t`
    (`Slot.d`) node is `< 2^128` so `PR-FC-1`'s `E.check` / `lowerK` succeeds mechanically. -/
def Fe52CoreDagSafe (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat) : Prop :=
  let x1 := d8
  let x2 := x1 / 2 ^ 64
  let x3 := x1 % 2 ^ 64
  let p3 := x3 * 0x1000003d10
  let x4 := d3 + p3
  let x5 := x4 / 2 ^ 52
  let x6 := x4 % 2 ^ 52
  let p2 := x2 * 0x1000003d10000
  let x7 := x5 + d4 + p2
  let x8 := x7 / 2 ^ 52
  let x9 := x7 % 2 ^ 52
  let x10 := x8 + d5
  let x11 := x10 / 2 ^ 52
  let x12 := x10 % 2 ^ 52
  let x13 := x9 / 2 ^ 48
  let x14 := x9 % 2 ^ 48
  let s12 := x12 * 16
  let m13 := x13 + s12
  let pm := m13 * 0x1000003d1
  let x15 := d0 + pm
  let x16 := x15 / 2 ^ 52
  let x17 := x15 % 2 ^ 52
  let x18 := x11 + d6
  let x19 := x18 / 2 ^ 52
  let x20 := x18 % 2 ^ 52
  let p20 := x20 * 0x1000003d10
  let x21 := x16 + d1 + p20
  let x22 := x21 / 2 ^ 52
  let x23 := x21 % 2 ^ 52
  let x24 := x19 + d7
  let x25 := x24 / 2 ^ 64
  let x26 := x24 % 2 ^ 64
  let p26 := x26 * 0x1000003d10
  let x27 := x22 + d2 + p26
  let x28 := x27 / 2 ^ 52
  let x29 := x27 % 2 ^ 52
  let w28 := x28 + x6
  let p25 := x25 * 0x1000003d10000
  let x30 := w28 + p25
  let x31 := x30 / 2 ^ 52
  let x32 := x30 % 2 ^ 52
  let x33 := x31 + x14
  -- All `Slot.d` (`uint128_t`) accumulators & wide products `< 2^128`:
  d0 < 2 ^ 128 ∧ d1 < 2 ^ 128 ∧ d2 < 2 ^ 128 ∧ d3 < 2 ^ 128 ∧ d4 < 2 ^ 128 ∧
  d5 < 2 ^ 128 ∧ d6 < 2 ^ 128 ∧ d7 < 2 ^ 128 ∧ x1 < 2 ^ 128 ∧
  p3 < 2 ^ 128 ∧ x4 < 2 ^ 128 ∧ p2 < 2 ^ 128 ∧ (x5 + d4) < 2 ^ 128 ∧ x7 < 2 ^ 128 ∧
  x10 < 2 ^ 128 ∧ pm < 2 ^ 128 ∧ x15 < 2 ^ 128 ∧ x18 < 2 ^ 128 ∧
  p20 < 2 ^ 128 ∧ (x16 + d1) < 2 ^ 128 ∧ x21 < 2 ^ 128 ∧ x24 < 2 ^ 128 ∧
  p26 < 2 ^ 128 ∧ (x22 + d2) < 2 ^ 128 ∧ x27 < 2 ^ 128 ∧ p25 < 2 ^ 128 ∧ x30 < 2 ^ 128 ∧
  -- All `Slot.w` (`uint64_t`) intermediates & outputs `< 2^64`:
  x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ x5 < 2 ^ 64 ∧ x6 < 2 ^ 64 ∧ x8 < 2 ^ 64 ∧ x9 < 2 ^ 64 ∧
  x11 < 2 ^ 64 ∧ x12 < 2 ^ 64 ∧ x13 < 2 ^ 64 ∧ x14 < 2 ^ 64 ∧
  s12 < 2 ^ 64 ∧ m13 < 2 ^ 64 ∧ x16 < 2 ^ 64 ∧ x17 < 2 ^ 64 ∧
  x19 < 2 ^ 64 ∧ x20 < 2 ^ 64 ∧ x22 < 2 ^ 64 ∧ x23 < 2 ^ 64 ∧
  x25 < 2 ^ 64 ∧ x26 < 2 ^ 64 ∧ x28 < 2 ^ 64 ∧ x29 < 2 ^ 64 ∧
  w28 < 2 ^ 64 ∧ x31 < 2 ^ 64 ∧ x32 < 2 ^ 64 ∧ x33 < 2 ^ 64

/-- Full intermediate `Slot.w` (`< 2^64`) & `Slot.d` (`< 2^128`) safety for `fe52_mul a b`. -/
def Fe52MulDagSafe (a b : Fe52) : Prop :=
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧ a.l3 < 2 ^ 64 ∧ a.l4 < 2 ^ 64 ∧
  b.l0 < 2 ^ 64 ∧ b.l1 < 2 ^ 64 ∧ b.l2 < 2 ^ 64 ∧ b.l3 < 2 ^ 64 ∧ b.l4 < 2 ^ 64 ∧
  Fe52CoreDagSafe
    (a.l0 * b.l0)
    (a.l0 * b.l1 + a.l1 * b.l0)
    (a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0)
    (a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0)
    (a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0)
    (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)
    (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2)
    (a.l3 * b.l4 + a.l4 * b.l3)
    (a.l4 * b.l4)

/-- Full intermediate `Slot.w` (`< 2^64`) & `Slot.d` (`< 2^128`) safety for `fe52_sqr a`
    (including `x1..x4 = 2 * a_i < 2^64`). -/
def Fe52SqrDagSafe (a : Fe52) : Prop :=
  let x1 := a.l3 * 2
  let x2 := a.l2 * 2
  let x3 := a.l1 * 2
  let x4 := a.l0 * 2
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧ a.l3 < 2 ^ 64 ∧ a.l4 < 2 ^ 64 ∧
  x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ x4 < 2 ^ 64 ∧
  Fe52CoreDagSafe
    (a.l0 * a.l0)
    (x4 * a.l1)
    (x4 * a.l2 + a.l1 * a.l1)
    (x4 * a.l3 + x3 * a.l2)
    (x4 * a.l4 + x3 * a.l3 + a.l2 * a.l2)
    (x3 * a.l4 + x2 * a.l3)
    (x2 * a.l4 + a.l3 * a.l3)
    (x1 * a.l4)
    (a.l4 * a.l4)

/-- Full `Slot.w`-only (`< 2^64`) DAG safety for `fe52_carry a`. -/
def Fe52CarryDagSafe (a : Fe52) : Prop :=
  let x := a.l4 / 2 ^ 48
  let t4 := a.l4 % 2 ^ 48
  let xc := x * 0x1000003d1
  let t0 := a.l0 + xc
  let t1 := a.l1 + t0 / 2 ^ 52
  let t2 := a.l2 + t1 / 2 ^ 52
  let t3 := a.l3 + t2 / 2 ^ 52
  let r4 := t4 + t3 / 2 ^ 52
  a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧ a.l3 < 2 ^ 64 ∧ a.l4 < 2 ^ 64 ∧
  x < 2 ^ 64 ∧ t4 < 2 ^ 64 ∧ xc < 2 ^ 64 ∧ t0 < 2 ^ 64 ∧
  t1 < 2 ^ 64 ∧ t2 < 2 ^ 64 ∧ t3 < 2 ^ 64 ∧ r4 < 2 ^ 64

end

/-! ## 2. Evaluation Bridge, Bound Hierarchy, and Core Reduction Proofs -/

@[local fc_limb] private theorem eval52_eq_evalRadix (a : Fe52) :
    eval52 a = evalRadix (2 ^ 52) [a.l0, a.l1, a.l2, a.l3, a.l4] := by
  unfold eval52; c0_limb

attribute [local fc_limb base] p_secp256k1 c_secp256k1

private theorem bnd_lt {a A C : Nat} (ha : a < A) (h : A ≤ C) : a < C :=
  Nat.lt_of_lt_of_le ha h

private theorem bnd_le_lt {a A C : Nat} (ha : a ≤ A) (h : A < C) : a < C :=
  Nat.lt_of_le_of_lt ha h

private theorem bnd_mul_lt {a A k C : Nat} (ha : a < A) (h : (A - 1) * k < C) : a * k < C :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.le_pred_of_lt ha)) h

private theorem bnd_mul_le_lt {a A k C : Nat} (ha : a ≤ A) (h : A * k < C) : a * k < C :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k ha) h

private theorem bnd_add_lt {a b A B C : Nat} (ha : a < A) (hb : b < B) (h : A + B ≤ C + 1) :
    a + b < C := by
  have := Nat.add_lt_add ha hb; omega

private theorem bnd_add_le_lt {a b A B C : Nat} (ha : a ≤ A) (hb : b < B) (h : A + B ≤ C) :
    a + b < C :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt ha hb) h

private theorem bnd_add_lt_le {a b A B C : Nat} (ha : a < A) (hb : b ≤ B) (h : A + B ≤ C) :
    a + b < C :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ha hb) h

private theorem bnd_div_lt {a A d C : Nat} (ha : a < A) (h : A ≤ C * d) : a / d < C :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm C d ▸ Nat.lt_of_lt_of_le ha h)

private theorem bnd_div_le {a A d C : Nat} (ha : a ≤ A) (h : A ≤ d * C) : a / d ≤ C :=
  Nat.div_le_of_le_mul (Nat.le_trans ha h)

public section

theorem eval52_eq_posEval (a : Fe52) :
    eval52 a = posEval secp256k1Params.weight 5 a.toList := by
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold eval52 Fe52.toList posEval toAssoc
  simp only [hr5, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    secp256k1_weight_eq, assocEval]
  c0_limb

theorem Fe52Mag.iff_dettmanMag (m : Nat) (a : Fe52) :
    Fe52Mag m a ↔ DettmanMag52 m a.toList := Iff.rfl

theorem Fe52FiatOut.iff_dettmanFiatOut (a : Fe52) :
    Fe52FiatOut a ↔ DettmanFiatOut52 a.toList := Iff.rfl

theorem Fe52Mag.mono {m1 m2 : Nat} {a : Fe52} (h : Fe52Mag m1 a) (hle : m1 ≤ m2) :
    Fe52Mag m2 a :=
  DettmanMag52.mono (xs := a.toList) h hle

theorem Fe52Tight.toLoose {a : Fe52} (h : Fe52Tight a) : Fe52Loose a :=
  Fe52Mag.mono (m1 := 1) (m2 := 8) h (by decide)

theorem Fe52FiatOut.toTight {a : Fe52} (h : Fe52FiatOut a) : Fe52Tight a :=
  DettmanFiatOut52.toTight (xs := a.toList) h

theorem Fe52Reduced.toFiatOut {a : Fe52} (h : Fe52Reduced a) : Fe52FiatOut a :=
  ⟨Nat.le_trans (Nat.le_pred_of_lt h.1) (by decide),
   Nat.le_trans (Nat.le_pred_of_lt h.2.1) (by decide),
   Nat.le_trans (Nat.le_pred_of_lt h.2.2.1) (by decide),
   Nat.le_trans (Nat.le_pred_of_lt h.2.2.2.1) (by decide), h.2.2.2.2⟩

theorem Fe52Reduced.l4_lt_pow49 {a : Fe52} (h : Fe52Reduced a) : a.l4 < 2 ^ 49 :=
  bnd_le_lt h.2.2.2.2 (by decide)

theorem Fe52Reduced.toTight {a : Fe52} (h : Fe52Reduced a) : Fe52Tight a :=
  h.toFiatOut.toTight

/-- Shared bound & `Slot.w`/`Slot.d` bit-width proof for `fe52ReduceCore d0..d8` whenever
    `d0..d8` satisfy the magnitude-8 diagonal partial-product upper bounds. -/
theorem fe52ReduceCore_bounds_and_dag {d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat}
    (hd0 : d0 ≤ 2 ^ 112)
    (hd1 : d1 ≤ 2 * 2 ^ 112)
    (hd2 : d2 ≤ 3 * 2 ^ 112)
    (hd3 : d3 ≤ 4 * 2 ^ 112)
    (hd4 : d4 ≤ 4 * 2 ^ 112)
    (hd5 : d5 ≤ 3 * 2 ^ 112)
    (hd6 : d6 ≤ 2 * 2 ^ 112)
    (hd7 : d7 ≤ 2 ^ 109)
    (hd8 : d8 ≤ 2 ^ 104) :
    Fe52Reduced (fe52ReduceCore d0 d1 d2 d3 d4 d5 d6 d7 d8) ∧
      Fe52CoreDagSafe d0 d1 d2 d3 d4 d5 d6 d7 d8 := by
  let x2 := d8 / 2 ^ 64; let x3 := d8 % 2 ^ 64; let p3 := x3 * 0x1000003d10
  let x4 := d3 + p3; let x5 := x4 / 2 ^ 52; let x6 := x4 % 2 ^ 52
  let p2 := x2 * 0x1000003d10000; let x7 := x5 + d4 + p2
  let x8 := x7 / 2 ^ 52; let x9 := x7 % 2 ^ 52; let x10 := x8 + d5
  let x11 := x10 / 2 ^ 52; let x12 := x10 % 2 ^ 52; let x13 := x9 / 2 ^ 48; let x14 := x9 % 2 ^ 48
  let s12 := x12 * 16; let m13 := x13 + s12; let pm := m13 * 0x1000003d1
  let x15 := d0 + pm; let x16 := x15 / 2 ^ 52; let x17 := x15 % 2 ^ 52
  let x18 := x11 + d6; let x19 := x18 / 2 ^ 52; let x20 := x18 % 2 ^ 52
  let p20 := x20 * 0x1000003d10; let x21 := x16 + d1 + p20
  let x22 := x21 / 2 ^ 52; let x23 := x21 % 2 ^ 52; let x24 := x19 + d7
  let x25 := x24 / 2 ^ 64; let x26 := x24 % 2 ^ 64; let p26 := x26 * 0x1000003d10
  let x27 := x22 + d2 + p26; let x28 := x27 / 2 ^ 52; let x29 := x27 % 2 ^ 52
  let w28 := x28 + x6; let p25 := x25 * 0x1000003d10000; let x30 := w28 + p25
  let x31 := x30 / 2 ^ 52; let x32 := x30 % 2 ^ 52; let x33 := x31 + x14
  have hx2 : x2 ≤ 2 ^ 40 := bnd_div_le hd8 (by decide)
  have hx3 : x3 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hp3 : p3 < 2 ^ 102 := bnd_mul_lt hx3 (by decide)
  have hx4 : x4 < 2 ^ 115 := bnd_add_le_lt hd3 hp3 (by decide)
  have hx5 : x5 < 2 ^ 63 := bnd_div_lt hx4 (by decide)
  have hx6 : x6 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hp2 : p2 < 2 ^ 90 := bnd_mul_le_lt hx2 (by decide)
  have hx5d4 : x5 + d4 < 5 * 2 ^ 112 := bnd_add_lt_le hx5 hd4 (by decide)
  have hx7 : x7 < 2 ^ 115 := bnd_add_lt hx5d4 hp2 (by decide)
  have hx8 : x8 < 2 ^ 63 := bnd_div_lt hx7 (by decide)
  have hx9 : x9 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx10 : x10 < 2 ^ 114 := bnd_add_lt_le hx8 hd5 (by decide)
  have hx11 : x11 < 2 ^ 62 := bnd_div_lt hx10 (by decide)
  have hx12 : x12 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx13 : x13 < 16 := bnd_div_lt hx9 (by decide)
  have hx14 : x14 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  have hs12 : s12 < 2 ^ 56 := bnd_mul_lt hx12 (by decide)
  have hm13 : m13 < 2 ^ 57 := bnd_add_lt hx13 hs12 (by decide)
  have hpm : pm < 2 ^ 91 := bnd_mul_lt hm13 (by decide)
  have hx15 : x15 < 2 ^ 113 := bnd_add_le_lt hd0 hpm (by decide)
  have hx16 : x16 < 2 ^ 61 := bnd_div_lt hx15 (by decide)
  have hx17 : x17 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx18 : x18 < 2 ^ 114 := bnd_add_lt_le hx11 hd6 (by decide)
  have hx19 : x19 < 2 ^ 62 := bnd_div_lt hx18 (by decide)
  have hx20 : x20 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hp20 : p20 < 2 ^ 90 := bnd_mul_lt hx20 (by decide)
  have hx16d1 : x16 + d1 < 3 * 2 ^ 112 := bnd_add_lt_le hx16 hd1 (by decide)
  have hx21 : x21 < 2 ^ 114 := bnd_add_lt hx16d1 hp20 (by decide)
  have hx22 : x22 < 2 ^ 62 := bnd_div_lt hx21 (by decide)
  have hx23 : x23 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx24 : x24 < 2 ^ 110 := bnd_add_lt_le hx19 hd7 (by decide)
  have hx25 : x25 < 2 ^ 46 := bnd_div_lt hx24 (by decide)
  have hx26 : x26 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hp26 : p26 < 2 ^ 102 := bnd_mul_lt hx26 (by decide)
  have hx22d2 : x22 + d2 < 4 * 2 ^ 112 := bnd_add_lt_le hx22 hd2 (by decide)
  have hx27 : x27 < 2 ^ 115 := bnd_add_lt hx22d2 hp26 (by decide)
  have hx28 : x28 < 2 ^ 63 := bnd_div_lt hx27 (by decide)
  have hx29 : x29 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hw28 : w28 < 2 ^ 64 := bnd_add_lt hx28 hx6 (by decide)
  have hp25 : p25 < 2 ^ 95 := bnd_mul_lt hx25 (by decide)
  have hx30 : x30 < 2 ^ 96 := bnd_add_lt hw28 hp25 (by decide)
  have hx31 : x31 < 2 ^ 44 := bnd_div_lt hx30 (by decide)
  have hx32 : x32 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx33 : x33 ≤ 0x17fffffffffff :=
    Nat.le_trans (Nat.add_le_add (Nat.le_pred_of_lt hx31) (Nat.le_pred_of_lt hx14)) (by decide)
  exact ⟨⟨hx17, hx23, hx29, hx32, hx33⟩,
    bnd_le_lt hd0 (by decide), bnd_le_lt hd1 (by decide), bnd_le_lt hd2 (by decide),
    bnd_le_lt hd3 (by decide), bnd_le_lt hd4 (by decide), bnd_le_lt hd5 (by decide),
    bnd_le_lt hd6 (by decide), bnd_le_lt hd7 (by decide), bnd_le_lt hd8 (by decide),
    bnd_lt hp3 (by decide), bnd_lt hx4 (by decide), bnd_lt hp2 (by decide),
    bnd_lt hx5d4 (by decide), bnd_lt hx7 (by decide), bnd_lt hx10 (by decide),
    bnd_lt hpm (by decide), bnd_lt hx15 (by decide), bnd_lt hx18 (by decide),
    bnd_lt hp20 (by decide), bnd_lt hx16d1 (by decide), bnd_lt hx21 (by decide),
    bnd_lt hx24 (by decide), bnd_lt hp26 (by decide), bnd_lt hx22d2 (by decide),
    bnd_lt hx27 (by decide), bnd_lt hp25 (by decide), bnd_lt hx30 (by decide),
    bnd_le_lt hx2 (by decide), hx3, bnd_lt hx5 (by decide), bnd_lt hx6 (by decide),
    bnd_lt hx8 (by decide), bnd_lt hx9 (by decide), bnd_lt hx11 (by decide),
    bnd_lt hx12 (by decide), bnd_lt hx13 (by decide), bnd_lt hx14 (by decide),
    bnd_lt hs12 (by decide), bnd_lt hm13 (by decide), bnd_lt hx16 (by decide),
    bnd_lt hx17 (by decide), bnd_lt hx19 (by decide), bnd_lt hx20 (by decide),
    bnd_lt hx22 (by decide), bnd_lt hx23 (by decide), bnd_lt hx25 (by decide),
    hx26, bnd_lt hx28 (by decide), bnd_lt hx29 (by decide), hw28,
    bnd_lt hx31 (by decide), bnd_lt hx32 (by decide), bnd_le_lt hx33 (by decide)⟩

/-! ## 3. `fe52_mul`: Modular Correctness, Dettman Equivalence, & Limb/DAG Bounds -/

theorem fe52_mul_toList_eq_schedule (a b : Fe52) :
    (fe52_mul a b).toList =
      dettmanSecp256k1Mul a.l0 a.l1 a.l2 a.l3 a.l4 b.l0 b.l1 b.l2 b.l3 b.l4 := rfl

/-- `fe52_mul` matches the general `Dettman.mulmod secp256k1Params` limb-for-limb. -/
theorem fe52_mul_eq_dettman (a b : Fe52) :
    (fe52_mul a b).toList = mulmod secp256k1Params a.toList b.toList :=
  (mulmod_secp256k1_eq_schedule a.l0 a.l1 a.l2 a.l3 a.l4 b.l0 b.l1 b.l2 b.l3 b.l4).symm

/-- **`fe52_mul` modular correctness (`Nat`):** holds unconditionally for all `a b : Fe52`. -/
theorem fe52_mul_eval_mod (a b : Fe52) :
    eval52 (fe52_mul a b) % p_secp256k1 = (eval52 a * eval52 b) % p_secp256k1 := by
  rw [eval52_eq_posEval (fe52_mul a b), fe52_mul_eq_dettman,
    eval52_eq_posEval a, eval52_eq_posEval b]
  exact secp256k1_eval_mulmod a.toList b.toList

/-- **`fe52_mul` modular correctness (`Int`):** direct bridge for `E.eval : E → Int`. -/
theorem fe52_mul_eval_mod_int (a b : Fe52) :
    ((eval52 (fe52_mul a b) : Nat) : Int) % (p_secp256k1 : Int) =
      (((eval52 a : Nat) : Int) * ((eval52 b : Nat) : Int)) % (p_secp256k1 : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Int.ofNat (fe52_mul_eval_mod a b)

private theorem sum2_le {a b A B C : Nat} (ha : a ≤ A) (hb : b ≤ B) (h : A + B ≤ C) :
    a + b ≤ C :=
  Nat.le_trans (Nat.add_le_add ha hb) h

private theorem sum3_le {a b c A B C D : Nat} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (h : A + B + C ≤ D) : a + b + c ≤ D :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) h

private theorem sum4_le {a b c d A B C D E : Nat} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hd : d ≤ D) (h : A + B + C + D ≤ E) : a + b + c + d ≤ E :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) h

private theorem sum5_le {a b c d e A B C D E F : Nat} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hd : d ≤ D) (he : e ≤ E) (h : A + B + C + D + E ≤ F) : a + b + c + d + e ≤ F :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) he) h

/-- **`fe52_mul` loose-to-tight bound preservation & full `< 2^64`/`< 2^128` DAG safety.** -/
theorem fe52_mul_bounds_and_dag (a b : Fe52) (ha : Fe52Loose a) (hb : Fe52Loose b) :
    Fe52Reduced (fe52_mul a b) ∧ Fe52FiatOut (fe52_mul a b) ∧
      Fe52Tight (fe52_mul a b) ∧ Fe52MulDagSafe a b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have ⟨hred, hcore⟩ := fe52ReduceCore_bounds_and_dag
    (d0 := a.l0 * b.l0)
    (d1 := a.l0 * b.l1 + a.l1 * b.l0)
    (d2 := a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0)
    (d3 := a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0)
    (d4 := a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0)
    (d5 := a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)
    (d6 := a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2)
    (d7 := a.l3 * b.l4 + a.l4 * b.l3)
    (d8 := a.l4 * b.l4)
    (Nat.le_trans (Nat.mul_le_mul ha0 hb0) (by decide))
    (sum2_le (Nat.mul_le_mul ha0 hb1) (Nat.mul_le_mul ha1 hb0) (by decide))
    (sum3_le (Nat.mul_le_mul ha0 hb2) (Nat.mul_le_mul ha1 hb1)
      (Nat.mul_le_mul ha2 hb0) (by decide))
    (sum4_le (Nat.mul_le_mul ha0 hb3) (Nat.mul_le_mul ha1 hb2)
      (Nat.mul_le_mul ha2 hb1) (Nat.mul_le_mul ha3 hb0) (by decide))
    (sum5_le (Nat.mul_le_mul ha0 hb4) (Nat.mul_le_mul ha1 hb3)
      (Nat.mul_le_mul ha2 hb2) (Nat.mul_le_mul ha3 hb1)
      (Nat.mul_le_mul ha4 hb0) (by decide))
    (sum4_le (Nat.mul_le_mul ha1 hb4) (Nat.mul_le_mul ha2 hb3)
      (Nat.mul_le_mul ha3 hb2) (Nat.mul_le_mul ha4 hb1) (by decide))
    (sum3_le (Nat.mul_le_mul ha2 hb4) (Nat.mul_le_mul ha3 hb3)
      (Nat.mul_le_mul ha4 hb2) (by decide))
    (sum2_le (Nat.mul_le_mul ha3 hb4) (Nat.mul_le_mul ha4 hb3) (by decide))
    (Nat.le_trans (Nat.mul_le_mul ha4 hb4) (by decide))
  exact ⟨hred, hred.toFiatOut, hred.toTight,
    bnd_le_lt ha0 (by decide), bnd_le_lt ha1 (by decide), bnd_le_lt ha2 (by decide),
    bnd_le_lt ha3 (by decide), bnd_le_lt ha4 (by decide), bnd_le_lt hb0 (by decide),
    bnd_le_lt hb1 (by decide), bnd_le_lt hb2 (by decide), bnd_le_lt hb3 (by decide),
    bnd_le_lt hb4 (by decide), hcore⟩

theorem fe52_mul_bounds_of_loose (a b : Fe52) (ha : Fe52Loose a) (hb : Fe52Loose b) :
    Fe52FiatOut (fe52_mul a b) ∧ Fe52Tight (fe52_mul a b) := by
  have h := fe52_mul_bounds_and_dag a b ha hb
  exact ⟨h.2.1, h.2.2.1⟩

theorem fe52_mul_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52FiatOut (fe52_mul a b) ∧ Fe52Tight (fe52_mul a b) :=
  fe52_mul_bounds_of_loose a b ha.toLoose hb.toLoose

/-! ## 4. `fe52_sqr`: Pointwise Equivalence to `fe52_mul a a`, Modular Spec, & Bounds -/

private theorem fe52_sqr_diags_eq (a : Fe52) :
    (a.l0 * 2) * a.l1 = a.l0 * a.l1 + a.l1 * a.l0 ∧
    (a.l0 * 2) * a.l2 + a.l1 * a.l1 = a.l0 * a.l2 + a.l1 * a.l1 + a.l2 * a.l0 ∧
    (a.l0 * 2) * a.l3 + (a.l1 * 2) * a.l2 =
      a.l0 * a.l3 + a.l1 * a.l2 + a.l2 * a.l1 + a.l3 * a.l0 ∧
    (a.l0 * 2) * a.l4 + (a.l1 * 2) * a.l3 + a.l2 * a.l2 =
      a.l0 * a.l4 + a.l1 * a.l3 + a.l2 * a.l2 + a.l3 * a.l1 + a.l4 * a.l0 ∧
    (a.l1 * 2) * a.l4 + (a.l2 * 2) * a.l3 =
      a.l1 * a.l4 + a.l2 * a.l3 + a.l3 * a.l2 + a.l4 * a.l1 ∧
    (a.l2 * 2) * a.l4 + a.l3 * a.l3 = a.l2 * a.l4 + a.l3 * a.l3 + a.l4 * a.l2 ∧
    (a.l3 * 2) * a.l4 = a.l3 * a.l4 + a.l4 * a.l3 :=
  ⟨by c0_limb, by c0_limb, by c0_limb, by c0_limb, by c0_limb, by c0_limb, by c0_limb⟩

/-- `fe52_sqr a` (15 wide products + 4 pre-doublings) produces the **exact same 5 limbs**
    as `fe52_mul a a` (25 wide products). -/
theorem fe52_sqr_eq_mul (a : Fe52) : fe52_sqr a = fe52_mul a a := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := fe52_sqr_diags_eq a
  unfold fe52_sqr fe52_mul; dsimp only []; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]

theorem fe52_sqr_eval_mod (a : Fe52) :
    eval52 (fe52_sqr a) % p_secp256k1 = (eval52 a * eval52 a) % p_secp256k1 := by
  rw [fe52_sqr_eq_mul, fe52_mul_eval_mod]

theorem fe52_sqr_eval_mod_int (a : Fe52) :
    ((eval52 (fe52_sqr a) : Nat) : Int) % (p_secp256k1 : Int) =
      (((eval52 a : Nat) : Int) * ((eval52 a : Nat) : Int)) % (p_secp256k1 : Int) := by
  rw [fe52_sqr_eq_mul, fe52_mul_eval_mod_int]

theorem fe52_sqr_bounds_and_dag (a : Fe52) (ha : Fe52Loose a) :
    Fe52Reduced (fe52_sqr a) ∧ Fe52FiatOut (fe52_sqr a) ∧
      Fe52Tight (fe52_sqr a) ∧ Fe52SqrDagSafe a := by
  have hmul := fe52_mul_bounds_and_dag a a ha ha
  rw [← fe52_sqr_eq_mul a] at hmul
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := fe52_sqr_diags_eq a
  have hcore : Fe52CoreDagSafe
      (a.l0 * a.l0) ((a.l0 * 2) * a.l1) ((a.l0 * 2) * a.l2 + a.l1 * a.l1)
      ((a.l0 * 2) * a.l3 + (a.l1 * 2) * a.l2)
      ((a.l0 * 2) * a.l4 + (a.l1 * 2) * a.l3 + a.l2 * a.l2)
      ((a.l1 * 2) * a.l4 + (a.l2 * 2) * a.l3)
      ((a.l2 * 2) * a.l4 + a.l3 * a.l3) ((a.l3 * 2) * a.l4) (a.l4 * a.l4) := by
    rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    exact hmul.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hmul.1, hmul.2.1, hmul.2.2.1,
    bnd_le_lt ha0 (by decide), bnd_le_lt ha1 (by decide), bnd_le_lt ha2 (by decide),
    bnd_le_lt ha3 (by decide), bnd_le_lt ha4 (by decide),
    bnd_mul_le_lt ha3 (by decide), bnd_mul_le_lt ha2 (by decide),
    bnd_mul_le_lt ha1 (by decide), bnd_mul_le_lt ha0 (by decide), hcore⟩

theorem fe52_sqr_bounds_of_loose (a : Fe52) (ha : Fe52Loose a) :
    Fe52FiatOut (fe52_sqr a) ∧ Fe52Tight (fe52_sqr a) := by
  have h := fe52_sqr_bounds_and_dag a ha
  exact ⟨h.2.1, h.2.2.1⟩

/-! ## 5. `fe52_add`, `fe52_sub`, and `fe52_carry`: Specs & Limb/DAG Bounds -/

theorem fe52_add_eval (a b : Fe52) :
    eval52 (fe52_add a b) = eval52 a + eval52 b := by
  unfold fe52_add; c0_limb

theorem fe52_add_eval_mod (a b : Fe52) :
    eval52 (fe52_add a b) % p_secp256k1 = (eval52 a + eval52 b) % p_secp256k1 := by
  rw [fe52_add_eval]

theorem fe52_add_mag {m1 m2 : Nat} (a b : Fe52)
    (ha : Fe52Mag m1 a) (hb : Fe52Mag m2 b) :
    Fe52Mag (m1 + m2) (fe52_add a b) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [fe52_add] <;> c0_limb

theorem fe52_add_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52Mag 2 (fe52_add a b) ∧ Fe52Loose (fe52_add a b) ∧
      (fe52_add a b).l0 < 2 ^ 64 ∧ (fe52_add a b).l1 < 2 ^ 64 ∧
      (fe52_add a b).l2 < 2 ^ 64 ∧ (fe52_add a b).l3 < 2 ^ 64 ∧
      (fe52_add a b).l4 < 2 ^ 64 := by
  have hm2 : Fe52Mag 2 (fe52_add a b) := fe52_add_mag (m1 := 1) (m2 := 1) a b ha hb
  have ⟨h0, h1, h2, h3, h4⟩ := hm2
  exact ⟨hm2, Fe52Mag.mono (m1 := 2) (m2 := 8) hm2 (by decide),
    bnd_le_lt h0 (by decide), bnd_le_lt h1 (by decide), bnd_le_lt h2 (by decide),
    bnd_le_lt h3 (by decide), bnd_le_lt h4 (by decide)⟩

theorem eval52_balance : eval52 fe52Balance = 4 * p_secp256k1 := by
  decide

/-- Underflow-freedom witness matching Fable §2.3 `E.sub` condition `lo(bal + a) ≥ hi(b)`. -/
theorem fe52_sub_no_underflow (b : Fe52) (hb : Fe52Tight b) :
    b.l0 ≤ fe52Balance.l0 ∧ b.l1 ≤ fe52Balance.l1 ∧ b.l2 ≤ fe52Balance.l2 ∧
      b.l3 ≤ fe52Balance.l3 ∧ b.l4 ≤ fe52Balance.l4 :=
  ⟨Nat.le_trans hb.1 (by decide), Nat.le_trans hb.2.1 (by decide),
   Nat.le_trans hb.2.2.1 (by decide), Nat.le_trans hb.2.2.2.1 (by decide),
   Nat.le_trans hb.2.2.2.2 (by decide)⟩

theorem fe52_sub_eval_eq (a b : Fe52) (hb : Fe52Tight b) :
    eval52 (fe52_sub a b) + eval52 b = 4 * p_secp256k1 + eval52 a := by
  have ⟨h0, h1, h2, h3, h4⟩ := fe52_sub_no_underflow b hb
  rw [← eval52_balance]
  have e0 : fe52Balance.l0 + a.l0 - b.l0 + b.l0 = fe52Balance.l0 + a.l0 := by omega
  have e1 : fe52Balance.l1 + a.l1 - b.l1 + b.l1 = fe52Balance.l1 + a.l1 := by omega
  have e2 : fe52Balance.l2 + a.l2 - b.l2 + b.l2 = fe52Balance.l2 + a.l2 := by omega
  have e3 : fe52Balance.l3 + a.l3 - b.l3 + b.l3 = fe52Balance.l3 + a.l3 := by omega
  have e4 : fe52Balance.l4 + a.l4 - b.l4 + b.l4 = fe52Balance.l4 + a.l4 := by omega
  unfold fe52_sub; c0_limb

theorem fe52_sub_eval_mod_nat (a b : Fe52) (hb : Fe52Tight b) :
    eval52 (fe52_sub a b) % p_secp256k1 =
      (4 * p_secp256k1 + eval52 a - eval52 b) % p_secp256k1 := by
  have heq := fe52_sub_eval_eq a b hb
  rw [Nat.eq_sub_of_add_eq heq]

theorem fe52_sub_eval_mod_int (a b : Fe52) (hb : Fe52Tight b) :
    ((eval52 (fe52_sub a b) : Nat) : Int) % (p_secp256k1 : Int) =
      (((eval52 a : Nat) : Int) - ((eval52 b : Nat) : Int)) % (p_secp256k1 : Int) := by
  have heq := fe52_sub_eval_eq a b hb
  have hint : ((eval52 (fe52_sub a b) : Nat) : Int) =
      (((eval52 a : Nat) : Int) - ((eval52 b : Nat) : Int)) +
        (p_secp256k1 : Int) * 4 := by c0_limb
  rw [hint, Int.add_mul_emod_self_left]

theorem fe52_sub_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52Mag 3 (fe52_sub a b) ∧ Fe52Loose (fe52_sub a b) ∧
      fe52Balance.l0 + a.l0 < 2 ^ 64 ∧ fe52Balance.l1 + a.l1 < 2 ^ 64 ∧
      fe52Balance.l2 + a.l2 < 2 ^ 64 ∧ fe52Balance.l3 + a.l3 < 2 ^ 64 ∧
      fe52Balance.l4 + a.l4 < 2 ^ 64 := by
  have _ := hb
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  have hm3 : Fe52Mag 3 (fe52_sub a b) :=
    ⟨Nat.le_trans (Nat.sub_le _ _) (sum2_le (Nat.le_refl _) ha0 (by decide)),
     Nat.le_trans (Nat.sub_le _ _) (sum2_le (Nat.le_refl _) ha1 (by decide)),
     Nat.le_trans (Nat.sub_le _ _) (sum2_le (Nat.le_refl _) ha2 (by decide)),
     Nat.le_trans (Nat.sub_le _ _) (sum2_le (Nat.le_refl _) ha3 (by decide)),
     Nat.le_trans (Nat.sub_le _ _) (sum2_le (Nat.le_refl _) ha4 (by decide))⟩
  exact ⟨hm3, Fe52Mag.mono (m1 := 3) (m2 := 8) hm3 (by decide),
    bnd_le_lt (Nat.add_le_add_left ha0 _) (by decide),
    bnd_le_lt (Nat.add_le_add_left ha1 _) (by decide),
    bnd_le_lt (Nat.add_le_add_left ha2 _) (by decide),
    bnd_le_lt (Nat.add_le_add_left ha3 _) (by decide),
    bnd_le_lt (Nat.add_le_add_left ha4 _) (by decide)⟩

private theorem carry52_alg {B T C P l0 l1 l2 l3 l4 x t4 r0 q0 r1 q1 r2 q2 r3 q3 : Nat}
    (hp : P + C = B * (B * (B * B)) * T)
    (h4 : T * x + t4 = l4) (h0 : B * q0 + r0 = l0 + x * C)
    (h1 : B * q1 + r1 = l1 + q0) (h2 : B * q2 + r2 = l2 + q1) (h3 : B * q3 + r3 = l3 + q2) :
    evalRadix B [l0, l1, l2, l3, l4] = evalRadix B [r0, r1, r2, r3, t4 + q3] + P * x := by
  apply Nat.add_right_cancel (m := x * C)
  have hP : (P + C) * x = B * (B * (B * (B * (T * x)))) := by rw [hp]; c0_limb
  have hL : evalRadix B [l0, l1, l2, l3, l4] + x * C =
      (l0 + x * C) + B * (l1 + B * (l2 + B * (l3 + B * (T * x + t4)))) := by rw [← h4]; c0_limb
  rw [hL, ← h0]
  have hR0 : (B * q0 + r0) + B * (l1 + B * (l2 + B * (l3 + B * (T * x + t4)))) =
      r0 + B * ((l1 + q0) + B * (l2 + B * (l3 + B * (T * x + t4)))) := by c0_limb
  rw [hR0, ← h1]
  have hR1 : r0 + B * ((B * q1 + r1) + B * (l2 + B * (l3 + B * (T * x + t4)))) =
      r0 + B * (r1 + B * ((l2 + q1) + B * (l3 + B * (T * x + t4)))) := by c0_limb
  rw [hR1, ← h2]
  have hR2 : r0 + B * (r1 + B * ((B * q2 + r2) + B * (l3 + B * (T * x + t4)))) =
      r0 + B * (r1 + B * (r2 + B * ((l3 + q2) + B * (T * x + t4)))) := by c0_limb
  rw [hR2, ← h3]
  have hR3 : r0 + B * (r1 + B * (r2 + B * ((B * q3 + r3) + B * (T * x + t4)))) =
      evalRadix B [r0, r1, r2, r3, t4 + q3] + B * (B * (B * (B * (T * x)))) := by c0_limb
  rw [hR3, ← hP]; c0_limb

theorem fe52_carry_eval_eq (a : Fe52) :
    eval52 a = eval52 (fe52_carry a) + p_secp256k1 * (a.l4 / 2 ^ 48) := by
  rw [eval52_eq_evalRadix, eval52_eq_evalRadix]
  exact carry52_alg (B := 2 ^ 52) (T := 2 ^ 48) (C := 0x1000003d1)
    (by decide) (Nat.div_add_mod _ _) (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)
    (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)

theorem fe52_carry_eval_mod (a : Fe52) :
    eval52 (fe52_carry a) % p_secp256k1 = eval52 a % p_secp256k1 := by
  rw [fe52_carry_eval_eq a, Nat.add_mul_mod_self_left]

theorem fe52_carry_bounds_and_dag (a : Fe52) (ha : Fe52Loose a) :
    Fe52Reduced (fe52_carry a) ∧ Fe52FiatOut (fe52_carry a) ∧
      Fe52Tight (fe52_carry a) ∧ Fe52CarryDagSafe a := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  let x := a.l4 / 2 ^ 48; let t4 := a.l4 % 2 ^ 48; let xc := x * 0x1000003d1
  let t0 := a.l0 + xc; let r0 := t0 % 2 ^ 52; let q0 := t0 / 2 ^ 52
  let t1 := a.l1 + q0; let r1 := t1 % 2 ^ 52; let q1 := t1 / 2 ^ 52
  let t2 := a.l2 + q1; let r2 := t2 % 2 ^ 52; let q2 := t2 / 2 ^ 52
  let t3 := a.l3 + q2; let r3 := t3 % 2 ^ 52; let q3 := t3 / 2 ^ 52
  let r4 := t4 + q3
  have hx : x ≤ 16 := bnd_div_le ha4 (by decide)
  have ht4 : t4 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  have hxc : xc < 2 ^ 38 := bnd_mul_le_lt hx (by decide)
  have ht0 : t0 < 17 * 2 ^ 52 := bnd_add_le_lt ha0 hxc (by decide)
  have hr0 : r0 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq0 : q0 ≤ 16 := Nat.le_pred_of_lt (bnd_div_lt (C := 17) ht0 (by decide))
  have ht1 : t1 ≤ 16 * 2 ^ 52 := sum2_le ha1 hq0 (by decide)
  have hr1 : r1 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq1 : q1 ≤ 16 := bnd_div_le ht1 (by decide)
  have ht2 : t2 ≤ 16 * 2 ^ 52 := sum2_le ha2 hq1 (by decide)
  have hr2 : r2 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq2 : q2 ≤ 16 := bnd_div_le ht2 (by decide)
  have ht3 : t3 ≤ 16 * 2 ^ 52 := sum2_le ha3 hq2 (by decide)
  have hr3 : r3 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq3 : q3 ≤ 16 := bnd_div_le ht3 (by decide)
  have hr4 : r4 ≤ 0x17fffffffffff :=
    Nat.le_trans (Nat.add_le_add (Nat.le_pred_of_lt ht4) hq3) (by decide)
  have hred : Fe52Reduced (fe52_carry a) := ⟨hr0, hr1, hr2, hr3, hr4⟩
  exact ⟨hred, hred.toFiatOut, hred.toTight,
    bnd_le_lt ha0 (by decide), bnd_le_lt ha1 (by decide), bnd_le_lt ha2 (by decide),
    bnd_le_lt ha3 (by decide), bnd_le_lt ha4 (by decide),
    bnd_le_lt hx (by decide), bnd_lt ht4 (by decide), bnd_lt hxc (by decide),
    bnd_lt ht0 (by decide), bnd_le_lt ht1 (by decide), bnd_le_lt ht2 (by decide),
    bnd_le_lt ht3 (by decide), bnd_le_lt hr4 (by decide)⟩

theorem fe52_carry_bounds_of_loose (a : Fe52) (ha : Fe52Loose a) :
    Fe52FiatOut (fe52_carry a) ∧ Fe52Tight (fe52_carry a) := by
  have h := fe52_carry_bounds_and_dag a ha
  exact ⟨h.2.1, h.2.2.1⟩

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
