module

public import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman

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

public section

theorem eval52_eq_posEval (a : Fe52) :
    eval52 a = posEval secp256k1Params.weight 5 a.toList := by
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold eval52 Fe52.toList posEval toAssoc
  simp only [hr5, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    secp256k1_weight_eq, assocEval]
  have hp0 : (2 : Nat) ^ (52 * 0) = 1 := rfl
  have hp1 : (2 : Nat) ^ (52 * 1) = 2 ^ 52 := rfl
  have hp2 : (2 : Nat) ^ (52 * 2) = 2 ^ 104 := rfl
  have hp3 : (2 : Nat) ^ (52 * 3) = 2 ^ 156 := rfl
  have hp4 : (2 : Nat) ^ (52 * 4) = 2 ^ 208 := rfl
  rw [hp0, hp1, hp2, hp3, hp4]
  omega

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

theorem Fe52Reduced.toFiatOut {a : Fe52} (h : Fe52Reduced a) : Fe52FiatOut a := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  unfold Fe52FiatOut
  exact ⟨by omega, by omega, by omega, by omega, h4⟩

theorem Fe52Reduced.l4_lt_pow49 {a : Fe52} (h : Fe52Reduced a) : a.l4 < 2 ^ 49 := by
  have h4 := h.2.2.2.2
  omega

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
  unfold fe52ReduceCore Fe52CoreDagSafe
  dsimp only []
  obtain ⟨x2, hx2_def⟩ : ∃ v, d8 / 2 ^ 64 = v := ⟨_, rfl⟩
  obtain ⟨x3, hx3_def⟩ : ∃ v, d8 % 2 ^ 64 = v := ⟨_, rfl⟩
  have hx2 : x2 ≤ 2 ^ 40 := by omega
  have hx3 : x3 < 2 ^ 64 := by rw [← hx3_def]; exact Nat.mod_lt _ (by decide)
  rw [hx2_def, hx3_def]; clear hx2_def hx3_def
  obtain ⟨p3, hp3_def⟩ : ∃ v, x3 * 0x1000003d10 = v := ⟨_, rfl⟩
  have hp3 : p3 < 2 ^ 102 := by omega
  rw [hp3_def]; clear hp3_def
  obtain ⟨x4, hx4_def⟩ : ∃ v, d3 + p3 = v := ⟨_, rfl⟩
  have hx4 : x4 < 2 ^ 115 := by omega
  rw [hx4_def]; clear hx4_def
  obtain ⟨x5, hx5_def⟩ : ∃ v, x4 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x6, hx6_def⟩ : ∃ v, x4 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx5 : x5 < 2 ^ 63 := by omega
  have hx6 : x6 < 2 ^ 52 := by rw [← hx6_def]; exact Nat.mod_lt _ (by decide)
  rw [hx5_def, hx6_def]; clear hx5_def hx6_def
  obtain ⟨p2, hp2_def⟩ : ∃ v, x2 * 0x1000003d10000 = v := ⟨_, rfl⟩
  have hp2 : p2 < 2 ^ 90 := by omega
  rw [hp2_def]; clear hp2_def
  obtain ⟨x5d4, hx5d4_def⟩ : ∃ v, x5 + d4 = v := ⟨_, rfl⟩
  have hx5d4 : x5d4 < 5 * 2 ^ 112 := by omega
  rw [hx5d4_def]; clear hx5d4_def
  obtain ⟨x7, hx7_def⟩ : ∃ v, x5d4 + p2 = v := ⟨_, rfl⟩
  have hx7 : x7 < 2 ^ 115 := by omega
  rw [hx7_def]; clear hx7_def
  obtain ⟨x8, hx8_def⟩ : ∃ v, x7 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x9, hx9_def⟩ : ∃ v, x7 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx8 : x8 < 2 ^ 63 := by omega
  have hx9 : x9 < 2 ^ 52 := by rw [← hx9_def]; exact Nat.mod_lt _ (by decide)
  rw [hx8_def, hx9_def]; clear hx8_def hx9_def
  obtain ⟨x10, hx10_def⟩ : ∃ v, x8 + d5 = v := ⟨_, rfl⟩
  have hx10 : x10 < 2 ^ 114 := by omega
  rw [hx10_def]; clear hx10_def
  obtain ⟨x11, hx11_def⟩ : ∃ v, x10 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x12, hx12_def⟩ : ∃ v, x10 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx11 : x11 < 2 ^ 62 := by omega
  have hx12 : x12 < 2 ^ 52 := by rw [← hx12_def]; exact Nat.mod_lt _ (by decide)
  rw [hx11_def, hx12_def]; clear hx11_def hx12_def
  obtain ⟨x13, hx13_def⟩ : ∃ v, x9 / 2 ^ 48 = v := ⟨_, rfl⟩
  obtain ⟨x14, hx14_def⟩ : ∃ v, x9 % 2 ^ 48 = v := ⟨_, rfl⟩
  have hx13 : x13 < 16 := by omega
  have hx14 : x14 < 2 ^ 48 := by rw [← hx14_def]; exact Nat.mod_lt _ (by decide)
  rw [hx13_def, hx14_def]; clear hx13_def hx14_def
  obtain ⟨s12, hs12_def⟩ : ∃ v, x12 * 16 = v := ⟨_, rfl⟩
  have hs12 : s12 < 2 ^ 56 := by omega
  rw [hs12_def]; clear hs12_def
  obtain ⟨m13, hm13_def⟩ : ∃ v, x13 + s12 = v := ⟨_, rfl⟩
  have hm13 : m13 < 2 ^ 57 := by omega
  rw [hm13_def]; clear hm13_def
  obtain ⟨pm, hpm_def⟩ : ∃ v, m13 * 0x1000003d1 = v := ⟨_, rfl⟩
  have hpm : pm < 2 ^ 91 := by omega
  rw [hpm_def]; clear hpm_def
  obtain ⟨x15, hx15_def⟩ : ∃ v, d0 + pm = v := ⟨_, rfl⟩
  have hx15 : x15 < 2 ^ 113 := by omega
  rw [hx15_def]; clear hx15_def
  obtain ⟨x16, hx16_def⟩ : ∃ v, x15 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x17, hx17_def⟩ : ∃ v, x15 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx16 : x16 < 2 ^ 61 := by omega
  have hx17 : x17 < 2 ^ 52 := by rw [← hx17_def]; exact Nat.mod_lt _ (by decide)
  rw [hx16_def, hx17_def]; clear hx16_def hx17_def
  obtain ⟨x18, hx18_def⟩ : ∃ v, x11 + d6 = v := ⟨_, rfl⟩
  have hx18 : x18 < 2 ^ 114 := by omega
  rw [hx18_def]; clear hx18_def
  obtain ⟨x19, hx19_def⟩ : ∃ v, x18 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x20, hx20_def⟩ : ∃ v, x18 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx19 : x19 < 2 ^ 62 := by omega
  have hx20 : x20 < 2 ^ 52 := by rw [← hx20_def]; exact Nat.mod_lt _ (by decide)
  rw [hx19_def, hx20_def]; clear hx19_def hx20_def
  obtain ⟨p20, hp20_def⟩ : ∃ v, x20 * 0x1000003d10 = v := ⟨_, rfl⟩
  have hp20 : p20 < 2 ^ 90 := by omega
  rw [hp20_def]; clear hp20_def
  obtain ⟨x16d1, hx16d1_def⟩ : ∃ v, x16 + d1 = v := ⟨_, rfl⟩
  have hx16d1 : x16d1 < 3 * 2 ^ 112 := by omega
  rw [hx16d1_def]; clear hx16d1_def
  obtain ⟨x21, hx21_def⟩ : ∃ v, x16d1 + p20 = v := ⟨_, rfl⟩
  have hx21 : x21 < 2 ^ 114 := by omega
  rw [hx21_def]; clear hx21_def
  obtain ⟨x22, hx22_def⟩ : ∃ v, x21 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x23, hx23_def⟩ : ∃ v, x21 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx22 : x22 < 2 ^ 62 := by omega
  have hx23 : x23 < 2 ^ 52 := by rw [← hx23_def]; exact Nat.mod_lt _ (by decide)
  rw [hx22_def, hx23_def]; clear hx22_def hx23_def
  obtain ⟨x24, hx24_def⟩ : ∃ v, x19 + d7 = v := ⟨_, rfl⟩
  have hx24 : x24 < 2 ^ 110 := by omega
  rw [hx24_def]; clear hx24_def
  obtain ⟨x25, hx25_def⟩ : ∃ v, x24 / 2 ^ 64 = v := ⟨_, rfl⟩
  obtain ⟨x26, hx26_def⟩ : ∃ v, x24 % 2 ^ 64 = v := ⟨_, rfl⟩
  have hx25 : x25 < 2 ^ 46 := by omega
  have hx26 : x26 < 2 ^ 64 := by rw [← hx26_def]; exact Nat.mod_lt _ (by decide)
  rw [hx25_def, hx26_def]; clear hx25_def hx26_def
  obtain ⟨p26, hp26_def⟩ : ∃ v, x26 * 0x1000003d10 = v := ⟨_, rfl⟩
  have hp26 : p26 < 2 ^ 102 := by omega
  rw [hp26_def]; clear hp26_def
  obtain ⟨x22d2, hx22d2_def⟩ : ∃ v, x22 + d2 = v := ⟨_, rfl⟩
  have hx22d2 : x22d2 < 4 * 2 ^ 112 := by omega
  rw [hx22d2_def]; clear hx22d2_def
  obtain ⟨x27, hx27_def⟩ : ∃ v, x22d2 + p26 = v := ⟨_, rfl⟩
  have hx27 : x27 < 2 ^ 115 := by omega
  rw [hx27_def]; clear hx27_def
  obtain ⟨x28, hx28_def⟩ : ∃ v, x27 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x29, hx29_def⟩ : ∃ v, x27 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx28 : x28 < 2 ^ 63 := by omega
  have hx29 : x29 < 2 ^ 52 := by rw [← hx29_def]; exact Nat.mod_lt _ (by decide)
  rw [hx28_def, hx29_def]; clear hx28_def hx29_def
  obtain ⟨w28, hw28_def⟩ : ∃ v, x28 + x6 = v := ⟨_, rfl⟩
  have hw28 : w28 < 2 ^ 64 := by omega
  rw [hw28_def]; clear hw28_def
  obtain ⟨p25, hp25_def⟩ : ∃ v, x25 * 0x1000003d10000 = v := ⟨_, rfl⟩
  have hp25 : p25 < 2 ^ 95 := by omega
  rw [hp25_def]; clear hp25_def
  obtain ⟨x30, hx30_def⟩ : ∃ v, w28 + p25 = v := ⟨_, rfl⟩
  have hx30 : x30 < 2 ^ 96 := by omega
  rw [hx30_def]; clear hx30_def
  obtain ⟨x31, hx31_def⟩ : ∃ v, x30 / 2 ^ 52 = v := ⟨_, rfl⟩
  obtain ⟨x32, hx32_def⟩ : ∃ v, x30 % 2 ^ 52 = v := ⟨_, rfl⟩
  have hx31 : x31 < 2 ^ 44 := by omega
  have hx32 : x32 < 2 ^ 52 := by rw [← hx32_def]; exact Nat.mod_lt _ (by decide)
  rw [hx31_def, hx32_def]; clear hx31_def hx32_def
  obtain ⟨x33, hx33_def⟩ : ∃ v, x31 + x14 = v := ⟨_, rfl⟩
  have hx33 : x33 ≤ 0x17fffffffffff := by omega
  rw [hx33_def]; clear hx33_def
  dsimp only [Fe52Reduced]
  refine ⟨⟨hx17, hx23, hx29, hx32, hx33⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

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

/-- **`fe52_mul` loose-to-tight bound preservation & full `< 2^64`/`< 2^128` DAG safety.** -/
theorem fe52_mul_bounds_and_dag (a b : Fe52) (ha : Fe52Loose a) (hb : Fe52Loose b) :
    Fe52Reduced (fe52_mul a b) ∧ Fe52FiatOut (fe52_mul a b) ∧
      Fe52Tight (fe52_mul a b) ∧ Fe52MulDagSafe a b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hp00 := Nat.mul_le_mul ha0 hb0
  have hp01 := Nat.mul_le_mul ha0 hb1
  have hp10 := Nat.mul_le_mul ha1 hb0
  have hp02 := Nat.mul_le_mul ha0 hb2
  have hp11 := Nat.mul_le_mul ha1 hb1
  have hp20 := Nat.mul_le_mul ha2 hb0
  have hp03 := Nat.mul_le_mul ha0 hb3
  have hp12 := Nat.mul_le_mul ha1 hb2
  have hp21 := Nat.mul_le_mul ha2 hb1
  have hp30 := Nat.mul_le_mul ha3 hb0
  have hp04 := Nat.mul_le_mul ha0 hb4
  have hp13 := Nat.mul_le_mul ha1 hb3
  have hp22 := Nat.mul_le_mul ha2 hb2
  have hp31 := Nat.mul_le_mul ha3 hb1
  have hp40 := Nat.mul_le_mul ha4 hb0
  have hp14 := Nat.mul_le_mul ha1 hb4
  have hp23 := Nat.mul_le_mul ha2 hb3
  have hp32 := Nat.mul_le_mul ha3 hb2
  have hp41 := Nat.mul_le_mul ha4 hb1
  have hp24 := Nat.mul_le_mul ha2 hb4
  have hp33 := Nat.mul_le_mul ha3 hb3
  have hp42 := Nat.mul_le_mul ha4 hb2
  have hp34 := Nat.mul_le_mul ha3 hb4
  have hp43 := Nat.mul_le_mul ha4 hb3
  have hp44 := Nat.mul_le_mul ha4 hb4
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
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨hred, hred.toFiatOut, hred.toTight,
    by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, hcore⟩

theorem fe52_mul_bounds_of_loose (a b : Fe52) (ha : Fe52Loose a) (hb : Fe52Loose b) :
    Fe52FiatOut (fe52_mul a b) ∧ Fe52Tight (fe52_mul a b) := by
  have h := fe52_mul_bounds_and_dag a b ha hb
  exact ⟨h.2.1, h.2.2.1⟩

theorem fe52_mul_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52FiatOut (fe52_mul a b) ∧ Fe52Tight (fe52_mul a b) :=
  fe52_mul_bounds_of_loose a b ha.toLoose hb.toLoose

/-! ## 4. `fe52_sqr`: Pointwise Equivalence to `fe52_mul a a`, Modular Spec, & Bounds -/

private theorem two_mul_cross (u v : Nat) : (u * 2) * v = u * v + v * u := by
  have h1 : (u * 2) * v = u * v + u * v := by
    rw [Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
  have h2 : u * v = v * u := Nat.mul_comm u v
  omega

/-- `fe52_sqr a` (15 wide products + 4 pre-doublings) produces the **exact same 5 limbs**
    as `fe52_mul a a` (25 wide products). -/
theorem fe52_sqr_eq_mul (a : Fe52) : fe52_sqr a = fe52_mul a a := by
  unfold fe52_sqr fe52_mul
  dsimp only []
  have hd1 : (a.l0 * 2) * a.l1 = a.l0 * a.l1 + a.l1 * a.l0 := two_mul_cross a.l0 a.l1
  have hd2 : (a.l0 * 2) * a.l2 + a.l1 * a.l1 =
      a.l0 * a.l2 + a.l1 * a.l1 + a.l2 * a.l0 := by
    have := two_mul_cross a.l0 a.l2; omega
  have hd3 : (a.l0 * 2) * a.l3 + (a.l1 * 2) * a.l2 =
      a.l0 * a.l3 + a.l1 * a.l2 + a.l2 * a.l1 + a.l3 * a.l0 := by
    have := two_mul_cross a.l0 a.l3; have := two_mul_cross a.l1 a.l2; omega
  have hd4 : (a.l0 * 2) * a.l4 + (a.l1 * 2) * a.l3 + a.l2 * a.l2 =
      a.l0 * a.l4 + a.l1 * a.l3 + a.l2 * a.l2 + a.l3 * a.l1 + a.l4 * a.l0 := by
    have := two_mul_cross a.l0 a.l4; have := two_mul_cross a.l1 a.l3; omega
  have hd5 : (a.l1 * 2) * a.l4 + (a.l2 * 2) * a.l3 =
      a.l1 * a.l4 + a.l2 * a.l3 + a.l3 * a.l2 + a.l4 * a.l1 := by
    have := two_mul_cross a.l1 a.l4; have := two_mul_cross a.l2 a.l3; omega
  have hd6 : (a.l2 * 2) * a.l4 + a.l3 * a.l3 =
      a.l2 * a.l4 + a.l3 * a.l3 + a.l4 * a.l2 := by
    have := two_mul_cross a.l2 a.l4; omega
  have hd7 : (a.l3 * 2) * a.l4 = a.l3 * a.l4 + a.l4 * a.l3 := two_mul_cross a.l3 a.l4
  rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]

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
  have hcore : Fe52CoreDagSafe
      (a.l0 * a.l0) ((a.l0 * 2) * a.l1) ((a.l0 * 2) * a.l2 + a.l1 * a.l1)
      ((a.l0 * 2) * a.l3 + (a.l1 * 2) * a.l2)
      ((a.l0 * 2) * a.l4 + (a.l1 * 2) * a.l3 + a.l2 * a.l2)
      ((a.l1 * 2) * a.l4 + (a.l2 * 2) * a.l3)
      ((a.l2 * 2) * a.l4 + a.l3 * a.l3)
      ((a.l3 * 2) * a.l4) (a.l4 * a.l4) := by
    have hd1 : (a.l0 * 2) * a.l1 = a.l0 * a.l1 + a.l1 * a.l0 := two_mul_cross a.l0 a.l1
    have hd2 : (a.l0 * 2) * a.l2 + a.l1 * a.l1 =
        a.l0 * a.l2 + a.l1 * a.l1 + a.l2 * a.l0 := by
      have := two_mul_cross a.l0 a.l2; omega
    have hd3 : (a.l0 * 2) * a.l3 + (a.l1 * 2) * a.l2 =
        a.l0 * a.l3 + a.l1 * a.l2 + a.l2 * a.l1 + a.l3 * a.l0 := by
      have := two_mul_cross a.l0 a.l3; have := two_mul_cross a.l1 a.l2; omega
    have hd4 : (a.l0 * 2) * a.l4 + (a.l1 * 2) * a.l3 + a.l2 * a.l2 =
        a.l0 * a.l4 + a.l1 * a.l3 + a.l2 * a.l2 + a.l3 * a.l1 + a.l4 * a.l0 := by
      have := two_mul_cross a.l0 a.l4; have := two_mul_cross a.l1 a.l3; omega
    have hd5 : (a.l1 * 2) * a.l4 + (a.l2 * 2) * a.l3 =
        a.l1 * a.l4 + a.l2 * a.l3 + a.l3 * a.l2 + a.l4 * a.l1 := by
      have := two_mul_cross a.l1 a.l4; have := two_mul_cross a.l2 a.l3; omega
    have hd6 : (a.l2 * 2) * a.l4 + a.l3 * a.l3 =
        a.l2 * a.l4 + a.l3 * a.l3 + a.l4 * a.l2 := by
      have := two_mul_cross a.l2 a.l4; omega
    have hd7 : (a.l3 * 2) * a.l4 = a.l3 * a.l4 + a.l4 * a.l3 := two_mul_cross a.l3 a.l4
    rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    exact hmul.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hmul.1, hmul.2.1, hmul.2.2.1,
    by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, hcore⟩

theorem fe52_sqr_bounds_of_loose (a : Fe52) (ha : Fe52Loose a) :
    Fe52FiatOut (fe52_sqr a) ∧ Fe52Tight (fe52_sqr a) := by
  have h := fe52_sqr_bounds_and_dag a ha
  exact ⟨h.2.1, h.2.2.1⟩

/-! ## 5. `fe52_add`, `fe52_sub`, and `fe52_carry`: Specs & Limb/DAG Bounds -/

theorem fe52_add_eval (a b : Fe52) :
    eval52 (fe52_add a b) = eval52 a + eval52 b := by
  unfold eval52 fe52_add
  dsimp only []
  omega

theorem fe52_add_eval_mod (a b : Fe52) :
    eval52 (fe52_add a b) % p_secp256k1 = (eval52 a + eval52 b) % p_secp256k1 := by
  rw [fe52_add_eval]

theorem fe52_add_mag {m1 m2 : Nat} (a b : Fe52)
    (ha : Fe52Mag m1 a) (hb : Fe52Mag m2 b) :
    Fe52Mag (m1 + m2) (fe52_add a b) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  unfold Fe52Mag fe52_add
  dsimp only []
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem fe52_add_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52Mag 2 (fe52_add a b) ∧ Fe52Loose (fe52_add a b) ∧
      (fe52_add a b).l0 < 2 ^ 64 ∧ (fe52_add a b).l1 < 2 ^ 64 ∧
      (fe52_add a b).l2 < 2 ^ 64 ∧ (fe52_add a b).l3 < 2 ^ 64 ∧
      (fe52_add a b).l4 < 2 ^ 64 := by
  have hm2 : Fe52Mag 2 (fe52_add a b) := fe52_add_mag (m1 := 1) (m2 := 1) a b ha hb
  have hl : Fe52Loose (fe52_add a b) := Fe52Mag.mono (m1 := 2) (m2 := 8) hm2 (by decide)
  have ⟨h0, h1, h2, h3, h4⟩ := hm2
  refine ⟨hm2, hl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (unfold fe52_add at *; dsimp only [] at *; omega)

theorem eval52_balance : eval52 fe52Balance = 4 * p_secp256k1 := by
  decide

/-- Underflow-freedom witness matching Fable §2.3 `E.sub` condition `lo(bal + a) ≥ hi(b)`. -/
theorem fe52_sub_no_underflow (b : Fe52) (hb : Fe52Tight b) :
    b.l0 ≤ fe52Balance.l0 ∧ b.l1 ≤ fe52Balance.l1 ∧ b.l2 ≤ fe52Balance.l2 ∧
      b.l3 ≤ fe52Balance.l3 ∧ b.l4 ≤ fe52Balance.l4 := by
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  unfold fe52Balance
  dsimp only []
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem fe52_sub_eval_eq (a b : Fe52) (hb : Fe52Tight b) :
    eval52 (fe52_sub a b) + eval52 b = 4 * p_secp256k1 + eval52 a := by
  have hnu := fe52_sub_no_underflow b hb
  have hbal := eval52_balance
  unfold eval52 fe52_sub fe52Balance at *
  dsimp only [] at *
  omega

theorem fe52_sub_eval_mod_nat (a b : Fe52) (hb : Fe52Tight b) :
    eval52 (fe52_sub a b) % p_secp256k1 =
      (4 * p_secp256k1 + eval52 a - eval52 b) % p_secp256k1 := by
  have heq := fe52_sub_eval_eq a b hb
  have hsub : eval52 (fe52_sub a b) = 4 * p_secp256k1 + eval52 a - eval52 b := by omega
  rw [hsub]

theorem fe52_sub_eval_mod_int (a b : Fe52) (hb : Fe52Tight b) :
    ((eval52 (fe52_sub a b) : Nat) : Int) % (p_secp256k1 : Int) =
      (((eval52 a : Nat) : Int) - ((eval52 b : Nat) : Int)) % (p_secp256k1 : Int) := by
  have heq := fe52_sub_eval_eq a b hb
  have hint : ((eval52 (fe52_sub a b) : Nat) : Int) =
      (((eval52 a : Nat) : Int) - ((eval52 b : Nat) : Int)) +
        (p_secp256k1 : Int) * 4 := by omega
  rw [hint, Int.add_mul_emod_self_left]

theorem fe52_sub_bounds_of_tight (a b : Fe52) (ha : Fe52Tight a) (hb : Fe52Tight b) :
    Fe52Mag 3 (fe52_sub a b) ∧ Fe52Loose (fe52_sub a b) ∧
      fe52Balance.l0 + a.l0 < 2 ^ 64 ∧ fe52Balance.l1 + a.l1 < 2 ^ 64 ∧
      fe52Balance.l2 + a.l2 < 2 ^ 64 ∧ fe52Balance.l3 + a.l3 < 2 ^ 64 ∧
      fe52Balance.l4 + a.l4 < 2 ^ 64 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hm3 : Fe52Mag 3 (fe52_sub a b) := by
    unfold Fe52Mag fe52_sub fe52Balance
    dsimp only []
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  unfold fe52Balance
  dsimp only []
  exact ⟨hm3, Fe52Mag.mono (m1 := 3) (m2 := 8) hm3 (by decide),
    by omega, by omega, by omega, by omega, by omega⟩

theorem fe52_carry_eval_eq (a : Fe52) :
    eval52 a = eval52 (fe52_carry a) + p_secp256k1 * (a.l4 / 2 ^ 48) := by
  let x := a.l4 / 2 ^ 48
  let t4 := a.l4 % 2 ^ 48
  have h4 : 2 ^ 48 * x + t4 = a.l4 := Nat.div_add_mod a.l4 (2 ^ 48)
  let t0 := a.l0 + x * 0x1000003d1
  let r0 := t0 % 2 ^ 52
  let q0 := t0 / 2 ^ 52
  have h0 : 2 ^ 52 * q0 + r0 = t0 := Nat.div_add_mod t0 (2 ^ 52)
  let t1 := a.l1 + q0
  let r1 := t1 % 2 ^ 52
  let q1 := t1 / 2 ^ 52
  have h1 : 2 ^ 52 * q1 + r1 = t1 := Nat.div_add_mod t1 (2 ^ 52)
  let t2 := a.l2 + q1
  let r2 := t2 % 2 ^ 52
  let q2 := t2 / 2 ^ 52
  have h2 : 2 ^ 52 * q2 + r2 = t2 := Nat.div_add_mod t2 (2 ^ 52)
  let t3 := a.l3 + q2
  let r3 := t3 % 2 ^ 52
  let q3 := t3 / 2 ^ 52
  have h3 : 2 ^ 52 * q3 + r3 = t3 := Nat.div_add_mod t3 (2 ^ 52)
  let r4 := t4 + q3
  have hcarry : fe52_carry a = ⟨r0, r1, r2, r3, r4⟩ := rfl
  rw [hcarry]
  change a.l0 + 2 ^ 52 * a.l1 + 2 ^ 104 * a.l2 + 2 ^ 156 * a.l3 + 2 ^ 208 * a.l4 =
    (r0 + 2 ^ 52 * r1 + 2 ^ 104 * r2 + 2 ^ 156 * r3 + 2 ^ 208 * r4) + p_secp256k1 * x
  unfold p_secp256k1 c_secp256k1
  omega

theorem fe52_carry_eval_mod (a : Fe52) :
    eval52 (fe52_carry a) % p_secp256k1 = eval52 a % p_secp256k1 := by
  rw [fe52_carry_eval_eq a, Nat.add_mul_mod_self_left]

theorem fe52_carry_bounds_and_dag (a : Fe52) (ha : Fe52Loose a) :
    Fe52Reduced (fe52_carry a) ∧ Fe52FiatOut (fe52_carry a) ∧
      Fe52Tight (fe52_carry a) ∧ Fe52CarryDagSafe a := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  let x := a.l4 / 2 ^ 48
  let t4 := a.l4 % 2 ^ 48
  have hx : x ≤ 16 := by omega
  have ht4 : t4 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  let xc := x * 0x1000003d1
  have hxc : xc < 2 ^ 38 := by omega
  let t0 := a.l0 + xc
  have ht0 : t0 < 17 * 2 ^ 52 := by omega
  let r0 := t0 % 2 ^ 52
  let q0 := t0 / 2 ^ 52
  have hr0 : r0 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq0 : q0 ≤ 16 := by omega
  let t1 := a.l1 + q0
  have ht1 : t1 ≤ 16 * 2 ^ 52 := by omega
  let r1 := t1 % 2 ^ 52
  let q1 := t1 / 2 ^ 52
  have hr1 : r1 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq1 : q1 ≤ 16 := by omega
  let t2 := a.l2 + q1
  have ht2 : t2 ≤ 16 * 2 ^ 52 := by omega
  let r2 := t2 % 2 ^ 52
  let q2 := t2 / 2 ^ 52
  have hr2 : r2 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq2 : q2 ≤ 16 := by omega
  let t3 := a.l3 + q2
  have ht3 : t3 ≤ 16 * 2 ^ 52 := by omega
  let r3 := t3 % 2 ^ 52
  let q3 := t3 / 2 ^ 52
  have hr3 : r3 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hq3 : q3 ≤ 16 := by omega
  let r4 := t4 + q3
  have hr4 : r4 ≤ 0x17fffffffffff := by omega
  have hcarry : fe52_carry a = ⟨r0, r1, r2, r3, r4⟩ := rfl
  have hred : Fe52Reduced (fe52_carry a) := by
    rw [hcarry]; exact ⟨hr0, hr1, hr2, hr3, hr4⟩
  refine ⟨hred, hred.toFiatOut, hred.toTight, ?_⟩
  change a.l0 < 2 ^ 64 ∧ a.l1 < 2 ^ 64 ∧ a.l2 < 2 ^ 64 ∧ a.l3 < 2 ^ 64 ∧ a.l4 < 2 ^ 64 ∧
    x < 2 ^ 64 ∧ t4 < 2 ^ 64 ∧ xc < 2 ^ 64 ∧ t0 < 2 ^ 64 ∧
    t1 < 2 ^ 64 ∧ t2 < 2 ^ 64 ∧ t3 < 2 ^ 64 ∧ r4 < 2 ^ 64
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

theorem fe52_carry_bounds_of_loose (a : Fe52) (ha : Fe52Loose a) :
    Fe52FiatOut (fe52_carry a) ∧ Fe52Tight (fe52_carry a) := by
  have h := fe52_carry_bounds_and_dag a ha
  exact ⟨h.2.1, h.2.2.1⟩

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
