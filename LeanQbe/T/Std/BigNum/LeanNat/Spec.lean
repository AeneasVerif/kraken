/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat

/-!
# Canonical Specifications & `SpecEntry` Table for `LeanNat` (`Std/BigNum/LeanNat/Spec.lean`)

Specification layer for `LeanQbe/T/Std/BigNum/LeanNat/`:
1. **Denotation & Constants**:
   - `LeanNat.Denotes` (non-negative `BigInt.Denotes`)
   - `lnLimbs`, `lnSizedBytesMaxLen`, `lnSizedBytesInvalid`, `lnPowLimbLimit`
   - `lnToU64Sat`, `lnPowPoolNeed`, `lnPowScratchNeed`, `lnShiftLeftPoolNeed`,
     `lnShiftLeftScratchNeed`, `lnShiftRightPoolNeed`, `lnShiftRightScratchNeed`
2. **Exit-Insensitive (`Spec.XFree`) Contracts** for all `23` `ln_*` functions:
   - Constructors & comparisons: `ln_from_u64`, `ln_to_u64_sat`, `ln_beq`, `ln_ble`
   - Exact Lean `Nat` arithmetic: `ln_add`, `ln_sub`, `ln_mul`, `ln_div`, `ln_mod`, `ln_gcd`,
     `ln_pow_u64`, `ln_pow`
   - Exact Lean `Nat` bitwise & shift ops: `ln_bitwise`, `ln_land`, `ln_lor`, `ln_lxor`,
     `ln_shift_left`, `ln_shift_right`
   - Contiguous LE limb import/export (`LeanMPZ` interop): `ln_from_le_limbs`, `ln_to_le_limbs`
   - Length-sentineled `NatBytes` wire codecs: `ln_encode_sized_bytes`, `ln_sized_bytes_len`,
     `ln_decode_sized_bytes`
3. **Canonical `SpecEntry` Table (`leanNatSpecs`, `52` rows)** aligned 1-to-1 with
   `leanNatMod.fns`, plus `leanNatSpecs_nodup`, `leanNatSpecs_sigs`,
   `sat_biSpecs_of_leanNatSpecs`, `has_bn_bitwise_of_ln`, `has_bn_shl_of_ln`, `has_bn_shr_of_ln`,
   and `has_ln_*` for all `23` functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.LeanNat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.LeanNat.Src

/-! ## 1. Denotation, Constants & Resource-Budget Helpers -/

@[expose] public section

/-- Denotation predicate linking a `u64` `BiPool` handle `h` in pool state `st` to `n : Nat`. -/
def LeanNat.Denotes (st : PoolState) (h : BitVec 64) (n : Nat) : Prop :=
  BigInt.Denotes st h (n : Int)

/-- Canonical 64-bit limb count of `n : Nat` (`0` for `0`, `n.log2 / 64 + 1` for `n > 0`). -/
def lnLimbs (n : Nat) : Nat := limbLenNat n

/-- Maximum byte length (`128 MiB = 2^27`) accepted by `ln_encode_sized_bytes` /
`ln_sized_bytes_len` / `ln_decode_sized_bytes`. -/
def lnSizedBytesMaxLen : Nat := 134217728

/-- Error sentinel (`0xFFFFFFFFFFFFFFFF#64`) returned on invalid `NatBytes` inputs or short
output buffers. -/
def lnSizedBytesInvalid : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Result limb bound (`2^23`) for `ln_pow_u64` / `ln_pow` so every intermediate `bi_mul` obeys
`2 * s ≤ biOpLimbLimit = 2^24`. -/
def lnPowLimbLimit : Nat := 2 ^ 23

/-- Saturating conversion of `n : Nat` to `BitVec 64` (`n` if `n < 2^64`, else `2^64 - 1`). -/
def lnToU64Sat (n : Nat) : BitVec 64 :=
  if n < 2 ^ 64 then BitVec.ofNat 64 n else 0xFFFFFFFFFFFFFFFF#64

/-- Upper bound on `BiPool` limb words allocated by `ln_pow_u64` / `ln_pow`. -/
def lnPowPoolNeed (aVal eVal : Nat) : Nat :=
  if eVal = 0 ∨ aVal ≤ 1 then 0
  else (4 * lnLimbs (aVal ^ eVal) + 2) * (eVal.log2 + 1)

/-- Scratch words needed by `ln_pow_u64` / `ln_pow`. -/
def lnPowScratchNeed (aVal eVal : Nat) : Nat :=
  if eVal = 0 ∨ aVal ≤ 1 then 0
  else 4 * lnLimbs (aVal ^ eVal)

/-- Upper bound on `BiPool` limb words allocated by `ln_shift_left`. -/
def lnShiftLeftPoolNeed (aVal sVal : Nat) : Nat :=
  if aVal = 0 ∨ sVal = 0 then 0 else sVal / 64 + lnLimbs aVal + 2

/-- Scratch words needed by `ln_shift_left`. -/
def lnShiftLeftScratchNeed (aVal sVal : Nat) : Nat :=
  if aVal = 0 ∨ sVal = 0 then 0 else 2 * lnLimbs aVal + sVal / 64 + 1

/-- Upper bound on `BiPool` limb words allocated by `ln_shift_right`. -/
def lnShiftRightPoolNeed (aVal sVal : Nat) : Nat :=
  if aVal = 0 ∨ sVal = 0 ∨ lnLimbs aVal ≤ sVal / 64 then 0
  else lnLimbs aVal - sVal / 64 + 1

/-- Scratch words needed by `ln_shift_right`. -/
def lnShiftRightScratchNeed (aVal sVal : Nat) : Nat :=
  if aVal = 0 ∨ sVal = 0 ∨ lnLimbs aVal ≤ sVal / 64 then 0
  else 2 * lnLimbs aVal - sVal / 64

/-! ## 2. Exit-Insensitive (`Spec.XFree`) Contracts for `LeanNat` (`23` Functions) -/

/-- `ln_from_u64(pool, x) -> handle(x.toNat)` (`≤ 2` pool words). -/
def lnFromU64Spec : Spec [i64, i64] [i64] :=
  fun (pool, x, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      2 ≤ st.freeLimbs ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        res ≠ 0#64 → LeanNat.Denotes st' res x.toNat →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_to_u64_sat(pool, a) -> lnToU64Sat n` (read-only on `pool`). -/
def lnToU64SatSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a n ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (lnToU64Sat n, ()) m

/-- `ln_beq(pool, a, b) -> (aVal = bVal ? 1 : 0)` (read-only on `pool`). -/
def lnBeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (if aVal = bVal then 1#64 else 0#64, ()) m

/-- `ln_ble(pool, a, b) -> (aVal ≤ bVal ? 1 : 0)` (read-only on `pool`). -/
def lnBleSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (if aVal ≤ bVal then 1#64 else 0#64, ()) m

/-- `ln_add(pool, a, b) -> handle(aVal + bVal)`. -/
def lnAddSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 2 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal + bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_sub(pool, a, b) -> handle(aVal - bVal)` (saturating `Nat.sub`). -/
def lnSubSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 2 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal - bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_mul(pool, a, b) -> handle(aVal * bVal)`. -/
def lnMulSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      na + nb + 1 ≤ st.freeLimbs ∧
      2 * (na + nb) ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + na + nb + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal * bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_div(pool, a, b) -> handle(aVal / bVal)` (total Lean `Nat.div`: `a / 0 = 0`). -/
def lnDivSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      na + nb + 2 ≤ st.freeLimbs ∧
      3 * na + 3 * nb + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + na + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal / bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_mod(pool, a, b) -> handle(aVal % bVal)` (total Lean `Nat.mod`: `a % 0 = a`). -/
def lnModSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      nb + 1 ≤ st.freeLimbs ∧
      2 * na + 2 * nb ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + nb + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal % bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_gcd(pool, a, b) -> handle(Nat.gcd aVal bVal)`. -/
def lnGcdSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      4 * maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (Nat.gcd aVal bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_pow_u64(pool, a, e) -> handle(aVal ^ e.toNat)` (binary exponentiation). -/
def lnPowU64Spec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, e, ()) m Q _ =>
    ∃ (st : PoolState) (aVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      lnLimbs (aVal ^ e.toNat) ≤ lnPowLimbLimit ∧
      lnPowPoolNeed aVal e.toNat ≤ st.freeLimbs ∧
      lnPowScratchNeed aVal e.toNat ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + lnPowPoolNeed aVal e.toNat →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal ^ e.toNat) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_pow(pool, a, b) -> handle(aVal ^ bVal)`. -/
def lnPowSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      lnLimbs (aVal ^ bVal) ≤ lnPowLimbLimit ∧
      lnPowPoolNeed aVal bVal ≤ st.freeLimbs ∧
      lnPowScratchNeed aVal bVal ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + lnPowPoolNeed aVal bVal →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal ^ bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_bitwise(pool, op, a, b) -> handle(land / lor / xor aVal bVal)`
(`op = 0`: AND, `op = 1`: OR, `op = 2`: XOR). -/
def lnBitwiseSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, op, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      let resVal :=
        if op = 0#64 then Nat.land aVal bVal
        else if op = 1#64 then Nat.lor aVal bVal
        else Nat.xor aVal bVal
      st.Wf ∧
      (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      na + nb + maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res resVal →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_land(pool, a, b) -> handle(Nat.land aVal bVal)`. -/
def lnLandSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      na + nb + maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (Nat.land aVal bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_lor(pool, a, b) -> handle(Nat.lor aVal bVal)`. -/
def lnLorSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      na + nb + maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (Nat.lor aVal bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_lxor(pool, a, b) -> handle(Nat.xor aVal bVal)`. -/
def lnLxorSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st b bVal ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      na + nb + maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res (Nat.xor aVal bVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_shift_left(pool, a, s) -> handle(aVal <<< sVal)`. -/
def lnShiftLeftSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, s, ()) m Q _ =>
    ∃ (st : PoolState) (aVal sVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st s sVal ∧
      (aVal ≠ 0 → sVal ≠ 0 → sVal / 64 + lnLimbs aVal + 1 < biMaxLimbs) ∧
      lnShiftLeftPoolNeed aVal sVal ≤ st.freeLimbs ∧
      lnShiftLeftScratchNeed aVal sVal ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + lnShiftLeftPoolNeed aVal sVal →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal <<< sVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_shift_right(pool, a, s) -> handle(aVal >>> sVal)`. -/
def lnShiftRightSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, s, ()) m Q _ =>
    ∃ (st : PoolState) (aVal sVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      LeanNat.Denotes st s sVal ∧
      lnShiftRightPoolNeed aVal sVal ≤ st.freeLimbs ∧
      lnShiftRightScratchNeed aVal sVal ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + lnShiftRightPoolNeed aVal sVal →
        res ≠ 0#64 → LeanNat.Denotes st' res (aVal >>> sVal) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_from_le_limbs(pool, src, nlimbs) -> handle(limbsVal (srcXs.take nlimbs.toNat))`
(contiguous little-endian `u64` limb import for `LeanMPZ` interop). -/
def lnFromLeLimbsSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, src, nlimbs, ()) m Q _ =>
    ∃ (st : PoolState) (srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let v := limbsVal (srcXs.take nlimbs.toNat)
      st.Wf ∧
      nlimbs.toNat ≤ srcXs.length ∧
      nlimbs.toNat ≤ biMaxLimbs ∧
      lnLimbs v < biMaxLimbs ∧
      lnLimbs v + 1 ≤ st.freeLimbs ∧
      (BiPool.At pool st ⋆ array64 src srcXs ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + lnLimbs v + 1 →
        res ≠ 0#64 → LeanNat.Denotes st' res v →
        (BiPool.At pool st' ⋆ array64 src srcXs ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_to_le_limbs(pool, a, dst, dst_cap) -> lnLimbs aVal | lnSizedBytesInvalid`
(contiguous little-endian `u64` limb export for `LeanMPZ` interop, read-only on `pool`). -/
def lnToLeLimbsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, dst, dstCap, ()) m Q _ =>
    ∃ (st : PoolState) (aVal : Nat) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let n := lnLimbs aVal
      st.Wf ∧
      LeanNat.Denotes st a aVal ∧
      dstCap.toNat ≤ dstXs.length ∧
      (BiPool.At pool st ⋆ array64 dst dstXs ⋆ R) m ∧
      (n ≤ dstCap.toNat →
        ∀ dstXs' m',
          dstXs'.length = dstXs.length →
          limbsVal (dstXs'.take n) = aVal →
          (0 < n → dstXs'[n - 1]! ≠ 0#64) →
          (BiPool.At pool st ⋆ array64 dst dstXs' ⋆ R) m' →
          Q (BitVec.ofNat 64 n, ()) m') ∧
      (dstCap.toNat < n →
        Q (lnSizedBytesInvalid, ()) m)

/-- `ln_encode_sized_bytes(pool, src, len) -> handle(encodeBytes bs)`
for `bs.length = len.toNat ≤ lnSizedBytesMaxLen`. -/
def lnEncodeSizedBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, src, len, ()) m Q _ =>
    ∃ (st : PoolState) (bs : List UInt8) (R : Mem 64 → Prop),
      let nw := bs.length / 8
      st.Wf ∧
      bs.length = len.toNat ∧
      bs.length ≤ lnSizedBytesMaxLen ∧
      nw + 2 ≤ st.freeLimbs ∧
      nw + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ bytes src bs ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + nw + 2 →
        res ≠ 0#64 → LeanNat.Denotes st' res (encodeBytes bs) →
        (BiPool.At pool st' ⋆ bytes src bs ⋆ R) m' →
        Q (res, ()) m'

/-- `ln_sized_bytes_len(pool, a) -> byteLen n | lnSizedBytesInvalid` (read-only on `pool`). -/
def lnSizedBytesLenSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a n ∧
      (BiPool.At pool st ⋆ R) m ∧
      (IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen →
        Q (BitVec.ofNat 64 (byteLen n), ()) m) ∧
      (¬ (IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen) →
        Q (lnSizedBytesInvalid, ()) m)

/-- `ln_decode_sized_bytes(pool, a, dst, dst_cap) -> byteLen n | lnSizedBytesInvalid`
(read-only on `pool`). -/
def lnDecodeSizedBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, dst, dstCap, ()) m Q _ =>
    ∃ (st : PoolState) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st a n ∧
      (BiPool.At pool st ⋆ region dst dstCap.toNat ⋆ R) m ∧
      (IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
        byteLen n ≤ dstCap.toNat →
        ∀ m',
          (BiPool.At pool st ⋆ bytes dst (decodeBytes n) ⋆
           region (dst + BitVec.ofNat 64 (byteLen n)) (dstCap.toNat - byteLen n) ⋆ R) m' →
          Q (BitVec.ofNat 64 (byteLen n), ()) m') ∧
      (¬ (IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
          byteLen n ≤ dstCap.toNat) →
        Q (lnSizedBytesInvalid, ()) m)

/-! ## 3. Canonical `SpecEntry` Tables (`lnLimbPrimSpecs`, `lnCoreSpecs`, `leanNatSpecs`) -/

/-- `13`-row specification table for the reused `LcnfC0BigNum` unsigned limb primitives. -/
def lnLimbPrimSpecs : List SpecEntry :=
  limbPrimSpecs ++
  [ ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩
  , ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩
  , ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩ ]

/-- `23`-row specification table aligned 1-to-1 with `lnCore_fns`. -/
def lnCoreSpecs : List SpecEntry :=
  [ ⟨"ln_from_u64", [i64, i64], [i64], lnFromU64Spec, false⟩
  , ⟨"ln_to_u64_sat", [i64, i64], [i64], lnToU64SatSpec, false⟩
  , ⟨"ln_beq", [i64, i64, i64], [i64], lnBeqSpec, false⟩
  , ⟨"ln_ble", [i64, i64, i64], [i64], lnBleSpec, false⟩
  , ⟨"ln_add", [i64, i64, i64], [i64], lnAddSpec, false⟩
  , ⟨"ln_sub", [i64, i64, i64], [i64], lnSubSpec, false⟩
  , ⟨"ln_mul", [i64, i64, i64], [i64], lnMulSpec, false⟩
  , ⟨"ln_div", [i64, i64, i64], [i64], lnDivSpec, false⟩
  , ⟨"ln_mod", [i64, i64, i64], [i64], lnModSpec, false⟩
  , ⟨"ln_gcd", [i64, i64, i64], [i64], lnGcdSpec, false⟩
  , ⟨"ln_pow_u64", [i64, i64, i64], [i64], lnPowU64Spec, false⟩
  , ⟨"ln_pow", [i64, i64, i64], [i64], lnPowSpec, false⟩
  , ⟨"ln_bitwise", [i64, i64, i64, i64], [i64], lnBitwiseSpec, false⟩
  , ⟨"ln_land", [i64, i64, i64], [i64], lnLandSpec, false⟩
  , ⟨"ln_lor", [i64, i64, i64], [i64], lnLorSpec, false⟩
  , ⟨"ln_lxor", [i64, i64, i64], [i64], lnLxorSpec, false⟩
  , ⟨"ln_shift_left", [i64, i64, i64], [i64], lnShiftLeftSpec, false⟩
  , ⟨"ln_shift_right", [i64, i64, i64], [i64], lnShiftRightSpec, false⟩
  , ⟨"ln_from_le_limbs", [i64, i64, i64], [i64], lnFromLeLimbsSpec, false⟩
  , ⟨"ln_to_le_limbs", [i64, i64, i64, i64], [i64], lnToLeLimbsSpec, false⟩
  , ⟨"ln_encode_sized_bytes", [i64, i64, i64], [i64], lnEncodeSizedBytesSpec, false⟩
  , ⟨"ln_sized_bytes_len", [i64, i64], [i64], lnSizedBytesLenSpec, false⟩
  , ⟨"ln_decode_sized_bytes", [i64, i64, i64, i64], [i64], lnDecodeSizedBytesSpec, false⟩ ]

/-- `52`-row closed specification table aligned 1-to-1 with `leanNatMod.fns`. -/
def leanNatSpecs : List SpecEntry := lnLimbPrimSpecs ++ biCoreSpecs ++ lnCoreSpecs

end

/-! ## 4. Structural Lemmas, Monotonicity & `Env.Sat` Lookup Helpers -/

public section

theorem leanNatSpecs_nodup : (leanNatSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem leanNatSpecs_sigs : leanNatSpecs.map SpecEntry.sig = leanNatMod.fns.map Fn.sig := rfl

theorem LeanNat.Denotes.mono {st st' : PoolState} {h : BitVec 64} {n : Nat}
    (hExt : st.Extends st') (hd : LeanNat.Denotes st h n) : LeanNat.Denotes st' h n :=
  BigInt.Denotes.mono hExt hd

theorem sat_biSpecs_of_leanNatSpecs {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Sat biSpecs :=
  fun e he => h e (by
    simp only [leanNatSpecs, lnLimbPrimSpecs, biSpecs, List.mem_append] at he ⊢
    rcases he with hPrim | hBi
    · exact Or.inl (Or.inl (Or.inl hPrim))
    · exact Or.inl (Or.inr hBi))

theorem has_bn_bitwise_of_ln {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "bn_bitwise" bnBitwiseSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩)
    h (by simp [leanNatSpecs, lnLimbPrimSpecs]) rfl

theorem has_bn_shl_of_ln {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "bn_shl" bnShlSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩)
    h (by simp [leanNatSpecs, lnLimbPrimSpecs]) rfl

theorem has_bn_shr_of_ln {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "bn_shr" bnShrSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩)
    h (by simp [leanNatSpecs, lnLimbPrimSpecs]) rfl

theorem has_ln_from_u64 {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_from_u64" lnFromU64Spec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_from_u64", [i64, i64], [i64], lnFromU64Spec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_to_u64_sat {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_to_u64_sat" lnToU64SatSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_to_u64_sat", [i64, i64], [i64], lnToU64SatSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_beq {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_beq" lnBeqSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_beq", [i64, i64, i64], [i64], lnBeqSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_ble {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_ble" lnBleSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_ble", [i64, i64, i64], [i64], lnBleSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_add {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_add" lnAddSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_add", [i64, i64, i64], [i64], lnAddSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_sub {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_sub" lnSubSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_sub", [i64, i64, i64], [i64], lnSubSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_mul {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_mul" lnMulSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_mul", [i64, i64, i64], [i64], lnMulSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_div {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_div" lnDivSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_div", [i64, i64, i64], [i64], lnDivSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_mod {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_mod" lnModSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_mod", [i64, i64, i64], [i64], lnModSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_gcd {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_gcd" lnGcdSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_gcd", [i64, i64, i64], [i64], lnGcdSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_pow_u64 {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_pow_u64" lnPowU64Spec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_pow_u64", [i64, i64, i64], [i64], lnPowU64Spec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_pow {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_pow" lnPowSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_pow", [i64, i64, i64], [i64], lnPowSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_bitwise {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_bitwise" lnBitwiseSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_bitwise", [i64, i64, i64, i64], [i64], lnBitwiseSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_land {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_land" lnLandSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_land", [i64, i64, i64], [i64], lnLandSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_lor {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_lor" lnLorSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_lor", [i64, i64, i64], [i64], lnLorSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_lxor {Γ : Env} (h : Γ.Sat leanNatSpecs) : Γ.Has "ln_lxor" lnLxorSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_lxor", [i64, i64, i64], [i64], lnLxorSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_shift_left {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_shift_left" lnShiftLeftSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_shift_left", [i64, i64, i64], [i64], lnShiftLeftSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_shift_right {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_shift_right" lnShiftRightSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_shift_right", [i64, i64, i64], [i64], lnShiftRightSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_from_le_limbs {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_from_le_limbs" lnFromLeLimbsSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_from_le_limbs", [i64, i64, i64], [i64], lnFromLeLimbsSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_to_le_limbs {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_to_le_limbs" lnToLeLimbsSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_to_le_limbs", [i64, i64, i64, i64], [i64], lnToLeLimbsSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_encode_sized_bytes {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_encode_sized_bytes" lnEncodeSizedBytesSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_encode_sized_bytes", [i64, i64, i64], [i64], lnEncodeSizedBytesSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_sized_bytes_len {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_sized_bytes_len", [i64, i64], [i64], lnSizedBytesLenSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

theorem has_ln_decode_sized_bytes {Γ : Env} (h : Γ.Sat leanNatSpecs) :
    Γ.Has "ln_decode_sized_bytes" lnDecodeSizedBytesSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"ln_decode_sized_bytes", [i64, i64, i64, i64], [i64], lnDecodeSizedBytesSpec, false⟩)
    h (by simp [leanNatSpecs, lnCoreSpecs]) rfl

end

end LeanQbe.T.Std.BigNum.LeanNat
