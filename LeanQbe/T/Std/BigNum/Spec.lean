/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import Init.Data.Rat.Lemmas
import Kraken.Separation

/-!
# Canonical Mathematical Models, Heap Predicates & WP Specs (`Std/BigNum/Spec.lean`)

Unified specification layer for `LeanQbe/T/Std/BigNum/`:
1. **Pure Mathematical Models**:
   - `BigInt` (`Int`) with 63-bit inline encoding `[-2^62, 2^62)` and canonical limb length
     `biLimbs`
   - `BigRat` `(num : Int, den : Nat, 0 < den, Nat.gcd num.natAbs den = 1)` with exact
     `ofInt`/`mkNorm`/`neg`/`add`/`sub`/`mul`/`div`/`cmp`/`floor` and bijection to Lean core `Rat`
   - `QDelta` `(rat + inf * δ)` with lexicographic order `QDelta.cmp`, `add`/`sub`/`mulRat`/`floor`
2. **FrameCalc Separation-Logic Heap Predicates**:
   - `PoolState`, `PoolState.Wf`, `PoolState.Extends`, `BiPool.At`
   - `BigInt.Denotes`, `BigInt.At`, `BigRat.At`, `BigRat.AtRat`, `QDelta.At`, `QDelta.AtRat`
3. **Exit-Insensitive (`Spec.XFree`) Contracts** for all 16 `bi_*` and 14 `br_*`/`qd_*` functions,
   plus canonical `SpecEntry` tables (`biSpecs`, `bigNumSpecs`) aligned 1-to-1 with `biMod.fns` and
   `bigNumMod.fns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

/-! ## 1. Pure `BigInt` Mathematical Constants & Helpers -/

@[expose] public section

abbrev BigInt := Int

def biOom : BitVec 64 := 0#64
def biZero : BitVec 64 := 1#64
def biOne : BitVec 64 := 3#64
def biNegOne : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def biInlineBound : Nat := 2 ^ 62
def biMinInl : BitVec 64 := 0x8000000000000001#64
def biSignBit : BitVec 64 := 0x8000000000000000#64
def biMaxLimbs : Nat := 0x0FFFFFFF
def biOpLimbLimit : Nat := 2 ^ 24
def brSizeLimit : Nat := 2 ^ 22

/-- Canonical 64-bit limb count of `z : Int` (`0` for `0`, `|z|.log2 / 64 + 1` for `z ≠ 0`). -/
def biLimbs (z : Int) : Nat := limbLenNat z.natAbs

/-- Predicate for integers representable in the 63-bit inline fast path `[-2^62, 2^62)`. -/
def isInlineInt (z : Int) : Prop :=
  -(4611686018427387904 : Int) ≤ z ∧ z < (4611686018427387904 : Int)

/-- Canonical inline encoding of `z ∈ [-2^62, 2^62)`: `(2 * z + 1) mod 2^64`. -/
def encodeInline (z : Int) : BitVec 64 :=
  BitVec.ofInt 64 (2 * z + 1)

/-- Signed 64-bit comparison encoding (`-1#64`, `0#64`, `1#64`). -/
def cmpInt64 (a b : Int) : BitVec 64 :=
  if a < b then (-1#64) else if b < a then 1#64 else 0#64

/-- Signed 64-bit encoding of an `Ordering`. -/
def ordToBv64 : Ordering → BitVec 64
  | .lt => -1#64
  | .eq => 0#64
  | .gt => 1#64

/-! ## 2. Pure `BigRat` Canonical Rational Model -/

/-- Canonical arbitrary-precision rational `num / den` with `den > 0` and `gcd(|num|, den) = 1`. -/
structure BigRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : Nat.gcd num.natAbs den = 1
  deriving DecidableEq

end

public section

theorem BigRat.ext {a b : BigRat} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b; simp only [BigRat.mk.injEq]; exact ⟨hn, hd⟩

theorem gcd_div_gcd_eq_one (a b : Nat) (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hb)

theorem div_gcd_pos (a b : Nat) (hb : 0 < b) : 0 < b / Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  have hle : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  exact Nat.div_pos hle hg

theorem int_tdiv_natAbs (n : Int) (g : Nat) :
    (n.tdiv (g : Int)).natAbs = n.natAbs / g :=
  Int.natAbs_tdiv n (g : Int)

end

@[expose] public section

namespace BigRat

def zero : BigRat := ⟨0, 1, by omega, by decide⟩
def one : BigRat := ⟨1, 1, by omega, by decide⟩

instance : Inhabited BigRat := ⟨zero⟩

instance : Repr BigRat where
  reprPrec q _ := s!"({q.num}/{q.den})"

/-- Embed an exact integer `z : Int` as canonical `z / 1`. -/
def ofInt (z : Int) : BigRat :=
  ⟨z, 1, by omega, Nat.gcd_one_right z.natAbs⟩

/-- Canonicalize any pair `(n, d)` with `d ≠ 0` into `BigRat`. -/
def mkNorm (n d : Int) (hd : d ≠ 0) : BigRat :=
  let n' : Int := if d < 0 then -n else n
  let d' : Nat := d.natAbs
  let g : Nat := Nat.gcd n'.natAbs d'
  ⟨n'.tdiv (g : Int), d' / g,
    div_gcd_pos n'.natAbs d' (Int.natAbs_pos.mpr hd),
    by rw [int_tdiv_natAbs]; exact gcd_div_gcd_eq_one n'.natAbs d' (Int.natAbs_pos.mpr hd)⟩

/-- Convert to Lean core `Rat`. -/
def toRat (q : BigRat) : Rat :=
  ⟨q.num, q.den, Nat.ne_of_gt q.den_pos, q.reduced⟩

/-- Convert from Lean core `Rat`. -/
def ofRat (q : Rat) : BigRat :=
  ⟨q.num, q.den, Nat.pos_of_ne_zero q.den_nz, q.reduced⟩

/-- Exact unary negation `-q`. -/
def neg (q : BigRat) : BigRat :=
  ⟨-q.num, q.den, q.den_pos, by simpa [Int.natAbs_neg] using q.reduced⟩

/-- Exact addition `a + b`. -/
def add (a b : BigRat) : BigRat :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int))
    ((a.den * b.den : Nat) : Int)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos)))

/-- Exact subtraction `a - b`. -/
def sub (a b : BigRat) : BigRat :=
  mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int))
    ((a.den * b.den : Nat) : Int)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos)))

/-- Exact multiplication `a * b`. -/
def mul (a b : BigRat) : BigRat :=
  mkNorm (a.num * b.num)
    ((a.den * b.den : Nat) : Int)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos)))

/-- Exact division `a / b` for `b.num ≠ 0`. -/
def div (a b : BigRat) (hb : b.num ≠ 0) : BigRat :=
  mkNorm (a.num * (b.den : Int)) ((a.den : Int) * b.num)
    (Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.den_pos)) hb)

/-- Exact comparison on `BigRat`. -/
def cmp (a b : BigRat) : Ordering :=
  compare (a.num * (b.den : Int)) (b.num * (a.den : Int))

/-- Exact 64-bit comparison encoding (`-1#64`, `0#64`, `1#64`). -/
def cmp64 (a b : BigRat) : BitVec 64 :=
  cmpInt64 (a.num * (b.den : Int)) (b.num * (a.den : Int))

/-- Exact rational floor `⌊a⌋ = a.num.ediv a.den`. -/
def floor (a : BigRat) : Int :=
  a.num.ediv (a.den : Int)

/-- Limb-size measure `max (biLimbs q.num) (biLimbs q.den)` (`≥ 1`). -/
def size (q : BigRat) : Nat :=
  max (biLimbs q.num) (biLimbs (q.den : Int))

instance : Add BigRat := ⟨add⟩
instance : Sub BigRat := ⟨sub⟩
instance : Mul BigRat := ⟨mul⟩
instance : Neg BigRat := ⟨neg⟩
instance : LT BigRat := ⟨fun a b => a.num * (b.den : Int) < b.num * (a.den : Int)⟩
instance : LE BigRat := ⟨fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int)⟩

end BigRat

/-! ## 3. Pure `QDelta` Infinitesimal Simplex Model (`a + b * δ`) -/

/-- Infinitesimal simplex value `rat + inf * δ` with lexicographic order. -/
structure QDelta where
  rat : BigRat
  inf : BigRat
  deriving DecidableEq

namespace QDelta

def zero : QDelta := ⟨BigRat.zero, BigRat.zero⟩
def one : QDelta := ⟨BigRat.one, BigRat.zero⟩
def delta : QDelta := ⟨BigRat.zero, BigRat.one⟩
def ofRat (r : BigRat) : QDelta := ⟨r, BigRat.zero⟩

instance : Inhabited QDelta := ⟨zero⟩

instance : Repr QDelta where
  reprPrec x _ := s!"({repr x.rat} + {repr x.inf}·δ)"

/-- Exact componentwise addition `(a + b δ) + (c + d δ) = (a + c) + (b + d) δ`. -/
def add (x y : QDelta) : QDelta :=
  ⟨x.rat.add y.rat, x.inf.add y.inf⟩

/-- Exact componentwise subtraction. -/
def sub (x y : QDelta) : QDelta :=
  ⟨x.rat.sub y.rat, x.inf.sub y.inf⟩

/-- Exact scalar multiplication by `k : BigRat`: `k * (a + b δ) = (a * k) + (b * k) δ`. -/
def mulRat (x : QDelta) (k : BigRat) : QDelta :=
  ⟨x.rat.mul k, x.inf.mul k⟩

/-- Exact lexicographic comparison on `QDelta`. -/
def cmp (x y : QDelta) : Ordering :=
  match x.rat.cmp y.rat with
  | .eq => x.inf.cmp y.inf
  | o => o

/-- Exact 64-bit comparison encoding (`-1#64`, `0#64`, `1#64`). -/
def cmp64 (x y : QDelta) : BitVec 64 :=
  if x.rat.cmp64 y.rat ≠ 0#64 then x.rat.cmp64 y.rat else x.inf.cmp64 y.inf

/-- Exact integer floor `⌊a + b δ⌋` matching Sundance `QDelta::floor`. -/
def floor (x : QDelta) : Int :=
  if x.rat.den = 1 then
    if x.inf.num < 0 then x.rat.num - 1 else x.rat.num
  else
    x.rat.floor

/-- Limb-size measure `max x.rat.size x.inf.size` (`≥ 1`). -/
def size (x : QDelta) : Nat :=
  max x.rat.size x.inf.size

instance : Add QDelta := ⟨add⟩
instance : Sub QDelta := ⟨sub⟩
instance : LT QDelta := ⟨fun x y => x.rat < y.rat ∨ (x.rat = y.rat ∧ x.inf < y.inf)⟩
instance : LE QDelta := ⟨fun x y => x.rat < y.rat ∨ (x.rat = y.rat ∧ x.inf ≤ y.inf)⟩

end QDelta

/-! ## 4. FrameCalc Heap State & Separation-Logic Predicates -/

/-- Logical snapshot of a `BiPool` (`limbs` bump array + `scratch` workspace). -/
structure PoolState where
  limbsPtr : BitVec 64
  len : Nat
  limbs : List (BitVec 64)
  scratchPtr : BitVec 64
  scratch : List (BitVec 64)

namespace PoolState

/-- Structural well-formedness of a `PoolState`. -/
def Wf (st : PoolState) : Prop :=
  st.len ≤ st.limbs.length ∧
  st.limbs.length < 2 ^ 58 ∧
  st.scratch.length < 2 ^ 58

/-- Remaining free `u64` words available in the bump limb pool. -/
def freeLimbs (st : PoolState) : Nat :=
  st.limbs.length - st.len

/-- Monotonic pool-extension relation: preserves pointers, capacities, and committed prefix. -/
def Extends (st st' : PoolState) : Prop :=
  st'.limbsPtr = st.limbsPtr ∧
  st'.scratchPtr = st.scratchPtr ∧
  st'.limbs.length = st.limbs.length ∧
  st'.scratch.length = st.scratch.length ∧
  st.len ≤ st'.len ∧
  st'.limbs.take st.len = st.limbs.take st.len

end PoolState

/-- FrameCalc heap predicate for a `BiPool` header (`40` B) plus its owned `limbs` array
(leaving `scratch` separate so callers can split `scratch` around `bi_from_mag1` /
`bi_pack_limbs`). -/
def BiPool.LimbsAt (pool : BitVec 64) (st : PoolState) : Mem 64 → Prop :=
  cell64 pool st.limbsPtr ⋆
  cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
  cell64 (pool + 24#64) st.scratchPtr ⋆
  cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
  array64 st.limbsPtr st.limbs

/-- FrameCalc heap predicate for a `BiPool` header (`40` B) plus its owned `limbs` and `scratch`
arrays. -/
def BiPool.At (pool : BitVec 64) (st : PoolState) : Mem 64 → Prop :=
  BiPool.LimbsAt pool st ⋆
  array64 st.scratchPtr st.scratch

/-- Pure denotation predicate linking a `u64` handle `h` in pool state `st` to exact `z : Int`. -/
def BigInt.Denotes (st : PoolState) (h : BitVec 64) (z : Int) : Prop :=
  (isInlineInt z ∧ h = encodeInline z) ∨
  (¬ isInlineInt z ∧
    h ≠ 0#64 ∧
    (h &&& 1#64) = 0#64 ∧
    let idx := (h >>> 1).toNat - 1
    let n := biLimbs z
    let neg := if z < 0 then 1 else 0
    idx + 1 + n ≤ st.len ∧
    1 ≤ n ∧ n < biMaxLimbs ∧
    h = BitVec.ofNat 64 (2 * (idx + 1)) ∧
    st.limbs.getD idx 0#64 = BitVec.ofNat 64 (2 * n + neg) ∧
    limbsVal ((st.limbs.drop (idx + 1)).take n) = z.natAbs ∧
    st.limbs.getD (idx + n) 0#64 ≠ 0#64)

/-- FrameCalc heap predicate: a `u64` `BigInt` handle at address `p` denoting `z : Int`. -/
def BigInt.At (st : PoolState) (p : BitVec 64) (z : Int) : Mem 64 → Prop :=
  fun m => ∃ h, cell64 p h m ∧ BigInt.Denotes st h z

/-- Optional `cell64` predicate: `emp` when `p = 0#64` (NULL), `cell64 p w` otherwise. -/
def optCell64 (p w : BitVec 64) : Mem 64 → Prop :=
  if p = 0#64 then emp else cell64 p w

/-- Uninitialized `16`-byte `BigRat` output slot (`2` contiguous `u64` cells). -/
def BigRat.Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1, (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m

/-- FrameCalc heap predicate: canonical `BigRat` (`16` B) at address `p` denoting `q : BigRat`. -/
def BigRat.At (st : PoolState) (p : BitVec 64) (q : BigRat) : Mem 64 → Prop :=
  fun m => ∃ hn hd,
    (cell64 p hn ⋆ cell64 (p + 8#64) hd) m ∧
    BigInt.Denotes st hn q.num ∧
    BigInt.Denotes st hd (q.den : Int)

/-- FrameCalc heap predicate linking address `p` directly to Lean core `q : Rat`. -/
def BigRat.AtRat (st : PoolState) (p : BitVec 64) (q : Rat) : Mem 64 → Prop :=
  BigRat.At st p (BigRat.ofRat q)

/-- Uninitialized `32`-byte `QDelta` output slot (`2` contiguous `BigRat` slots). -/
def QDelta.Slot (p : BitVec 64) : Mem 64 → Prop :=
  BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)

/-- FrameCalc heap predicate: `QDelta` (`32` B) at address `p` denoting `qd.rat + qd.inf * δ`. -/
def QDelta.At (st : PoolState) (p : BitVec 64) (qd : QDelta) : Mem 64 → Prop :=
  BigRat.At st p qd.rat ⋆ BigRat.At st (p + 16#64) qd.inf

/-- FrameCalc heap predicate linking address `p` directly to a pair `(a, b) : Rat × Rat`. -/
def QDelta.AtRat (st : PoolState) (p : BitVec 64) (a b : Rat) : Mem 64 → Prop :=
  QDelta.At st p ⟨BigRat.ofRat a, BigRat.ofRat b⟩

/-! ## 5. Exit-Insensitive (`Spec.XFree`) Contracts for `BigInt` (`16` Functions) -/

/-- `bi_pool_init(pool, buf, total_words, scratch_words) -> 1 | 0`. -/
def biPoolInitSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, buf, totalW, scrW, ()) m Q _ =>
    ∃ (p0 p1 p2 p3 p4 : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      ws.length = totalW.toNat ∧
      ws.length < 2 ^ 58 ∧
      (cell64 pool p0 ⋆ cell64 (pool + 8#64) p1 ⋆ cell64 (pool + 16#64) p2 ⋆
       cell64 (pool + 24#64) p3 ⋆ cell64 (pool + 32#64) p4 ⋆
       array64 buf ws ⋆ R) m ∧
      (scrW.toNat > totalW.toNat →
        Q (0#64, ()) m) ∧
      (scrW.toNat ≤ totalW.toNat →
        let limbsCap := totalW.toNat - scrW.toNat
        let st : PoolState :=
          { limbsPtr := buf
            len := 0
            limbs := ws.take limbsCap
            scratchPtr := buf + BitVec.ofNat 64 (8 * limbsCap)
            scratch := ws.drop limbsCap }
        ∀ m', st.Wf → (BiPool.At pool st ⋆ R) m' → Q (1#64, ()) m')

/-- `bi_is_neg(pool, a) -> (z < 0 ? 1 : 0)` (read-only on `pool`). -/
def biIsNegSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a z ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (if z < 0 then 1#64 else 0#64, ()) m

/-- `bi_limb_len(pool, a) -> biLimbs z` (read-only on `pool`). -/
def biLimbLenSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a z ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (BitVec.ofNat 64 (biLimbs z), ()) m

/-- `bi_unpack_mag(pool, a, dst) -> (biLimbs z << 1) | (z < 0 ? 1 : 0)`. -/
def biUnpackMagSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, dst, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a z ∧
      biLimbs z ≤ dstXs.length ∧
      (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆ array64 dst dstXs ⋆ R) m ∧
      ∀ dstXs' m',
        dstXs'.length = dstXs.length →
        limbsVal (dstXs'.take (biLimbs z)) = z.natAbs →
        (0 < biLimbs z → dstXs'[biLimbs z - 1]! ≠ 0#64) →
        (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆ array64 dst dstXs' ⋆ R) m' →
        let neg := if z < 0 then 1 else 0
        Q (BitVec.ofNat 64 (2 * biLimbs z + neg), ()) m'

/-- `bi_from_mag1(pool, neg, mag) -> handle` (canonical 1-limb constructor, `≤ 2` pool words,
touches only `BiPool.LimbsAt` so it composes when `scratch` is carved). -/
def biFromMag1Spec : Spec [i64, i64, i64] [i64] :=
  fun (pool, neg, mag, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      (neg = 0#64 ∨ neg = 1#64) ∧
      2 ≤ st.freeLimbs ∧
      (BiPool.LimbsAt pool st ⋆ R) m ∧
      let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_pack_limbs(pool, neg, src, n) -> handle` (canonical multi-limb constructor). -/
def biPackLimbsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, neg, src, n, ()) m Q _ =>
    ∃ (st : PoolState) (srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let v := limbsVal (srcXs.take n.toNat)
      let z : Int := if neg = 0#64 then (v : Int) else -(v : Int)
      st.Wf ∧
      (neg = 0#64 ∨ neg = 1#64) ∧
      n.toNat ≤ srcXs.length ∧
      biLimbs z < biMaxLimbs ∧
      biLimbs z + 1 ≤ st.freeLimbs ∧
      (BiPool.LimbsAt pool st ⋆ array64 src srcXs ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_from_i64(pool, x) -> handle` (63-bit inline fast path + 1-limb promotion). -/
def biFromI64Spec : Spec [i64, i64] [i64] :=
  fun (pool, x, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      2 ≤ st.freeLimbs ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res x.toInt →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_cmp_pool_mag(limbs, off_a, off_b, n) -> cmpResult64` (single-array, alias-safe). -/
def biCmpPoolMagSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, offA, offB, n, ()) m Q _ =>
    ∃ (limbs : List (BitVec 64)) (R : Mem 64 → Prop),
      limbs.length < 2 ^ 58 ∧
      offA.toNat + n.toNat ≤ limbs.length ∧
      offB.toNat + n.toNat ≤ limbs.length ∧
      (array64 limbsPtr limbs ⋆ R) m ∧
      let aVal := limbsVal ((limbs.drop offA.toNat).take n.toNat)
      let bVal := limbsVal ((limbs.drop offB.toNat).take n.toNat)
      Q (cmpResult64 aVal bVal, ()) m

/-- `bi_cmp(pool, a, b) -> cmpInt64 za zb` (read-only on `pool`, alias-safe). -/
def biCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      Q (cmpInt64 za zb, ()) m

/-- `bi_neg(pool, a) -> handle(-za)` (`≤ biLimbs za + 1` pool words, `0` scratch). -/
def biNegSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (za : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      biLimbs za + 1 ≤ st.freeLimbs ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs za + 1 →
        res ≠ 0#64 → BigInt.Denotes st' res (-za) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_add_core(pool, a, b, flip_b) -> handle(za ± zb)`. -/
def biAddCoreSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, b, flipB, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      let maxn := max na nb
      let resZ := if flipB = 0#64 then za + zb else za - zb
      st.Wf ∧
      (flipB = 0#64 ∨ flipB = 1#64) ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 2 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res resZ →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_add(pool, a, b) -> handle(za + zb)` (inline fast path + limb-pool promotion). -/
def biAddSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      let maxn := max na nb
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 2 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res (za + zb) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_sub(pool, a, b) -> handle(za - zb)` (inline fast path + limb-pool promotion). -/
def biSubSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      let maxn := max na nb
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 2 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res (za - zb) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_mul(pool, a, b) -> handle(za * zb)` (inline `c0_umul128` fast path + `bn_mul`). -/
def biMulSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      na + nb + 1 ≤ st.freeLimbs ∧
      2 * (na + nb) ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + na + nb + 1 →
        res ≠ 0#64 → BigInt.Denotes st' res (za * zb) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- `bi_divmod(pool, a, b, rem_out) -> handle(za.ediv zb)` (Euclidean divmod, `0 ≤ rem < |zb|`;
returns `0#64` on `zb = 0`; writes remainder to `*rem_out` iff `rem_out ≠ 0#64`). -/
def biDivModSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, b, remOut, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (oldRem : BitVec 64) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      na + nb + 2 ≤ st.freeLimbs ∧
      3 * na + 3 * nb + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m ∧
      (zb = 0 → Q (0#64, ()) m) ∧
      (zb ≠ 0 →
        ∀ qh rh st' m',
          st'.Wf → st.Extends st' →
          st'.len ≤ st.len + (if remOut = 0#64 then na + 1 else na + nb + 2) →
          qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
          (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
          (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' →
          Q (qh, ()) m')

/-- `bi_gcd(pool, a, b) -> handle(Nat.gcd |za| |zb|)` (inline Euclidean fast path + multi-limb). -/
def biGcdSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let na := biLimbs za
      let nb := biLimbs zb
      let maxn := max na nb
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      maxn + 1 ≤ st.freeLimbs ∧
      4 * maxn ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
        res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-! ## 6. Exit-Insensitive (`Spec.XFree`) Contracts for `BigRat` & `QDelta` (`14` Functions) -/

/-- `br_normalize(pool, out, num, den) -> 1 | 0` (returns `0` iff `zd = 0`, else canonicalizes). -/
def brNormalizeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, num, den, ()) m Q _ =>
    ∃ (st : PoolState) (zn zd : Int) (R : Mem 64 → Prop),
      let mLimbs := max (biLimbs zn) (biLimbs zd)
      st.Wf ∧
      BigInt.Denotes st num zn ∧
      BigInt.Denotes st den zd ∧
      mLimbs ≤ biOpLimbLimit ∧
      6 * mLimbs + 6 ≤ st.freeLimbs ∧
      6 * mLimbs + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
      (zd = 0 → Q (0#64, ()) m) ∧
      (∀ (hzd : zd ≠ 0),
        ∀ st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + 6 * mLimbs + 6 →
          (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.mkNorm zn zd hzd) ⋆ R) m' →
          Q (1#64, ()) m')

/-- `br_from_i64(pool, out, x) -> 1`. -/
def brFromI64Spec : Spec [i64, i64, i64] [i64] :=
  fun (pool, out, x, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      2 ≤ st.freeLimbs ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.ofInt x.toInt) ⋆ R) m' →
        Q (1#64, ()) m'

/-- `br_from_i64_pair(pool, out, num, den) -> 1 | 0`. -/
def brFromI64PairSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, num, den, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      16 ≤ st.freeLimbs ∧
      7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
      (den.toInt = 0 → ∀ st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + 4 →
        (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (hd : den.toInt ≠ 0),
        ∀ st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + 16 →
          (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.mkNorm num.toInt den.toInt hd) ⋆ R) m' →
          Q (1#64, ()) m')

/-- `br_add(pool, out, a, b) -> 1` (integer fast path + exact reduced rational sum). -/
def brAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      20 * s + 18 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
         BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
        Q (1#64, ()) m'

/-- `br_sub(pool, out, a, b) -> 1` (integer fast path + exact reduced rational difference). -/
def brSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      20 * s + 18 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
         BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
        Q (1#64, ()) m'

/-- `br_mul(pool, out, a, b) -> 1` (zero/integer fast paths + exact reduced rational product). -/
def brMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      16 * s + 12 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 16 * s + 12 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
         BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
        Q (1#64, ()) m'

/-- `br_div(pool, out, a, b) -> 1 | 0` (returns `0` iff `qb.num = 0`, else exact quotient). -/
def brDivSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      16 * s + 12 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
      (qb.num = 0 → Q (0#64, ()) m) ∧
      (∀ (hb : qb.num ≠ 0),
        ∀ st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + 16 * s + 12 →
          (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
           BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
          Q (1#64, ()) m')

/-- `br_cmp(pool, a, b) -> qa.cmp64 qb` (`-1#64`, `0#64`, `1#64`). -/
def brCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      4 * s + 2 ≤ st.freeLimbs ∧
      4 * s ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 4 * s + 2 →
        (BiPool.At pool st' ⋆ BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
        Q (qa.cmp64 qb, ()) m'

/-- `br_floor(pool, a) -> handle(qa.floor)`. -/
def brFloorSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (qa : BigRat) (R : Mem 64 → Prop),
      let s := qa.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      2 * s + 2 ≤ st.freeLimbs ∧
      6 * s + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ BigRat.At st a qa ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 * s + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res qa.floor →
        (BiPool.At pool st' ⋆ BigRat.At st' a qa ⋆ R) m' →
        Q (res, ()) m'

/-- `qd_add(pool, out, a, b) -> 1`. -/
def qdAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : QDelta) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      40 * s + 36 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ QDelta.Slot out ⋆ QDelta.At st a qa ⋆ QDelta.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 40 * s + 36 →
        (BiPool.At pool st' ⋆ QDelta.At st' out (qa.add qb) ⋆
         QDelta.At st' a qa ⋆ QDelta.At st' b qb ⋆ R) m' →
        Q (1#64, ()) m'

/-- `qd_sub(pool, out, a, b) -> 1`. -/
def qdSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : QDelta) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      40 * s + 36 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ QDelta.Slot out ⋆ QDelta.At st a qa ⋆ QDelta.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 40 * s + 36 →
        (BiPool.At pool st' ⋆ QDelta.At st' out (qa.sub qb) ⋆
         QDelta.At st' a qa ⋆ QDelta.At st' b qb ⋆ R) m' →
        Q (1#64, ()) m'

/-- `qd_cmp(pool, a, b) -> qa.cmp64 qb` (exact lexicographic order). -/
def qdCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : QDelta) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      8 * s + 4 ≤ st.freeLimbs ∧
      4 * s ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ QDelta.At st a qa ⋆ QDelta.At st b qb ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 8 * s + 4 →
        (BiPool.At pool st' ⋆ QDelta.At st' a qa ⋆ QDelta.At st' b qb ⋆ R) m' →
        Q (qa.cmp64 qb, ()) m'

/-- `qd_mul_rat(pool, out, a, k) -> 1`. -/
def qdMulRatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, k, ()) m Q _ =>
    ∃ (st : PoolState) (qa : QDelta) (qk : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qk.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      32 * s + 24 ≤ st.freeLimbs ∧
      12 * s + 7 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ QDelta.Slot out ⋆ QDelta.At st a qa ⋆ BigRat.At st k qk ⋆ R) m ∧
      ∀ st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 32 * s + 24 →
        (BiPool.At pool st' ⋆ QDelta.At st' out (qa.mulRat qk) ⋆
         QDelta.At st' a qa ⋆ BigRat.At st' k qk ⋆ R) m' →
        Q (1#64, ()) m'

/-- `qd_floor(pool, a) -> handle(qa.floor)`. -/
def qdFloorSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (qa : QDelta) (R : Mem 64 → Prop),
      let s := qa.size
      st.Wf ∧
      s ≤ brSizeLimit ∧
      2 * s + 2 ≤ st.freeLimbs ∧
      6 * s + 1 ≤ st.scratch.length ∧
      (BiPool.At pool st ⋆ QDelta.At st a qa ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 * s + 2 →
        res ≠ 0#64 → BigInt.Denotes st' res qa.floor →
        (BiPool.At pool st' ⋆ QDelta.At st' a qa ⋆ R) m' →
        Q (res, ()) m'

/-! ## 7. Canonical `SpecEntry` Tables (`biSpecs`, `bigNumSpecs`) -/

/-- `bi_bn_mul_add_row(out, b, nb, ai)` adds `ai * b[0..nb-1]` into `out[0..nb]`. -/
def biBnMulAddRowSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, b, nb, ai, ()) m Q _ =>
    ∃ (outXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
      nb.toNat + 1 ≤ outXs.length ∧
      nb.toNat ≤ bXs.length ∧
      (array64 out outXs ⋆ array64 b bXs ⋆ R) m ∧
      ∀ outXs' m',
        outXs'.length = outXs.length →
        outXs'.drop (nb.toNat + 1) = outXs.drop (nb.toNat + 1) →
        limbsVal (outXs'.take (nb.toNat + 1)) =
          limbsVal (outXs.take nb.toNat) + ai.toNat * limbsVal (bXs.take nb.toNat) →
        (array64 out outXs' ⋆ array64 b bXs ⋆ R) m' →
        Q () m'

/-- `bi_bn_shl1_add(r, nb, cin) -> carry` computes `(carry, r') = 2 * r + cin` (`cin ≤ 1`). -/
def biBnShl1AddSpec : Spec [i64, i64, i64] [i64] :=
  fun (r, nb, cin, ()) m Q _ =>
    ∃ (rXs : List (BitVec 64)) (R : Mem 64 → Prop),
      nb.toNat ≤ rXs.length ∧
      cin.toNat ≤ 1 ∧
      (array64 r rXs ⋆ R) m ∧
      ∀ carry rXs' m',
        rXs'.length = rXs.length →
        rXs'.drop nb.toNat = rXs.drop nb.toNat →
        carry.toNat ≤ 1 →
        limbsVal (rXs'.take nb.toNat) + 2 ^ (64 * nb.toNat) * carry.toNat =
          2 * limbsVal (rXs.take nb.toNat) + cin.toNat →
        (array64 r rXs' ⋆ R) m' →
        Q (carry, ()) m'

/-- `bi_bn_sub_inplace(r, b, nb)` subtracts `b[0..nb-1]` from `r[0..nb-1]` modulo `2^(64*nb)`. -/
def biBnSubInplaceSpec : Spec [i64, i64, i64] [] :=
  fun (r, b, nb, ()) m Q _ =>
    ∃ (rXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
      nb.toNat ≤ rXs.length ∧
      nb.toNat ≤ bXs.length ∧
      (array64 r rXs ⋆ array64 b bXs ⋆ R) m ∧
      ∀ (brw : Nat) rXs' m',
        rXs'.length = rXs.length →
        rXs'.drop nb.toNat = rXs.drop nb.toNat →
        brw ≤ 1 →
        limbsVal (rXs'.take nb.toNat) + limbsVal (bXs.take nb.toNat) =
          limbsVal (rXs.take nb.toNat) + 2 ^ (64 * nb.toNat) * brw →
        (array64 r rXs' ⋆ array64 b bXs ⋆ R) m' →
        Q () m'

/-- `bi_bn_divmod_word(aw, b, nb, r) -> qw`: 1-word (64-bit) restoring division step. -/
def biBnDivmodWordSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (aw, b, nb, r, ()) m Q _ =>
    ∃ (bXs rXs : List (BitVec 64)) (R : Mem 64 → Prop),
      0 < nb.toNat ∧
      nb.toNat ≤ bXs.length ∧
      nb.toNat ≤ rXs.length ∧
      0 < limbsVal (bXs.take nb.toNat) ∧
      limbsVal (rXs.take nb.toNat) < limbsVal (bXs.take nb.toNat) ∧
      (array64 b bXs ⋆ array64 r rXs ⋆ R) m ∧
      ∀ qw rXs' m',
        rXs'.length = rXs.length →
        rXs'.drop nb.toNat = rXs.drop nb.toNat →
        limbsVal (rXs'.take nb.toNat) < limbsVal (bXs.take nb.toNat) →
        2 ^ 64 * limbsVal (rXs.take nb.toNat) + aw.toNat =
          limbsVal (bXs.take nb.toNat) * qw.toNat + limbsVal (rXs'.take nb.toNat) →
        (array64 b bXs ⋆ array64 r rXs' ⋆ R) m' →
        Q (qw, ()) m'

/-- `14`-row specification table for the unsigned limb primitives (`8` `LcnfC0BigNum` + `6`
`bi_bn_*` multiply/divide primitives). -/
def limbPrimSpecs : List SpecEntry :=
  [ ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩
  , ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩
  , ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩
  , ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩
  , ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩
  , ⟨"bi_bn_mul_add_row", [i64, i64, i64, i64], [], biBnMulAddRowSpec, false⟩
  , ⟨"bi_bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩
  , ⟨"bi_bn_shl1_add", [i64, i64, i64], [i64], biBnShl1AddSpec, false⟩
  , ⟨"bi_bn_sub_inplace", [i64, i64, i64], [], biBnSubInplaceSpec, false⟩
  , ⟨"bi_bn_divmod_word", [i64, i64, i64, i64], [i64], biBnDivmodWordSpec, false⟩
  , ⟨"bi_bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩ ]

/-- `16`-row specification table aligned 1-to-1 with `biCore_fns`. -/
def biCoreSpecs : List SpecEntry :=
  [ ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩
  , ⟨"bi_is_neg", [i64, i64], [i64], biIsNegSpec, false⟩
  , ⟨"bi_limb_len", [i64, i64], [i64], biLimbLenSpec, false⟩
  , ⟨"bi_unpack_mag", [i64, i64, i64], [i64], biUnpackMagSpec, false⟩
  , ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec, false⟩
  , ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64], biPackLimbsSpec, false⟩
  , ⟨"bi_from_i64", [i64, i64], [i64], biFromI64Spec, false⟩
  , ⟨"bi_cmp_pool_mag", [i64, i64, i64, i64], [i64], biCmpPoolMagSpec, false⟩
  , ⟨"bi_cmp", [i64, i64, i64], [i64], biCmpSpec, false⟩
  , ⟨"bi_neg", [i64, i64], [i64], biNegSpec, false⟩
  , ⟨"bi_add_core", [i64, i64, i64, i64], [i64], biAddCoreSpec, false⟩
  , ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec, false⟩
  , ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec, false⟩
  , ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec, false⟩
  , ⟨"bi_divmod", [i64, i64, i64, i64], [i64], biDivModSpec, false⟩
  , ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec, false⟩ ]

/-- `14`-row specification table aligned 1-to-1 with `brCore_fns`. -/
def brCoreSpecs : List SpecEntry :=
  [ ⟨"br_normalize", [i64, i64, i64, i64], [i64], brNormalizeSpec, false⟩
  , ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec, false⟩
  , ⟨"br_from_i64_pair", [i64, i64, i64, i64], [i64], brFromI64PairSpec, false⟩
  , ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec, false⟩
  , ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec, false⟩
  , ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec, false⟩
  , ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec, false⟩
  , ⟨"br_cmp", [i64, i64, i64], [i64], brCmpSpec, false⟩
  , ⟨"br_floor", [i64, i64], [i64], brFloorSpec, false⟩
  , ⟨"qd_add", [i64, i64, i64, i64], [i64], qdAddSpec, false⟩
  , ⟨"qd_sub", [i64, i64, i64, i64], [i64], qdSubSpec, false⟩
  , ⟨"qd_cmp", [i64, i64, i64], [i64], qdCmpSpec, false⟩
  , ⟨"qd_mul_rat", [i64, i64, i64, i64], [i64], qdMulRatSpec, false⟩
  , ⟨"qd_floor", [i64, i64], [i64], qdFloorSpec, false⟩ ]

/-- `26`-row closed specification table aligned 1-to-1 with `biMod.fns`. -/
def biSpecs : List SpecEntry := limbPrimSpecs ++ biCoreSpecs

/-- `40`-row closed specification table aligned 1-to-1 with `bigNumMod.fns`. -/
def bigNumSpecs : List SpecEntry := limbPrimSpecs ++ biCoreSpecs ++ brCoreSpecs

end

/-! ## 8. Structural Lemmas, `PoolState.Extends` Monotonicity & Table Accessors -/

public section

theorem biSpecs_nodup : (biSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem bigNumSpecs_nodup : (bigNumSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem biSpecs_sigs : biSpecs.map SpecEntry.sig = biMod.fns.map Fn.sig := rfl

theorem bigNumSpecs_sigs : bigNumSpecs.map SpecEntry.sig = bigNumMod.fns.map Fn.sig := rfl

theorem PoolState.Extends.refl (st : PoolState) : st.Extends st :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩

theorem PoolState.Extends.trans {s1 s2 s3 : PoolState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 := by
  rcases h12 with ⟨lp12, sp12, ll12, sl12, le12, tk12⟩
  rcases h23 with ⟨lp23, sp23, ll23, sl23, le23, tk23⟩
  refine ⟨lp23.trans lp12, sp23.trans sp12, ll23.trans ll12, sl23.trans sl12,
    Nat.le_trans le12 le23, ?_⟩
  have h1 : (s3.limbs.take s2.len).take s1.len = (s2.limbs.take s2.len).take s1.len := by
    rw [tk23]
  rw [List.take_take, List.take_take, Nat.min_eq_left le12] at h1
  exact h1.trans tk12

theorem BigInt.Denotes.mono {st st' : PoolState} {h : BitVec 64} {z : Int}
    (hExt : st.Extends st') (hd : BigInt.Denotes st h z) : BigInt.Denotes st' h z := by
  rcases hd with ⟨hi, rfl⟩ | ⟨hni, hne, heven, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · exact Or.inl ⟨hi, rfl⟩
  · rcases hExt with ⟨_, _, _, _, hle, htk⟩
    let idx := (h >>> 1).toNat - 1
    let n := biLimbs z
    have hget : ∀ k, k < st.len → st'.limbs.getD k 0#64 = st.limbs.getD k 0#64 := fun k hk => by
      have htk_eq : (st'.limbs.take st.len).getD k 0#64 = (st.limbs.take st.len).getD k 0#64 := by
        rw [htk]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk] using htk_eq
    have hslice : (st'.limbs.drop (idx + 1)).take n = (st.limbs.drop (idx + 1)).take n := by
      have h1 : ((st'.limbs.take st.len).drop (idx + 1)).take n =
          ((st.limbs.take st.len).drop (idx + 1)).take n := by rw [htk]
      rw [List.drop_take, List.take_take, List.drop_take, List.take_take] at h1
      have hm : min n (st.len - (idx + 1)) = n := Nat.min_eq_left (by omega)
      simpa [hm] using h1
    refine Or.inr ⟨hni, hne, heven, by omega, hn1, hnm, hbv, ?_, ?_, ?_⟩
    · rw [hget idx (by omega)]; exact hhdr
    · rw [hslice]; exact hval
    · rw [hget (idx + n) (by omega)]; exact htop

theorem BigInt.At.mono {st st' : PoolState} {p : BitVec 64} {z : Int} {m : Mem 64}
    (hExt : st.Extends st') (ha : BigInt.At st p z m) : BigInt.At st' p z m := by
  rcases ha with ⟨h, hc, hden⟩
  exact ⟨h, hc, BigInt.Denotes.mono hExt hden⟩

theorem BigRat.At.mono {st st' : PoolState} {p : BitVec 64} {q : BigRat} {m : Mem 64}
    (hExt : st.Extends st') (ha : BigRat.At st p q m) : BigRat.At st' p q m := by
  rcases ha with ⟨hn, hdv, hm, hdn, hdd⟩
  exact ⟨hn, hdv, hm, BigInt.Denotes.mono hExt hdn, BigInt.Denotes.mono hExt hdd⟩

theorem QDelta.At.mono {st st' : PoolState} {p : BitVec 64} {qd : QDelta} {m : Mem 64}
    (hExt : st.Extends st') (ha : QDelta.At st p qd m) : QDelta.At st' p qd m := by
  unfold QDelta.At at ha ⊢
  have h1 := sep_mono (fun _ h => BigRat.At.mono hExt h) ha
  rw [sep_comm] at h1 ⊢
  exact sep_mono (fun _ h => BigRat.At.mono hExt h) h1

theorem BigRat.toRat_ofRat (q : Rat) : (BigRat.ofRat q).toRat = q := by
  cases q; rfl

theorem BigRat.ofRat_toRat (q : BigRat) : BigRat.ofRat q.toRat = q := by
  cases q; rfl

theorem BigRat.size_pos (q : BigRat) : 1 ≤ q.size := by
  unfold BigRat.size biLimbs limbLenNat
  have hne : (q.den : Int).natAbs ≠ 0 := by simpa using Nat.ne_of_gt q.den_pos
  simp only [hne, ↓reduceIte]
  omega

theorem QDelta.size_pos (x : QDelta) : 1 ≤ x.size := by
  unfold QDelta.size
  have := x.rat.size_pos
  omega

/-! ### `Env.Sat` Lookup Helpers for `biSpecs` and `bigNumSpecs` -/

theorem has_bn_trim_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_trim" bnTrimSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_copy_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_copy" bnCopySpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_zero_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_zero" bnZeroSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_cmp_fixed_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bn_cmp_fixed" bnCmpFixedSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_cmp_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_cmp" bnCmpSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_add_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_add" bnAddSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_add_one_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_add_one" bnAddOneSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bn_sub_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bn_sub" bnSubSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_mul_add_row_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_bn_mul_add_row" biBnMulAddRowSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_mul_add_row", [i64, i64, i64, i64], [], biBnMulAddRowSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_mul_of_bi {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_bn_mul" bnMulSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_shl1_add_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_bn_shl1_add" biBnShl1AddSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_shl1_add", [i64, i64, i64], [i64], biBnShl1AddSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_sub_inplace_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_bn_sub_inplace" biBnSubInplaceSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_sub_inplace", [i64, i64, i64], [], biBnSubInplaceSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_divmod_word_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_bn_divmod_word" biBnDivmodWordSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_divmod_word", [i64, i64, i64, i64], [i64], biBnDivmodWordSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl
theorem has_bi_bn_divmod_of_bi {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_bn_divmod" bnDivModSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩)
    h (by simp [biSpecs, limbPrimSpecs]) rfl

theorem has_bi_pool_init {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_pool_init" biPoolInitSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_is_neg {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_is_neg" biIsNegSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_is_neg", [i64, i64], [i64], biIsNegSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_limb_len {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_limb_len" biLimbLenSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_limb_len", [i64, i64], [i64], biLimbLenSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_unpack_mag {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_unpack_mag" biUnpackMagSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_unpack_mag", [i64, i64, i64], [i64], biUnpackMagSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_from_mag1 {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_from_mag1" biFromMag1Spec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_pack_limbs {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_pack_limbs" biPackLimbsSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64], biPackLimbsSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_from_i64 {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_from_i64" biFromI64Spec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_from_i64", [i64, i64], [i64], biFromI64Spec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_cmp_pool_mag {Γ : Env} (h : Γ.Sat biSpecs) :
    Γ.Has "bi_cmp_pool_mag" biCmpPoolMagSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_cmp_pool_mag", [i64, i64, i64, i64], [i64], biCmpPoolMagSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_cmp {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_cmp" biCmpSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_cmp", [i64, i64, i64], [i64], biCmpSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_neg {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_neg" biNegSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_neg", [i64, i64], [i64], biNegSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_add_core {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_add_core" biAddCoreSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_add_core", [i64, i64, i64, i64], [i64], biAddCoreSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_add {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_add" biAddSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_sub {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_sub" biSubSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_mul {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_mul" biMulSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_divmod {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_divmod" biDivModSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"bi_divmod", [i64, i64, i64, i64], [i64], biDivModSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl
theorem has_bi_gcd {Γ : Env} (h : Γ.Sat biSpecs) : Γ.Has "bi_gcd" biGcdSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec, false⟩)
    h (by simp [biSpecs, biCoreSpecs]) rfl

theorem sat_biSpecs_of_bigNumSpecs {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Sat biSpecs :=
  fun e he => h e (by simp only [bigNumSpecs, biSpecs, List.mem_append] at he ⊢; exact Or.inl he)

theorem has_br_normalize {Γ : Env} (h : Γ.Sat bigNumSpecs) :
    Γ.Has "br_normalize" brNormalizeSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"br_normalize", [i64, i64, i64, i64], [i64], brNormalizeSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_from_i64 {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_from_i64" brFromI64Spec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_from_i64_pair {Γ : Env} (h : Γ.Sat bigNumSpecs) :
    Γ.Has "br_from_i64_pair" brFromI64PairSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"br_from_i64_pair", [i64, i64, i64, i64], [i64], brFromI64PairSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_add {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_add" brAddSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_sub {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_sub" brSubSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_mul {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_mul" brMulSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_div {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_div" brDivSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_cmp {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_cmp" brCmpSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_cmp", [i64, i64, i64], [i64], brCmpSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_br_floor {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "br_floor" brFloorSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"br_floor", [i64, i64], [i64], brFloorSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_qd_add {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "qd_add" qdAddSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"qd_add", [i64, i64, i64, i64], [i64], qdAddSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_qd_sub {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "qd_sub" qdSubSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"qd_sub", [i64, i64, i64, i64], [i64], qdSubSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_qd_cmp {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "qd_cmp" qdCmpSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"qd_cmp", [i64, i64, i64], [i64], qdCmpSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_qd_mul_rat {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "qd_mul_rat" qdMulRatSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"qd_mul_rat", [i64, i64, i64, i64], [i64], qdMulRatSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl
theorem has_qd_floor {Γ : Env} (h : Γ.Sat bigNumSpecs) : Γ.Has "qd_floor" qdFloorSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"qd_floor", [i64, i64], [i64], qdFloorSpec, false⟩)
    h (by simp [bigNumSpecs, brCoreSpecs]) rfl

end

end LeanQbe.T.Std.BigNum
