module

public import LeanQbe.T.Ty
public import LeanQbe.T.Ops

/-!
# Word-level representation and semantics for FastInterp (`LeanQbe.T.FastInterp.Word`)

Defines the v1 supported fragment (`Ty.wordSupported`, `OpCode.wordSupported`), canonical 64-bit
zero-extended encoding (`enc`, `encWordTup`), pure-Lean word operations (`mask64`, `sextWord`,
`mulHi64`, `smulHi64`, `umulHiWord`, `smulHiWord`, `cmpWord`, `addcWord`, `subbWord`,
`clzAux`, `ctzAux`, `popcntAux`, `bswapBytes`, etc.), and the reference word-level evaluator
`evalWord`.

No proofs live in this module (Firewall Rule M1).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## Supported Fragment (`v1`: `.bool` and `.bits n` with `n ≤ 64`) -/

/-- Types supported by FastInterp v1: `.bool` and `.bits n` with `n ≤ 64`. -/
def Ty.wordSupported : Ty → Bool
  | .bool => true
  | .bits n => n ≤ 64
  | .float _ => false
  | .pair _ _ => false

/-- Bit width of a supported type (`1` for `.bool`, `n` for `.bits n`, `0` otherwise). -/
def Ty.wordWidth : Ty → Nat
  | .bool => 1
  | .bits n => n
  | .float _ => 0
  | .pair _ _ => 0

/-- Opcodes supported by FastInterp v1.
Excludes floats, pairs/SIMD (`mkpair`, `unpair`, `blend`, `shuf*`, `alignr`, `blendw`,
`sha256*`), and niche bitwise ops (`ternlog`, `fshl`, `fshr`, `cls`, `rbit`). -/
def OpCode.wordSupported : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy t | _, _, .declassify t => t.wordSupported
  | _, _, .add t => t.wordSupported
  | _, _, .sub t => t.wordSupported
  | _, _, .mul t => t.wordSupported
  | _, _, .neg t => t.wordSupported
  | _, _, .and t => t.wordSupported
  | _, _, .or t => t.wordSupported
  | _, _, .xor t => t.wordSupported
  | _, _, .not t => t.wordSupported
  | _, _, .shl t => t.wordSupported
  | _, _, .lshr t => t.wordSupported
  | _, _, .ashr t => t.wordSupported
  | _, _, .rotl t => t.wordSupported
  | _, _, .rotr t => t.wordSupported
  | _, _, .bswap t => t.wordSupported
  | _, _, .clz n => n ≤ 64
  | _, _, .ctz n => n ≤ 64
  | _, _, .popcnt n => n ≤ 64
  | _, _, .cmp _ t _ _ => t.wordSupported
  | _, _, .select t => t.wordSupported
  | _, _, .zext m n => m ≤ 64 && n ≤ 64
  | _, _, .sext m n => m ≤ 64 && n ≤ 64
  | _, _, .trunc m n => m ≤ 64 && n ≤ 64
  | _, _, .ofBool n => n ≤ 64
  | _, _, .addc n => n ≤ 64
  | _, _, .subb n => n ≤ 64
  | _, _, .umulw n => n ≤ 64
  | _, _, .smulw n => n ≤ 64
  | _, _, .udiv n => n ≤ 64
  | _, _, .sdiv n => n ≤ 64
  | _, _, .urem n => n ≤ 64
  | _, _, .srem n => n ≤ 64
  | _, _, .udiv0 n => n ≤ 64
  | _, _, .sdiv0 n => n ≤ 64
  | _, _, .bitcast t u _ => t.wordSupported && u.wordSupported
  | _, _, .prefetch _ => true
  | _, _, _ => false

end LeanQbe.T

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Canonical 64-bit Zero-Extended Value Encoding -/

/-- Encode a typed IR value as a zero-extended `UInt64` word. -/
def enc : (t : Ty) → Val t → UInt64
  | .bool, b => if b then 1 else 0
  | .bits _, x => UInt64.ofNat x.toNat
  | .float _, _ => 0
  | .pair _ _, _ => 0

/-- Encode a tuple of typed IR values into a tuple of `UInt64` words. -/
def encWordTup : {ts : List Ty} → Tup Val ts → Tup (fun _ : Ty => UInt64) ts
  | [], () => ()
  | t :: _, (x, xs) => (enc t x, encWordTup xs)

/-! ## Pure-Lean Word Primitives -/

/-- `n`-bit low mask `2^n - 1` as `UInt64` (returns `0` for `n = 0`, all ones for `n ≥ 64`). -/
@[inline] def mask64 (n : Nat) : UInt64 :=
  if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< UInt64.ofNat n) - 1

/-- Sign-extend an `m`-bit value (`m ≤ 64`) in `x` and mask to `n` bits (`n ≤ 64`). -/
@[inline] def sextWord (m n : Nat) (x : UInt64) : UInt64 :=
  if m == 0 then 0
  else
    let sh := UInt64.ofNat (64 - m)
    ((x <<< sh).toInt64 >>> sh.toInt64).toUInt64 &&& mask64 n

/-- Upper 64 bits of unsigned 64×64 → 128-bit product via four 32-bit products. -/
@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

/-- Upper 64 bits of signed 64×64 → 128-bit product. -/
@[inline] def smulHi64 (a b : UInt64) : UInt64 :=
  let hi := mulHi64 a b
  let hi := if a.toInt64 < 0 then hi - b else hi
  if b.toInt64 < 0 then hi - a else hi

/-- High `n` bits of unsigned `n × n → 2n`-bit product (`n ≤ 64`). -/
@[inline] def umulHiWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else if n ≥ 64 then mulHi64 a b
  else
    let lo := a * b
    let hi := mulHi64 a b
    ((lo >>> UInt64.ofNat n) ||| (hi <<< UInt64.ofNat (64 - n))) &&& mask64 n

/-- High `n` bits of signed `n × n → 2n`-bit product (`n ≤ 64`). -/
@[inline] def smulHiWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else if n ≥ 64 then smulHi64 a b
  else
    let sa := sextWord n 64 a
    let sb := sextWord n 64 b
    let lo := sa * sb
    let hi := smulHi64 sa sb
    ((lo >>> UInt64.ofNat n) ||| (hi <<< UInt64.ofNat (64 - n))) &&& mask64 n

/-- Width-`n` logical left shift (`n ≤ 64`). -/
@[inline] def shlWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0 else (a <<< (b % UInt64.ofNat n)) &&& mask64 n

/-- Width-`n` logical right shift (`n ≤ 64`). -/
@[inline] def lshrWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0 else a >>> (b % UInt64.ofNat n)

/-- Width-`n` arithmetic right shift (`n ≤ 64`). -/
@[inline] def ashrWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else
    let sa := sextWord n 64 a
    let sh := b % UInt64.ofNat n
    (sa.toInt64 >>> sh.toInt64).toUInt64 &&& mask64 n

/-- Width-`n` rotate left (`n ≤ 64`). -/
@[inline] def rotlWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else
    let s := b % UInt64.ofNat n
    if s == 0 then a
    else ((a <<< s) ||| (a >>> (UInt64.ofNat n - s))) &&& mask64 n

/-- Width-`n` rotate right (`n ≤ 64`). -/
@[inline] def rotrWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else
    let s := b % UInt64.ofNat n
    if s == 0 then a
    else ((a >>> s) ||| (a <<< (UInt64.ofNat n - s))) &&& mask64 n

/-- Reverse `k` low bytes of `x`. -/
def bswapBytes : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, x, acc => bswapBytes k (x >>> 8) ((acc <<< 8) ||| (x &&& 0xFF))

/-- Byte-swap an `n`-bit word (`n % 8 = 0`, `n ≤ 64`). -/
@[inline] def bswapWord (n : Nat) (x : UInt64) : UInt64 :=
  bswapBytes (n / 8) x 0

/-- Count leading zeros in the low `k` bits of `x` (`k ≤ 64`). -/
def clzAux : Nat → UInt64 → UInt64
  | 0, _ => 0
  | k + 1, x =>
    if ((x >>> UInt64.ofNat k) &&& (1 : UInt64)) != 0 then 0 else (1 : UInt64) + clzAux k x

/-- Count trailing zeros in the low `k` bits of `x` (`k ≤ 64`). -/
def ctzAux : Nat → UInt64 → UInt64
  | 0, _ => 0
  | k + 1, x => if (x &&& (1 : UInt64)) != 0 then 0 else (1 : UInt64) + ctzAux k (x >>> 1)

/-- Population count of the low `k` bits of `x` (`k ≤ 64`). -/
def popcntAux : Nat → UInt64 → UInt64
  | 0, _ => 0
  | k + 1, x => (x &&& (1 : UInt64)) + popcntAux k (x >>> 1)

/-- Integer comparison at width `n` (`n ≤ 64`), returning `1` or `0`. -/
@[inline] def cmpWord (o : CmpOp) (n : Nat) (a b : UInt64) : UInt64 :=
  let res : Bool :=
    match o with
    | .eq => a == b
    | .ne => a != b
    | .ult => a < b
    | .ule => a <= b
    | .ugt => b < a
    | .uge => b <= a
    | .slt => (sextWord n 64 a).toInt64 < (sextWord n 64 b).toInt64
    | .sle => (sextWord n 64 a).toInt64 <= (sextWord n 64 b).toInt64
    | .sgt => (sextWord n 64 b).toInt64 < (sextWord n 64 a).toInt64
    | .sge => (sextWord n 64 b).toInt64 <= (sextWord n 64 a).toInt64
  if res then 1 else 0

/-- Width-`n` addition with carry-in (`n ≤ 64`), returning `(sum, carryOut)`. -/
@[inline] def addcWord (n : Nat) (a b c : UInt64) : UInt64 × UInt64 :=
  if n ≥ 64 then
    let s1 := a + b
    let s2 := s1 + c
    let carry : UInt64 := if s1 < a || s2 < s1 then 1 else 0
    (s2, carry)
  else
    let s := a + b + c
    let carry : UInt64 := if (s >>> UInt64.ofNat n) != 0 then 1 else 0
    (s &&& mask64 n, carry)

/-- Width-`n` subtraction with borrow-in (`n ≤ 64`), returning `(diff, borrowOut)`. -/
@[inline] def subbWord (n : Nat) (a b c : UInt64) : UInt64 × UInt64 :=
  let d1 := a - b
  let d2 := d1 - c
  let borrow : UInt64 := if a < b || d1 < c then 1 else 0
  (d2 &&& mask64 n, borrow)

/-- Signed division predicate at width `n` (`0 < n ≤ 64`). -/
@[inline] def sdivWordOk (n : Nat) (a b : UInt64) : Bool :=
  n != 0 && b != 0 && !(a == ((1 : UInt64) <<< UInt64.ofNat (n - 1)) && b == mask64 n)

/-- Width-`n` signed division (`n ≤ 64`, truncating toward zero). -/
@[inline] def sdivWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else
    let sa := (sextWord n 64 a).toInt64
    let sb := (sextWord n 64 b).toInt64
    (sa / sb).toUInt64 &&& mask64 n

/-- Width-`n` signed remainder (`n ≤ 64`, T-rounding matching `sdivWord`). -/
@[inline] def sremWord (n : Nat) (a b : UInt64) : UInt64 :=
  if n == 0 then 0
  else
    let sa := (sextWord n 64 a).toInt64
    let sb := (sextWord n 64 b).toInt64
    (sa % sb).toUInt64 &&& mask64 n

/-! ## Word-Level `OpCode` Evaluator -/

/-- Pure-Lean `UInt64` evaluation of supported `OpCode`s. -/
def evalWord : {as rs : List Ty} → OpCode as rs →
    Tup (fun _ : Ty => UInt64) as → Option (Tup (fun _ : Ty => UInt64) rs)
  | _, _, .copy t, (a, ()) | _, _, .declassify t, (a, ()) =>
    if t.wordSupported then some (a, ()) else none
  | _, _, .add t, (a, b, ()) =>
    if t.wordSupported then some ((a + b) &&& mask64 t.wordWidth, ()) else none
  | _, _, .sub t, (a, b, ()) =>
    if t.wordSupported then some ((a - b) &&& mask64 t.wordWidth, ()) else none
  | _, _, .mul t, (a, b, ()) =>
    if t.wordSupported then some ((a * b) &&& mask64 t.wordWidth, ()) else none
  | _, _, .neg t, (a, ()) =>
    if t.wordSupported then some ((0 - a) &&& mask64 t.wordWidth, ()) else none
  | _, _, .and t, (a, b, ()) =>
    if t.wordSupported then some (a &&& b, ()) else none
  | _, _, .or t, (a, b, ()) =>
    if t.wordSupported then some (a ||| b, ()) else none
  | _, _, .xor t, (a, b, ()) =>
    if t.wordSupported then some (a ^^^ b, ()) else none
  | _, _, .not t, (a, ()) =>
    if t.wordSupported then some ((~~~a) &&& mask64 t.wordWidth, ()) else none
  | _, _, .shl t, (a, b, ()) =>
    if t.wordSupported then some (shlWord t.wordWidth a b, ()) else none
  | _, _, .lshr t, (a, b, ()) =>
    if t.wordSupported then some (lshrWord t.wordWidth a b, ()) else none
  | _, _, .ashr t, (a, b, ()) =>
    if t.wordSupported then some (ashrWord t.wordWidth a b, ()) else none
  | _, _, .rotl t, (a, b, ()) =>
    if t.wordSupported then some (rotlWord t.wordWidth a b, ()) else none
  | _, _, .rotr t, (a, b, ()) =>
    if t.wordSupported then some (rotrWord t.wordWidth a b, ()) else none
  | _, _, .bswap t, (a, ()) =>
    if t.wordSupported then
      some (match t with | .bool => a | _ => bswapWord t.wordWidth a, ())
    else none
  | _, _, .clz n, (a, ()) =>
    if n ≤ 64 then some (clzAux n a &&& mask64 n, ()) else none
  | _, _, .ctz n, (a, ()) =>
    if n ≤ 64 then some (ctzAux n a &&& mask64 n, ()) else none
  | _, _, .popcnt n, (a, ()) =>
    if n ≤ 64 then some (popcntAux n a &&& mask64 n, ()) else none
  | _, _, .cmp o t _ _, (a, b, ()) =>
    if t.wordSupported then some (cmpWord o t.wordWidth a b, ()) else none
  | _, _, .select t, (c, a, b, ()) =>
    if t.wordSupported then some (if c != 0 then a else b, ()) else none
  | _, _, .zext m n, (a, ()) =>
    if m ≤ 64 && n ≤ 64 then some (if m ≤ n then a else a &&& mask64 n, ()) else none
  | _, _, .sext m n, (a, ()) =>
    if m ≤ 64 && n ≤ 64 then some (if m ≤ n then sextWord m n a else a &&& mask64 n, ()) else none
  | _, _, .trunc m n, (a, ()) =>
    if m ≤ 64 && n ≤ 64 then some (if n ≤ m then a &&& mask64 n else a, ()) else none
  | _, _, .ofBool n, (c, ()) =>
    if n ≤ 64 then some (c &&& mask64 n, ()) else none
  | _, _, .addc n, (a, b, c, ()) =>
    if n ≤ 64 then
      let (s, cy) := addcWord n a b c
      some (s, cy, ())
    else none
  | _, _, .subb n, (a, b, c, ()) =>
    if n ≤ 64 then
      let (d, bw) := subbWord n a b c
      some (d, bw, ())
    else none
  | _, _, .umulw n, (a, b, ()) =>
    if n ≤ 64 then some ((a * b) &&& mask64 n, umulHiWord n a b, ()) else none
  | _, _, .smulw n, (a, b, ()) =>
    if n ≤ 64 then some ((a * b) &&& mask64 n, smulHiWord n a b, ()) else none
  | _, _, .udiv n, (a, b, ()) =>
    if n ≤ 64 && b != 0 then some (a / b, ()) else none
  | _, _, .sdiv n, (a, b, ()) =>
    if n ≤ 64 && sdivWordOk n a b then some (sdivWord n a b, ()) else none
  | _, _, .urem n, (a, b, ()) =>
    if n ≤ 64 && b != 0 then some (a % b, ()) else none
  | _, _, .srem n, (a, b, ()) =>
    if n ≤ 64 && sdivWordOk n a b then some (sremWord n a b, ()) else none
  | _, _, .udiv0 n, (a, b, ()) =>
    if n ≤ 64 then some (if b == 0 then 0 else a / b, ()) else none
  | _, _, .sdiv0 n, (a, b, ()) =>
    if n ≤ 64 then some (if b == 0 then 0 else sdivWord n a b, ()) else none
  | _, _, .bitcast t u _, (a, ()) =>
    if t.wordSupported && u.wordSupported then some (a, ()) else none
  | _, _, .prefetch _, (_, ()) => some ()
  | _, _, _, _ => none

end LeanQbe.T.FastInterp
