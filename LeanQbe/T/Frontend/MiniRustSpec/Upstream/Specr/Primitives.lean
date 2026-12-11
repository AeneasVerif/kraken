/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Specr.ITree

set_option autoImplicit false

namespace Specr

@[expose] public section

inductive Signedness where
  | Signed
  | Unsigned
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

export Signedness (Signed Unsigned)

inductive Mutability where
  | Mutable
  | Immutable
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

export Mutability (Mutable Immutable)

inductive Endianness where
  | LittleEndian
  | BigEndian
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

export Endianness (LittleEndian BigEndian)

/-- Wrapper type for names of any kind (`libspecr::Name`, serialized as `u32`). -/
structure Name where
  raw : UInt32
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord Name where compare a b := compare a.raw b.raw

namespace SpecInt

/-- Truncating integer division matching Rust `/` on `Int`. -/
@[inline] def tdiv (a b : Int) : Int := Int.tdiv a b

/-- Truncating integer remainder matching Rust `%` on `Int`. -/
@[inline] def tmod (a b : Int) : Int := Int.tmod a b

/-- Checked division returning `none` when `b == 0`. -/
@[inline] def checkedDiv (a b : Int) : Option Int :=
  if b == 0 then none else some (Int.tdiv a b)

/-- Euclidean quotient matching `libspecr::Int::div_euclid`. -/
@[inline] def divEuclid (a b : Int) : Int := Int.ediv a b

/-- Euclidean remainder matching `libspecr::Int::rem_euclid`. -/
@[inline] def remEuclid (a b : Int) : Int := Int.emod a b

/-- Absolute value returning mathematical `Int`. -/
@[inline] def abs (a : Int) : Int := Int.ofNat a.natAbs

/-- Division rounding toward `+∞`, matching `num_integer::Integer::div_ceil` /
`libspecr::Int::div_ceil`. -/
def divCeil (a b : Int) : Int :=
  let q := Int.tdiv a b
  let r := Int.tmod a b
  if r != 0 && ((a > 0) == (b > 0)) then q + 1 else q

/-- `libspecr::Int::next_multiple_of` (panics if `b == 0`). -/
def nextMultipleOfM (a b : Int) : ITree PanicSig Int := do
  assertM (b != 0) "next_multiple_of: divisor is zero"
  return divCeil a b * b

/-- Pure `next_multiple_of` for non-zero divisor (returns `0` if `b == 0`). -/
def nextMultipleOf (a b : Int) : Int :=
  if b == 0 then 0 else divCeil a b * b

/-- Integer exponentiation matching `libspecr::Int::pow` (panics if `exp` does not fit in `u32`). -/
def powM (base exp : Int) : ITree PanicSig Int := do
  assertM (0 ≤ exp && exp < (2 ^ 32 : Int)) "Int.pow: exponent out of range of u32"
  return base ^ exp.toNat

/-- Pure `Nat` power of an `Int`. -/
@[inline] def powNat (base : Int) (exp : Nat) : Int := base ^ exp

/-- Returns `true` iff `a` is a positive power of two. -/
def isPowerOfTwo (a : Int) : Bool :=
  if a ≤ 0 then false
  else
    let n := a.toNat
    n > 0 && (n &&& (n - 1)) == 0

def nextPow2Nat (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else
    let k := (n - 1).log2 + 1
    2 ^ k

/-- Smallest power of two `≥ a` (returns `1` for non-positive inputs, matching `libspecr`). -/
def nextPowerOfTwo (a : Int) : Int :=
  if a ≤ 0 then 1 else Int.ofNat (nextPow2Nat a.toNat)

def trailingZerosNat : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 == 1 then 0
    else 1 + trailingZerosNat ((n + 1) / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

/-- Count of trailing zero bits, or `none` if `a == 0`. -/
def trailingZeros (a : Int) : Option Int :=
  if a == 0 then none
  else some (Int.ofNat (trailingZerosNat a.natAbs))

def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

/-- Two's-complement bitwise NOT on unbounded `Int` (`~x = -x - 1`). -/
@[inline] def bitNot (a : Int) : Int := -a - 1

/-- Two's-complement bitwise AND matching `num_bigint::BigInt::bitand`. -/
def bitAnd (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.land (Int.emod a m).toNat (Int.emod b m).toNat
  if a < 0 && b < 0 then Int.ofNat lo - m else Int.ofNat lo

/-- Two's-complement bitwise OR matching `num_bigint::BigInt::bitor`. -/
def bitOr (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.lor (Int.emod a m).toNat (Int.emod b m).toNat
  if a < 0 || b < 0 then Int.ofNat lo - m else Int.ofNat lo

/-- Two's-complement bitwise XOR matching `num_bigint::BigInt::bitxor`. -/
def bitXor (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.xor (Int.emod a m).toNat (Int.emod b m).toNat
  if (a < 0) != (b < 0) then Int.ofNat lo - m else Int.ofNat lo

/-- Two's-complement shift left matching `libspecr::Int::shl`. -/
def shlM (a b : Int) : ITree PanicSig Int := do
  assertM (0 ≤ b && b < (2 ^ 128 : Int)) "Int.shl: negative or too large shift"
  return a * (2 ^ b.toNat : Int)

/-- Pure non-negative shift left. -/
@[inline] def shlNat (a : Int) (b : Nat) : Int :=
  a * (2 ^ b : Int)

/-- Two's-complement arithmetic shift right matching `libspecr::Int::shr`
(floor division by `2^b`). -/
def shrM (a b : Int) : ITree PanicSig Int := do
  assertM (0 ≤ b && b < (2 ^ 128 : Int)) "Int.shr: negative or too large shift"
  return Int.fdiv a (2 ^ b.toNat : Int)

/-- Pure non-negative arithmetic shift right. -/
@[inline] def shrNat (a : Int) (b : Nat) : Int :=
  Int.fdiv a (2 ^ b : Int)

@[inline] def tryToU8 (a : Int) : Option UInt8 :=
  if 0 ≤ a && a < 256 then some (UInt8.ofNat a.toNat) else none

@[inline] def tryToNat (a : Int) : Option Nat :=
  if 0 ≤ a then some a.toNat else none

end SpecInt

/-- Non-negative number of bytes (`libspecr::Size`, without proof fields). -/
structure Size where
  raw : Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord Size where compare a b := compare a.raw b.raw

/-- Alignment in bytes as a power of two `2^log2` (`libspecr::Align`, without proof fields). -/
structure Align where
  log2 : Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord Align where compare a b := compare a.log2 b.log2

instance : LT Size := ⟨fun a b => a.raw < b.raw⟩
instance : LE Size := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : Size) : Decidable (a < b) := inferInstanceAs (Decidable (a.raw < b.raw))
instance (a b : Size) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.raw ≤ b.raw))
instance : Min Size := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max Size := ⟨fun a b => if a ≤ b then b else a⟩

instance : LT Align := ⟨fun a b => a.log2 < b.log2⟩
instance : LE Align := ⟨fun a b => a.log2 ≤ b.log2⟩
instance (a b : Align) : Decidable (a < b) := inferInstanceAs (Decidable (a.log2 < b.log2))
instance (a b : Align) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.log2 ≤ b.log2))
instance : Min Align := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max Align := ⟨fun a b => if a ≤ b then b else a⟩

namespace Align

def ONE : Align := ⟨0⟩

@[inline] def bytesNat (a : Align) : Nat := 2 ^ a.log2
@[inline] def bytes (a : Align) : Int := Int.ofNat a.bytesNat

def fromBytes (bytes : Int) : Option Align :=
  if SpecInt.isPowerOfTwo bytes then
    some ⟨bytes.toNat.log2⟩
  else
    none

def fromBytesConst (bytes : Nat) : Option Align :=
  if bytes > 0 && (bytes &&& (bytes - 1)) == 0 then
    some ⟨bytes.log2⟩
  else
    none

def fromBits (bits : Int) : Option Align :=
  if bits < 0 || SpecInt.tmod bits 8 != 0 then none
  else fromBytes (SpecInt.tdiv bits 8)

def fromBitsConst (bits : Nat) : Option Align :=
  if bits % 8 != 0 then none
  else fromBytesConst (bits / 8)

def maxForOffset (offset : Size) : Option Align :=
  match SpecInt.trailingZeros (Int.ofNat offset.raw) with
  | none => none
  | some tz => some ⟨tz.toNat⟩

def restrictForOffset (self : Align) (offset : Size) : Align :=
  match maxForOffset offset with
  | some a => min a self
  | none => self

@[inline] def isAligned (self : Align) (addr : Int) : Bool :=
  Int.emod addr self.bytes == 0

end Align

namespace Size

def ZERO : Size := ⟨0⟩

def fromBytes (bytes : Int) : Option Size :=
  if bytes < 0 then none else some ⟨bytes.toNat⟩

@[inline] def fromBytesConst (bytes : Nat) : Size := ⟨bytes⟩

def fromBits (bits : Int) : Option Size :=
  if bits < 0 || SpecInt.tmod bits 8 != 0 then none
  else some ⟨(SpecInt.tdiv bits 8).toNat⟩

def fromBitsConst (bits : Nat) : Option Size :=
  if bits % 8 != 0 then none
  else some ⟨bits / 8⟩

@[inline] def bytesNat (s : Size) : Nat := s.raw
@[inline] def bytes (s : Size) : Int := Int.ofNat s.raw
@[inline] def bits (s : Size) : Int := Int.ofNat (s.raw * 8)
@[inline] def isZero (s : Size) : Bool := s.raw == 0

def alignTo (s : Size) (a : Align) : Size :=
  let ab := a.bytesNat
  ⟨((s.raw + ab - 1) / ab) * ab⟩

def mulM (s : Size) (rhs : Int) : ITree PanicSig Size :=
  Size.fromBytes (s.bytes * rhs) |>.unwrapM "Size.mul: negative size"

@[inline] def mulNat (s : Size) (rhs : Nat) : Size :=
  ⟨s.raw * rhs⟩

instance : HAdd Size Size Size where
  hAdd a b := ⟨a.raw + b.raw⟩

end Size

namespace SpecInt

/-- Pure `bring_in_bounds` (requires nonzero `size`; returns `0` if `size.isZero`). -/
def bringInBounds (x : Int) (signed : Signedness) (size : Size) : Int :=
  if size.isZero then 0
  else
    let m : Int := Int.ofNat (2 ^ (size.raw * 8))
    let rem := Int.emod x m
    match signed with
    | .Unsigned => rem
    | .Signed =>
      let half : Int := Int.ofNat (2 ^ (size.raw * 8 - 1))
      if rem >= half then rem - m else rem

/-- Monadic `bring_in_bounds` matching `libspecr` panic on `size == 0`. -/
def bringInBoundsM (x : Int) (signed : Signedness) (size : Size) : ITree PanicSig Int := do
  assertM (!size.isZero) "Int::bring_in_bounds received invalid size zero!"
  return bringInBounds x signed size

/-- Pure `in_bounds` usable inside `pick` predicates and `Target.validSize`. -/
def inBounds (x : Int) (signed : Signedness) (size : Size) : Bool :=
  !size.isZero && x == bringInBounds x signed size

end SpecInt

namespace Endianness

/-- Decode two's-complement or unsigned bytes according to endianness
(`libspecr::Endianness::decode`). -/
def decode (self : Endianness) (signed : Signedness) (bytes : List UInt8) :
    ITree PanicSig Int := do
  let ordered := match self with
    | .LittleEndian => bytes.reverse
    | .BigEndian => bytes
  let first ← ordered.head?.unwrapM "Endianness.decode: empty byte list"
  let init : Int := match signed with
    | .Signed =>
      let n := first.toNat
      if n >= 128 then Int.ofNat n - 256 else Int.ofNat n
    | .Unsigned => Int.ofNat first.toNat
  return ordered.tail.foldl (fun acc b => acc * 256 + Int.ofNat b.toNat) init

/-- Encode an integer to bytes according to endianness (`libspecr::Endianness::encode`). -/
def encode (self : Endianness) (signed : Signedness) (size : Size) (x : Int) :
    Option (List UInt8) :=
  if !SpecInt.inBounds x signed size then
    none
  else
    let m : Int := Int.ofNat (2 ^ (size.raw * 8))
    let x' := if x < 0 then x + m else x
    let nBytes := size.raw
    -- Extract bytes from most-significant (`j = nBytes - 1`) down to `0` matching BigEndian order
    let beBytes := (List.range nBytes).reverse.map fun j =>
      let byteNat := (SpecInt.shrNat x' (j * 8) |> fun v => Int.emod v 256).toNat
      UInt8.ofNat byteNat
    some (match self with
      | .LittleEndian => beBytes.reverse
      | .BigEndian => beBytes)

end Endianness

end

public section

-- Unit tests ported from `libspecr/src/int/func.rs`, `size.rs`, `align.rs`, and `endianness.rs`
private example : (SpecInt.divEuclid 7 4 == 1) = true := by decide
private example : (SpecInt.divEuclid (-7) 4 == -2) = true := by decide
private example : (SpecInt.divEuclid 7 (-4) == -1) = true := by decide
private example : (SpecInt.divEuclid (-7) (-4) == 2) = true := by decide

private example : (SpecInt.remEuclid 7 4 == 3) = true := by decide
private example : (SpecInt.remEuclid (-7) 4 == 1) = true := by decide
private example : (SpecInt.remEuclid 7 (-4) == 3) = true := by decide
private example : (SpecInt.remEuclid (-7) (-4) == 1) = true := by decide

private example : (SpecInt.nextMultipleOf 16 8 == 16) = true := by decide
private example : (SpecInt.nextMultipleOf 23 8 == 24) = true := by decide
private example : (SpecInt.nextMultipleOf 16 (-8) == 16) = true := by decide
private example : (SpecInt.nextMultipleOf 23 (-8) == 16) = true := by decide
private example : (SpecInt.nextMultipleOf (-16) 8 == -16) = true := by decide
private example : (SpecInt.nextMultipleOf (-23) 8 == -16) = true := by decide
private example : (SpecInt.nextMultipleOf (-16) (-8) == -16) = true := by decide
private example : (SpecInt.nextMultipleOf (-23) (-8) == -24) = true := by decide

private example : (SpecInt.bitAnd (-5) 3 == 3) = true := by decide
private example : (SpecInt.bitOr (-5) 3 == -5) = true := by decide
private example : (SpecInt.bitXor (-5) 3 == -8) = true := by decide
private example : (SpecInt.bitAnd (-5) (-3) == -7) = true := by decide
private example : (SpecInt.bitXor (-5) (-3) == 6) = true := by decide
private example : (SpecInt.shrNat (-1) 1 == -1) = true := by decide
private example : (SpecInt.shrNat (-2) 1 == -1) = true := by decide
private example : (SpecInt.shrNat (-3) 1 == -2) = true := by decide
private example : (SpecInt.shrNat (-4) 1 == -2) = true := by decide

private example :
    ((Size.fromBytesConst 0).alignTo (Align.fromBytesConst 16 |>.get!) ==
      Size.fromBytesConst 0) = true := by decide
private example :
    ((Size.fromBytesConst 1).alignTo (Align.fromBytesConst 4 |>.get!) ==
      Size.fromBytesConst 4) = true := by decide
private example :
    ((Size.fromBytesConst 4).alignTo (Align.fromBytesConst 4 |>.get!) ==
      Size.fromBytesConst 4) = true := by decide
private example :
    ((Size.fromBytesConst 7489).alignTo (Align.fromBytesConst 1 |>.get!) ==
      Size.fromBytesConst 7489) = true := by decide

private example : (Align.fromBytes 1 |>.isSome) = true := by decide
private example : (Align.fromBytes 8 |>.isSome) = true := by decide
private example : (!(Align.fromBytes 6 |>.isSome)) = true := by decide
private example : (!(Align.fromBytes 0 |>.isSome)) = true := by decide
private example : ((Align.fromBytes 8 |>.get!).bytes == 8) = true := by decide

private example :
    (let s4 := Size.fromBytesConst 4
     let bytes := Endianness.LittleEndian.encode .Signed s4 (-1024) |>.get!
     runPanic (Endianness.LittleEndian.decode .Signed bytes) == .ok (-1024)) = true := by decide

private example :
    (let s4 := Size.fromBytesConst 4
     let bytes := Endianness.BigEndian.encode .Signed s4 (-2147483648) |>.get!
     runPanic (Endianness.BigEndian.decode .Signed bytes) == .ok (-2147483648)) = true := by decide

private example :
    (let s4 := Size.fromBytesConst 4
     (Endianness.LittleEndian.encode .Unsigned s4 (2^32 - 1)).isSome &&
     (Endianness.LittleEndian.encode .Unsigned s4 (2^32)).isNone &&
     (Endianness.LittleEndian.encode .Unsigned s4 (-1)).isNone) = true := by decide

end

end Specr
