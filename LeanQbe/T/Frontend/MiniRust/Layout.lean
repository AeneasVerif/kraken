/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ty
public import Kraken.ToBytes

/-!
# MiniRust Target Layouts, Types, Abstract Bytes & Little-Endian Codec (`MiniRust.Layout`)

AeneasBelt-compatible target specification, integer/aggregate type layout, abstract byte model
(`uninit` | `init UInt8`), and verified little-endian integer byte encoding/decoding
(`decodeInt_encodeInt`), parameterized by `PtrSize` (`p32` for RV32 Baochip-1x, `p64` for
x86-64/AArch64, little-endian).

Zero external dependencies (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

@[expose] public section

/-! ## 1. Pointer Size & Target Specification -/

/-- Target pointer width (`p32` for RV32 Baochip-1x, `p64` for x86-64/AArch64). -/
inductive PtrSize where
  | p32
  | p64
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace PtrSize

/-- Pointer size in bytes (`4` for `p32`, `8` for `p64`). -/
@[reducible] def bytes : PtrSize → Nat
  | .p32 => 4
  | .p64 => 8

/-- Pointer width in bits (`32` for `p32`, `64` for `p64`). -/
@[reducible] def bits : PtrSize → Nat
  | .p32 => 32
  | .p64 => 64

/-- Corresponding `LeanQbe.T.Ty` bitvector type for a pointer. -/
@[reducible] def toQbeTy (ps : PtrSize) : LeanQbe.T.Ty :=
  .bits ps.bits

end PtrSize

/-- MiniRust little-endian target specification parameterized by pointer size. -/
structure TargetSpec where
  ptrSize : PtrSize
  deriving DecidableEq, Repr, Inhabited

namespace TargetSpec

/-- Pointer size in bytes. -/
@[reducible] def ptrBytes (tgt : TargetSpec) : Nat := tgt.ptrSize.bytes

/-- Pointer width in bits. -/
@[reducible] def ptrBits (tgt : TargetSpec) : Nat := tgt.ptrSize.bits

/-- 32-bit little-endian target (e.g., RV32 Baochip-1x). -/
def rv32 : TargetSpec := ⟨.p32⟩

/-- 64-bit little-endian target (e.g., x86-64 / AArch64). -/
def x64 : TargetSpec := ⟨.p64⟩

end TargetSpec

/-! ## 2. Integer Types & Layout Primitives -/

/-- Integer signedness. -/
inductive Signedness where
  | unsigned
  | signed
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Fixed-width integer byte sizes (`8`, `16`, `32`, `64` bits). -/
inductive IntSize where
  | b8
  | b16
  | b32
  | b64
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace IntSize

/-- Byte size (`1`, `2`, `4`, or `8`). -/
@[reducible] def bytes : IntSize → Nat
  | .b8 => 1
  | .b16 => 2
  | .b32 => 4
  | .b64 => 8

/-- Bit width (`8`, `16`, `32`, or `64`). -/
@[reducible] def bits : IntSize → Nat
  | .b8 => 8
  | .b16 => 16
  | .b32 => 32
  | .b64 => 64

/-- Corresponding `LeanQbe.T.Ty` bitvector type. -/
@[reducible] def toQbeTy (s : IntSize) : LeanQbe.T.Ty :=
  .bits s.bits

end IntSize

/-- Concrete MiniRust integer type (`signedness`, `size`). -/
structure IntType where
  signedness : Signedness
  size : IntSize
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace IntType

/-- Whether the integer type is signed. -/
@[reducible] def isSigned (it : IntType) : Bool :=
  match it.signedness with
  | .unsigned => false
  | .signed => true

/-- Size in bytes. -/
@[reducible] def bytes (it : IntType) : Nat := it.size.bytes

/-- Width in bits. -/
@[reducible] def bits (it : IntType) : Nat := it.size.bits

/-- Corresponding `LeanQbe.T.Ty`. -/
@[reducible] def toQbeTy (it : IntType) : LeanQbe.T.Ty := it.size.toQbeTy

@[reducible] def u8 : IntType := ⟨.unsigned, .b8⟩
@[reducible] def u16 : IntType := ⟨.unsigned, .b16⟩
@[reducible] def u32 : IntType := ⟨.unsigned, .b32⟩
@[reducible] def u64 : IntType := ⟨.unsigned, .b64⟩
@[reducible] def i8 : IntType := ⟨.signed, .b8⟩
@[reducible] def i16 : IntType := ⟨.signed, .b16⟩
@[reducible] def i32 : IntType := ⟨.signed, .b32⟩
@[reducible] def i64 : IntType := ⟨.signed, .b64⟩

end IntType

/-- Memory layout descriptor (`size` and `align`, both in bytes). -/
structure Layout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Round `n` up to a multiple of `a` (no-op when `a ≤ 1`). -/
def alignUp (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

/-! ## 3. MiniRust Monomorphic Type Universe (`MrType`) -/

/-- Monomorphic MiniRust types (`int`, `bool`, untyped `ptr`, `tuple`, `array`, `enum`). -/
inductive MrType where
  | int (it : IntType)
  | bool
  | ptr
  | tuple (fields : List MrType)
  | array (elem : MrType) (count : Nat)
  | enum (tag : IntType) (variants : List (List MrType))
  deriving Repr, Inhabited

namespace MrType

/-- Zero-sized unit type `()`. -/
def unit : MrType := .tuple []

mutual
  /-- Structural boolean equality on `MrType`. -/
  def beq : MrType → MrType → Bool
    | .int a, .int b => a == b
    | .bool, .bool => true
    | .ptr, .ptr => true
    | .tuple fs1, .tuple fs2 => beqList fs1 fs2
    | .array e1 n1, .array e2 n2 => beq e1 e2 && (n1 == n2)
    | .enum t1 vs1, .enum t2 vs2 => (t1 == t2) && beqVariants vs1 vs2
    | _, _ => false

  /-- Structural boolean equality on `List MrType`. -/
  def beqList : List MrType → List MrType → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false

  /-- Structural boolean equality on enum variant field lists. -/
  def beqVariants : List (List MrType) → List (List MrType) → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqList x y && beqVariants xs ys
    | _, _ => false
end

instance : BEq MrType := ⟨MrType.beq⟩

mutual
  /-- Compute alignment in bytes for a `MrType` under target `tgt` (always `≥ 1`). -/
  def align (tgt : TargetSpec) : MrType → Nat
    | .int it => it.bytes
    | .bool => 1
    | .ptr => tgt.ptrBytes
    | .tuple fs => max 1 (alignList tgt fs)
    | .array elem _ => elem.align tgt
    | .enum tag vs => max tag.bytes (alignVariants tgt vs)

  /-- Maximum alignment across a list of field types (`1` for empty). -/
  def alignList (tgt : TargetSpec) : List MrType → Nat
    | [] => 1
    | t :: ts => max (t.align tgt) (alignList tgt ts)

  /-- Maximum alignment across enum variants. -/
  def alignVariants (tgt : TargetSpec) : List (List MrType) → Nat
    | [] => 1
    | v :: vs => max (alignList tgt v) (alignVariants tgt vs)
end

mutual
  /-- Compute size in bytes for a `MrType` under target `tgt`. -/
  def size (tgt : TargetSpec) : MrType → Nat
    | .int it => it.bytes
    | .bool => 1
    | .ptr => tgt.ptrBytes
    | .tuple fs => alignUp (sizeListCursor tgt 0 fs) (max 1 (alignList tgt fs))
    | .array elem count => alignUp (elem.size tgt) (elem.align tgt) * count
    | .enum tag vs =>
        let al := max tag.bytes (alignVariants tgt vs)
        alignUp (sizeVariantsEnd tgt tag.bytes vs) al

  /-- Running byte cursor across aligned tuple fields. -/
  def sizeListCursor (tgt : TargetSpec) (cursor : Nat) : List MrType → Nat
    | [] => cursor
    | t :: ts =>
        let off := alignUp cursor (t.align tgt)
        sizeListCursor tgt (off + t.size tgt) ts

  /-- Maximum end offset across enum variants starting after `tagSize` bytes. -/
  def sizeVariantsEnd (tgt : TargetSpec) (tagSize : Nat) : List (List MrType) → Nat
    | [] => tagSize
    | v :: vs =>
        let payOff := alignUp tagSize (alignList tgt v)
        let vEnd := sizeListCursor tgt payOff v
        max vEnd (sizeVariantsEnd tgt tagSize vs)
end

/-- Combined `Layout` (`size`, `align`) for a `MrType` under `tgt`. -/
def layout (tgt : TargetSpec) (t : MrType) : Layout :=
  ⟨t.size tgt, t.align tgt⟩

/-- Stride in bytes between consecutive elements of an array `[T; N]`. -/
def elemStride (tgt : TargetSpec) (t : MrType) : Nat :=
  alignUp (t.size tgt) (t.align tgt)

/-- Byte offset of field `idx` inside a tuple `fs` starting from byte cursor `cursor`. -/
def fieldOffsetFrom (tgt : TargetSpec) (cursor : Nat) : List MrType → Nat → Option Nat
  | [], _ => none
  | t :: _, 0 => some (alignUp cursor (t.align tgt))
  | t :: ts, k + 1 =>
      let off := alignUp cursor (t.align tgt)
      fieldOffsetFrom tgt (off + t.size tgt) ts k

/-- Byte offset of field `idx` inside a tuple `fs`. -/
def fieldOffset (tgt : TargetSpec) (fs : List MrType) (idx : Nat) : Option Nat :=
  fieldOffsetFrom tgt 0 fs idx

end MrType

/-! ## 4. Abstract MiniRust Bytes (`MrByte`) & Little-Endian Codec -/

/-- Abstract MiniRust byte: either uninitialized (`uninit`) or a concrete initialized byte.
Note: provenance / Stacked Borrows tags are intentionally elided to match AeneasBelt's
MiniRust foundation. -/
inductive MrByte where
  | uninit
  | init (val : UInt8)
  deriving DecidableEq, Repr, Inhabited

namespace MrByte

/-- Extract concrete `UInt8` if initialized, else `none` (reading uninit is UB). -/
def getInit? : MrByte → Option UInt8
  | .uninit => none
  | .init b => some b

end MrByte

/-- Encode a natural number `v` into `n` little-endian `UInt8` bytes. -/
def encodeNat : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: encodeNat n (v / 256)

/-- Decode a list of little-endian `UInt8` bytes into a natural number. -/
def decodeNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeNat bs

/-- Encode an integer bitvector of `IntSize` `sz` into little-endian `UInt8` bytes. -/
def encodeInt (sz : IntSize) (v : BitVec sz.bits) : List UInt8 :=
  encodeNat sz.bytes v.toNat

/-- Decode little-endian `UInt8` bytes into a `BitVec sz.bits` (requires `bs.length = sz.bytes`). -/
def decodeInt (sz : IntSize) (bs : List UInt8) : Option (BitVec sz.bits) :=
  if bs.length == sz.bytes then
    some (BitVec.ofNat sz.bits (decodeNat bs))
  else
    none

/-- Encode a `MrByte` list from initialized `UInt8` bytes. -/
def initBytes (bs : List UInt8) : List MrByte :=
  bs.map MrByte.init

/-- Extract initialized `UInt8` bytes from a `List MrByte` (`none` if any byte is `.uninit`). -/
def readInitBytes : List MrByte → Option (List UInt8)
  | [] => some []
  | .uninit :: _ => none
  | .init b :: bs => (readInitBytes bs).map (b :: ·)

end

/-! ## 5. Codec Roundtrip & Kraken Compatibility Proofs -/

public section

theorem encodeNat_length : ∀ (n v : Nat), (encodeNat n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (encodeNat_length n (v / 256))

theorem decodeNat_encodeNat : ∀ (n v : Nat), decodeNat (encodeNat n v) = v % 2 ^ (8 * n)
  | 0, v => by simp [encodeNat, decodeNat, Nat.mod_one]
  | n + 1, v => by
      dsimp only [encodeNat, decodeNat]
      rw [decodeNat_encodeNat n (v / 256)]
      have hbyte : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
        rw [UInt8.toNat_ofNat']
        exact Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))
      rw [hbyte]
      have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
      rw [hpow, Nat.mod_mul]

theorem encodeInt_length (sz : IntSize) (v : BitVec sz.bits) :
    (encodeInt sz v).length = sz.bytes :=
  encodeNat_length sz.bytes v.toNat

theorem IntSize.eight_mul_bytes (sz : IntSize) : 8 * sz.bytes = sz.bits := by
  cases sz <;> rfl

/-- Fundamental little-endian roundtrip theorem: decoding `encodeInt sz v` recovers `v`. -/
theorem decodeInt_encodeInt (sz : IntSize) (v : BitVec sz.bits) :
    decodeInt sz (encodeInt sz v) = some v := by
  unfold decodeInt encodeInt
  simp only [encodeNat_length, beq_self_eq_true, ↓reduceIte, decodeNat_encodeNat,
    sz.eight_mul_bytes]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt v.isLt

theorem readInitBytes_initBytes : ∀ (bs : List UInt8), readInitBytes (initBytes bs) = some bs
  | [] => rfl
  | b :: bs => by
      change (readInitBytes (initBytes bs)).map (b :: ·) = some (b :: bs)
      rw [readInitBytes_initBytes bs]
      rfl

/-- Compatibility between MiniRust's `decodeNat` and Kraken's `Int.ofBytes`. -/
theorem intOfBytes_eq_decodeNat : ∀ (bs : List UInt8), Int.ofBytes bs = (decodeNat bs : Int)
  | [] => rfl
  | b :: bs => by
      rw [Int.ofBytes_cons, intOfBytes_eq_decodeNat bs]
      dsimp only [decodeNat]
      omega

/-- Compatibility between MiniRust's `encodeNat` and Kraken's `Int.toBytes`. -/
theorem intToBytes_eq_encodeNat :
    ∀ (k : Nat) (z : Int) (v : Nat),
      z % (2 : Int) ^ (8 * k) = ((v % 2 ^ (8 * k) : Nat) : Int) →
      Int.toBytes k z = encodeNat k v
  | 0, _, _, _ => rfl
  | k + 1, z, v, hmod => by
      dsimp only [Int.toBytes, encodeNat, Int.take]
      have hpow : (2 : Int) ^ (8 * (k + 1)) = (2 : Int) ^ (8 * k) * 256 := by
        rw [show 8 * (k + 1) = 8 * k + 8 by omega, Int.pow_add]; rfl
      have hpowN : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
        rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
      have hhead : z % 256 = ((v % 256 : Nat) : Int) := by
        have h1 : (z % ((2 : Int) ^ (8 * k) * 256)) % 256 = z % 256 := by
          rw [Int.mul_comm, Int.emod_emod_of_dvd]
          exact ⟨(2 : Int) ^ (8 * k), rfl⟩
        have h2 : (((v % (2 ^ (8 * k) * 256) : Nat) : Int)) % 256 = ((v % 256 : Nat) : Int) := by
          have : (v % (2 ^ (8 * k) * 256)) % 256 = v % 256 := by
            rw [Nat.mul_comm, Nat.mod_mod_of_dvd _ ⟨2 ^ (8 * k), rfl⟩]
          omega
        rw [← h1, ← hpow, hmod, hpowN, h2]
      have hbyte : (z % (2 : Int) ^ 8).toNat.toUInt8 = UInt8.ofNat (v % 256) := by
        change (z % 256).toNat.toUInt8 = UInt8.ofNat (v % 256)
        rw [hhead]; rfl
      have htail : (z / 256) % (2 : Int) ^ (8 * k) = (((v / 256) % 2 ^ (8 * k) : Nat) : Int) := by
        have hz1 : z = ((2 : Int) ^ (8 * k) * 256) * (z / ((2 : Int) ^ (8 * k) * 256)) +
            z % ((2 : Int) ^ (8 * k) * 256) := (Int.mul_ediv_add_emod z _).symm
        have hzdiv : z / 256 =
            (2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256)) +
            (z % ((2 : Int) ^ (8 * k) * 256)) / 256 := by
          have hq := congrArg (· / 256) hz1
          have hmul : (2 : Int) ^ (8 * k) * 256 * (z / ((2 : Int) ^ (8 * k) * 256)) =
              256 * ((2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256))) := by
            rw [Int.mul_assoc, Int.mul_left_comm, ← Int.mul_assoc]
          rw [hmul, Int.mul_add_ediv_left _ _ (by omega : (256 : Int) ≠ 0)] at hq
          exact hq
        rw [hzdiv, Int.mul_add_emod_self_left, ← hpow, hmod, hpowN]
        have hdivN : v % (2 ^ (8 * k) * 256) / 256 = (v / 256) % 2 ^ (8 * k) := by
          rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
        have hcastDiv : ((v % (2 ^ (8 * k) * 256) : Nat) : Int) / (256 : Int) =
            (((v % (2 ^ (8 * k) * 256)) / 256 : Nat) : Int) := by omega
        rw [hcastDiv, hdivN]
        have hltN : (v / 256) % 2 ^ (8 * k) < 2 ^ (8 * k) :=
          Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hltI : (((v / 256) % 2 ^ (8 * k) : Nat) : Int) < (2 : Int) ^ (8 * k) := by
          have : ((2 ^ (8 * k) : Nat) : Int) = (2 : Int) ^ (8 * k) := Int.natCast_pow 2 (8 * k)
          omega
        exact Int.emod_eq_of_lt (by omega) hltI
      rw [hbyte, intToBytes_eq_encodeNat k (z / 256) (v / 256) htail]

/-- Specialization of `intToBytes_eq_encodeNat` for `BitVec.toInt` of any `IntSize`. -/
theorem intToBytes_bv_eq_encodeInt (sz : IntSize) (v : BitVec sz.bits) :
    Int.toBytes sz.bytes v.toInt = encodeInt sz v := by
  apply intToBytes_eq_encodeNat
  rw [sz.eight_mul_bytes]
  have h1 : v.toInt % (2 : Int) ^ sz.bits = ((v.toNat : Nat) : Int) := by
    have hpow : ((2 ^ sz.bits : Nat) : Int) = (2 : Int) ^ sz.bits := Int.natCast_pow 2 sz.bits
    have hpos : (0 : Int) < (2 : Int) ^ sz.bits := Int.pow_pos (by decide)
    have hmod := BitVec.toNat_ofInt (n := sz.bits) v.toInt
    rw [BitVec.ofInt_toInt, hpow] at hmod
    have hnn : 0 ≤ v.toInt % (2 : Int) ^ sz.bits := Int.emod_nonneg _ (by omega)
    omega
  rw [h1, Nat.mod_eq_of_lt v.isLt]

end

end LeanQbe.T.Frontend.MiniRust
