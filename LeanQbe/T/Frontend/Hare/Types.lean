/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ty

/-!
# Core Hare Types, Values, ABI Layout, and FNV-1a Type IDs (`Hare.Types`)

Upstream-specification-faithful (`harelang.org/specification.html` §6.6) core type universe,
denotational value domains, LP64 memory layout, FNV-1a 32-bit Type IDs, and tagged-union
error-partitioning witnesses for Hare Core PHOAS.

## Modeled Types
- All Hare integer types (`u8`, `u16`, `u32`, `u64`, `uint`, `size`, `uintptr`,
  `i8`, `i16`, `i32`, `i64`, `int`) preserving nominal distinction (`int ≠ i32`,
  `uint ≠ u32`, `size ≠ u64`, `uintptr ≠ u64`) for tagged-union Type IDs.
- `bool`, `rune` (valid Unicode scalar invariant: `≤ 0x10FFFF` and non-surrogate
  `∉ [0xD800, 0xDFFF]`), `void`, `done` (distinct iterator sentinel), `never` (uninhabited
  bottom type), `null` (singleton null pointer value).
- Non-nullable pointers `*T` (`NonNullPtr`, `addr ≠ 0#64` invariant) and nullable pointers
  `nullable *T` (`Option NonNullPtr`).
- Slices `[]T` (`{ data, len, cap }`, 24-byte LP64 descriptor).
- Distinct error types `!T` (`.err`) and nominal aliases `type Name = T` (`.alias`).
- Tuples `(T₁, T₂, ...)`, structs (`@packed` and default LP64 aligned), and tagged unions
  `(T₁ | T₂ | ...)` with FNV-1a 32-bit Type IDs.

## Explicitly Deferred Types (Out of Scope for Initial Core)
- Floating point (`f32`, `f64`): awaiting dual-arch backend & `FastInterp` FP support.
- Stack fixed/unbounded arrays (`[N]T`, `[*]T`) and addressable stack locals `&local`:
  awaiting `exp/stack-alloca`.
- Function pointers (`*fn(...)`): awaiting `exp/indirect-call-and-cpp-objects`.
- UTF-8 `str` literals & `.rodata` const tables: awaiting `feat/rodata-wordloop-boringssl`.
- Incomplete `opaque` (only valid behind pointers), untagged `union`, `@offset`,
  `@threadlocal`, and optional C-ABI variadics (`valist`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

open LeanQbe.T (Member Tup)

/-! ## 1. Integer Types (`IntTy`) -/

/-- All concrete Hare integer types, preserving nominal distinctions (`int ≠ i32`,
`uint ≠ u32`, `size ≠ u64`, `uintptr ≠ u64`) required for Type IDs (§6.6.15). -/
inductive IntTy where
  | u8
  | u16
  | u32
  | u64
  | uint
  | size
  | uintptr
  | i8
  | i16
  | i32
  | i64
  | int
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace IntTy

/-- Bit width of a Hare integer type on LP64 targets (`x86_64` / `aarch64`). -/
@[reducible] def width : IntTy → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .uint | .i32 | .int => 32
  | .u64 | .size | .uintptr | .i64 => 64

/-- Whether the integer type uses signed two's-complement interpretation. -/
@[reducible] def isSigned : IntTy → Bool
  | .u8 | .u16 | .u32 | .u64 | .uint | .size | .uintptr => false
  | .i8 | .i16 | .i32 | .i64 | .int => true

/-- Size in bytes (`width / 8`). -/
@[reducible] def bytes (it : IntTy) : Nat := it.width / 8

/-- Alignment in bytes on LP64 targets (equal to `bytes`). -/
@[reducible] def align (it : IntTy) : Nat := it.bytes

/-- Corresponding `LeanQbe.T.Ty` bitvector type. -/
@[reducible] def toQbeTy (it : IntTy) : LeanQbe.T.Ty := .bits it.width

/-- Exact minimum representable mathematical integer. -/
def minInt (it : IntTy) : Int :=
  if it.isSigned then -(2 ^ (it.width - 1) : Int) else 0

/-- Exact maximum representable mathematical integer. -/
def maxInt (it : IntTy) : Int :=
  if it.isSigned then (2 ^ (it.width - 1) : Int) - 1 else (2 ^ it.width : Int) - 1

/-- Canonical type tag string used in FNV-1a Type ID hashing. -/
def tagName : IntTy → String
  | .u8 => "u8"
  | .u16 => "u16"
  | .u32 => "u32"
  | .u64 => "u64"
  | .uint => "uint"
  | .size => "size"
  | .uintptr => "uintptr"
  | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .i64 => "i64"
  | .int => "int"

end IntTy

/-! ## 2. Refined Scalar & Descriptor Values (`RuneVal`, `NonNullPtr`, `SliceVal`) -/

/-- Valid Unicode scalar value predicate: `0 ≤ c ≤ 0x10FFFF` and not a UTF-16 surrogate
code point (`0xD800..0xDFFF`). -/
def isUnicodeScalar (x : BitVec 32) : Bool :=
  x.toNat ≤ 0x10FFFF && !(0xD800 ≤ x.toNat && x.toNat ≤ 0xDFFF)

/-- Value of Hare's `rune` type (§6.6.9): a 32-bit Unicode scalar value. -/
structure RuneVal where
  bits : BitVec 32
  valid : isUnicodeScalar bits = true
  deriving DecidableEq, Repr

instance : Inhabited RuneVal := ⟨⟨0#32, rfl⟩⟩

/-- Value of Hare's non-nullable pointer `*T` (§6.6.12): guaranteed `addr ≠ 0#64`. -/
structure NonNullPtr where
  addr : BitVec 64
  ne_zero : addr ≠ 0#64
  deriving DecidableEq, Repr

instance : Inhabited NonNullPtr := ⟨⟨1#64, by decide⟩⟩

/-- Raw 64-bit address of a `nullable *T` value (`none ↦ 0#64`, `some p ↦ p.addr`). -/
def nullablePtrAddr : Option NonNullPtr → BitVec 64
  | none => 0#64
  | some p => p.addr

/-- Reconstruct a `nullable *T` value from a raw 64-bit address. -/
def nullablePtrOfAddr (a : BitVec 64) : Option NonNullPtr :=
  if h : a = 0#64 then none else some ⟨a, h⟩

/-- Value of Hare's slice descriptor `[]T` (§6.6.12 / LP64 24-byte ABI:
`struct { data: nullable *T @ 0, len: size @ 8, cap: size @ 16 }`). -/
structure SliceVal where
  data : Option NonNullPtr
  len : BitVec 64
  cap : BitVec 64
  deriving DecidableEq, Repr

namespace SliceVal

/-- The canonical empty slice `[]` (`data = null, len = 0, cap = 0`). -/
def empty : SliceVal := ⟨none, 0#64, 0#64⟩

/-- Construct a non-empty or buffer-backed slice descriptor. -/
def ofPtr (p : NonNullPtr) (len cap : BitVec 64) : SliceVal := ⟨some p, len, cap⟩

/-- Raw 64-bit address of the `data` field (`0#64` for `null`). -/
def dataAddr (s : SliceVal) : BitVec 64 := nullablePtrAddr s.data

/-- Well-formedness invariant on a Hare slice descriptor: `len ≤ cap` and any non-empty
slice carries a non-null backing pointer. -/
def Wf (s : SliceVal) : Prop :=
  s.len.toNat ≤ s.cap.toNat ∧ (0 < s.len.toNat → s.data.isSome = true)

end SliceVal

instance : Inhabited SliceVal := ⟨SliceVal.empty⟩

/-! ## 3. Core Hare Type Universe (`HareTy`) -/

/-- Core Hare type universe. -/
inductive HareTy where
  | int (it : IntTy)
  | bool
  | rune
  | void
  | done
  | never
  | null
  | ptr (elem : HareTy)
  | nullablePtr (elem : HareTy)
  | slice (elem : HareTy)
  | err (payload : HareTy)
  | alias (name : String) (underlying : HareTy)
  | tuple (elems : List HareTy)
  | struct (name : String) (packed : Bool) (fields : List (String × HareTy))
  | tagged (members : List HareTy)

/-- Named struct field list. -/
abbrev StructFields := List (String × HareTy)

/-- Function signature `(paramTypes, returnType)`. -/
abbrev FnSig := List HareTy × HareTy

/-! ### Convenient Type Abbreviations -/

abbrev HareTy.u8 : HareTy := .int .u8
abbrev HareTy.u16 : HareTy := .int .u16
abbrev HareTy.u32 : HareTy := .int .u32
abbrev HareTy.u64 : HareTy := .int .u64
abbrev HareTy.uint : HareTy := .int .uint
abbrev HareTy.size : HareTy := .int .size
abbrev HareTy.uintptr : HareTy := .int .uintptr
abbrev HareTy.i8 : HareTy := .int .i8
abbrev HareTy.i16 : HareTy := .int .i16
abbrev HareTy.i32 : HareTy := .int .i32
abbrev HareTy.i64 : HareTy := .int .i64
abbrev HareTy.int_ : HareTy := .int .int

/-! ### Decidable Equality and `BEq` on `HareTy` -/

mutual
  /-- Structural boolean equality on `HareTy`. -/
  def HareTy.beq : HareTy → HareTy → Bool
    | .int a, .int b => a == b
    | .bool, .bool => true
    | .rune, .rune => true
    | .void, .void => true
    | .done, .done => true
    | .never, .never => true
    | .null, .null => true
    | .ptr a, .ptr b => HareTy.beq a b
    | .nullablePtr a, .nullablePtr b => HareTy.beq a b
    | .slice a, .slice b => HareTy.beq a b
    | .err a, .err b => HareTy.beq a b
    | .alias n1 u1, .alias n2 u2 => (n1 == n2) && HareTy.beq u1 u2
    | .tuple ts1, .tuple ts2 => HareTy.beqList ts1 ts2
    | .struct n1 p1 fs1, .struct n2 p2 fs2 =>
        (n1 == n2) && (p1 == p2) && HareTy.beqFields fs1 fs2
    | .tagged ms1, .tagged ms2 => HareTy.beqList ms1 ms2
    | _, _ => false

  /-- Structural boolean equality on `List HareTy`. -/
  def HareTy.beqList : List HareTy → List HareTy → Bool
    | [], [] => true
    | t1 :: r1, t2 :: r2 => HareTy.beq t1 t2 && HareTy.beqList r1 r2
    | _, _ => false

  /-- Structural boolean equality on `StructFields`. -/
  def HareTy.beqFields : StructFields → StructFields → Bool
    | [], [] => true
    | (n1, t1) :: r1, (n2, t2) :: r2 =>
        (n1 == n2) && HareTy.beq t1 t2 && HareTy.beqFields r1 r2
    | _, _ => false
end

instance : BEq HareTy := ⟨HareTy.beq⟩

mutual
  /-- Decidable equality on `HareTy`. -/
  def HareTy.decEq : (a b : HareTy) → Decidable (a = b)
    | .int a, .int b =>
        if h : a = b then isTrue (h ▸ rfl)
        else isFalse (fun heq => by cases heq; exact h rfl)
    | .bool, .bool => isTrue rfl
    | .rune, .rune => isTrue rfl
    | .void, .void => isTrue rfl
    | .done, .done => isTrue rfl
    | .never, .never => isTrue rfl
    | .null, .null => isTrue rfl
    | .ptr a, .ptr b =>
        match HareTy.decEq a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .nullablePtr a, .nullablePtr b =>
        match HareTy.decEq a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .slice a, .slice b =>
        match HareTy.decEq a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .err a, .err b =>
        match HareTy.decEq a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .alias n1 u1, .alias n2 u2 =>
        match _root_.decEq n1 n2, HareTy.decEq u1 u2 with
        | isTrue hn, isTrue hu => isTrue (by subst hn; subst hu; rfl)
        | isFalse hn, _ => isFalse (fun h => by cases h; exact hn rfl)
        | _, isFalse hu => isFalse (fun h => by cases h; exact hu rfl)
    | .tuple ts1, .tuple ts2 =>
        match HareTy.decEqList ts1 ts2 with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .struct n1 p1 fs1, .struct n2 p2 fs2 =>
        match _root_.decEq n1 n2, _root_.decEq p1 p2, HareTy.decEqFields fs1 fs2 with
        | isTrue hn, isTrue hp, isTrue hfs =>
            isTrue (by subst hn; subst hp; subst hfs; rfl)
        | isFalse hn, _, _ => isFalse (fun h => by cases h; exact hn rfl)
        | _, isFalse hp, _ => isFalse (fun h => by cases h; exact hp rfl)
        | _, _, isFalse hfs => isFalse (fun h => by cases h; exact hfs rfl)
    | .tagged ms1, .tagged ms2 =>
        match HareTy.decEqList ms1 ms2 with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .int _, .bool | .int _, .rune | .int _, .void | .int _, .done | .int _, .never
    | .int _, .null | .int _, .ptr _ | .int _, .nullablePtr _ | .int _, .slice _
    | .int _, .err _ | .int _, .alias _ _ | .int _, .tuple _ | .int _, .struct _ _ _
    | .int _, .tagged _
    | .bool, .int _ | .bool, .rune | .bool, .void | .bool, .done | .bool, .never
    | .bool, .null | .bool, .ptr _ | .bool, .nullablePtr _ | .bool, .slice _
    | .bool, .err _ | .bool, .alias _ _ | .bool, .tuple _ | .bool, .struct _ _ _
    | .bool, .tagged _
    | .rune, .int _ | .rune, .bool | .rune, .void | .rune, .done | .rune, .never
    | .rune, .null | .rune, .ptr _ | .rune, .nullablePtr _ | .rune, .slice _
    | .rune, .err _ | .rune, .alias _ _ | .rune, .tuple _ | .rune, .struct _ _ _
    | .rune, .tagged _
    | .void, .int _ | .void, .bool | .void, .rune | .void, .done | .void, .never
    | .void, .null | .void, .ptr _ | .void, .nullablePtr _ | .void, .slice _
    | .void, .err _ | .void, .alias _ _ | .void, .tuple _ | .void, .struct _ _ _
    | .void, .tagged _
    | .done, .int _ | .done, .bool | .done, .rune | .done, .void | .done, .never
    | .done, .null | .done, .ptr _ | .done, .nullablePtr _ | .done, .slice _
    | .done, .err _ | .done, .alias _ _ | .done, .tuple _ | .done, .struct _ _ _
    | .done, .tagged _
    | .never, .int _ | .never, .bool | .never, .rune | .never, .void | .never, .done
    | .never, .null | .never, .ptr _ | .never, .nullablePtr _ | .never, .slice _
    | .never, .err _ | .never, .alias _ _ | .never, .tuple _ | .never, .struct _ _ _
    | .never, .tagged _
    | .null, .int _ | .null, .bool | .null, .rune | .null, .void | .null, .done
    | .null, .never | .null, .ptr _ | .null, .nullablePtr _ | .null, .slice _
    | .null, .err _ | .null, .alias _ _ | .null, .tuple _ | .null, .struct _ _ _
    | .null, .tagged _
    | .ptr _, .int _ | .ptr _, .bool | .ptr _, .rune | .ptr _, .void | .ptr _, .done
    | .ptr _, .never | .ptr _, .null | .ptr _, .nullablePtr _ | .ptr _, .slice _
    | .ptr _, .err _ | .ptr _, .alias _ _ | .ptr _, .tuple _ | .ptr _, .struct _ _ _
    | .ptr _, .tagged _
    | .nullablePtr _, .int _ | .nullablePtr _, .bool | .nullablePtr _, .rune
    | .nullablePtr _, .void | .nullablePtr _, .done | .nullablePtr _, .never
    | .nullablePtr _, .null | .nullablePtr _, .ptr _ | .nullablePtr _, .slice _
    | .nullablePtr _, .err _ | .nullablePtr _, .alias _ _ | .nullablePtr _, .tuple _
    | .nullablePtr _, .struct _ _ _ | .nullablePtr _, .tagged _
    | .slice _, .int _ | .slice _, .bool | .slice _, .rune | .slice _, .void
    | .slice _, .done | .slice _, .never | .slice _, .null | .slice _, .ptr _
    | .slice _, .nullablePtr _ | .slice _, .err _ | .slice _, .alias _ _
    | .slice _, .tuple _ | .slice _, .struct _ _ _ | .slice _, .tagged _
    | .err _, .int _ | .err _, .bool | .err _, .rune | .err _, .void | .err _, .done
    | .err _, .never | .err _, .null | .err _, .ptr _ | .err _, .nullablePtr _
    | .err _, .slice _ | .err _, .alias _ _ | .err _, .tuple _ | .err _, .struct _ _ _
    | .err _, .tagged _
    | .alias _ _, .int _ | .alias _ _, .bool | .alias _ _, .rune | .alias _ _, .void
    | .alias _ _, .done | .alias _ _, .never | .alias _ _, .null | .alias _ _, .ptr _
    | .alias _ _, .nullablePtr _ | .alias _ _, .slice _ | .alias _ _, .err _
    | .alias _ _, .tuple _ | .alias _ _, .struct _ _ _ | .alias _ _, .tagged _
    | .tuple _, .int _ | .tuple _, .bool | .tuple _, .rune | .tuple _, .void
    | .tuple _, .done | .tuple _, .never | .tuple _, .null | .tuple _, .ptr _
    | .tuple _, .nullablePtr _ | .tuple _, .slice _ | .tuple _, .err _
    | .tuple _, .alias _ _ | .tuple _, .struct _ _ _ | .tuple _, .tagged _
    | .struct _ _ _, .int _ | .struct _ _ _, .bool | .struct _ _ _, .rune
    | .struct _ _ _, .void | .struct _ _ _, .done | .struct _ _ _, .never
    | .struct _ _ _, .null | .struct _ _ _, .ptr _ | .struct _ _ _, .nullablePtr _
    | .struct _ _ _, .slice _ | .struct _ _ _, .err _ | .struct _ _ _, .alias _ _
    | .struct _ _ _, .tuple _ | .struct _ _ _, .tagged _
    | .tagged _, .int _ | .tagged _, .bool | .tagged _, .rune | .tagged _, .void
    | .tagged _, .done | .tagged _, .never | .tagged _, .null | .tagged _, .ptr _
    | .tagged _, .nullablePtr _ | .tagged _, .slice _ | .tagged _, .err _
    | .tagged _, .alias _ _ | .tagged _, .tuple _ | .tagged _, .struct _ _ _ =>
        isFalse (fun h => by cases h)

  /-- Decidable equality on `List HareTy`. -/
  def HareTy.decEqList : (a b : List HareTy) → Decidable (a = b)
    | [], [] => isTrue rfl
    | t1 :: r1, t2 :: r2 =>
        match HareTy.decEq t1 t2, HareTy.decEqList r1 r2 with
        | isTrue ht, isTrue hr => isTrue (by subst ht; subst hr; rfl)
        | isFalse ht, _ => isFalse (fun h => by cases h; exact ht rfl)
        | _, isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)

  /-- Decidable equality on `StructFields`. -/
  def HareTy.decEqFields : (a b : StructFields) → Decidable (a = b)
    | [], [] => isTrue rfl
    | (n1, t1) :: r1, (n2, t2) :: r2 =>
        match _root_.decEq n1 n2, HareTy.decEq t1 t2, HareTy.decEqFields r1 r2 with
        | isTrue hn, isTrue ht, isTrue hr => isTrue (by subst hn; subst ht; subst hr; rfl)
        | isFalse hn, _, _ => isFalse (fun h => by cases h; exact hn rfl)
        | _, isFalse ht, _ => isFalse (fun h => by cases h; exact ht rfl)
        | _, _, isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)
end

instance : DecidableEq HareTy := HareTy.decEq

/-! ## 4. Type Classification & LP64 ABI Memory Layout (§6.6) -/

/-- Whether a Hare type is an error type (`!T`, or a nominal alias of an error type). -/
def HareTy.isError : HareTy → Bool
  | .err _ => true
  | .alias _ u => u.isError
  | _ => false

/-- Round `n` up to a multiple of `a` (no-op when `a ≤ 1`, matching Hare zero-align rules). -/
def alignUp (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

mutual
  /-- Alignment in bytes on LP64 targets (§6.6).
  Zero-sized primitives (`void`, `done`, `never`) have alignment `0`; `@packed` structs
  have alignment `1`; tagged unions have alignment `max 4 (max_i align(Tᵢ))` (§6.6.15.5). -/
  def HareTy.align : HareTy → Nat
    | .int it => it.align
    | .bool => 1
    | .rune => 4
    | .void | .done | .never => 0
    | .null | .ptr _ | .nullablePtr _ | .slice _ => 8
    | .err t => t.align
    | .alias _ t => t.align
    | .tuple ts => HareTy.alignList ts
    | .struct _ true _ => 1
    | .struct _ false fs => HareTy.alignFields fs
    | .tagged ms => max 4 (HareTy.alignList ms)

  /-- Maximum alignment across a list of types. -/
  def HareTy.alignList : List HareTy → Nat
    | [] => 0
    | t :: ts => max t.align (HareTy.alignList ts)

  /-- Maximum alignment across struct fields. -/
  def HareTy.alignFields : StructFields → Nat
    | [] => 0
    | (_, t) :: fs => max t.align (HareTy.alignFields fs)
end

mutual
  /-- Size in bytes on LP64 targets (§6.6).
  NOTE (CONTRIBUTING.md ABI note): For tagged unions, payload placement follows §6.6.15.3
  verbatim (`alignUp 4 (align Tᵢ)` per constituent type `Tᵢ`); cross-check mixed-alignment
  fixed-array cases against upstream `harec` when `[N]T` arrays are added. -/
  def HareTy.byteSize : HareTy → Nat
    | .int it => it.bytes
    | .bool => 1
    | .rune => 4
    | .void | .done | .never => 0
    | .null | .ptr _ | .nullablePtr _ => 8
    | .slice _ => 24
    | .err t => t.byteSize
    | .alias _ t => t.byteSize
    | .tuple ts => alignUp (HareTy.sizeListCursor 0 ts) (HareTy.alignList ts)
    | .struct _ true fs => HareTy.sizeFieldsPacked fs
    | .struct _ false fs => alignUp (HareTy.sizeFieldsCursor 0 fs) (HareTy.alignFields fs)
    | .tagged ms => alignUp (HareTy.sizeTaggedEnd ms) (max 4 (HareTy.alignList ms))

  /-- Running byte cursor across aligned tuple elements. -/
  def HareTy.sizeListCursor (cursor : Nat) : List HareTy → Nat
    | [] => cursor
    | t :: ts =>
        let off := alignUp cursor t.align
        HareTy.sizeListCursor (off + t.byteSize) ts

  /-- Running byte cursor across aligned struct fields. -/
  def HareTy.sizeFieldsCursor (cursor : Nat) : StructFields → Nat
    | [] => cursor
    | (_, t) :: fs =>
        let off := alignUp cursor t.align
        HareTy.sizeFieldsCursor (off + t.byteSize) fs

  /-- Total byte size of a `@packed` struct (zero inter-field or trailing padding). -/
  def HareTy.sizeFieldsPacked : StructFields → Nat
    | [] => 0
    | (_, t) :: fs => t.byteSize + HareTy.sizeFieldsPacked fs

  /-- Maximum end byte offset across tagged-union constituents (at least `4` for the `u32` tag). -/
  def HareTy.sizeTaggedEnd : List HareTy → Nat
    | [] => 4
    | t :: ms =>
        let payOff := alignUp 4 t.align
        max (payOff + t.byteSize) (HareTy.sizeTaggedEnd ms)
end

/-- Stride in bytes between consecutive elements of a slice `[]T`. -/
def HareTy.stride (t : HareTy) : Nat := alignUp t.byteSize t.align

/-- Payload byte offset for constituent `t` inside a tagged union (§6.6.15.3). -/
def HareTy.taggedPayloadOffset (t : HareTy) : Nat := alignUp 4 t.align

/-- Byte offset of element `m` inside a tuple starting from byte cursor `cursor`. -/
def HareTy.tupleOffsetFrom (cursor : Nat) :
    {ts : List HareTy} → {t : HareTy} → Member t ts → Nat
  | t :: _, _, .here => alignUp cursor t.align
  | hd :: _, _, .there m =>
      let off := alignUp cursor hd.align
      HareTy.tupleOffsetFrom (off + hd.byteSize) m

/-- Byte offset of element `m` inside a tuple. -/
def HareTy.tupleOffset {ts : List HareTy} {t : HareTy} (m : Member t ts) : Nat :=
  HareTy.tupleOffsetFrom 0 m

/-- Byte offset of field `m` inside a struct starting from byte cursor `cursor`. -/
def HareTy.fieldOffsetFrom (packed : Bool) (cursor : Nat) :
    {fs : StructFields} → {nm : String} → {t : HareTy} → Member (nm, t) fs → Nat
  | (_, t) :: _, _, _, .here => if packed then cursor else alignUp cursor t.align
  | (_, hd) :: _, _, _, .there m =>
      let off := if packed then cursor else alignUp cursor hd.align
      HareTy.fieldOffsetFrom packed (off + hd.byteSize) m

/-- Byte offset of field `m` inside a struct (`packed = true` for `@packed`). -/
def HareTy.fieldOffset (packed : Bool) {fs : StructFields} {nm : String} {t : HareTy}
    (m : Member (nm, t) fs) : Nat :=
  HareTy.fieldOffsetFrom packed 0 m

/-! ## 5. FNV-1a 32-bit Type IDs (`HareTy.typeId`, Matching `harec`) -/

/-- FNV-1a 32-bit offset basis (`0x811c9dc5`). -/
def fnv1aBasis : BitVec 32 := 0x811c9dc5#32

/-- FNV-1a 32-bit prime (`0x01000193`). -/
def fnv1aPrime : BitVec 32 := 0x01000193#32

/-- Mix one byte into an FNV-1a 32-bit state. -/
def fnv1aByte (h : BitVec 32) (b : UInt8) : BitVec 32 :=
  (h ^^^ BitVec.ofNat 32 b.toNat) * fnv1aPrime

/-- Mix a list of bytes into an FNV-1a 32-bit state. -/
def fnv1aBytes (h : BitVec 32) (bs : List UInt8) : BitVec 32 :=
  bs.foldl fnv1aByte h

/-- Pure kernel-reducible UTF-8 encoding of a single Unicode scalar `Char`. -/
def charToUtf8Bytes (c : Char) : List UInt8 :=
  let n := c.toNat
  if n < 0x80 then
    [UInt8.ofNat n]
  else if n < 0x800 then
    [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + (n / 64) % 64),
     UInt8.ofNat (0x80 + n % 64)]
  else
    [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + (n / 4096) % 64),
     UInt8.ofNat (0x80 + (n / 64) % 64), UInt8.ofNat (0x80 + n % 64)]

/-- Mix a UTF-8 string (plus NUL delimiter) into an FNV-1a 32-bit state. -/
def fnv1aStr (h : BitVec 32) (s : String) : BitVec 32 :=
  fnv1aByte (fnv1aBytes h (s.toList.flatMap charToUtf8Bytes)) 0

/-- Mix a 32-bit word in little-endian byte order into an FNV-1a 32-bit state. -/
def fnv1aU32 (h : BitVec 32) (x : BitVec 32) : BitVec 32 :=
  let b0 : UInt8 := UInt8.ofNat (x.toNat % 256)
  let b1 : UInt8 := UInt8.ofNat ((x.toNat >>> 8) % 256)
  let b2 : UInt8 := UInt8.ofNat ((x.toNat >>> 16) % 256)
  let b3 : UInt8 := UInt8.ofNat ((x.toNat >>> 24) % 256)
  fnv1aBytes h [b0, b1, b2, b3]

/-- Insertion-sort a list of `BitVec 32` in ascending unsigned order (canonical tagged-union
member ID ordering for order-independent tagged-union Type IDs). -/
def sortU32 : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | x :: xs => insertU32 x (sortU32 xs)
where
  insertU32 (x : BitVec 32) : List (BitVec 32) → List (BitVec 32)
    | [] => [x]
    | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertU32 x ys

mutual
  /-- Deterministic FNV-1a 32-bit Type ID for a `HareTy`.
  Distinct nominal types (`int` vs `i32`, `!T` vs `T`, distinct `alias` names, distinct
  struct names) hash distinct tags/names; tagged unions sort member Type IDs so
  `(A | B)` and `(B | A)` produce the same Type ID. -/
  def HareTy.typeId : HareTy → BitVec 32
    | .int it => fnv1aStr (fnv1aByte fnv1aBasis 0x01) it.tagName
    | .bool => fnv1aByte fnv1aBasis 0x02
    | .rune => fnv1aByte fnv1aBasis 0x03
    | .void => fnv1aByte fnv1aBasis 0x04
    | .done => fnv1aByte fnv1aBasis 0x05
    | .never => fnv1aByte fnv1aBasis 0x06
    | .null => fnv1aByte fnv1aBasis 0x07
    | .ptr t => fnv1aU32 (fnv1aByte fnv1aBasis 0x08) t.typeId
    | .nullablePtr t => fnv1aU32 (fnv1aByte fnv1aBasis 0x09) t.typeId
    | .slice t => fnv1aU32 (fnv1aByte fnv1aBasis 0x0A) t.typeId
    | .err t => fnv1aU32 (fnv1aByte fnv1aBasis 0x0B) t.typeId
    | .alias name u => fnv1aU32 (fnv1aStr (fnv1aByte fnv1aBasis 0x0C) name) u.typeId
    | .tuple ts => (HareTy.typeIdList ts).foldl fnv1aU32 (fnv1aByte fnv1aBasis 0x0D)
    | .struct name packed fs =>
        let h0 := fnv1aByte (fnv1aStr (fnv1aByte fnv1aBasis 0x0E) name) (if packed then 1 else 0)
        HareTy.hashFields h0 fs
    | .tagged ms =>
        (sortU32 (HareTy.typeIdList ms)).foldl fnv1aU32 (fnv1aByte fnv1aBasis 0x0F)

  /-- Map `typeId` over a list of Hare types. -/
  def HareTy.typeIdList : List HareTy → List (BitVec 32)
    | [] => []
    | t :: ts => t.typeId :: HareTy.typeIdList ts

  /-- Mix struct field names and Type IDs into an FNV-1a state. -/
  def HareTy.hashFields (h : BitVec 32) : StructFields → BitVec 32
    | [] => h
    | (nm, t) :: fs => HareTy.hashFields (fnv1aU32 (fnv1aStr h nm) t.typeId) fs
end

/-- Kernel-computable check that every constituent type in `ts` has a distinct FNV-1a Type ID. -/
def HareTy.typeIdsDistinct (ts : List HareTy) : Bool :=
  LeanQbe.T.listNodup (HareTy.typeIdList ts)

/-! ## 6. Denotational Value Domain (`Val`, `ValTuple`, `ValStruct`, `ValTagged`) -/

mutual
  /-- Denotational Lean value domain for a `HareTy`. -/
  @[reducible] def Val : HareTy → Type
    | .int it => BitVec it.width
    | .bool => Bool
    | .rune => RuneVal
    | .void => Unit
    | .done => Unit
    | .never => Empty
    | .null => Unit
    | .ptr _ => NonNullPtr
    | .nullablePtr _ => Option NonNullPtr
    | .slice _ => SliceVal
    | .err t => Val t
    | .alias _ t => Val t
    | .tuple ts => ValTuple ts
    | .struct _ _ fs => ValStruct fs
    | .tagged ms => ValTagged ms

  /-- Right-nested tuple value ending in `Unit`. -/
  @[reducible] def ValTuple : List HareTy → Type
    | [] => Unit
    | t :: ts => Val t × ValTuple ts

  /-- Right-nested struct field value ending in `Unit`. -/
  @[reducible] def ValStruct : StructFields → Type
    | [] => Unit
    | (_, t) :: fs => Val t × ValStruct fs

  /-- Right-nested disjoint sum value for a tagged union (`[] ↦ Empty`). -/
  @[reducible] def ValTagged : List HareTy → Type
    | [] => Empty
    | t :: ts => Val t ⊕ ValTagged ts
end

mutual
  /-- Decidable equality on `Val t`. -/
  @[instance_reducible] def Val.decEq : (t : HareTy) → DecidableEq (Val t)
    | .int _ => inferInstanceAs (DecidableEq (BitVec _))
    | .bool => inferInstanceAs (DecidableEq Bool)
    | .rune => inferInstanceAs (DecidableEq RuneVal)
    | .void => inferInstanceAs (DecidableEq Unit)
    | .done => inferInstanceAs (DecidableEq Unit)
    | .never => inferInstanceAs (DecidableEq Empty)
    | .null => inferInstanceAs (DecidableEq Unit)
    | .ptr _ => inferInstanceAs (DecidableEq NonNullPtr)
    | .nullablePtr _ => inferInstanceAs (DecidableEq (Option NonNullPtr))
    | .slice _ => inferInstanceAs (DecidableEq SliceVal)
    | .err t => Val.decEq t
    | .alias _ t => Val.decEq t
    | .tuple ts => ValTuple.decEq ts
    | .struct _ _ fs => ValStruct.decEq fs
    | .tagged ms => ValTagged.decEq ms

  /-- Decidable equality on `ValTuple ts`. -/
  @[instance_reducible] def ValTuple.decEq : (ts : List HareTy) → DecidableEq (ValTuple ts)
    | [] => inferInstanceAs (DecidableEq Unit)
    | t :: ts => @instDecidableEqProd _ _ (Val.decEq t) (ValTuple.decEq ts)

  /-- Decidable equality on `ValStruct fs`. -/
  @[instance_reducible] def ValStruct.decEq : (fs : StructFields) → DecidableEq (ValStruct fs)
    | [] => inferInstanceAs (DecidableEq Unit)
    | (_, t) :: fs => @instDecidableEqProd _ _ (Val.decEq t) (ValStruct.decEq fs)

  /-- Decidable equality on `ValTagged ms`. -/
  @[instance_reducible] def ValTagged.decEq : (ms : List HareTy) → DecidableEq (ValTagged ms)
    | [] => inferInstanceAs (DecidableEq Empty)
    | t :: ms => @instDecidableEqSum _ _ (Val.decEq t) (ValTagged.decEq ms)
end

@[instance_reducible] instance (priority := low) instDecidableEqHareVal (t : HareTy) :
    DecidableEq (Val t) :=
  Val.decEq t

/-! ### Tuple, Struct, and Tagged-Union Value Operations -/

/-- Convert a `Tup Val ts` into `ValTuple ts`. -/
def ValTuple.ofTup : {ts : List HareTy} → Tup Val ts → ValTuple ts
  | [], () => ()
  | _ :: _, (v, vs) => (v, ValTuple.ofTup vs)

/-- Convert a `ValTuple ts` into `Tup Val ts`. -/
def ValTuple.toTup : {ts : List HareTy} → ValTuple ts → Tup Val ts
  | [], () => ()
  | _ :: _, (v, vs) => (v, ValTuple.toTup vs)

/-- Project element `m` from a tuple value. -/
def ValTuple.get : {ts : List HareTy} → {t : HareTy} → ValTuple ts → Member t ts → Val t
  | _ :: _, _, (v, _), .here => v
  | _ :: _, _, (_, vs), .there m => ValTuple.get vs m

/-- Update element `m` in a tuple value. -/
def ValTuple.set : {ts : List HareTy} → {t : HareTy} → ValTuple ts → Member t ts → Val t →
    ValTuple ts
  | _ :: _, _, (_, vs), .here, v' => (v', vs)
  | _ :: _, _, (v, vs), .there m, v' => (v, ValTuple.set vs m v')

/-- Project field `m` from a struct value. -/
def ValStruct.get : {fs : StructFields} → {nm : String} → {t : HareTy} →
    ValStruct fs → Member (nm, t) fs → Val t
  | _ :: _, _, _, (v, _), .here => v
  | _ :: _, _, _, (_, vs), .there m => ValStruct.get vs m

/-- Update field `m` in a struct value. -/
def ValStruct.set : {fs : StructFields} → {nm : String} → {t : HareTy} →
    ValStruct fs → Member (nm, t) fs → Val t → ValStruct fs
  | _ :: _, _, _, (_, vs), .here, v' => (v', vs)
  | _ :: _, _, _, (v, vs), .there m, v' => (v, ValStruct.set vs m v')

/-- Inject a value of member type `t` into a tagged union `.tagged ts` at witness `m`. -/
def ValTagged.inj : {ts : List HareTy} → {t : HareTy} → Member t ts → Val t → ValTagged ts
  | _ :: _, _, .here, v => .inl v
  | _ :: _, _, .there m, v => .inr (ValTagged.inj m v)

/-- Attempt to project member `m` out of a tagged-union value (`none` on tag mismatch). -/
def ValTagged.prj : {ts : List HareTy} → {t : HareTy} → Member t ts → ValTagged ts → Option (Val t)
  | _ :: _, _, .here, .inl v => some v
  | _ :: _, _, .here, .inr _ => none
  | _ :: _, _, .there _, .inl _ => none
  | _ :: _, _, .there m, .inr r => ValTagged.prj m r

/-- Boolean tag check (`e is T`) at witness `m`. -/
def ValTagged.isMember : {ts : List HareTy} → {t : HareTy} → Member t ts → ValTagged ts → Bool
  | _ :: _, _, .here, .inl _ => true
  | _ :: _, _, .here, .inr _ => false
  | _ :: _, _, .there _, .inl _ => false
  | _ :: _, _, .there m, .inr r => ValTagged.isMember m r

/-- Active member type carried by a tagged-union value. -/
def ValTagged.activeTy : {ts : List HareTy} → ValTagged ts → HareTy
  | [], v => nomatch v
  | t :: _, .inl _ => t
  | _ :: _, .inr r => ValTagged.activeTy r

/-- Active FNV-1a 32-bit Type ID of a tagged-union value. -/
def ValTagged.activeTypeId {ts : List HareTy} (v : ValTagged ts) : BitVec 32 :=
  (ValTagged.activeTy v).typeId

/-! ## 7. Error Partitioning Witnesses (for `?` Propagation and `!` Assertion) -/

/-- Remainder Hare type after stripping error variants from a tagged union:
`[] ↦ never`, `[t] ↦ t`, `[t₁, t₂, ...] ↦ (t₁ | t₂ | ...)`. -/
@[reducible] def HareTy.unwrapTy : List HareTy → HareTy
  | [] => .never
  | [t] => t
  | ts => .tagged ts

/-- Convert a `ValTagged okTs` into `Val (HareTy.unwrapTy okTs)` with zero casts. -/
def ValTagged.unwrap : {okTs : List HareTy} → ValTagged okTs → Val (HareTy.unwrapTy okTs)
  | [], v => nomatch v
  | [_], .inl x => x
  | [_], .inr e => nomatch e
  | _ :: _ :: _, v => v

/-- Witness that error type `t` embeds into enclosing function return type `retTy`
(either directly when `retTy = t`, or as a member of a tagged union `retTy = .tagged rts`). -/
inductive ErrInject : HareTy → HareTy → Type where
  | refl {t : HareTy} : ErrInject t t
  | union {t : HareTy} {rts : List HareTy} (m : Member t rts) : ErrInject t (.tagged rts)

/-- Apply an error injection to a concrete value. -/
def ErrInject.apply {t retTy : HareTy} : ErrInject t retTy → Val t → Val retTy
  | .refl, v => v
  | .union m, v => ValTagged.inj m v

/-- Typed partition of tagged-union members `ts` into non-error remainder `okTs` and error
variants each injected into `retTy` (for Hare `?` error propagation, §6.7.32). -/
inductive ErrPartition : List HareTy → List HareTy → HareTy → Type where
  | nil {retTy : HareTy} : ErrPartition [] [] retTy
  | ok {t : HareTy} {ts okTs : List HareTy} {retTy : HareTy}
      (hok : t.isError = false) (rest : ErrPartition ts okTs retTy) :
      ErrPartition (t :: ts) (t :: okTs) retTy
  | err {t : HareTy} {ts okTs : List HareTy} {retTy : HareTy}
      (herr : t.isError = true) (inj : ErrInject t retTy) (rest : ErrPartition ts okTs retTy) :
      ErrPartition (t :: ts) okTs retTy

/-- Split a tagged-union value into either a propagated return error (`Sum.inl`) or the
non-error remainder (`Sum.inr`). -/
def ErrPartition.split {ts okTs : List HareTy} {retTy : HareTy} :
    ErrPartition ts okTs retTy → ValTagged ts → Val retTy ⊕ ValTagged okTs
  | .nil, v => nomatch v
  | .ok _ _, .inl x => .inr (.inl x)
  | .ok _ rest, .inr r =>
      match rest.split r with
      | .inl errV => .inl errV
      | .inr okV => .inr (.inr okV)
  | .err _ inj _, .inl x => .inl (inj.apply x)
  | .err _ _ rest, .inr r => rest.split r

/-- Typed partition of tagged-union members `ts` into non-error remainder `okTs` and error
variants that abort (for Hare `!` error assertion, §6.7.33). -/
inductive AssertPartition : List HareTy → List HareTy → Type where
  | nil : AssertPartition [] []
  | ok {t : HareTy} {ts okTs : List HareTy}
      (hok : t.isError = false) (rest : AssertPartition ts okTs) :
      AssertPartition (t :: ts) (t :: okTs)
  | err {t : HareTy} {ts okTs : List HareTy}
      (herr : t.isError = true) (rest : AssertPartition ts okTs) :
      AssertPartition (t :: ts) okTs

/-- Split a tagged-union value for `!`: returns `none` on an error variant, else `some ok`. -/
def AssertPartition.split {ts okTs : List HareTy} :
    AssertPartition ts okTs → ValTagged ts → Option (ValTagged okTs)
  | .nil, v => nomatch v
  | .ok _ _, .inl x => some (.inl x)
  | .ok _ rest, .inr r => (rest.split r).map .inr
  | .err _ _, .inl _ => none
  | .err _ rest, .inr r => rest.split r

end

/-! ## 8. Foundational Type & Value Lemmas -/

public section

theorem nullablePtrOfAddr_addr : ∀ p : Option NonNullPtr,
    nullablePtrOfAddr (nullablePtrAddr p) = p
  | none => by simp [nullablePtrOfAddr, nullablePtrAddr]
  | some ⟨a, h⟩ => by simp [nullablePtrOfAddr, nullablePtrAddr, h]

theorem nullablePtrAddr_ofAddr (a : BitVec 64) :
    nullablePtrAddr (nullablePtrOfAddr a) = a := by
  unfold nullablePtrOfAddr
  split
  · next h => exact h.symm
  · rfl

theorem ValTuple.toTup_ofTup : ∀ {ts : List HareTy} (xs : Tup Val ts),
    ValTuple.toTup (ValTuple.ofTup xs) = xs
  | [], () => rfl
  | _ :: _, (v, vs) => congrArg (Prod.mk v) (ValTuple.toTup_ofTup vs)

theorem ValTuple.ofTup_toTup : ∀ {ts : List HareTy} (xs : ValTuple ts),
    ValTuple.ofTup (ValTuple.toTup xs) = xs
  | [], () => rfl
  | _ :: _, (v, vs) => congrArg (Prod.mk v) (ValTuple.ofTup_toTup vs)

theorem ValTagged.prj_inj_self :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts) (v : Val t),
      ValTagged.prj m (ValTagged.inj m v) = some v
  | _ :: _, _, .here, _ => rfl
  | _ :: _, _, .there m, v => ValTagged.prj_inj_self m v

theorem ValTagged.isMember_inj_self :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts) (v : Val t),
      ValTagged.isMember m (ValTagged.inj m v) = true
  | _ :: _, _, .here, _ => rfl
  | _ :: _, _, .there m, v => ValTagged.isMember_inj_self m v

theorem ValTagged.activeTy_inj :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts) (v : Val t),
      ValTagged.activeTy (ValTagged.inj m v) = t
  | _ :: _, _, .here, _ => rfl
  | _ :: _, _, .there m, v => ValTagged.activeTy_inj m v

theorem ValTuple.get_set_self :
    ∀ {ts : List HareTy} {t : HareTy} (xs : ValTuple ts) (m : Member t ts) (v : Val t),
      ValTuple.get (ValTuple.set xs m v) m = v
  | _ :: _, _, (_, _), .here, _ => rfl
  | _ :: _, _, (_, vs), .there m, v => ValTuple.get_set_self vs m v

theorem ValStruct.get_set_self :
    ∀ {fs : StructFields} {nm : String} {t : HareTy}
      (xs : ValStruct fs) (m : Member (nm, t) fs) (v : Val t),
      ValStruct.get (ValStruct.set xs m v) m = v
  | _ :: _, _, _, (_, _), .here, _ => rfl
  | _ :: _, _, _, (_, vs), .there m, v => ValStruct.get_set_self vs m v

end

end LeanQbe.T.Frontend.Hare
