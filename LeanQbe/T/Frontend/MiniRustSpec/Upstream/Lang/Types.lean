/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Pointer

set_option autoImplicit false

namespace MiniRust

open Specr

section

@[expose] public section

/-- Integer type descriptor (`spec/lang/types.md`). -/
structure IntType where
  signed : Signedness
  size : Size
  deriving Repr, BEq, DecidableEq, Ord, Hashable

/-- Pattern restriction for `Type::PatternedPrim`. -/
inductive PrimPattern where
  | PatternedInt (niches : SpecList (Int × Int))
  | PatternedPtrNonNull
  deriving Repr, BEq, DecidableEq, Ord

/-- Decision tree computing the discriminant from encoded enum tag bytes. -/
inductive Discriminator where
  | Known : Int → Discriminator
  | Invalid
  | Branch (offset : Offset) (value_type : IntType) (fallback : Discriminator)
      (children : SpecMap (Int × Int) Discriminator)
  deriving Repr, Ord

mutual
  def Discriminator.beq : Discriminator → Discriminator → Bool
    | .Known a, .Known b => a == b
    | .Invalid, .Invalid => true
    | .Branch o1 t1 f1 ⟨e1⟩, .Branch o2 t2 f2 ⟨e2⟩ =>
      o1 == o2 && t1 == t2 && Discriminator.beq f1 f2 && Discriminator.beqChildren e1 e2
    | _, _ => false

  def Discriminator.beqChildren :
      List ((Int × Int) × Discriminator) → List ((Int × Int) × Discriminator) → Bool
    | [], [] => true
    | (k1, d1) :: r1, (k2, d2) :: r2 =>
      k1 == k2 && Discriminator.beq d1 d2 && Discriminator.beqChildren r1 r2
    | _, _ => false
end

instance : BEq Discriminator := ⟨Discriminator.beq⟩

mutual
  /-- MiniRust types (`spec/lang/types.md`). Named `Ty` because `Type` is reserved in Lean. -/
  inductive Ty where
    | Int : IntType → Ty
    | Bool
    | Ptr : PtrType → Ty
    | PatternedPrim (ty : Ty) (pat : PrimPattern)
    | Tuple (sized_fields : List (Offset × Ty)) (sized_head_layout : TupleHeadLayout)
        (unsized_field : Option Ty)
    | Array (elem : Ty) (count : Int)
    | Slice (elem : Ty)
    | Union (fields : List (Offset × Ty)) (chunks : SpecList (Offset × Size))
        (size : Size) (align : Align)
    | Enum (variants : SpecMap Int Variant) (discriminant_ty : IntType)
        (discriminator : Discriminator) (size : Size) (align : Align)
    | TraitObject : TraitName → Ty
    deriving Repr

  /-- One variant of an enum type. -/
  structure Variant where
    ty : Ty
    tagger : SpecMap Offset (IntType × Int)
    deriving Repr
end

mutual
  def Ty.beq : Ty → Ty → Bool
    | .Int a, .Int b => a == b
    | .Bool, .Bool => true
    | .Ptr a, .Ptr b => a == b
    | .PatternedPrim t1 p1, .PatternedPrim t2 p2 => Ty.beq t1 t2 && p1 == p2
    | .Tuple f1 l1 u1, .Tuple f2 l2 u2 =>
      Ty.beqFields f1 f2 && l1 == l2 && Ty.beqOpt u1 u2
    | .Array e1 c1, .Array e2 c2 => Ty.beq e1 e2 && c1 == c2
    | .Slice e1, .Slice e2 => Ty.beq e1 e2
    | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
      Ty.beqFields f1 f2 && c1 == c2 && s1 == s2 && a1 == a2
    | .Enum ⟨v1⟩ dt1 disc1 s1 a1, .Enum ⟨v2⟩ dt2 disc2 s2 a2 =>
      Ty.beqVariantEntries v1 v2 && dt1 == dt2 && disc1 == disc2 && s1 == s2 && a1 == a2
    | .TraitObject n1, .TraitObject n2 => n1 == n2
    | _, _ => false

  def Variant.beq : Variant → Variant → Bool
    | ⟨t1, tag1⟩, ⟨t2, tag2⟩ => Ty.beq t1 t2 && tag1 == tag2

  def Ty.beqFields : List (Offset × Ty) → List (Offset × Ty) → Bool
    | [], [] => true
    | (o1, t1) :: r1, (o2, t2) :: r2 => o1 == o2 && Ty.beq t1 t2 && Ty.beqFields r1 r2
    | _, _ => false

  def Ty.beqOpt : Option Ty → Option Ty → Bool
    | none, none => true
    | some t1, some t2 => Ty.beq t1 t2
    | _, _ => false

  def Ty.beqVariantEntries : List (Int × Variant) → List (Int × Variant) → Bool
    | [], [] => true
    | (d1, v1) :: r1, (d2, v2) :: r2 =>
      d1 == d2 && Variant.beq v1 v2 && Ty.beqVariantEntries r1 r2
    | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩
instance : BEq Variant := ⟨Variant.beq⟩
instance : Inhabited Ty := ⟨.Bool⟩

/-- List of `(offset, ty)` pairs for structs, tuples, and unions. -/
abbrev Fields := SpecList (Offset × Ty)

namespace IntType

def align (T : Type) [Target T] (self : IntType) : PanicM Align := do
  let natural ←
    (Align.fromBytes self.size.bytes).unwrapM "IntType.align: size is not a power of two"
  return min natural (Target.intMaxAlign T)

/-- Pure, total counterpart to `IntType.align`, returning `none` if `size` is not a power of
two. -/
def align? (T : Type) [Target T] (self : IntType) : Option Align :=
  match Align.fromBytes self.size.bytes with
  | some natural => some (min natural (Target.intMaxAlign T))
  | none => none

def I8 : IntType := ⟨.Signed, Size.fromBytesConst 1⟩
def I32 : IntType := ⟨.Signed, Size.fromBytesConst 4⟩
def U32 : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩

def charType : Ty :=
  .PatternedPrim (.Int U32)
    (.PatternedInt [(0xD800, 0xE000), (0x110000, 0x100000000)])

def usizeTy (T : Type) [Target T] : IntType :=
  ⟨.Unsigned, Target.ptrSize T⟩

def canRepresent (self : IntType) (i : Int) : Bool :=
  SpecInt.inBounds i self.signed self.size

def bringInBounds (self : IntType) (i : Int) : Int :=
  SpecInt.bringInBounds i self.signed self.size

def withOverflow (T : Type) [Target T] (self : IntType) : PanicM Ty := do
  let fields : Fields := [(Size.ZERO, .Int self), (self.size, .Bool)]
  let align ← self.align T
  let alignBytes ←
    (Size.fromBytes align.bytes).unwrapM "IntType.withOverflow: invalid align bytes"
  let size := self.size + alignBytes
  return .Tuple fields ⟨size, align, none⟩ none

/-- Pure, total counterpart to `IntType.withOverflow`, returning `none` if `self` has invalid
alignment. -/
def withOverflow? (T : Type) [Target T] (self : IntType) : Option Ty :=
  let fields : Fields := [(Size.ZERO, .Int self), (self.size, .Bool)]
  match self.align? T with
  | none => none
  | some align =>
    match Size.fromBytes align.bytes with
    | none => none
    | some alignBytes =>
      let size := self.size + alignBytes
      some (.Tuple fields ⟨size, align, none⟩ none)

end IntType

/-- The zero-sized, one-aligned unit tuple type `()`. -/
def unitTy : Ty :=
  .Tuple [] ⟨Size.ZERO, Align.ONE, none⟩ none

namespace Ty

/-- Compute the layout strategy of a MiniRust type (`spec/lang/types.md`). -/
def layout (T : Type) [Target T] : Ty → PanicM LayoutStrategy
  | .Int int_type => do
    let align ← int_type.align T
    return .Sized int_type.size align
  | .Bool =>
    return .Sized (Size.fromBytesConst 1) Align.ONE
  | .Ptr p =>
    if p.metaKind == .None then
      return .Sized (Target.ptrSize T) (Target.ptrAlign T)
    else do
      let s ← (Target.ptrSize T).mulM 2
      return .Sized s (Target.ptrAlign T)
  | .PatternedPrim ty _ => ty.layout T
  | .Union _ _ size align | .Enum _ _ _ size align =>
    return .Sized size align
  | .Tuple _ sized_head_layout none =>
    let (size, align) := sized_head_layout.headSizeAndAlign
    return .Sized size align
  | .Tuple _ sized_head_layout (some tail_ty) => do
    let tail ← tail_ty.layout T
    return .Tuple sized_head_layout tail
  | .Array elem count => do
    let elemLayout ← elem.layout T
    let elemSize ← elemLayout.expectSize "WF ensures array element is sized"
    let elemAlign ← elemLayout.expectAlign "WF ensures array element is sized"
    let totalSize ← elemSize.mulM count
    return .Sized totalSize elemAlign
  | .Slice elem => do
    let elemLayout ← elem.layout T
    let elemSize ← elemLayout.expectSize "WF ensures slice element is sized"
    let elemAlign ← elemLayout.expectAlign "WF ensures slice element is sized"
    return .Slice elemSize elemAlign
  | .TraitObject trait_name =>
    return .TraitObject trait_name

/-- Pure, total (`Option`-returning) counterpart to `Ty.layout`, returning `none` on
ill-formed/unsized elements or negative counts. -/
def layout? (T : Type) [Target T] : Ty → Option LayoutStrategy
  | .Int int_type =>
    match int_type.align? T with
    | some align => some (.Sized int_type.size align)
    | none => none
  | .Bool =>
    some (.Sized (Size.fromBytesConst 1) Align.ONE)
  | .Ptr p =>
    if p.metaKind == .None then
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T))
    else
      some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T))
  | .PatternedPrim ty _ => ty.layout? T
  | .Union _ _ size align | .Enum _ _ _ size align =>
    some (.Sized size align)
  | .Tuple _ sized_head_layout none =>
    let (size, align) := sized_head_layout.headSizeAndAlign
    some (.Sized size align)
  | .Tuple _ sized_head_layout (some tail_ty) =>
    match tail_ty.layout? T with
    | some tail => some (.Tuple sized_head_layout tail)
    | none => none
  | .Array elem count =>
    if count < 0 then
      none
    else
      match elem.layout? T with
      | some (.Sized elemSize elemAlign) =>
        match Size.fromBytes (elemSize.bytes * count) with
        | some totalSize => some (.Sized totalSize elemAlign)
        | none => none
      | _ => none
  | .Slice elem =>
    match elem.layout? T with
    | some (.Sized elemSize elemAlign) =>
      some (.Slice elemSize elemAlign)
    | _ => none
  | .TraitObject trait_name =>
    some (.TraitObject trait_name)

/-- Target-independent metadata kind when `self` is used as a pointee. -/
def metaKind : Ty → PointerMetaKind
  | .Slice _ => .ElementCount
  | .TraitObject trait_name => .VTablePointer trait_name
  | .Tuple _ _ (some ty) => ty.metaKind
  | _ => .None

/-- Strip outer `PatternedPrim` wrappers for ABI compatibility checks. -/
def unpattern : Ty → Ty
  | .PatternedPrim inner _ => inner.unpattern
  | t => t

end Ty

end

public section

private example :
    (let lay := runPanic (unitTy.layout X86_64)
     lay == .ok (.Sized Size.ZERO Align.ONE) &&
       unitTy.layout? X86_64 == some (.Sized Size.ZERO Align.ONE)) = true := by decide

private example :
    (let lay := runPanic ((Ty.Int IntType.I32).layout X86_64)
     let expected := LayoutStrategy.Sized (Size.fromBytesConst 4) (Align.fromBytesConst 4 |>.get!)
     lay == .ok expected &&
       (Ty.Int IntType.I32).layout? X86_64 == some expected) = true := by decide

private example :
    (let lay := runPanic ((Ty.Array (.Int IntType.I32) 3).layout X86_64)
     let expected :=
       LayoutStrategy.Sized (Size.fromBytesConst 12) (Align.fromBytesConst 4 |>.get!)
     lay == .ok expected &&
       (Ty.Array (.Int IntType.I32) 3).layout? X86_64 == some expected) = true := by decide

private example :
    (((Ty.Int ⟨.Signed, Size.fromBytesConst 3⟩).layout? X86_64).isNone) = true := by decide
private example :
    (((Ty.Array unitTy (-1)).layout? X86_64).isNone) = true := by decide
private example :
    (((Ty.Array (.Slice (.Int IntType.I32)) 2).layout? X86_64).isNone) = true := by decide

end

end

section

@[expose] public section

/-- High-level mathematical values of MiniRust (`spec/lang/values.md`). -/
inductive Value (Prov : Type) where
  | Int : Int → Value Prov
  | Bool : Bool → Value Prov
  | Ptr : Pointer Prov → Value Prov
  | Tuple : List (Value Prov) → Value Prov
  | Variant (discriminant : Int) (data : Value Prov)
  | Union : List (List (AbstractByte Prov)) → Value Prov
  deriving Repr

mutual
  def Value.beq {Prov : Type} [BEq Prov] : Value Prov → Value Prov → _root_.Bool
    | .Int a, .Int b => a == b
    | .Bool a, .Bool b => a == b
    | .Ptr a, .Ptr b => a == b
    | .Tuple a, .Tuple b => Value.beqList a b
    | .Variant d1 v1, .Variant d2 v2 => d1 == d2 && Value.beq v1 v2
    | .Union a, .Union b => a == b
    | _, _ => false

  def Value.beqList {Prov : Type} [BEq Prov] :
      List (Value Prov) → List (Value Prov) → _root_.Bool
    | [], [] => true
    | x :: xs, y :: ys => Value.beq x y && Value.beqList xs ys
    | _, _ => false
end

instance {Prov : Type} [BEq Prov] : BEq (Value Prov) := ⟨Value.beq⟩

/-- Result of place evaluation: pointer together with static alignment flag. -/
structure Place (Prov : Type) where
  ptr : Pointer Prov
  aligned : Bool
  deriving Repr, BEq, Ord

def unitValue {Prov : Type} : Value Prov :=
  .Tuple []

end

end

end MiniRust
