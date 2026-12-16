/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Prelude.Target

set_option autoImplicit false

namespace MiniRust

open Specr

section

@[expose] public section

/-- Memory address as a mathematical integer (`spec/mem/pointer.md`). -/
abbrev Address := Int

/-- A thin pointer consists of an address and optional provenance. -/
structure ThinPointer (Prov : Type) where
  addr : Address
  provenance : Option Prov
  deriving Repr, BEq, DecidableEq, Ord

/-- Runtime metadata stored in a wide pointer. -/
inductive PointerMeta (Prov : Type) where
  | ElementCount : Int → PointerMeta Prov
  | VTablePointer : ThinPointer Prov → PointerMeta Prov
  deriving Repr, BEq, DecidableEq, Ord

/-- Wide pointer consisting of a thin pointer and optional metadata. -/
structure Pointer (Prov : Type) where
  thin_pointer : ThinPointer Prov
  metadata : Option (PointerMeta Prov)
  deriving Repr, BEq, DecidableEq, Ord

namespace ThinPointer

/-- Wrapping byte-offset arithmetic (`spec/mem/pointer.md`). -/
def wrappingOffset {Prov : Type} (T : Type) [Target T]
    (self : ThinPointer Prov) (offset : Int) : ThinPointer Prov :=
  let addr := SpecInt.bringInBounds (self.addr + offset) .Unsigned (Target.ptrSize T)
  { self with addr := addr }

def widen {Prov : Type} (self : ThinPointer Prov) (metadata : Option (PointerMeta Prov)) :
    Pointer Prov :=
  { thin_pointer := self, metadata := metadata }

end ThinPointer

/-- Identifier for the trait a vtable implements. -/
structure TraitName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord TraitName where compare a b := compare a.raw.raw b.raw.raw

/-- Layout description of the sized head of a tuple `(head.., tail)`. -/
structure TupleHeadLayout where
  «end» : Offset
  align : Align
  packed_align : Option Align
  deriving Repr, DecidableEq, Ord, Inhabited

instance : BEq TupleHeadLayout where
  beq a b :=
    a.«end».raw == b.«end».raw &&
    a.align.log2 == b.align.log2 &&
    match a.packed_align, b.packed_align with
    | none, none => true
    | some x, some y => x.log2 == y.log2
    | _, _ => false

namespace TupleHeadLayout

def cappedTailAlign (self : TupleHeadLayout) (tail_align : Align) : Align :=
  match self.packed_align with
  | some packed_align => min tail_align packed_align
  | none => tail_align

def tailOffset (self : TupleHeadLayout) (tail_align : Align) : Offset :=
  let capped := self.cappedTailAlign tail_align
  self.«end».alignTo capped

def fullSizeAndAlign (self : TupleHeadLayout) (tail_size : Size) (tail_align : Align) :
    Size × Align :=
  let capped := self.cappedTailAlign tail_align
  let align := max capped self.align
  let tail_offset := self.tailOffset tail_align
  let endPos := tail_offset + tail_size
  let size := endPos.alignTo align
  (size, align)

def headSizeAndAlign (self : TupleHeadLayout) : Size × Align :=
  (self.«end».alignTo self.align, self.align)

end TupleHeadLayout

/-- Strategy for computing size and alignment of a potentially unsized type. -/
inductive LayoutStrategy where
  | Sized : Size → Align → LayoutStrategy
  | Slice : Size → Align → LayoutStrategy
  | TraitObject : TraitName → LayoutStrategy
  | Tuple (head : TupleHeadLayout) (tail : LayoutStrategy)
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Locations of `UnsafeCell` inside a potentially unsized pointee. -/
inductive UnsafeCellStrategy where
  | Sized (cells : SpecList (Offset × Size))
  | Slice (element_cells : SpecList (Offset × Size))
  | TraitObject
  | Tuple (head_cells : SpecList (Offset × Size)) (tail_cells : UnsafeCellStrategy)
  deriving Repr, BEq, DecidableEq, Ord

/-- Information known statically about data behind a pointer. -/
structure PointeeInfo where
  layout : LayoutStrategy
  inhabited : Bool
  unsafe_cells : UnsafeCellStrategy
  freeze : Bool
  unpin : Bool
  deriving Repr, BEq, DecidableEq, Ord

/-- Statically known kind of metadata carried by a pointer. -/
inductive PointerMetaKind where
  | None
  | ElementCount
  | VTablePointer : TraitName → PointerMetaKind
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Representation of all pointer types (references, boxes, raw, fn, vtable). -/
inductive PtrType where
  | Ref (mutbl : Mutability) (pointee : PointeeInfo)
  | Box (pointee : PointeeInfo)
  | Raw (meta_kind : PointerMetaKind)
  | FnPtr
  | VTablePtr : TraitName → PtrType
  deriving Repr, BEq, DecidableEq, Ord

namespace LayoutStrategy

def isSized : LayoutStrategy → Bool
  | .Sized _ _ => true
  | _ => false

def expectSize (self : LayoutStrategy) (msg : String) : PanicM Size :=
  match self with
  | .Sized size _ => pure size
  | _ => specPanic s!"expect_size called on unsized type: {msg}"

def expectAlign (self : LayoutStrategy) (msg : String) : PanicM Align :=
  match self with
  | .Sized _ align => pure align
  | _ => specPanic s!"expect_align called on unsized type: {msg}"

def metaKind : LayoutStrategy → PointerMetaKind
  | .Sized _ _ => .None
  | .Slice _ _ => .ElementCount
  | .TraitObject trait_name => .VTablePointer trait_name
  | .Tuple _ tail => tail.metaKind

end LayoutStrategy

namespace PtrType

def safePointee : PtrType → Option PointeeInfo
  | .Ref _ pointee => some pointee
  | .Box pointee => some pointee
  | .Raw _ | .FnPtr | .VTablePtr _ => none

def metaKind : PtrType → PointerMetaKind
  | .Ref _ pointee | .Box pointee => pointee.layout.metaKind
  | .Raw meta_kind => meta_kind
  | .FnPtr | .VTablePtr _ => .None

end PtrType

/-- A one-byte provenance fragment tracking byte position inside an encoded pointer. -/
structure ProvenanceFrag (Prov : Type) where
  provenance : Prov
  position : Int
  deriving Repr, BEq, DecidableEq, Ord

/-- Untyped unit of MiniRust memory (`spec/mem/interface.md`). -/
inductive AbstractByte (Prov : Type) where
  | Uninit
  | Init : UInt8 → Option (ProvenanceFrag Prov) → AbstractByte Prov
  deriving Repr, BEq, DecidableEq, Ord

namespace AbstractByte

def data {Prov : Type} : AbstractByte Prov → Option UInt8
  | .Uninit => none
  | .Init b _ => some b

def provenanceFrag {Prov : Type} : AbstractByte Prov → Option (ProvenanceFrag Prov)
  | .Uninit => none
  | .Init _ frag => frag

end AbstractByte

/-- Allocation category distinguishing stack, heap, global, function, and vtable allocations. -/
inductive AllocationKind where
  | Stack
  | Heap
  | Global
  | Function
  | VTable
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

end

end

section

@[expose] public section

/-- State of the integer-pointer cast subsystem tracking exposed provenances
(`spec/mem/intptrcast.md`). -/
structure IntPtrCast (Prov : Type) where
  exposed : SpecSet Prov
  deriving Repr, BEq

instance {Prov : Type} : Inhabited (IntPtrCast Prov) := ⟨⟨SpecSet.empty⟩⟩

namespace IntPtrCast

def new {Prov : Type} : IntPtrCast Prov :=
  { exposed := SpecSet.empty }

def expose {Prov : Type} [Ord Prov] (self : IntPtrCast Prov) (ptr : ThinPointer Prov) :
    IntPtrCast Prov :=
  match ptr.provenance with
  | some provenance => { exposed := self.exposed.insert provenance }
  | none => self

def int2ptr {Prov : Type} [Ord Prov] (self : IntPtrCast Prov) (addr : Int) :
    NdResultM Prov (ThinPointer Prov) := do
  let provenance ← liftM <| predictOptProv fun prov =>
    match prov with
    | none => true
    | some p => self.exposed.contains p
  return { addr := addr, provenance := provenance }

end IntPtrCast

end

end

end MiniRust
