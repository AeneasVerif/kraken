/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Specr

/-!
# Curated MiniRust Core Types, Memory, Values & AST (`MiniRustSpec.Core`)

Minimal, verbatim-aligned curation of `minirust-lean/tcb/MiniRustSpec/`:
- `Prelude/{Main,Target}`: `Offset`, `TerminationInfo`, `PanicM`/`ResultPanicM`/`NdResultM`,
  `Target`, `X86_64`.
- `Mem/{Pointer,Basic}`: `Address`, `ThinPointer`, `Pointer`, `TupleHeadLayout`, `LayoutStrategy`,
  `PointeeInfo`, `PtrType`, `ProvenanceFrag`, `AbstractByte`, `AllocationKind`, `AllocId`,
  `BasicProvenance`, `Allocation`, `BasicMemory`, `BasicMem`.
- `Lang/{Types,Values,Syntax}`: `IntType`, `PrimPattern`, `Discriminator`, `Ty`, `Variant`,
  `Value`, `Place`, `FnName`, `LocalName`, `BbName`, `Constant`, `IntUnOp`, `CastOp`, `UnOp`,
  `IntBinOp`, `IntBinOpWithOverflow`, `RelOp`, `BinOp`, `ValueExpr`, `PlaceExpr`,
  `ArgumentExpr`, `CallingConvention`, `IntrinsicOp`, `Statement`, `Terminator`,
  `BasicBlock`, `Function`, `Program`.

Adaptations from upstream `minirust-lean/tcb/MiniRustSpec/`:
1. Omitted `ToJson`/`FromJson` codecs, `TraitObject`/`VTable`, `Union`, `ConcurrentMemory`,
   `TreeBorrowsMemory`, and multi-threading/unwinding terminators (`Spawn`/`Join`/`Lock`/
   `Atomic*`/`*Unwind`). All remaining constructors match upstream names and payloads verbatim.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr

@[expose] public section

/-! ## 1. Prelude & Target (`Prelude/Main`, `Prelude/Target`) -/

abbrev Offset := Size

inductive TerminationInfo where
  | Ub (msg : String)
  | MachineStop
  | Abort
  | IllFormed (msg : String)
  | Deadlock
  | MemoryLeak

abbrev PanicM := ITree PanicSig
abbrev OptionM (E : EffectSig) := OptionT (ITree E)
abbrev ResultM (E : EffectSig) := ExceptT TerminationInfo (ITree E)
abbrev ResultPanicM := ResultM PanicSig
abbrev NdResultM (Prov : Type) := ExceptT TerminationInfo (SpecTree Prov)

@[inline] def throwUb {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type}
    (msg : String) : m α :=
  throw (.Ub msg)

@[inline] def throwAbort {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} : m α :=
  throw .Abort

@[inline] def throwMachineStop {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} :
    m α :=
  throw .MachineStop

def ensureElseUb {m : Type → Type} [Monad m] [MonadExceptOf TerminationInfo m]
    (b : Bool) (msg : String) : m Unit :=
  if !b then throwUb msg else pure ()

/-- Target architecture parameters (`spec/prelude/target.md`). -/
class Target (T : Type) where
  PTR_SIZE : Size
  PTR_ALIGN : Align
  INT_MAX_ALIGN : Align
  ENDIANNESS : Endianness
  MAX_ATOMIC_SIZE : Size
  valid_size : Size → Bool

namespace Target
@[inline] def ptrSize (T : Type) [t : Target T] : Size := t.PTR_SIZE
@[inline] def ptrAlign (T : Type) [t : Target T] : Align := t.PTR_ALIGN
@[inline] def intMaxAlign (T : Type) [t : Target T] : Align := t.INT_MAX_ALIGN
@[inline] def endianness (T : Type) [t : Target T] : Endianness := t.ENDIANNESS
@[inline] def validSize (T : Type) [t : Target T] (s : Size) : Bool := t.valid_size s
end Target

/-- 64-bit little-endian x86_64 target matching upstream `MiniRust.X86_64`. -/
inductive X86_64 where
  | mk

instance : Target X86_64 where
  PTR_SIZE := Size.fromBytesConst 8
  PTR_ALIGN := ⟨3⟩
  INT_MAX_ALIGN := ⟨4⟩
  ENDIANNESS := .LittleEndian
  MAX_ATOMIC_SIZE := Size.fromBytesConst 8
  valid_size size := SpecInt.inBounds size.bytes .Signed (Size.fromBytesConst 8)

/-! ## 2. Pointers, Layouts & Abstract Bytes (`Mem/Pointer`) -/

abbrev Address := Int

structure ThinPointer (Prov : Type) where
  addr : Address
  provenance : Option Prov

inductive PointerMeta (Prov : Type) where
  | ElementCount : Int → PointerMeta Prov

structure Pointer (Prov : Type) where
  thin_pointer : ThinPointer Prov
  metadata : Option (PointerMeta Prov)

namespace ThinPointer

def wrappingOffset {Prov : Type} (T : Type) [Target T]
    (self : ThinPointer Prov) (offset : Int) : ThinPointer Prov :=
  let addr := SpecInt.bringInBounds (self.addr + offset) .Unsigned (Target.ptrSize T)
  { self with addr := addr }

def widen {Prov : Type} (self : ThinPointer Prov)
    (metadata : Option (PointerMeta Prov)) : Pointer Prov :=
  { thin_pointer := self, metadata := metadata }

end ThinPointer

structure TupleHeadLayout where
  «end» : Offset
  align : Align
  packed_align : Option Align

namespace TupleHeadLayout
def headSizeAndAlign (self : TupleHeadLayout) : Size × Align :=
  (self.«end».alignTo self.align, self.align)
end TupleHeadLayout

inductive LayoutStrategy where
  | Sized : Size → Align → LayoutStrategy
  | Slice : Size → Align → LayoutStrategy
  | Tuple (head : TupleHeadLayout) (tail : LayoutStrategy)

inductive UnsafeCellStrategy where
  | Sized (cells : SpecList (Offset × Size))
  | Slice (element_cells : SpecList (Offset × Size))

structure PointeeInfo where
  layout : LayoutStrategy
  inhabited : Bool
  unsafe_cells : UnsafeCellStrategy
  freeze : Bool
  unpin : Bool

inductive PointerMetaKind where
  | None
  | ElementCount

instance : BEq PointerMetaKind where
  beq a b := a.ctorIdx == b.ctorIdx

inductive PtrType where
  | Ref (mutbl : Mutability) (pointee : PointeeInfo)
  | Box (pointee : PointeeInfo)
  | Raw (meta_kind : PointerMetaKind)
  | FnPtr

namespace LayoutStrategy
def metaKind : LayoutStrategy → PointerMetaKind
  | .Sized _ _ => .None
  | .Slice _ _ => .ElementCount
  | .Tuple _ tail => tail.metaKind
end LayoutStrategy

namespace PtrType
def metaKind : PtrType → PointerMetaKind
  | .Ref _ pointee | .Box pointee => pointee.layout.metaKind
  | .Raw meta_kind => meta_kind
  | .FnPtr => .None
end PtrType

structure ProvenanceFrag (Prov : Type) where
  provenance : Prov
  position : Int

set_option genInjectivity true in
inductive AbstractByte (Prov : Type) where
  | Uninit
  | Init : UInt8 → Option (ProvenanceFrag Prov) → AbstractByte Prov

namespace AbstractByte
def data {Prov : Type} : AbstractByte Prov → Option UInt8
  | .Uninit => none
  | .Init b _ => some b

def provenanceFrag {Prov : Type} : AbstractByte Prov → Option (ProvenanceFrag Prov)
  | .Uninit => none
  | .Init _ frag => frag
end AbstractByte

inductive AllocationKind where
  | Stack
  | Heap
  | Global
  | Function

instance : BEq AllocationKind where
  beq a b := a.ctorIdx == b.ctorIdx

/-! ## 3. Basic Memory Model (`Mem/Basic`) -/

structure AllocId where
  id : Int

instance : BEq AllocId where
  beq a b := a.id == b.id

abbrev BasicProvenance (Extra : Type) := AllocId × Extra

structure Allocation (ProvExtra AllocExtra : Type) where
  data : SpecList (AbstractByte (BasicProvenance ProvExtra))
  addr : Address
  align : Align
  kind : AllocationKind
  live : Bool
  extra : AllocExtra

namespace Allocation

@[inline] def size {ProvExtra AllocExtra : Type}
    (self : Allocation ProvExtra AllocExtra) : Size :=
  ⟨self.data.length⟩

def overlaps {ProvExtra AllocExtra : Type} (self : Allocation ProvExtra AllocExtra)
    (other_addr : Address) (other_size : Size) : Bool :=
  let end_addr := self.addr + self.size.bytes
  let other_end_addr := other_addr + other_size.bytes
  if end_addr ≤ other_addr || other_end_addr ≤ self.addr then
    self.addr == other_addr
  else
    true

end Allocation

structure BasicMemory (T : Type) (ProvExtra AllocExtra : Type) where
  allocations : SpecList (Allocation ProvExtra AllocExtra)

/-- Standard MiniRust basic memory (`ProvExtra = Unit`, `AllocExtra = Unit`, no aliasing UB). -/
abbrev BasicMem (T : Type) := BasicMemory T Unit Unit
abbrev BasicProv := BasicProvenance Unit

namespace BasicMemory

def new {T ProvExtra AllocExtra : Type} : BasicMemory T ProvExtra AllocExtra :=
  { allocations := SpecList.empty }

def allocate {T : Type} [Target T] {ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (kind : AllocationKind) (size : Size) (align : Align)
    (prov_extra : ProvExtra) (alloc_extra : AllocExtra) :
    NdResultM (BasicProvenance ProvExtra)
      (ThinPointer (BasicProvenance ProvExtra) × BasicMemory T ProvExtra AllocExtra) := do
  if !(Target.validSize T size) then
    throwUb "asking for a too large allocation"
  let distr : IntDistribution := {
    start := 1
    «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat
    divisor := align.bytes
  }
  let addr ← liftM <| pickInt (Prov := BasicProvenance ProvExtra) distr fun addr =>
    if addr ≤ 0 then false
    else if !(align.isAligned addr) then false
    else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
    else if self.allocations.any (fun a => a.live && a.overlaps addr size) then false
    else true
  let allocation : Allocation ProvExtra AllocExtra := {
    data := List.replicate size.bytesNat .Uninit
    addr := addr
    align := align
    kind := kind
    live := true
    extra := alloc_extra
  }
  let id : AllocId := ⟨self.allocations.len⟩
  let allocations := self.allocations.push allocation
  return ({ addr := addr, provenance := some (id, prov_extra) },
    { allocations := allocations })

def deallocate {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (kind : AllocationKind) (size : Size) (align : Align) :
    ResultPanicM (BasicMemory T ProvExtra AllocExtra) := do
  let some (id, _) := ptr.provenance
    | throwUb "deallocating invalid pointer"
  let allocation ← liftM (self.allocations.indexAtM id.id)
  if !allocation.live then
    throwUb "double-free"
  if ptr.addr != allocation.addr then
    throwUb "deallocating with pointer not to the beginning of its allocation"
  if kind != allocation.kind then
    throwUb "deallocating memory with mismatched allocation kind"
  if size != allocation.size then
    throwUb "deallocating with incorrect size information"
  if align != allocation.align then
    throwUb "deallocating with incorrect alignment information"
  let allocation' := { allocation with live := false }
  let allocations' ← liftM (self.allocations.setM id.id allocation')
  return { allocations := allocations' }

def checkPtr {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra)) (len : Size) :
    ResultPanicM (Option (AllocId × ProvExtra × Offset)) := do
  if len.isZero then
    return none
  let some (id, prov_extra) := ptr.provenance
    | throwUb "dereferencing pointer without provenance"
  let allocation ← liftM (self.allocations.indexAtM id.id)
  if !allocation.live then
    throwUb "dereferencing pointer to dead allocation"
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len.bytes > allocation.size.bytes then
    throwUb "dereferencing pointer outside the bounds of its allocation"
  let off ← liftM (unwrapOptM (Size.fromBytes offset_in_alloc)
    "BasicMemory.checkPtr: negative offset")
  return some (id, prov_extra, off)

def store {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (bytes : SpecList (AbstractByte (BasicProvenance ProvExtra)))
    (align : Align) :
    ResultPanicM (BasicMemory T ProvExtra AllocExtra) := do
  if !align.isAligned ptr.addr then
    throwUb "storing with unaligned pointer"
  let some (id, _, off) ← self.checkPtr ptr ⟨bytes.length⟩
    | return self
  let allocation ← liftM (self.allocations.indexAtM id.id)
  let data' ← liftM (allocation.data.writeSubsliceAtIndexM off.bytes bytes)
  let allocations' ← liftM (self.allocations.setM id.id { allocation with data := data' })
  return { allocations := allocations' }

def load {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (len : Size) (align : Align) :
    ResultPanicM (SpecList (AbstractByte (BasicProvenance ProvExtra))) := do
  if !align.isAligned ptr.addr then
    throwUb "loading with unaligned pointer"
  let some (id, _, off) ← self.checkPtr ptr len
    | return []
  let allocation ← liftM (self.allocations.indexAtM id.id)
  liftM (allocation.data.subsliceWithLengthM off.bytes len.bytes)

end BasicMemory

/-! ## 4. MiniRust Types & Values (`Lang/Types`, `Lang/Values`) -/

set_option genInjectivity true in
structure IntType where
  signed : Signedness
  size : Size

instance : BEq IntType where
  beq a b := a.signed == b.signed && a.size == b.size

instance : DecidableEq IntType
  | ⟨s1, z1⟩, ⟨s2, z2⟩ =>
    if hs : s1 = s2 then
      if hz : z1 = z2 then isTrue (by subst hs hz; rfl)
      else isFalse (fun h => hz (by cases h; rfl))
    else isFalse (fun h => hs (by cases h; rfl))

namespace IntType

def align? (T : Type) [Target T] (self : IntType) : Option Align :=
  match Align.fromBytes self.size.bytes with
  | some natural => some (min natural (Target.intMaxAlign T))
  | none => none

def U8 : IntType := ⟨.Unsigned, Size.fromBytesConst 1⟩
def U16 : IntType := ⟨.Unsigned, Size.fromBytesConst 2⟩
def U32 : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
def U64 : IntType := ⟨.Unsigned, Size.fromBytesConst 8⟩
def I8 : IntType := ⟨.Signed, Size.fromBytesConst 1⟩
def I16 : IntType := ⟨.Signed, Size.fromBytesConst 2⟩
def I32 : IntType := ⟨.Signed, Size.fromBytesConst 4⟩
def I64 : IntType := ⟨.Signed, Size.fromBytesConst 8⟩

def usizeTy (T : Type) [Target T] : IntType := ⟨.Unsigned, Target.ptrSize T⟩

def canRepresent (self : IntType) (i : Int) : Bool :=
  SpecInt.inBounds i self.signed self.size

def bringInBounds (self : IntType) (i : Int) : Int :=
  SpecInt.bringInBounds i self.signed self.size

end IntType

inductive PrimPattern where
  | PatternedInt (niches : SpecList (Int × Int))
  | PatternedPtrNonNull

inductive Discriminator where
  | Known : Int → Discriminator
  | Invalid
  | Branch (offset : Offset) (value_type : IntType) (fallback : Discriminator)
      (children : SpecMap (Int × Int) Discriminator)

mutual
  inductive Ty where
    | Int : IntType → Ty
    | Bool
    | Ptr : PtrType → Ty
    | PatternedPrim (ty : Ty) (pat : PrimPattern)
    | Tuple (sized_fields : List (Offset × Ty)) (sized_head_layout : TupleHeadLayout)
        (unsized_field : Option Ty)
    | Array (elem : Ty) (count : Int)
    | Enum (variants : SpecMap Int Variant) (discriminant_ty : IntType)
        (discriminator : Discriminator) (size : Size) (align : Align)

  structure Variant where
    ty : Ty
    tagger : SpecMap Offset (IntType × Int)
end

end

/-! ### Private recursive `Ty.beq` / `Ty.layout?` kernels (kept out of public `.olean`) -/

private def tupleHeadLayoutBeq (a b : TupleHeadLayout) : Bool :=
  a.«end» == b.«end» && a.align == b.align && a.packed_align == b.packed_align

private def layoutStrategyBeq : LayoutStrategy → LayoutStrategy → Bool
  | .Sized s1 a1, .Sized s2 a2 => s1 == s2 && a1 == a2
  | .Slice s1 a1, .Slice s2 a2 => s1 == s2 && a1 == a2
  | .Tuple h1 t1, .Tuple h2 t2 => tupleHeadLayoutBeq h1 h2 && layoutStrategyBeq t1 t2
  | _, _ => false

private def unsafeCellStrategyBeq : UnsafeCellStrategy → UnsafeCellStrategy → Bool
  | .Sized c1, .Sized c2 => c1 == c2
  | .Slice c1, .Slice c2 => c1 == c2
  | _, _ => false

private def pointeeInfoBeq (a b : PointeeInfo) : Bool :=
  layoutStrategyBeq a.layout b.layout && a.inhabited == b.inhabited &&
    unsafeCellStrategyBeq a.unsafe_cells b.unsafe_cells &&
    a.freeze == b.freeze && a.unpin == b.unpin

private def ptrTypeBeq : PtrType → PtrType → Bool
  | .Ref m1 p1, .Ref m2 p2 => m1 == m2 && pointeeInfoBeq p1 p2
  | .Box p1, .Box p2 => pointeeInfoBeq p1 p2
  | .Raw k1, .Raw k2 => k1 == k2
  | .FnPtr, .FnPtr => true
  | _, _ => false

private def primPatternBeq : PrimPattern → PrimPattern → Bool
  | .PatternedInt n1, .PatternedInt n2 => n1 == n2
  | .PatternedPtrNonNull, .PatternedPtrNonNull => true
  | _, _ => false

mutual
  private def discBeqAux (a b : Discriminator) : Bool :=
    match a with
    | .Known x => match b with | .Known y => x == y | .Invalid | .Branch _ _ _ _ => false
    | .Invalid => match b with | .Invalid => true | .Known _ | .Branch _ _ _ _ => false
    | .Branch o1 t1 f1 ⟨e1⟩ =>
      match b with
      | .Branch o2 t2 f2 ⟨e2⟩ =>
        o1 == o2 && t1 == t2 && discBeqAux f1 f2 && discBeqChildrenAux e1 e2
      | .Known _ | .Invalid => false
  termination_by structural a

  private def discBeqChildrenAux (a b : List ((Int × Int) × Discriminator)) : Bool :=
    match a with
    | [] => match b with | [] => true | _ :: _ => false
    | (k1, d1) :: r1 =>
      match b with
      | [] => false
      | (k2, d2) :: r2 => k1 == k2 && discBeqAux d1 d2 && discBeqChildrenAux r1 r2
  termination_by structural a
end

mutual
  private def tyBeqAux (a b : Ty) : Bool :=
    match a with
    | .Int x =>
      match b with
      | .Int y => x == y
      | .Bool | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
    | .Bool =>
      match b with
      | .Bool => true
      | .Int _ | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
    | .Ptr x =>
      match b with
      | .Ptr y => ptrTypeBeq x y
      | .Int _ | .Bool | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
    | .PatternedPrim t1 p1 =>
      match b with
      | .PatternedPrim t2 p2 => tyBeqAux t1 t2 && primPatternBeq p1 p2
      | .Int _ | .Bool | .Ptr _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
    | .Tuple f1 l1 u1 =>
      match b with
      | .Tuple f2 l2 u2 =>
        tyBeqFieldsAux f1 f2 && tupleHeadLayoutBeq l1 l2 && tyBeqOptAux u1 u2
      | .Int _ | .Bool | .Ptr _ | .PatternedPrim _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
    | .Array e1 c1 =>
      match b with
      | .Array e2 c2 => tyBeqAux e1 e2 && c1 == c2
      | .Int _ | .Bool | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Enum _ _ _ _ _ => false
    | .Enum ⟨v1⟩ dt1 disc1 s1 a1 =>
      match b with
      | .Enum ⟨v2⟩ dt2 disc2 s2 a2 =>
        tyBeqVariantEntriesAux v1 v2 && dt1 == dt2 && discBeqAux disc1 disc2 &&
          s1 == s2 && a1 == a2
      | .Int _ | .Bool | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ => false
  termination_by structural a

  private def variantBeqAux (a b : Variant) : Bool :=
    match a, b with
    | ⟨t1, tag1⟩, ⟨t2, tag2⟩ => tyBeqAux t1 t2 && tag1 == tag2
  termination_by structural a

  private def tyBeqFieldsAux (a b : List (Offset × Ty)) : Bool :=
    match a with
    | [] => match b with | [] => true | _ :: _ => false
    | (o1, t1) :: r1 =>
      match b with
      | [] => false
      | (o2, t2) :: r2 => o1 == o2 && tyBeqAux t1 t2 && tyBeqFieldsAux r1 r2
  termination_by structural a

  private def tyBeqOptAux (a b : Option Ty) : Bool :=
    match a with
    | none => match b with | none => true | some _ => false
    | some t1 => match b with | none => false | some t2 => tyBeqAux t1 t2
  termination_by structural a

  private def tyBeqVariantEntriesAux (a b : List (Int × Variant)) : Bool :=
    match a with
    | [] => match b with | [] => true | _ :: _ => false
    | (d1, v1) :: r1 =>
      match b with
      | [] => false
      | (d2, v2) :: r2 => d1 == d2 && variantBeqAux v1 v2 && tyBeqVariantEntriesAux r1 r2
  termination_by structural a
end

private def tyLayoutAux? (T : Type) [Target T] : Ty → Option LayoutStrategy
  | .Int int_type =>
    match int_type.align? T with
    | some align => some (.Sized int_type.size align)
    | none => none
  | .Bool => some (.Sized (Size.fromBytesConst 1) Align.ONE)
  | .Ptr p =>
    if p.metaKind == .None then
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T))
    else
      some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T))
  | .PatternedPrim ty _ => tyLayoutAux? T ty
  | .Enum _ _ _ size align => some (.Sized size align)
  | .Tuple _ sized_head_layout none =>
    let (size, align) := sized_head_layout.headSizeAndAlign
    some (.Sized size align)
  | .Tuple _ sized_head_layout (some tail_ty) =>
    match tyLayoutAux? T tail_ty with
    | some tail => some (.Tuple sized_head_layout tail)
    | none => none
  | .Array elem count =>
    if count < 0 then none
    else
      match tyLayoutAux? T elem with
      | some (.Sized elemSize elemAlign) =>
        match Size.fromBytes (elemSize.bytes * count) with
        | some totalSize => some (.Sized totalSize elemAlign)
        | none => none
      | _ => none

public section

def Ty.beqComplex (a b : Ty) : _root_.Bool := tyBeqAux a b
def Ty.layoutComplex? (T : Type) [Target T] (ty : Ty) : Option LayoutStrategy := tyLayoutAux? T ty

end

@[expose] public section

def Ty.beq (a b : Ty) : _root_.Bool :=
  match a with
  | .Int x =>
    match b with
    | .Int y => x == y
    | .Bool | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
  | .Bool =>
    match b with
    | .Bool => true
    | .Int _ | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => false
  | .Ptr _ | .PatternedPrim _ _ | .Tuple _ _ _ | .Array _ _ | .Enum _ _ _ _ _ => Ty.beqComplex a b

instance : BEq Ty := ⟨Ty.beq⟩
instance : Inhabited Ty := ⟨.Bool⟩

def unitTy : Ty :=
  .Tuple [] ⟨Size.ZERO, Align.ONE, none⟩ none

namespace Ty

def layout? (T : Type) [Target T] : Ty → Option LayoutStrategy
  | .Int int_type =>
    match int_type.align? T with
    | some align => some (.Sized int_type.size align)
    | none => none
  | .Bool => some (.Sized (Size.fromBytesConst 1) Align.ONE)
  | .Ptr p =>
    if p.metaKind == .None then
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T))
    else
      some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T))
  | .Enum _ _ _ size align => some (.Sized size align)
  | ty@(.PatternedPrim _ _) | ty@(.Tuple _ _ _) | ty@(.Array _ _) => Ty.layoutComplex? T ty

end Ty

/-- High-level mathematical values of MiniRust (`spec/lang/values.md`). -/
inductive Value (Prov : Type) where
  | Int : Int → Value Prov
  | Bool : Bool → Value Prov
  | Ptr : Pointer Prov → Value Prov
  | Tuple : List (Value Prov) → Value Prov
  | Variant (discriminant : Int) (data : Value Prov)

instance {Prov : Type} : Inhabited (Value Prov) := ⟨.Bool false⟩

structure Place (Prov : Type) where
  ptr : Pointer Prov
  aligned : Bool

def unitValue {Prov : Type} : Value Prov := .Tuple []

/-! ## 5. MiniRust Syntax (`Lang/Syntax`) -/

structure FnName where
  raw : Name

instance : BEq FnName where
  beq a b := a.raw.raw == b.raw.raw

instance : Ord FnName where
  compare a b := compare a.raw.raw b.raw.raw

structure LocalName where
  raw : Name

instance : BEq LocalName where
  beq a b := a.raw.raw == b.raw.raw

instance : Ord LocalName where
  compare a b := compare a.raw.raw b.raw.raw

structure BbName where
  raw : Name

instance : BEq BbName where
  beq a b := a.raw.raw == b.raw.raw

instance : Ord BbName where
  compare a b := compare a.raw.raw b.raw.raw

inductive Constant where
  | Int : Int → Constant
  | Bool : Bool → Constant
  | FnPointer : FnName → Constant
  | PointerWithoutProvenance : Address → Constant

inductive IntUnOp where
  | Neg
  | BitNot

inductive CastOp where
  | IntToInt : IntType → CastOp
  | Transmute : Ty → CastOp

inductive UnOp where
  | Int : IntUnOp → UnOp
  | Cast : CastOp → UnOp

inductive IntBinOp where
  | Add | AddUnchecked
  | Sub | SubUnchecked
  | Mul | MulUnchecked
  | Div | DivExact
  | Rem
  | Shl | ShlUnchecked
  | Shr | ShrUnchecked
  | BitAnd | BitOr | BitXor

inductive IntBinOpWithOverflow where
  | Add | Sub | Mul

inductive RelOp where
  | Lt | Gt | Le | Ge | Eq | Ne

inductive BinOp where
  | Int : IntBinOp → BinOp
  | IntWithOverflow : IntBinOpWithOverflow → BinOp
  | Rel : RelOp → BinOp
  | PtrOffset (inbounds : Bool)

mutual
  inductive ValueExpr where
    | Constant : Constant → Ty → ValueExpr
    | Tuple : List ValueExpr → Ty → ValueExpr
    | Variant (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    | GetDiscriminant (place : PlaceExpr)
    | Load (source : PlaceExpr)
    | AddrOf (target : PlaceExpr) (ptr_ty : PtrType)
    | UnOp (operator : UnOp) (operand : ValueExpr)
    | BinOp (operator : BinOp) (left : ValueExpr) (right : ValueExpr)

  inductive PlaceExpr where
    | Local : LocalName → PlaceExpr
    | Deref (operand : ValueExpr) (ty : Ty)
    | Field (root : PlaceExpr) (field : Int)
    | Index (root : PlaceExpr) (index : ValueExpr)
    | Downcast (root : PlaceExpr) (discriminant : Int)
end

inductive ArgumentExpr where
  | ByValue : ValueExpr → ArgumentExpr
  | InPlace : PlaceExpr → ArgumentExpr

inductive CallingConvention where
  | Rust
  | C

inductive IntrinsicOp where
  | Abort
  | Assume

inductive Statement where
  | Assign (destination : PlaceExpr) (source : ValueExpr)
  | PlaceMention : PlaceExpr → Statement
  | SetDiscriminant (destination : PlaceExpr) (value : Int)
  | Validate (place : PlaceExpr) (fn_entry : Bool)
  | Deinit (place : PlaceExpr)
  | StorageLive : LocalName → Statement
  | StorageDead : LocalName → Statement

inductive Terminator where
  | Goto : BbName → Terminator
  | Switch (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
  | Unreachable
  | Intrinsic (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret : PlaceExpr)
      (next_block : Option BbName)
  | Call (callee : ValueExpr) (calling_convention : CallingConvention)
      (arguments : SpecList ArgumentExpr) (ret : PlaceExpr)
      (next_block : Option BbName)
  | Return

structure BasicBlock where
  statements : SpecList Statement
  terminator : Terminator

structure Function where
  locals : SpecMap LocalName Ty
  args : SpecList LocalName
  ret : LocalName
  calling_convention : CallingConvention
  blocks : SpecMap BbName BasicBlock
  start : BbName

structure Program where
  functions : SpecMap FnName Function
  start : FnName

end

/-! ## 6. Private `Repr` Implementations & Thin Public Instances -/

private def reprIntTypeAux (x : IntType) (_ : Nat) : Std.Format :=
  Std.Format.text "{ signed := " ++ repr x.signed ++ ", size := " ++ repr x.size ++ " }"

private def reprFnNameAux (x : FnName) (_ : Nat) : Std.Format :=
  Std.Format.text "{ raw := " ++ repr x.raw ++ " }"

private def reprLocalNameAux (x : LocalName) (_ : Nat) : Std.Format :=
  Std.Format.text "{ raw := " ++ repr x.raw ++ " }"

private def reprBbNameAux (x : BbName) (_ : Nat) : Std.Format :=
  Std.Format.text "{ raw := " ++ repr x.raw ++ " }"

private def reprAllocIdAux (x : AllocId) (_ : Nat) : Std.Format :=
  Std.Format.text "{ id := " ++ repr x.id ++ " }"

private def reprThinPointerAux {Prov : Type} [Repr Prov] (x : ThinPointer Prov) (_ : Nat) :
    Std.Format :=
  Std.Format.text "{ addr := " ++ repr x.addr ++ ", provenance := " ++ repr x.provenance ++ " }"

private def reprPointerMetaAux {Prov : Type} [Repr Prov] (x : PointerMeta Prov) (p : Nat) :
    Std.Format :=
  match x with
  | .ElementCount n => Repr.addAppParen (Std.Format.text "PointerMeta.ElementCount " ++ reprArg n) p

private def reprPointerAux {Prov : Type} [Repr Prov] (x : Pointer Prov) (_ : Nat) : Std.Format :=
  let metaFmt := match x.metadata with
    | none => Std.Format.text "none"
    | some m => Std.Format.text "(some " ++ reprPointerMetaAux m 1025 ++ ")"
  Std.Format.text "{ thin_pointer := " ++ reprThinPointerAux x.thin_pointer 0 ++
    ", metadata := " ++ metaFmt ++ " }"

private def reprPlaceAux {Prov : Type} [Repr Prov] (x : Place Prov) (_ : Nat) : Std.Format :=
  Std.Format.text "{ ptr := " ++ reprPointerAux x.ptr 0 ++ ", aligned := " ++ repr x.aligned ++ " }"

private def reprAllocKindAux : AllocationKind → Std.Format
  | .Stack => Std.Format.text "AllocationKind.Stack"
  | .Heap => Std.Format.text "AllocationKind.Heap"
  | .Global => Std.Format.text "AllocationKind.Global"
  | .Function => Std.Format.text "AllocationKind.Function"

private def reprAbstractByteAux {Prov : Type} [Repr Prov] : AbstractByte Prov → Std.Format
  | .Uninit => Std.Format.text "AbstractByte.Uninit"
  | .Init b none => Std.Format.text "(AbstractByte.Init " ++ reprArg b ++ " none)"
  | .Init b (some frag) =>
    Std.Format.text "(AbstractByte.Init " ++ reprArg b ++ " (some { provenance := " ++
      repr frag.provenance ++ ", position := " ++ repr frag.position ++ " }))"

private def reprListAux {α : Type} (f : α → Std.Format) (xs : List α) : Std.Format :=
  Std.Format.text "[" ++ Std.Format.joinSep (xs.map f) ", " ++ "]"

private def reprBasicMemoryAux {T ProvExtra AllocExtra : Type} [Repr ProvExtra] [Repr AllocExtra]
    (m : BasicMemory T ProvExtra AllocExtra) (_ : Nat) : Std.Format :=
  letI : Repr AllocId := ⟨reprAllocIdAux⟩
  let reprAlloc (a : Allocation ProvExtra AllocExtra) : Std.Format :=
    Std.Format.text "{ data := " ++ reprListAux reprAbstractByteAux a.data ++
      ", addr := " ++ repr a.addr ++ ", align := " ++ repr a.align ++
      ", kind := " ++ reprAllocKindAux a.kind ++ ", live := " ++ repr a.live ++
      ", extra := " ++ repr a.extra ++ " }"
  Std.Format.text "{ allocations := " ++ reprListAux reprAlloc m.allocations ++ " }"

private def reprValueAux {Prov : Type} [Repr Prov] : Nat → Value Prov → Nat → Std.Format
  | 0, _, _ => Std.Format.text "..."
  | _ + 1, .Int n, p => Repr.addAppParen (Std.Format.text "Value.Int " ++ reprArg n) p
  | _ + 1, .Bool b, p => Repr.addAppParen (Std.Format.text "Value.Bool " ++ reprArg b) p
  | _ + 1, .Ptr ptr, p =>
    Repr.addAppParen (Std.Format.text "Value.Ptr " ++ reprPointerAux ptr 1025) p
  | fuel + 1, .Tuple vs, p =>
    Repr.addAppParen (Std.Format.text "Value.Tuple " ++
      reprListAux (fun v => reprValueAux fuel v 0) vs) p
  | fuel + 1, .Variant d v, p =>
    Repr.addAppParen (Std.Format.text "Value.Variant " ++ reprArg d ++ " " ++
      reprValueAux fuel v 1025) p

private def reprTyAux : Nat → Ty → Nat → Std.Format
  | 0, _, _ => Std.Format.text "..."
  | _ + 1, .Int it, p =>
    Repr.addAppParen (Std.Format.text "Ty.Int " ++ reprIntTypeAux it 1025) p
  | _ + 1, .Bool, _ => Std.Format.text "Ty.Bool"
  | _ + 1, .Ptr _, _ => Std.Format.text "Ty.Ptr ..."
  | fuel + 1, .PatternedPrim ty _, p =>
    Repr.addAppParen (Std.Format.text "Ty.PatternedPrim " ++ reprTyAux fuel ty 1025 ++ " ...") p
  | fuel + 1, .Tuple fs _ u, p =>
    let fsFmt := reprListAux (fun (o, t) => Std.Format.text "(" ++ repr o ++ ", " ++
      reprTyAux fuel t 0 ++ ")") fs
    let uFmt := match u with
      | none => Std.Format.text "none"
      | some t => Std.Format.text "(some " ++ reprTyAux fuel t 1025 ++ ")"
    Repr.addAppParen (Std.Format.text "Ty.Tuple " ++ fsFmt ++ " ... " ++ uFmt) p
  | fuel + 1, .Array e c, p =>
    Repr.addAppParen (Std.Format.text "Ty.Array " ++ reprTyAux fuel e 1025 ++ " " ++ reprArg c) p
  | _ + 1, .Enum _ dt _ sz al, p =>
    Repr.addAppParen (Std.Format.text "Ty.Enum ... " ++ reprIntTypeAux dt 1025 ++ " ... " ++
      reprArg sz ++ " " ++ reprArg al) p

public section

def IntType.reprPrec (x : IntType) (p : Nat) : Std.Format := reprIntTypeAux x p
instance : Repr IntType := ⟨IntType.reprPrec⟩

def FnName.reprPrec (x : FnName) (p : Nat) : Std.Format := reprFnNameAux x p
instance : Repr FnName := ⟨FnName.reprPrec⟩

def LocalName.reprPrec (x : LocalName) (p : Nat) : Std.Format := reprLocalNameAux x p
instance : Repr LocalName := ⟨LocalName.reprPrec⟩

def BbName.reprPrec (x : BbName) (p : Nat) : Std.Format := reprBbNameAux x p
instance : Repr BbName := ⟨BbName.reprPrec⟩

def AllocId.reprPrec (x : AllocId) (p : Nat) : Std.Format := reprAllocIdAux x p
instance : Repr AllocId := ⟨AllocId.reprPrec⟩

def ThinPointer.reprPrec {Prov : Type} [Repr Prov] (x : ThinPointer Prov) (p : Nat) : Std.Format :=
  reprThinPointerAux x p
instance {Prov : Type} [Repr Prov] : Repr (ThinPointer Prov) := ⟨ThinPointer.reprPrec⟩

def Place.reprPrec {Prov : Type} [Repr Prov] (x : Place Prov) (p : Nat) : Std.Format :=
  reprPlaceAux x p
instance {Prov : Type} [Repr Prov] : Repr (Place Prov) := ⟨Place.reprPrec⟩

def BasicMemory.reprPrec {T ProvExtra AllocExtra : Type} [Repr ProvExtra] [Repr AllocExtra]
    (m : BasicMemory T ProvExtra AllocExtra) (p : Nat) : Std.Format :=
  reprBasicMemoryAux m p
instance {T ProvExtra AllocExtra : Type} [Repr ProvExtra] [Repr AllocExtra] :
    Repr (BasicMemory T ProvExtra AllocExtra) := ⟨BasicMemory.reprPrec⟩

def Value.reprPrec {Prov : Type} [Repr Prov] (v : Value Prov) (p : Nat) : Std.Format :=
  reprValueAux 64 v p
instance {Prov : Type} [Repr Prov] : Repr (Value Prov) := ⟨Value.reprPrec⟩

def Ty.reprPrec (ty : Ty) (p : Nat) : Std.Format := reprTyAux 64 ty p
instance : Repr Ty := ⟨Ty.reprPrec⟩

end

end LeanQbe.T.Frontend.MiniRustSpec
