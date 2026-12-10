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
  deriving Repr, BEq, DecidableEq, Inhabited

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
  deriving Repr, BEq, DecidableEq, Inhabited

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
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

inductive PointerMeta (Prov : Type) where
  | ElementCount : Int → PointerMeta Prov
  deriving Repr, BEq, DecidableEq, Ord

structure Pointer (Prov : Type) where
  thin_pointer : ThinPointer Prov
  metadata : Option (PointerMeta Prov)
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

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
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

namespace TupleHeadLayout
def headSizeAndAlign (self : TupleHeadLayout) : Size × Align :=
  (self.«end».alignTo self.align, self.align)
end TupleHeadLayout

inductive LayoutStrategy where
  | Sized : Size → Align → LayoutStrategy
  | Slice : Size → Align → LayoutStrategy
  | Tuple (head : TupleHeadLayout) (tail : LayoutStrategy)
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

inductive UnsafeCellStrategy where
  | Sized (cells : SpecList (Offset × Size))
  | Slice (element_cells : SpecList (Offset × Size))
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

structure PointeeInfo where
  layout : LayoutStrategy
  inhabited : Bool
  unsafe_cells : UnsafeCellStrategy
  freeze : Bool
  unpin : Bool
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

inductive PointerMetaKind where
  | None
  | ElementCount
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

inductive PtrType where
  | Ref (mutbl : Mutability) (pointee : PointeeInfo)
  | Box (pointee : PointeeInfo)
  | Raw (meta_kind : PointerMetaKind)
  | FnPtr
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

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
  deriving Repr, BEq, DecidableEq, Ord

inductive AbstractByte (Prov : Type) where
  | Uninit
  | Init : UInt8 → Option (ProvenanceFrag Prov) → AbstractByte Prov
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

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
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

/-! ## 3. Basic Memory Model (`Mem/Basic`) -/

structure AllocId where
  id : Int
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

abbrev BasicProvenance (Extra : Type) := AllocId × Extra

structure Allocation (ProvExtra AllocExtra : Type) where
  data : SpecList (AbstractByte (BasicProvenance ProvExtra))
  addr : Address
  align : Align
  kind : AllocationKind
  live : Bool
  extra : AllocExtra
  deriving Repr, BEq, Inhabited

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
  deriving Repr, BEq, Inhabited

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

structure IntType where
  signed : Signedness
  size : Size
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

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
  deriving Repr, BEq, DecidableEq, Ord

inductive Discriminator where
  | Known : Int → Discriminator
  | Invalid
  | Branch (offset : Offset) (value_type : IntType) (fallback : Discriminator)
      (children : SpecMap (Int × Int) Discriminator)
  deriving Repr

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
    deriving Repr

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
    | .Enum ⟨v1⟩ dt1 disc1 s1 a1, .Enum ⟨v2⟩ dt2 disc2 s2 a2 =>
      Ty.beqVariantEntries v1 v2 && dt1 == dt2 && disc1 == disc2 && s1 == s2 && a1 == a2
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
  | .PatternedPrim ty _ => ty.layout? T
  | .Enum _ _ _ size align => some (.Sized size align)
  | .Tuple _ sized_head_layout none =>
    let (size, align) := sized_head_layout.headSizeAndAlign
    some (.Sized size align)
  | .Tuple _ sized_head_layout (some tail_ty) =>
    match tail_ty.layout? T with
    | some tail => some (.Tuple sized_head_layout tail)
    | none => none
  | .Array elem count =>
    if count < 0 then none
    else
      match elem.layout? T with
      | some (.Sized elemSize elemAlign) =>
        match Size.fromBytes (elemSize.bytes * count) with
        | some totalSize => some (.Sized totalSize elemAlign)
        | none => none
      | _ => none

end Ty

/-- High-level mathematical values of MiniRust (`spec/lang/values.md`). -/
inductive Value (Prov : Type) where
  | Int : Int → Value Prov
  | Bool : Bool → Value Prov
  | Ptr : Pointer Prov → Value Prov
  | Tuple : List (Value Prov) → Value Prov
  | Variant (discriminant : Int) (data : Value Prov)
  deriving Repr

instance {Prov : Type} : Inhabited (Value Prov) := ⟨.Bool false⟩

structure Place (Prov : Type) where
  ptr : Pointer Prov
  aligned : Bool
  deriving Repr, BEq, Ord, Inhabited

def unitValue {Prov : Type} : Value Prov := .Tuple []

/-! ## 5. MiniRust Syntax (`Lang/Syntax`) -/

structure FnName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

structure LocalName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord LocalName where
  compare a b := compare a.raw.raw b.raw.raw

structure BbName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord BbName where
  compare a b := compare a.raw.raw b.raw.raw

inductive Constant where
  | Int : Int → Constant
  | Bool : Bool → Constant
  | FnPointer : FnName → Constant
  | PointerWithoutProvenance : Address → Constant
  deriving Repr, BEq, Ord

inductive IntUnOp where
  | Neg
  | BitNot
  deriving Repr, BEq, DecidableEq, Ord

inductive CastOp where
  | IntToInt : IntType → CastOp
  | Transmute : Ty → CastOp
  deriving Repr

inductive UnOp where
  | Int : IntUnOp → UnOp
  | Cast : CastOp → UnOp
  deriving Repr

inductive IntBinOp where
  | Add | AddUnchecked
  | Sub | SubUnchecked
  | Mul | MulUnchecked
  | Div | DivExact
  | Rem
  | Shl | ShlUnchecked
  | Shr | ShrUnchecked
  | BitAnd | BitOr | BitXor
  deriving Repr, BEq, DecidableEq, Ord

inductive IntBinOpWithOverflow where
  | Add | Sub | Mul
  deriving Repr, BEq, DecidableEq, Ord

inductive RelOp where
  | Lt | Gt | Le | Ge | Eq | Ne
  deriving Repr, BEq, DecidableEq, Ord

inductive BinOp where
  | Int : IntBinOp → BinOp
  | IntWithOverflow : IntBinOpWithOverflow → BinOp
  | Rel : RelOp → BinOp
  | PtrOffset (inbounds : Bool)
  deriving Repr, BEq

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
    deriving Repr

  inductive PlaceExpr where
    | Local : LocalName → PlaceExpr
    | Deref (operand : ValueExpr) (ty : Ty)
    | Field (root : PlaceExpr) (field : Int)
    | Index (root : PlaceExpr) (index : ValueExpr)
    | Downcast (root : PlaceExpr) (discriminant : Int)
    deriving Repr
end

instance : Inhabited ValueExpr := ⟨.Constant (.Bool false) .Bool⟩
instance : Inhabited PlaceExpr := ⟨.Local default⟩

inductive ArgumentExpr where
  | ByValue : ValueExpr → ArgumentExpr
  | InPlace : PlaceExpr → ArgumentExpr
  deriving Repr

inductive CallingConvention where
  | Rust
  | C
  deriving Repr, BEq, DecidableEq, Ord

inductive IntrinsicOp where
  | Abort
  | Assume
  deriving Repr, BEq, DecidableEq, Ord

inductive Statement where
  | Assign (destination : PlaceExpr) (source : ValueExpr)
  | PlaceMention : PlaceExpr → Statement
  | SetDiscriminant (destination : PlaceExpr) (value : Int)
  | Validate (place : PlaceExpr) (fn_entry : Bool)
  | Deinit (place : PlaceExpr)
  | StorageLive : LocalName → Statement
  | StorageDead : LocalName → Statement
  deriving Repr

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
  deriving Repr

structure BasicBlock where
  statements : SpecList Statement
  terminator : Terminator
  deriving Repr

structure Function where
  locals : SpecMap LocalName Ty
  args : SpecList LocalName
  ret : LocalName
  calling_convention : CallingConvention
  blocks : SpecMap BbName BasicBlock
  start : BbName
  deriving Repr

structure Program where
  functions : SpecMap FnName Function
  start : FnName
  deriving Repr

end

end LeanQbe.T.Frontend.MiniRustSpec
