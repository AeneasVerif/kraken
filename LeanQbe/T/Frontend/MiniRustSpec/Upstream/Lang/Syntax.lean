/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Values

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Transparent wrapper types for MiniRust AST identifiers (`spec/lang/syntax.md`). -/
structure FnName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord FnName where compare a b := compare a.raw.raw b.raw.raw

structure GlobalName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord GlobalName where compare a b := compare a.raw.raw b.raw.raw

structure VTableName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord VTableName where compare a b := compare a.raw.raw b.raw.raw

structure TraitMethodName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord TraitMethodName where compare a b := compare a.raw.raw b.raw.raw

structure LocalName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord LocalName where compare a b := compare a.raw.raw b.raw.raw

structure BbName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord BbName where compare a b := compare a.raw.raw b.raw.raw

/-- A pointer into a global allocation (`Relocation`). -/
structure Relocation where
  name : GlobalName
  offset : Offset
  deriving Repr, BEq, DecidableEq, Ord

/-- Compile-time constant values (`Constant`). -/
inductive Constant where
  | Int : Int → Constant
  | Bool : Bool → Constant
  | GlobalPointer : Relocation → Constant
  | FnPointer : FnName → Constant
  | VTablePointer : VTableName → Constant
  | PointerWithoutProvenance : Address → Constant
  deriving Repr, BEq, Ord

inductive IntUnOp where
  | Neg
  | BitNot
  | CountOnes
  deriving Repr, BEq, DecidableEq, Ord

inductive CastOp where
  | IntToInt : IntType → CastOp
  | Transmute : Ty → CastOp
  deriving Repr, BEq

inductive UnOp where
  | Int : IntUnOp → UnOp
  | Cast : CastOp → UnOp
  | GetThinPointer
  | GetMetadata
  | ComputeSize : Ty → UnOp
  | ComputeAlign : Ty → UnOp
  | VTableMethodLookup : TraitMethodName → UnOp
  deriving Repr, BEq

inductive IntBinOp where
  | Add
  | AddUnchecked
  | Sub
  | SubUnchecked
  | Mul
  | MulUnchecked
  | Div
  | DivExact
  | Rem
  | Shl
  | ShlUnchecked
  | Shr
  | ShrUnchecked
  | BitAnd
  | BitOr
  | BitXor
  deriving Repr, BEq, DecidableEq, Ord

inductive IntBinOpWithOverflow where
  | Add
  | Sub
  | Mul
  deriving Repr, BEq, DecidableEq, Ord

inductive RelOp where
  | Lt
  | Gt
  | Le
  | Ge
  | Eq
  | Ne
  | Cmp
  deriving Repr, BEq, DecidableEq, Ord

inductive BinOp where
  | Int : IntBinOp → BinOp
  | IntWithOverflow : IntBinOpWithOverflow → BinOp
  | Rel : RelOp → BinOp
  | PtrOffset (inbounds : Bool)
  | PtrOffsetFrom (inbounds : Bool) (nonneg : Bool)
  | ConstructWidePointer : PtrType → BinOp
  deriving Repr, BEq

mutual
  /-- Value expressions evaluating to `Value` (`spec/lang/syntax.md`). -/
  inductive ValueExpr where
    | Constant : Constant → Ty → ValueExpr
    | Tuple : List ValueExpr → Ty → ValueExpr
    | Union (field : Int) (expr : ValueExpr) (union_ty : Ty)
    | Variant (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    | GetDiscriminant (place : PlaceExpr)
    | Load (source : PlaceExpr)
    | AddrOf (target : PlaceExpr) (ptr_ty : PtrType)
    | UnOp (operator : UnOp) (operand : ValueExpr)
    | BinOp (operator : BinOp) (left : ValueExpr) (right : ValueExpr)
    deriving Repr

  /-- Place expressions evaluating to `Place` (`spec/lang/syntax.md`). -/
  inductive PlaceExpr where
    | Local : LocalName → PlaceExpr
    | Deref (operand : ValueExpr) (ty : Ty)
    | Field (root : PlaceExpr) (field : Int)
    | Index (root : PlaceExpr) (index : ValueExpr)
    | Downcast (root : PlaceExpr) (discriminant : Int)
    deriving Repr
end

mutual
  def ValueExpr.beq : ValueExpr → ValueExpr → Bool
    | .Constant c1 t1, .Constant c2 t2 => c1 == c2 && t1 == t2
    | .Tuple e1 t1, .Tuple e2 t2 => ValueExpr.beqList e1 e2 && t1 == t2
    | .Union f1 e1 t1, .Union f2 e2 t2 => f1 == f2 && ValueExpr.beq e1 e2 && t1 == t2
    | .Variant d1 e1 t1, .Variant d2 e2 t2 => d1 == d2 && ValueExpr.beq e1 e2 && t1 == t2
    | .GetDiscriminant p1, .GetDiscriminant p2 => PlaceExpr.beq p1 p2
    | .Load p1, .Load p2 => PlaceExpr.beq p1 p2
    | .AddrOf p1 t1, .AddrOf p2 t2 => PlaceExpr.beq p1 p2 && t1 == t2
    | .UnOp o1 e1, .UnOp o2 e2 => o1 == o2 && ValueExpr.beq e1 e2
    | .BinOp o1 l1 r1, .BinOp o2 l2 r2 =>
      o1 == o2 && ValueExpr.beq l1 l2 && ValueExpr.beq r1 r2
    | _, _ => false

  def PlaceExpr.beq : PlaceExpr → PlaceExpr → Bool
    | .Local n1, .Local n2 => n1 == n2
    | .Deref e1 t1, .Deref e2 t2 => ValueExpr.beq e1 e2 && t1 == t2
    | .Field r1 f1, .Field r2 f2 => PlaceExpr.beq r1 r2 && f1 == f2
    | .Index r1 i1, .Index r2 i2 => PlaceExpr.beq r1 r2 && ValueExpr.beq i1 i2
    | .Downcast r1 d1, .Downcast r2 d2 => PlaceExpr.beq r1 r2 && d1 == d2
    | _, _ => false

  def ValueExpr.beqList : List ValueExpr → List ValueExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => ValueExpr.beq x y && ValueExpr.beqList xs ys
    | _, _ => false
end

instance : BEq ValueExpr := ⟨ValueExpr.beq⟩
instance : BEq PlaceExpr := ⟨PlaceExpr.beq⟩

instance : Inhabited ValueExpr := ⟨.Constant (.Bool false) .Bool⟩
instance : Inhabited PlaceExpr := ⟨.Local default⟩

inductive ArgumentExpr where
  | ByValue : ValueExpr → ArgumentExpr
  | InPlace : PlaceExpr → ArgumentExpr
  deriving Repr, BEq

inductive CallingConvention where
  | Rust
  | C
  deriving Repr, BEq, DecidableEq, Ord

inductive IntrinsicLockOp where
  | Acquire
  | Release
  | Create
  deriving Repr, BEq, DecidableEq, Ord

inductive IntrinsicOp where
  | Abort
  | Assume
  | Exit
  | PrintStdout
  | PrintStderr
  | Allocate
  | Deallocate
  | Spawn
  | Join
  | RawEq
  | AtomicStore
  | AtomicLoad
  | AtomicCompareExchange
  | AtomicFetchAndOp : IntBinOp → IntrinsicOp
  | Lock : IntrinsicLockOp → IntrinsicOp
  | PointerExposeProvenance
  | PointerWithExposedProvenance
  | GetUnwindPayload
  deriving Repr, BEq, DecidableEq, Ord

inductive Statement where
  | Assign (destination : PlaceExpr) (source : ValueExpr)
  | PlaceMention : PlaceExpr → Statement
  | SetDiscriminant (destination : PlaceExpr) (value : Int)
  | Validate (place : PlaceExpr) (fn_entry : Bool)
  | Deinit (place : PlaceExpr)
  | StorageLive : LocalName → Statement
  | StorageDead : LocalName → Statement
  deriving Repr, BEq

inductive Terminator where
  | Goto : BbName → Terminator
  | Switch (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
  | Unreachable
  | Intrinsic (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret : PlaceExpr)
      (next_block : Option BbName)
  | Call (callee : ValueExpr) (calling_convention : CallingConvention)
      (arguments : SpecList ArgumentExpr) (ret : PlaceExpr)
      (next_block : Option BbName) (unwind_block : Option BbName)
  | Return
  | StartUnwind (unwind_payload : ValueExpr) (unwind_block : BbName)
  | StopUnwind : BbName → Terminator
  | ResumeUnwind
  deriving Repr, BEq

inductive BbKind where
  | Regular
  | Cleanup
  | Catch
  | Terminate
  deriving Repr, BEq, DecidableEq, Ord

structure BasicBlock where
  statements : SpecList Statement
  terminator : Terminator
  kind : BbKind
  deriving Repr, BEq

structure Function where
  locals : SpecMap LocalName Ty
  args : SpecList LocalName
  ret : LocalName
  calling_convention : CallingConvention
  blocks : SpecMap BbName BasicBlock
  start : BbName
  implicit_writes : Bool
  deriving Repr, BEq

structure Global where
  bytes : SpecList (Option UInt8)
  relocations : SpecList (Offset × Relocation)
  align : Align
  deriving Repr, BEq

structure VTable where
  trait_name : TraitName
  size : Size
  align : Align
  cells : SpecList (Offset × Size)
  methods : SpecMap TraitMethodName FnName
  deriving Repr, BEq, Inhabited

structure Program where
  functions : SpecMap FnName Function
  start : FnName
  globals : SpecMap GlobalName Global
  traits : SpecMap TraitName (SpecSet TraitMethodName)
  vtables : SpecMap VTableName VTable
  deriving Repr, BEq

namespace LayoutStrategy

/-- Compute dynamic size and alignment given pointer metadata and a vtable lookup oracle
(`spec/lang/types.md`). -/
def computeSizeAndAlign {Prov : Type}
    (self : LayoutStrategy)
    (metaOpt : Option (PointerMeta Prov))
    (vtables : ThinPointer Prov → PanicM VTable) : PanicM (Size × Align) := do
  match self, metaOpt with
  | .Sized size align, none => return (size, align)
  | .Slice elemSize align, some (.ElementCount count) => do
    let total ← elemSize.mulM count
    return (total, align)
  | .TraitObject _, some (.VTablePointer vtablePtr) => do
    let vtable ← vtables vtablePtr
    return (vtable.size, vtable.align)
  | .Tuple head tail, some metaVal => do
    let (tailSize, tailAlign) ← tail.computeSizeAndAlign (some metaVal) vtables
    return head.fullSizeAndAlign tailSize tailAlign
  | _, _ => specPanic "pointer meta data does not match type"

end LayoutStrategy

end

end MiniRust
