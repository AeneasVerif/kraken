/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.Layout

/-!
# Monomorphic Basic-Block MiniRust AST (`MiniRust.Syntax`)

AeneasBelt / `specr`-faithful monomorphic basic-block MiniRust AST:
- Places (`PlaceExpr`): `local`, `deref`, `field`, `index`
- Values (`ValueExpr`): `constInt`, `constBool`, `load`, `addrOf`, `unOp`, `binOp`, `cast`, `tuple`
- Statements (`Stmt`): `assign`, `storageLive`, `storageDead`, `deinit`, `nop`
- Terminators (`Terminator`): `goto`, `switchInt`, `call`, `ret`, `abort`, `unreachable`
- Functions (`MrFunc`) and Programs (`MrProgram`).

Zero external dependencies (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

@[expose] public section

/-! ## 1. Identifiers & Operators -/

/-- Local variable index (0-indexed into `MrFunc.locals`). -/
abbrev LocalId := Nat

/-- Basic block index (0-indexed into `MrFunc.blocks`). -/
abbrev BbId := Nat

/-- Monomorphic function symbol name. -/
abbrev FnName := String

/-- Unary operators on scalars. -/
inductive UnOp where
  | neg (it : IntType)
  | bitNot (it : IntType)
  | boolNot
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators on scalars (wrapping integer arithmetic, division/rem, bitwise, shifts,
and comparisons). -/
inductive BinOp where
  | add (it : IntType)
  | sub (it : IntType)
  | mul (it : IntType)
  | div (it : IntType)
  | rem (it : IntType)
  | bitAnd (it : IntType)
  | bitOr (it : IntType)
  | bitXor (it : IntType)
  | shl (it : IntType)
  | shr (it : IntType)
  | eq (it : IntType)
  | ne (it : IntType)
  | lt (it : IntType)
  | le (it : IntType)
  | gt (it : IntType)
  | ge (it : IntType)
  | ptrAdd
  deriving DecidableEq, Repr, Inhabited

/-- Scalar cast operators. -/
inductive CastOp where
  | intToInt (src dst : IntType)
  | boolToInt (dst : IntType)
  | intToPtr (src : IntType)
  | ptrToInt (dst : IntType)
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Places & Value Expressions -/

mutual
  /-- MiniRust place expression (denotes a memory/local location with type `ty`). -/
  inductive PlaceExpr where
    | local (id : LocalId)
    | deref (ptr : ValueExpr) (ty : MrType)
    | field (base : PlaceExpr) (idx : Nat) (ty : MrType)
    | index (base : PlaceExpr) (idx : ValueExpr) (elemTy : MrType) (bound : Option Nat := none)
    | downcast (base : PlaceExpr) (tagTy : IntType) (variant : Nat) (payloadTy : MrType)
    deriving Repr, Inhabited

  /-- MiniRust value expression (evaluates to a typed runtime value). -/
  inductive ValueExpr where
    | constInt (it : IntType) (val : BitVec it.bits)
    | constBool (val : Bool)
    | load (place : PlaceExpr)
    | addrOf (place : PlaceExpr)
    | readDiscriminant (place : PlaceExpr) (tagTy : IntType)
    | unOp (op : UnOp) (arg : ValueExpr)
    | binOp (op : BinOp) (lhs rhs : ValueExpr)
    | cast (op : CastOp) (arg : ValueExpr)
    | tuple (elems : List ValueExpr)
    deriving Repr, Inhabited
end

/-! ## 3. Statements, Terminators, Basic Blocks, Functions & Programs -/

/-- MiniRust basic-block statement. -/
inductive Stmt where
  | assign (dst : PlaceExpr) (rhs : ValueExpr)
  | setDiscriminant (dst : PlaceExpr) (tagTy : IntType) (tagVal : BitVec tagTy.bits)
  | storageLive (id : LocalId)
  | storageDead (id : LocalId)
  | deinit (dst : PlaceExpr)
  | nop
  deriving Repr, Inhabited

/-- MiniRust basic-block terminator (`panic=abort` model matching AeneasBelt). -/
inductive Terminator where
  | goto (target : BbId)
  | switchInt (discr : ValueExpr) (it : IntType)
      (targets : List (BitVec it.bits × BbId)) (otherwise : BbId)
  | call (callee : FnName) (args : List ValueExpr) (dest : LocalId) (next : BbId)
  | ret
  | abort
  | unreachable
  deriving Repr, Inhabited

/-- A single MiniRust basic block: sequential statements ending in a terminator. -/
structure BasicBlock where
  stmts : List Stmt
  term : Terminator
  deriving Repr, Inhabited

/-- A monomorphic MiniRust function.
Convention (matching MIR / MiniRust):
- `locals` lists the types of all locals (`0 .. locals.length - 1`),
- `retLocal` is the return place local (typically `0`),
- `args` lists the local IDs holding the function parameters (typically `[1, ..., arity]`),
- `start` is the entry basic block ID (typically `0`). -/
structure MrFunc where
  name : FnName
  locals : List MrType
  args : List LocalId
  retLocal : LocalId
  blocks : List BasicBlock
  start : BbId := 0
  stackLocals : List LocalId := []
  deriving Repr, Inhabited

/-- A closed monomorphic MiniRust program. -/
structure MrProgram where
  funcs : List MrFunc
  entry : FnName
  deriving Repr, Inhabited

namespace MrProgram

/-- Look up a function by symbol name. -/
def findFunc (p : MrProgram) (name : FnName) : Option MrFunc :=
  p.funcs.find? (fun f => f.name == name)

end MrProgram

end

end LeanQbe.T.Frontend.MiniRust
