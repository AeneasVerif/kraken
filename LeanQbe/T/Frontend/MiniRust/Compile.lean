/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.Sem
public import LeanQbe.T.IL
public import LeanQbe.T.Module

/-!
# Verified 64-Bit MiniRust → `LeanQbe.T` Compiler (`MiniRust.Compile`)

Compiles the core 64-bit (`TargetSpec.x64`) MiniRust subset into `LeanQbe.T.Fn` /
`LeanQbe.T.Module` using `LeanQbe.T.Expr.group` for arbitrary basic-block CFGs:

- **Typed scalar lowering (`STy`, `SVal`, `SEnv`)**: maps MiniRust scalar types (`int`,
  `bool`, `ptr`, `unit`) to flat `LeanQbe.T.Ty` registers (`{.bool, i8, i16, i32, i64}`).
- **Pointer loads/stores & address arithmetic**: lowers `PlaceExpr.deref`, `PlaceExpr.field`,
  `PlaceExpr.index`, `ValueExpr.addrOf`, and `BinOp.ptrAdd` directly to `LeanQbe.T.Expr.load`
  / `LeanQbe.T.Expr.store` over `Kraken.Mem 64`.
- **Arbitrary CFG basic blocks**: every block in `MrFunc.blocks` is a join point in a single
  `Expr.group` carrying the packed local register environment `flatTysList locals`; `goto`,
  `switchInt`, and `call` continuations jump directly to the target block label.
- **`panic=abort`**: `Terminator.abort` lowers to `.exit "mr_abort" ()`; `Terminator.unreachable`
  lowers to `.hlt`.

Reuses the battle-tested repeat-signature `lookupRepLabel`, `tupAppend`/`tupSplit`, and
`letOp1`/`letOp2` patterns from LeanQbe's earlier MIR→QBE work, with zero external
dependencies (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

@[expose] public section

open LeanQbe.T (Ty Arg Tup TRel Sym CmpOp OpCode op1 op2 i8 i16 i32 i64)

/-- Abort exit symbol emitted by `Terminator.abort`. -/
def mrAbortSym : Sym := "mr_abort"

/-! ## 1. Core 64-Bit Scalar Type Classification (`STy`) -/

/-- Scalar MiniRust types supported in the core 64-bit compiled subset. -/
inductive STy where
  | unit
  | bool
  | int (it : IntType)
  | ptr
  deriving DecidableEq, Repr, Inhabited

namespace STy

/-- Classify a `MrType` into a core scalar `STy`. -/
def ofMrType : MrType → Option STy
  | .tuple [] => some .unit
  | .bool => some .bool
  | .int it => some (.int it)
  | .ptr => some .ptr
  | _ => none

/-- Reconstruct the `MrType` corresponding to an `STy`. -/
def toMrType : STy → MrType
  | .unit => .tuple []
  | .bool => .bool
  | .int it => .int it
  | .ptr => .ptr

/-- Flat `LeanQbe.T.Ty` register list for an `STy`. -/
@[reducible] def flatTys : STy → List Ty
  | .unit => []
  | .bool => [.bool]
  | .int it => [it.toQbeTy]
  | .ptr => [i64]

end STy

/-- Flat `LeanQbe.T.Ty` signature for a list of `STy`s. -/
@[reducible] def flatTysList : List STy → List Ty
  | [] => []
  | a :: as => a.flatTys ++ flatTysList as

/-- Classify a list of `MrType`s into `List STy`, assigning `.unit` (0 SSA registers) to
stack-allocated locals in `stackIds` (allowing aggregates and `&mut local`). -/
def parseLocalTysGo (stackIds : List LocalId) (idx : Nat) : List MrType → Option (List STy)
  | [] => some []
  | t :: ts =>
      if stackIds.contains idx then
        (parseLocalTysGo stackIds (idx + 1) ts).map (STy.unit :: ·)
      else
        (STy.ofMrType t).bind fun s =>
          (parseLocalTysGo stackIds (idx + 1) ts).map (s :: ·)

/-- Classify a list of `MrType`s into `List STy` (all register locals). -/
def parseScalarTys (ts : List MrType) : Option (List STy) :=
  parseLocalTysGo [] 0 ts

/-! ## 2. Tuple Append/Split & Repeat-Signature Label Lookup -/

/-- Concatenate two right-nested tuples. -/
def tupAppend {α : Type} {f : α → Type} :
    {xs ys : List α} → Tup f xs → Tup f ys → Tup f (xs ++ ys)
  | [], _, (), bs => bs
  | _ :: _, _, (a, as), bs => (a, tupAppend as bs)

/-- Split a right-nested tuple along `xs ++ ys`. -/
def tupSplit {α : Type} {f : α → Type} :
    (xs : List α) → {ys : List α} → Tup f (xs ++ ys) → Tup f xs × Tup f ys
  | [], _, bs => ((), bs)
  | _ :: xs, _, (a, rest) =>
      let (as, bs) := tupSplit xs rest
      ((a, as), bs)

/-- Look up label `idx` inside `Tup L (List.replicate k ts)`. -/
def lookupRepLabel {L : List Ty → Type} {ts : List Ty} :
    (k : Nat) → Tup L (List.replicate k ts) → Nat → Option (L ts)
  | 0, (), _ => none
  | _ + 1, (j, _), 0 => some j
  | k + 1, (_, js), idx + 1 => lookupRepLabel k js idx

/-! ## 3. Typed PHOAS Local Values (`SVal`) & Environments (`SEnv`) -/

/-- PHOAS representation of a single core scalar MiniRust value of type `s : STy`. -/
inductive SVal (V : Ty → Type) : STy → Type where
  | unit : SVal V .unit
  | bool (v : Arg V .bool) : SVal V .bool
  | int {it : IntType} (v : Arg V it.toQbeTy) : SVal V (.int it)
  | ptr (v : Arg V i64) : SVal V .ptr

namespace SVal

/-- Arbitrary default immediate value for uninitialized/dead local slots. -/
def default {V : Ty → Type} : (s : STy) → SVal V s
  | .unit => .unit
  | .bool => .bool (.imm false)
  | .int it => .int (.imm (0#it.bits))
  | .ptr => .ptr (.imm 0#64)

/-- Pack an `SVal V s` into `Tup (Arg V) s.flatTys`. -/
def toTup {V : Ty → Type} : {s : STy} → SVal V s → Tup (Arg V) s.flatTys
  | .unit, .unit => ()
  | .bool, .bool v => (v, ())
  | .int _, .int v => (v, ())
  | .ptr, .ptr v => (v, ())

/-- Unpack a flat `Tup V s.flatTys` (bound at block/function entry) into an `SVal V s`. -/
def ofTup {V : Ty → Type} : (s : STy) → Tup V s.flatTys → SVal V s
  | .unit, () => .unit
  | .bool, (v, ()) => .bool (.var v)
  | .int _, (v, ()) => .int (.var v)
  | .ptr, (v, ()) => .ptr (.var v)

end SVal

/-- Typed PHOAS local variable environment matching `locals : List STy`. -/
abbrev SEnv (V : Ty → Type) (locals : List STy) : Type :=
  Tup (SVal V) locals

namespace SEnv

/-- Default (all-zero immediate) environment for `locals`. -/
def default {V : Ty → Type} : (locals : List STy) → SEnv V locals
  | [] => ()
  | s :: rest => (SVal.default s, default rest)

/-- Pack a typed `SEnv V locals` into a flat `Tup (Arg V) (flatTysList locals)`. -/
def pack {V : Ty → Type} : {locals : List STy} → SEnv V locals → Tup (Arg V) (flatTysList locals)
  | [], () => ()
  | _ :: _, (sv, rest) => tupAppend sv.toTup (pack rest)

/-- Unpack a flat `Tup V (flatTysList locals)` into a typed `SEnv V locals`. -/
def unpack {V : Ty → Type} :
    (locals : List STy) → Tup V (flatTysList locals) → SEnv V locals
  | [], () => ()
  | s :: rest, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      (SVal.ofTup s hd, unpack rest tl)

/-- Look up local `idx` in `SEnv V locals`. -/
def get? {V : Ty → Type} : {locals : List STy} → SEnv V locals → Nat → Option ((s : STy) × SVal V s)
  | [], (), _ => none
  | s :: _, (sv, _), 0 => some ⟨s, sv⟩
  | _ :: _, (_, rest), idx + 1 => get? rest idx

/-- Update local `idx` in `SEnv V locals` if its type matches `s`, else unchanged. -/
def set {V : Ty → Type} : {locals : List STy} → SEnv V locals → Nat →
    (s : STy) → SVal V s → SEnv V locals
  | [], (), _, _, _ => ()
  | s' :: _, (sv, rest), 0, s, v =>
      if h : s = s' then (h ▸ v, rest) else (sv, rest)
  | _ :: _, (sv, rest), idx + 1, s, v => (sv, set rest idx s v)

/-- Unpack a flat list of argument registers into a list of typed `SVal`s. -/
def unpackArgs {V : Ty → Type} :
    (argTys : List STy) → Tup V (flatTysList argTys) → List ((s : STy) × SVal V s)
  | [], () => []
  | s :: rest, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      ⟨s, SVal.ofTup s hd⟩ :: unpackArgs rest tl

/-- Initialize `SEnv` from parameter local IDs and unpacked parameter values. -/
def initFromArgs {V : Ty → Type} {locals : List STy}
    (argIds : List LocalId) (argVals : List ((s : STy) × SVal V s)) : SEnv V locals :=
  (argIds.zip argVals).foldl (fun env (lid, ⟨s, sv⟩) => SEnv.set env lid s sv)
    (SEnv.default locals)

end SEnv

/-! ## 4. PHOAS OpCode & Memory Emitters -/

/-- Emit a single-result operation. -/
def letOp1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t r : Ty}
    (c : OpCode [t] [r]) (a : Arg V t) (k : Arg V r → LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  .let_ (op1 c a) (fun (v, ()) => k (.var v))

/-- Emit a two-operand single-result operation. -/
def letOp2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t u r : Ty}
    (c : OpCode [t, u] [r]) (a : Arg V t) (b : Arg V u)
    (k : Arg V r → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  .let_ (op2 c a b) (fun (v, ()) => k (.var v))

/-- Emit a jump to block `target` passing packed local environment `env`, or `.hlt` if OOB. -/
def jumpBlock {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (target : BbId) (env : SEnv V locals) : LeanQbe.T.Expr V L rs :=
  match lookupRepLabel numBlocks Js target with
  | some j => .jump j (SEnv.pack env)
  | none => .hlt

/-- Emit a scalar memory load of `s : STy` from 64-bit address `addr`. -/
def emitLoadScalar {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (s : STy) (addr : Arg V i64) (k : SVal V s → LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  match s with
  | .unit => k .unit
  | .bool => .load .bool addr fun v => k (.bool (.var v))
  | .int it => .load it.toQbeTy addr fun v => k (.int (.var v))
  | .ptr => .load i64 addr fun v => k (.ptr (.var v))

/-- Emit a scalar memory store of `sv : SVal V s` to 64-bit address `addr`. -/
def emitStoreScalar {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {s : STy} (sv : SVal V s) (addr : Arg V i64) (k : LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  match sv with
  | .unit => k
  | .bool v => .store (t := .bool) v addr k
  | .int (it := it) v => .store (t := it.toQbeTy) v addr k
  | .ptr v => .store (t := i64) v addr k

/-- Transport a `LeanQbe.T.Arg` along a type equality. -/
def castArg {V : Ty → Type} {t u : Ty} (h : t = u) (x : Arg V t) : Arg V u :=
  h ▸ x

/-- Width-convert an integer operand from `src` to `dst` (`sext`/`zext`/`trunc`/id). -/
def emitIntCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (src dst : IntType) (x : Arg V src.toQbeTy)
    (k : Arg V dst.toQbeTy → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  if h : src.bits = dst.bits then
    k (castArg (congrArg Ty.bits h) x)
  else if src.bits < dst.bits then
    letOp1 (if src.isSigned then .sext src.bits dst.bits else .zext src.bits dst.bits) x k
  else
    letOp1 (.trunc src.bits dst.bits) x k

/-- Emit a MiniRust unary operator. -/
def emitUnOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {s : STy}
    (op : UnOp) (arg : SVal V s)
    (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .neg it =>
      match arg with
      | .int (it := it') x =>
          if h : it' = it then
            letOp1 (.neg it.toQbeTy) (h ▸ x) fun r => k ⟨.int it, .int r⟩
          else .hlt
      | _ => .hlt
  | .bitNot it =>
      match arg with
      | .int (it := it') x =>
          if h : it' = it then
            letOp1 (.not it.toQbeTy) (h ▸ x) fun r => k ⟨.int it, .int r⟩
          else .hlt
      | _ => .hlt
  | .boolNot =>
      match arg with
      | .bool b => letOp1 (.not .bool) b fun r => k ⟨.bool, .bool r⟩
      | _ => .hlt

/-- Emit an integer binary operator on matching `IntType` operands. -/
def emitIntBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : BinOp) {it1 it2 : IntType} (x : Arg V it1.toQbeTy) (y : Arg V it2.toQbeTy)
    (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .add it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.add it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .sub it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.sub it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .mul it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.mul it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .div it =>
      if h : it1 = it ∧ it2 = it then
        let code : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy] :=
          if it.isSigned then .sdiv it.bits else .udiv it.bits
        letOp2 code (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .rem it =>
      if h : it1 = it ∧ it2 = it then
        let code : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy] :=
          if it.isSigned then .srem it.bits else .urem it.bits
        letOp2 code (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .bitAnd it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.and it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .bitOr it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.or it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .bitXor it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.xor it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .shl it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.shl it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .shr it =>
      if h : it1 = it ∧ it2 = it then
        let code : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy] :=
          if it.isSigned then .ashr it.toQbeTy else .lshr it.toQbeTy
        letOp2 code (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt
  | .eq it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.cmp .eq it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .ne it =>
      if h : it1 = it ∧ it2 = it then
        letOp2 (.cmp .ne it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .lt it =>
      if h : it1 = it ∧ it2 = it then
        let cmpOp : CmpOp := if it.isSigned then .slt else .ult
        letOp2 (.cmp cmpOp it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .le it =>
      if h : it1 = it ∧ it2 = it then
        let cmpOp : CmpOp := if it.isSigned then .sle else .ule
        letOp2 (.cmp cmpOp it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .gt it =>
      if h : it1 = it ∧ it2 = it then
        let cmpOp : CmpOp := if it.isSigned then .sgt else .ugt
        letOp2 (.cmp cmpOp it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .ge it =>
      if h : it1 = it ∧ it2 = it then
        let cmpOp : CmpOp := if it.isSigned then .sge else .uge
        letOp2 (.cmp cmpOp it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt
  | .ptrAdd => .hlt

/-- Emit a MiniRust binary operator. -/
def emitBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {s1 s2 : STy}
    (op : BinOp) (lhs : SVal V s1) (rhs : SVal V s2)
    (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match lhs, rhs with
  | .int x, .int y => emitIntBinOp op x y k
  | .ptr p, .int (it := it) off =>
      match op with
      | .ptrAdd =>
          if h : it = IntType.u64 ∨ it = IntType.i64 then
            have hty : it.toQbeTy = i64 := by rcases h with rfl | rfl <;> rfl
            letOp2 (.add i64) p (hty ▸ off) fun r => k ⟨.ptr, .ptr r⟩
          else .hlt
      | _ => .hlt
  | _, _ => .hlt

/-- Emit a MiniRust scalar cast. -/
def emitCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {s : STy}
    (op : CastOp) (arg : SVal V s)
    (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match op with
  | .intToInt src dst =>
      match arg with
      | .int (it := it) x =>
          if h : it = src then
            emitIntCast src dst (h ▸ x) fun r => k ⟨.int dst, .int r⟩
          else .hlt
      | _ => .hlt
  | .boolToInt dst =>
      match arg with
      | .bool b => letOp1 (.ofBool dst.bits) b fun r => k ⟨.int dst, .int r⟩
      | _ => .hlt
  | .intToPtr src =>
      match arg with
      | .int (it := it) x =>
          if h : it = src then
            if h64 : src.bits = 64 then
              k ⟨.ptr, .ptr (castArg (congrArg Ty.bits h64) (h ▸ x))⟩
            else
              letOp1 (.zext src.bits 64) (h ▸ x) fun r => k ⟨.ptr, .ptr r⟩
          else .hlt
      | _ => .hlt
  | .ptrToInt dst =>
      match arg with
      | .ptr p =>
          if h64 : dst.bits = 64 then
            k ⟨.int dst, .int (castArg (congrArg Ty.bits h64.symm) p)⟩
          else
            letOp1 (.trunc 64 dst.bits) p fun r => k ⟨.int dst, .int r⟩
      | _ => .hlt

/-! ## 5. Expression, Statement, Terminator & Function Compiler -/

/-- Optional stack-frame context: `(framePtr, frameSlots)` when the function has stack locals. -/
abbrev FrameCtx (V : Ty → Type) : Type :=
  Option (Arg V i64 × List StackSlot)

/-- Emit a bounds check `idx64 < bound` (trapping via `.hlt` if out of bounds) when
`bound = some n`. -/
def emitIndexBound {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (idx64 : Arg V i64) (bound : Option Nat) (k : LeanQbe.T.Expr V L rs) :
    LeanQbe.T.Expr V L rs :=
  match bound with
  | none => k
  | some n =>
      if n < 2 ^ 64 then
        letOp2 (.cmp .ult i64) idx64 (.imm (BitVec.ofNat 64 n)) fun inB =>
          .jnz inB k .hlt
      else k

mutual
  /-- Compile a `ValueExpr` in continuation-passing style. -/
  def compileValue {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {locals : List STy}
      (frame : FrameCtx V) (env : SEnv V locals) (e : ValueExpr)
      (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
    match e with
    | .constInt it v => k ⟨.int it, .int (.imm v)⟩
    | .constBool b => k ⟨.bool, .bool (.imm b)⟩
    | .load p => compilePlaceLoad frame env p k
    | .addrOf p => compilePlaceAddr frame env p fun a => k ⟨.ptr, .ptr a⟩
    | .readDiscriminant p tagTy =>
        compilePlaceAddr frame env p fun a =>
          emitLoadScalar (.int tagTy) a fun sv => k ⟨.int tagTy, sv⟩
    | .unOp op e1 => compileValue frame env e1 fun ⟨_, v⟩ => emitUnOp op v k
    | .binOp op e1 e2 =>
        compileValue frame env e1 fun ⟨_, v1⟩ =>
          compileValue frame env e2 fun ⟨_, v2⟩ =>
            emitBinOp op v1 v2 k
    | .cast op e1 => compileValue frame env e1 fun ⟨_, v⟩ => emitCast op v k
    | .tuple [] => k ⟨.unit, .unit⟩
    | .tuple (_ :: _) => .hlt
  termination_by structural e

  /-- Compile an indirect or stack-allocated `PlaceExpr` to its 64-bit address. -/
  def compilePlaceAddr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {locals : List STy}
      (frame : FrameCtx V) (env : SEnv V locals) (p : PlaceExpr)
      (k : Arg V i64 → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
    match p with
    | .local id =>
        match frame with
        | some (fp, slots) =>
            match lookupStackSlot slots id with
            | some (off, _) =>
                if off == 0 then k fp
                else letOp2 (.add i64) fp (.imm (BitVec.ofNat 64 off)) k
            | none => .hlt
        | none => .hlt
    | .deref ptrExpr _ =>
        compileValue frame env ptrExpr fun
          | ⟨.ptr, .ptr a⟩ => k a
          | _ => .hlt
    | .field base idx _ =>
        compilePlaceAddr frame env base fun a =>
          letOp2 (.add i64) a (.imm (BitVec.ofNat 64 idx)) k
    | .index base idxExpr elemTy bound =>
        compilePlaceAddr frame env base fun a =>
          compileValue frame env idxExpr fun
            | ⟨.int it, .int idxArg⟩ =>
                let stride := elemTy.elemStride TargetSpec.x64
                if h64 : it.bits = 64 then
                  let idx64 := castArg (congrArg Ty.bits h64) idxArg
                  emitIndexBound idx64 bound
                    (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
                      letOp2 (.add i64) a off k)
                else
                  letOp1 (.zext it.bits 64) idxArg fun idx64 =>
                    emitIndexBound idx64 bound
                      (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
                        letOp2 (.add i64) a off k)
            | _ => .hlt
    | .downcast base tagTy _ payloadTy =>
        let off := enumPayloadOffset TargetSpec.x64 tagTy payloadTy
        compilePlaceAddr frame env base fun a =>
          letOp2 (.add i64) a (.imm (BitVec.ofNat 64 off)) k
  termination_by structural p

  /-- Compile a load from a `PlaceExpr`. -/
  def compilePlaceLoad {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {locals : List STy}
      (frame : FrameCtx V) (env : SEnv V locals) (p : PlaceExpr)
      (k : ((s : STy) × SVal V s) → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
    match p with
    | .local id =>
        match frame with
        | some (fp, slots) =>
            match lookupStackSlot slots id with
            | some (off, ty) =>
                match STy.ofMrType ty with
                | some s =>
                    if off == 0 then emitLoadScalar s fp fun sv => k ⟨s, sv⟩
                    else
                      letOp2 (.add i64) fp (.imm (BitVec.ofNat 64 off)) fun a =>
                        emitLoadScalar s a fun sv => k ⟨s, sv⟩
                | none => .hlt
            | none =>
                match SEnv.get? env id with
                | some v => k v
                | none => .hlt
        | none =>
            match SEnv.get? env id with
            | some v => k v
            | none => .hlt
    | .deref ptrExpr ty =>
        match STy.ofMrType ty with
        | some s =>
            compileValue frame env ptrExpr fun
              | ⟨.ptr, .ptr a⟩ => emitLoadScalar s a fun sv => k ⟨s, sv⟩
              | _ => .hlt
        | none => .hlt
    | .field base idx ty =>
        match STy.ofMrType ty with
        | some s =>
            compilePlaceAddr frame env base fun a =>
              letOp2 (.add i64) a (.imm (BitVec.ofNat 64 idx)) fun fa =>
                emitLoadScalar s fa fun sv => k ⟨s, sv⟩
        | none => .hlt
    | .index base idxExpr elemTy bound =>
        match STy.ofMrType elemTy with
        | some s =>
            compilePlaceAddr frame env base fun a =>
              compileValue frame env idxExpr fun
                | ⟨.int it, .int idxArg⟩ =>
                    let stride := elemTy.elemStride TargetSpec.x64
                    if h64 : it.bits = 64 then
                      let idx64 := castArg (congrArg Ty.bits h64) idxArg
                      emitIndexBound idx64 bound
                        (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
                          letOp2 (.add i64) a off fun ea =>
                            emitLoadScalar s ea fun sv => k ⟨s, sv⟩)
                    else
                      letOp1 (.zext it.bits 64) idxArg fun idx64 =>
                        emitIndexBound idx64 bound
                          (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
                            letOp2 (.add i64) a off fun ea =>
                              emitLoadScalar s ea fun sv => k ⟨s, sv⟩)
                | _ => .hlt
        | none => .hlt
    | .downcast base tagTy _ payloadTy =>
        match STy.ofMrType payloadTy with
        | some s =>
            let off := enumPayloadOffset TargetSpec.x64 tagTy payloadTy
            compilePlaceAddr frame env base fun a =>
              letOp2 (.add i64) a (.imm (BitVec.ofNat 64 off)) fun pa =>
                emitLoadScalar s pa fun sv => k ⟨s, sv⟩
        | none => .hlt
  termination_by structural p
end

/-- Compile a list of `ValueExpr`s left-to-right, packing them to match `expectedTys`. -/
def compileArgList {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {locals : List STy}
    (frame : FrameCtx V) (env : SEnv V locals) :
    (expectedTys : List STy) → List ValueExpr →
    (Tup (Arg V) (flatTysList expectedTys) → LeanQbe.T.Expr V L rs) →
    LeanQbe.T.Expr V L rs
  | [], [], k => k ()
  | s :: rest, e :: es, k =>
      compileValue frame env e fun ⟨s', sv⟩ =>
        if h : s' = s then
          compileArgList frame env rest es fun tl =>
            k (tupAppend (h ▸ sv).toTup tl)
        else .hlt
  | _, _, _ => .hlt

/-- Compiled callee signature entry: `(name, paramTys, retTy)`. -/
abbrev CompiledSig := FnName × List STy × STy

/-- Look up a callee signature by name. -/
def lookupSig (sigs : List CompiledSig) (name : FnName) : Option (List STy × STy) :=
  (sigs.find? (fun entry => entry.1 == name)).map Prod.snd

/-- Compile a single MiniRust `Stmt` updating `SEnv` / `Mem 64`. -/
def compileStmt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {locals : List STy}
    (frame : FrameCtx V) (env : SEnv V locals) (s : Stmt)
    (k : SEnv V locals → LeanQbe.T.Expr V L rs) : LeanQbe.T.Expr V L rs :=
  match s with
  | .nop => k env
  | .storageLive _ => k env
  | .storageDead _ => k env
  | .deinit _ => k env
  | .setDiscriminant dst tagTy tagVal =>
      compilePlaceAddr frame env dst fun a =>
        .store (t := tagTy.toQbeTy) (.imm tagVal) a (k env)
  | .assign (.local id) rhs =>
      match frame with
      | some (fp, slots) =>
          match lookupStackSlot slots id with
          | some (off, ty) =>
              match STy.ofMrType ty with
              | none => .hlt
              | some expected =>
                  compileValue frame env rhs fun ⟨actual, sv⟩ =>
                    if h : actual = expected then
                      if off == 0 then emitStoreScalar (h ▸ sv) fp (k env)
                      else
                        letOp2 (.add i64) fp (.imm (BitVec.ofNat 64 off)) fun a =>
                          emitStoreScalar (h ▸ sv) a (k env)
                    else .hlt
          | none =>
              compileValue frame env rhs fun ⟨ty, sv⟩ => k (SEnv.set env id ty sv)
      | none =>
          compileValue frame env rhs fun ⟨ty, sv⟩ => k (SEnv.set env id ty sv)
  | .assign (.deref ptrExpr ty) rhs =>
      match STy.ofMrType ty with
      | none => .hlt
      | some expected =>
          compileValue frame env rhs fun ⟨actual, sv⟩ =>
            if h : actual = expected then
              compileValue frame env ptrExpr fun
                | ⟨.ptr, .ptr a⟩ => emitStoreScalar (h ▸ sv) a (k env)
                | _ => .hlt
            else .hlt
  | .assign (.field base idx ty) rhs =>
      match STy.ofMrType ty with
      | none => .hlt
      | some expected =>
          compileValue frame env rhs fun ⟨actual, sv⟩ =>
            if h : actual = expected then
              compilePlaceAddr frame env (.field base idx ty) fun a =>
                emitStoreScalar (h ▸ sv) a (k env)
            else .hlt
  | .assign (.index base idxExpr elemTy bound) rhs =>
      match STy.ofMrType elemTy with
      | none => .hlt
      | some expected =>
          compileValue frame env rhs fun ⟨actual, sv⟩ =>
            if h : actual = expected then
              compilePlaceAddr frame env (.index base idxExpr elemTy bound) fun a =>
                emitStoreScalar (h ▸ sv) a (k env)
            else .hlt
  | .assign (.downcast base tagTy variant payloadTy) rhs =>
      match STy.ofMrType payloadTy with
      | none => .hlt
      | some expected =>
          compileValue frame env rhs fun ⟨actual, sv⟩ =>
            if h : actual = expected then
              compilePlaceAddr frame env (.downcast base tagTy variant payloadTy) fun a =>
                emitStoreScalar (h ▸ sv) a (k env)
            else .hlt

/-- Compile a `switchInt` target table as a chain of `.cmp .eq` + `.jnz`. -/
def compileSwitchTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (env : SEnv V locals) (it : IntType) (discr : Arg V it.toQbeTy) :
    List (BitVec it.bits × BbId) → BbId → LeanQbe.T.Expr V L rs
  | [], otherwise => jumpBlock Js otherwise env
  | (pat, tgt) :: rest, otherwise =>
      letOp2 (.cmp .eq it.toQbeTy) discr (.imm pat) fun isEq =>
        .jnz isEq (jumpBlock Js tgt env) (compileSwitchTargets Js env it discr rest otherwise)

/-- Compile a MiniRust `Terminator`. -/
def compileTerm {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs)
    (retLocal : LocalId) (frame : FrameCtx V)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (env : SEnv V locals) (t : Terminator) : LeanQbe.T.Expr V L rs :=
  match t with
  | .goto target => jumpBlock Js target env
  | .switchInt discr it targets otherwise =>
      compileValue frame env discr fun
        | ⟨.int it', .int d⟩ =>
            if h : it' = it then
              compileSwitchTargets Js env it (h ▸ d) targets otherwise
            else .hlt
        | _ => .hlt
  | .call callee argExprs dest nextBb =>
      match lookupSig sigs callee with
      | none => .hlt
      | some (paramTys, calleeRetTy) =>
          compileArgList frame env paramTys argExprs fun argTup =>
            .call callee (as := flatTysList paramTys) (bs := calleeRetTy.flatTys) argTup
              fun resTup =>
                let sv := SVal.ofTup calleeRetTy resTup
                jumpBlock Js nextBb (SEnv.set env dest calleeRetTy sv)
  | .ret =>
      match frame with
      | some (fp, slots) =>
          match lookupStackSlot slots retLocal with
          | some (off, ty) =>
              match STy.ofMrType ty with
              | some s =>
                  if h : s = retTy then
                    if off == 0 then
                      emitLoadScalar s fp fun sv => .ret (hret ▸ (h ▸ sv).toTup)
                    else
                      letOp2 (.add i64) fp (.imm (BitVec.ofNat 64 off)) fun a =>
                        emitLoadScalar s a fun sv => .ret (hret ▸ (h ▸ sv).toTup)
                  else .hlt
              | none => .hlt
          | none =>
              match SEnv.get? env retLocal with
              | some ⟨s, sv⟩ =>
                  if h : s = retTy then
                    .ret (hret ▸ (h ▸ sv).toTup)
                  else .hlt
              | none => .hlt
      | none =>
          match SEnv.get? env retLocal with
          | some ⟨s, sv⟩ =>
              if h : s = retTy then
                .ret (hret ▸ (h ▸ sv).toTup)
              else .hlt
          | none => .hlt
  | .abort => .exit mrAbortSym (as := []) ()
  | .unreachable => .hlt

/-- Compile a statement suffix followed by a block terminator. -/
def compileBlockFrom {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs)
    (retLocal : LocalId) (frame : FrameCtx V)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (env : SEnv V locals) : List Stmt → Terminator → LeanQbe.T.Expr V L rs
  | [], term => compileTerm sigs retTy hret retLocal frame Js env term
  | s :: rest, term =>
      compileStmt frame env s fun env' =>
        compileBlockFrom sigs retTy hret retLocal frame Js env' rest term

/-- Compile a list of `BasicBlock`s into `LeanQbe.T.Blocks`. -/
def compileBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs)
    (retLocal : LocalId) (frame : FrameCtx V)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals))) :
    (blks : List BasicBlock) →
    LeanQbe.T.Blocks V L rs (List.replicate blks.length (flatTysList locals))
  | [] => .nil
  | blk :: rest =>
      .cons
        (fun xs =>
          let env := SEnv.unpack locals xs
          compileBlockFrom sigs retTy hret retLocal frame Js env blk.stmts blk.term)
        (compileBlocks sigs retTy hret retLocal frame Js rest)

/-- Parsed metadata for a compiled core 64-bit MiniRust function (supporting both register-only
functions and stack-frame functions with `&mut local` and aggregates). -/
structure ParsedFunc where
  func : MrFunc
  localTys : List STy
  argTys : List STy
  retTy : STy
  frameSlots : List StackSlot := []
  frameSize : Nat := 0
  deriving Repr

/-- Whether `pf` requires a caller/ABI stack-frame buffer pointer parameter. -/
@[reducible] def ParsedFunc.hasFrame (pf : ParsedFunc) : Bool :=
  !pf.frameSlots.isEmpty

/-- QBE parameter types of `pf`: `flatTysList pf.argTys`, plus a trailing `i64` frame pointer
when `pf.hasFrame = true`. -/
@[reducible] def ParsedFunc.qbeArgTys (pf : ParsedFunc) : List Ty :=
  if pf.hasFrame then flatTysList pf.argTys ++ [i64] else flatTysList pf.argTys

/-- Look up the `STy` of each argument local ID in `localTys`. -/
def lookupArgTys (localTys : List STy) : List LocalId → Option (List STy)
  | [] => some []
  | id :: ids =>
      (localTys[id]?).bind fun s =>
        (lookupArgTys localTys ids).map (s :: ·)

/-- Parse and validate a `MrFunc` into the core 64-bit subset (with optional stack frame). -/
def parseFunc (f : MrFunc) : Option ParsedFunc :=
  (computeFrameLayout TargetSpec.x64 f).bind fun fl =>
    (parseLocalTysGo f.stackLocals 0 f.locals).bind fun localTys =>
      (f.locals[f.retLocal]?).bind fun retMrTy =>
        (STy.ofMrType retMrTy).bind fun retTy =>
          (lookupArgTys localTys f.args).bind fun argTys =>
            if f.start < f.blocks.length &&
                LeanQbe.T.listNodup f.stackLocals &&
                f.args.all (fun id => !f.stackLocals.contains id) then
              some ⟨f, localTys, argTys, retTy, fl.slots, fl.totalSize⟩
            else none

/-- Compile a `ParsedFunc` into a closed `LeanQbe.T.Func`. -/
def compileParsedBody (sigs : List CompiledSig) (pf : ParsedFunc) :
    LeanQbe.T.Func pf.qbeArgTys pf.retTy.flatTys :=
  fun V _L xs =>
    if h : pf.hasFrame = true then
      let xs' : Tup V (flatTysList pf.argTys ++ [i64]) := by
        simpa [ParsedFunc.qbeArgTys, h] using xs
      let (regXs, (fp, ())) := tupSplit (flatTysList pf.argTys) xs'
      let frame : FrameCtx V := some (.var fp, pf.frameSlots)
      let argVals := SEnv.unpackArgs pf.argTys regXs
      let initEnv : SEnv V pf.localTys := SEnv.initFromArgs pf.func.args argVals
      .group (sig := List.replicate pf.func.blocks.length (flatTysList pf.localTys))
        (fun Js => compileBlocks sigs pf.retTy rfl pf.func.retLocal frame Js pf.func.blocks)
        (fun Js => jumpBlock Js pf.func.start initEnv)
    else
      let regXs : Tup V (flatTysList pf.argTys) := by
        simpa [ParsedFunc.qbeArgTys, h] using xs
      let argVals := SEnv.unpackArgs pf.argTys regXs
      let initEnv : SEnv V pf.localTys := SEnv.initFromArgs pf.func.args argVals
      .group (sig := List.replicate pf.func.blocks.length (flatTysList pf.localTys))
        (fun Js => compileBlocks sigs pf.retTy rfl pf.func.retLocal none Js pf.func.blocks)
        (fun Js => jumpBlock Js pf.func.start initEnv)

/-- Compile a `ParsedFunc` into a named `LeanQbe.T.Fn`. -/
def compileParsedFn (sigs : List CompiledSig) (pf : ParsedFunc) : LeanQbe.T.Fn where
  name := pf.func.name
  as := pf.qbeArgTys
  rs := pf.retTy.flatTys
  body := compileParsedBody sigs pf

/-- Compile a single `MrFunc` (given callee signatures `sigs`) into `Option LeanQbe.T.Fn`. -/
def compileFunc (sigs : List CompiledSig) (f : MrFunc) : Option LeanQbe.T.Fn :=
  (parseFunc f).map (compileParsedFn sigs)

/-- Compile a list of functions in callees-first order, accumulating known signatures. -/
def compileFuncsGo (sigs : List CompiledSig) : List MrFunc → Option (List LeanQbe.T.Fn)
  | [] => some []
  | f :: rest =>
      (parseFunc f).bind fun pf =>
        let fn := compileParsedFn sigs pf
        let sigs' := if pf.hasFrame then sigs else (f.name, pf.argTys, pf.retTy) :: sigs
        (compileFuncsGo sigs' rest).map (fn :: ·)

/-- Compile an acyclic callees-first `MrProgram` into `Option LeanQbe.T.Module`. -/
def compileProgram (p : MrProgram) : Option LeanQbe.T.Module :=
  if LeanQbe.T.listNodup (p.funcs.map MrFunc.name) then
    (compileFuncsGo [] p.funcs).map fun fns =>
      { fns := fns, externs := [], exits := [mrAbortSym] }
  else
    none

end

end LeanQbe.T.Frontend.MiniRust
