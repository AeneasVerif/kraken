/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public meta import Lean
public meta import LeanQbe.T.Flat
public meta import LeanQbe.T.Module

/-!
# Zero-Bytecode `.olean` Inverse Decoder for Materialized `TFlatFn` Slices (`MainCertFlatDecode`)

Pure compiled `MetaM` inverse of `InlineMeta.tflatToExpr` / `tflatFnToExpr` that decodes exposed
`TFlatFn` / `denoteFunc`-backed `Fn` slice expressions directly from `(← getEnv).find?` without
calling `evalExpr` on `fnsE` or requiring `meta import` of the inlined module.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

meta section

open Lean Meta

private partial def decodeNat : Lean.Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const ``Nat.zero [] => some 0
  | .app (.const ``Nat.succ []) e => (· + 1) <$> decodeNat e
  | .mdata _ e => decodeNat e
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then decodeNat (e.getArg! 1) else none

private def decodeNatM (e : Lean.Expr) : OptionT MetaM Nat :=
  OptionT.mk do
    match decodeNat e with
    | some n => return some n
    | none => return decodeNat (← whnf e)

private def decodeBool (e : Lean.Expr) : Option Bool :=
  match e.consumeMData with
  | .const ``Bool.true [] => some true
  | .const ``Bool.false [] => some false
  | _ => none

private def decodeString (e : Lean.Expr) : Option String :=
  match e.consumeMData with | .lit (.strVal s) => some s | _ => none

private def decodeBitVec (n : Nat) (e : Lean.Expr) : Option (BitVec n) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then do
    let w ← decodeNat (e.getArg! 0)
    if w == n then BitVec.ofNat n <$> decodeNat (e.getArg! 1) else none
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    BitVec.ofNat n <$> decodeNat (e.getArg! 1)
  else none

private def decodeFmt (e : Lean.Expr) : Option Fmt :=
  match e.consumeMData with
  | .const ``LeanQbe.T.Fmt.h [] => some .h | .const ``LeanQbe.T.Fmt.s [] => some .s
  | .const ``LeanQbe.T.Fmt.d [] => some .d | .const ``LeanQbe.T.Fmt.q [] => some .q
  | _ => none

private def tyAliasTable : List (Name × Ty) :=
  [ (``LeanQbe.T.Ty.bool, .bool), (``LeanQbe.T.i8, i8), (``LeanQbe.T.i16, i16)
  , (``LeanQbe.T.i32, i32), (``LeanQbe.T.i64, i64), (``LeanQbe.T.f16, f16)
  , (``LeanQbe.T.f32, f32), (``LeanQbe.T.f64, f64), (``LeanQbe.T.f128, f128)
  , (``LeanQbe.T.v4i32, v4i32), (``LeanQbe.T.v8i32, v8i32)
  , (``LeanQbe.T.v2i64, v2i64), (``LeanQbe.T.v4f32, v4f32) ]

private partial def decodeTy (e : Lean.Expr) : Option Ty :=
  let e := e.consumeMData
  match e with
  | .const nm [] => tyAliasTable.lookup nm
  | _ =>
    if e.isAppOfArity ``LeanQbe.T.Ty.bits 1 then Ty.bits <$> decodeNat (e.getArg! 0)
    else if e.isAppOfArity ``LeanQbe.T.Ty.float 1 then Ty.float <$> decodeFmt (e.getArg! 0)
    else if e.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
      Ty.pair <$> decodeTy (e.getArg! 0) <*> decodeTy (e.getArg! 1)
    else if e.isAppOfArity ``LeanQbe.T.Ty.vec 2 then
      Ty.vec <$> decodeNat (e.getArg! 0) <*> decodeTy (e.getArg! 1)
    else if e.isAppOfArity ``LeanQbe.T.Ty.mask 1 then
      Ty.mask <$> decodeTy (e.getArg! 0)
    else none

private def decodeList {α : Type} (elem : Lean.Expr → Option α) (e0 : Lean.Expr) :
    Option (List α) := Id.run do
  let mut cur := e0.consumeMData
  let mut acc : Array α := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let some v := elem (cur.getArg! 1) | return none
    acc := acc.push v
    cur := (cur.getArg! 2).consumeMData
  if cur.isAppOfArity ``List.nil 1 then return some acc.toList else return none

private def cmpOpTable : List (Name × CmpOp) :=
  [ (``LeanQbe.T.CmpOp.eq, .eq), (``LeanQbe.T.CmpOp.ne, .ne)
  , (``LeanQbe.T.CmpOp.ult, .ult), (``LeanQbe.T.CmpOp.ule, .ule)
  , (``LeanQbe.T.CmpOp.ugt, .ugt), (``LeanQbe.T.CmpOp.uge, .uge)
  , (``LeanQbe.T.CmpOp.slt, .slt), (``LeanQbe.T.CmpOp.sle, .sle)
  , (``LeanQbe.T.CmpOp.sgt, .sgt), (``LeanQbe.T.CmpOp.sge, .sge) ]
private def fcmpOpTable : List (Name × FCmpOp) :=
  [ (``LeanQbe.T.FCmpOp.eq, .eq), (``LeanQbe.T.FCmpOp.ne, .ne)
  , (``LeanQbe.T.FCmpOp.lt, .lt), (``LeanQbe.T.FCmpOp.le, .le)
  , (``LeanQbe.T.FCmpOp.gt, .gt), (``LeanQbe.T.FCmpOp.ge, .ge)
  , (``LeanQbe.T.FCmpOp.ord, .ord), (``LeanQbe.T.FCmpOp.uno, .uno) ]
private def decodeConstFrom {α : Type} (tbl : List (Name × α)) (e : Lean.Expr) : Option α :=
  match e.consumeMData with | .const nm [] => tbl.lookup nm | _ => none
private partial def decodeVal (t : Ty) (e : Lean.Expr) : Option (Val t) :=
  match t with
  | .bool => decodeBool e
  | .bits n => decodeBitVec n e
  | .float f => decodeBitVec f.width e
  | .pair a b =>
    let e := e.consumeMData
    if e.isAppOfArity ``Prod.mk 4 then
      Prod.mk <$> decodeVal a (e.getArg! 2) <*> decodeVal b (e.getArg! 3)
    else none
private def decodeArgK (t : Ty) (e : Lean.Expr) : Option (Arg K t) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Arg.var 3 then Arg.var <$> decodeNat (e.getArg! 2)
  else if e.isAppOfArity ``LeanQbe.T.Arg.imm 3 then Arg.imm <$> decodeVal t (e.getArg! 2)
  else none
private def decodeTupArgK : (ts : List Ty) → Lean.Expr → Option (Tup (Arg K) ts)
  | [], e => if e.consumeMData.isConstOf ``Unit.unit then some () else none
  | t :: ts, e =>
    let e := e.consumeMData
    if e.isAppOfArity ``Prod.mk 4 then
      Prod.mk <$> decodeArgK t (e.getArg! 2) <*> decodeTupArgK ts (e.getArg! 3)
    else none

private abbrev AnyOpCode := (as : List Ty) × (rs : List Ty) × OpCode as rs

private def tyOpTable : List (Name × (Ty → AnyOpCode)) :=
  [ (``LeanQbe.T.OpCode.copy, fun t => ⟨[t], [t], .copy t⟩)
  , (``LeanQbe.T.OpCode.declassify, fun t => ⟨[t], [t], .declassify t⟩)
  , (``LeanQbe.T.OpCode.add, fun t => ⟨[t, t], [t], .add t⟩)
  , (``LeanQbe.T.OpCode.sub, fun t => ⟨[t, t], [t], .sub t⟩)
  , (``LeanQbe.T.OpCode.mul, fun t => ⟨[t, t], [t], .mul t⟩)
  , (``LeanQbe.T.OpCode.neg, fun t => ⟨[t], [t], .neg t⟩)
  , (``LeanQbe.T.OpCode.and, fun t => ⟨[t, t], [t], .and t⟩)
  , (``LeanQbe.T.OpCode.or, fun t => ⟨[t, t], [t], .or t⟩)
  , (``LeanQbe.T.OpCode.xor, fun t => ⟨[t, t], [t], .xor t⟩)
  , (``LeanQbe.T.OpCode.not, fun t => ⟨[t], [t], .not t⟩)
  , (``LeanQbe.T.OpCode.shl, fun t => ⟨[t, t], [t], .shl t⟩)
  , (``LeanQbe.T.OpCode.lshr, fun t => ⟨[t, t], [t], .lshr t⟩)
  , (``LeanQbe.T.OpCode.ashr, fun t => ⟨[t, t], [t], .ashr t⟩)
  , (``LeanQbe.T.OpCode.rotl, fun t => ⟨[t, t], [t], .rotl t⟩)
  , (``LeanQbe.T.OpCode.rotr, fun t => ⟨[t, t], [t], .rotr t⟩)
  , (``LeanQbe.T.OpCode.bswap, fun t => ⟨[t], [t], .bswap t⟩)
  , (``LeanQbe.T.OpCode.select, fun t => ⟨[.bool, t, t], [t], .select t⟩)
  , (``LeanQbe.T.OpCode.shufb, fun t => ⟨[t, t], [t], .shufb t⟩)
  , (``LeanQbe.T.OpCode.vmovemask, fun t => ⟨[t], [i64], .vmovemask t⟩)
  , (``LeanQbe.T.OpCode.fadd, fun t => ⟨[t, t], [t], .fadd t⟩)
  , (``LeanQbe.T.OpCode.fsub, fun t => ⟨[t, t], [t], .fsub t⟩)
  , (``LeanQbe.T.OpCode.fmul, fun t => ⟨[t, t], [t], .fmul t⟩)
  , (``LeanQbe.T.OpCode.fdiv, fun t => ⟨[t, t], [t], .fdiv t⟩)
  , (``LeanQbe.T.OpCode.ffma, fun t => ⟨[t, t, t], [t], .ffma t⟩)
  , (``LeanQbe.T.OpCode.fsqrt, fun t => ⟨[t], [t], .fsqrt t⟩)
  , (``LeanQbe.T.OpCode.fneg, fun t => ⟨[t], [t], .fneg t⟩)
  , (``LeanQbe.T.OpCode.fabs, fun t => ⟨[t], [t], .fabs t⟩) ]

private def natOpTable : List (Name × (Nat → AnyOpCode)) :=
  [ (``LeanQbe.T.OpCode.fshl, fun n => ⟨[.bits n, .bits n, .bits n], [.bits n], .fshl n⟩)
  , (``LeanQbe.T.OpCode.fshr, fun n => ⟨[.bits n, .bits n, .bits n], [.bits n], .fshr n⟩)
  , (``LeanQbe.T.OpCode.clz, fun n => ⟨[.bits n], [.bits n], .clz n⟩)
  , (``LeanQbe.T.OpCode.cls, fun n => ⟨[.bits n], [.bits n], .cls n⟩)
  , (``LeanQbe.T.OpCode.rbit, fun n => ⟨[.bits n], [.bits n], .rbit n⟩)
  , (``LeanQbe.T.OpCode.ctz, fun n => ⟨[.bits n], [.bits n], .ctz n⟩)
  , (``LeanQbe.T.OpCode.popcnt, fun n => ⟨[.bits n], [.bits n], .popcnt n⟩)
  , (``LeanQbe.T.OpCode.ofBool, fun n => ⟨[.bool], [.bits n], .ofBool n⟩)
  , (``LeanQbe.T.OpCode.addc, fun n => ⟨[.bits n, .bits n, .bool], [.bits n, .bool], .addc n⟩)
  , (``LeanQbe.T.OpCode.subb, fun n => ⟨[.bits n, .bits n, .bool], [.bits n, .bool], .subb n⟩)
  , (``LeanQbe.T.OpCode.umulw, fun n => ⟨[.bits n, .bits n], [.bits n, .bits n], .umulw n⟩)
  , (``LeanQbe.T.OpCode.smulw, fun n => ⟨[.bits n, .bits n], [.bits n, .bits n], .smulw n⟩)
  , (``LeanQbe.T.OpCode.udiv, fun n => ⟨[.bits n, .bits n], [.bits n], .udiv n⟩)
  , (``LeanQbe.T.OpCode.sdiv, fun n => ⟨[.bits n, .bits n], [.bits n], .sdiv n⟩)
  , (``LeanQbe.T.OpCode.urem, fun n => ⟨[.bits n, .bits n], [.bits n], .urem n⟩)
  , (``LeanQbe.T.OpCode.srem, fun n => ⟨[.bits n, .bits n], [.bits n], .srem n⟩)
  , (``LeanQbe.T.OpCode.udiv0, fun n => ⟨[.bits n, .bits n], [.bits n], .udiv0 n⟩)
  , (``LeanQbe.T.OpCode.sdiv0, fun n => ⟨[.bits n, .bits n], [.bits n], .sdiv0 n⟩)
  , (``LeanQbe.T.OpCode.urem0, fun n => ⟨[.bits n, .bits n], [.bits n], .urem0 n⟩)
  , (``LeanQbe.T.OpCode.srem0, fun n => ⟨[.bits n, .bits n], [.bits n], .srem0 n⟩) ]

private def decodeOpCode2 (nm : Name) (a0 a1 : Lean.Expr) : Option AnyOpCode :=
  match nm with
  | ``LeanQbe.T.OpCode.zext => do
    let m ← decodeNat a0; let n ← decodeNat a1; return ⟨[.bits m], [.bits n], .zext m n⟩
  | ``LeanQbe.T.OpCode.sext => do
    let m ← decodeNat a0; let n ← decodeNat a1; return ⟨[.bits m], [.bits n], .sext m n⟩
  | ``LeanQbe.T.OpCode.trunc => do
    let m ← decodeNat a0; let n ← decodeNat a1; return ⟨[.bits m], [.bits n], .trunc m n⟩
  | ``LeanQbe.T.OpCode.mkpair => do
    let a ← decodeTy a0; let b ← decodeTy a1; return ⟨[a, b], [.pair a b], .mkpair a b⟩
  | ``LeanQbe.T.OpCode.unpair => do
    let a ← decodeTy a0; let b ← decodeTy a1; return ⟨[.pair a b], [a, b], .unpair a b⟩
  | ``LeanQbe.T.OpCode.fptoui => do
    let f ← decodeFmt a0; let n ← decodeNat a1; return ⟨[.float f], [.bits n], .fptoui f n⟩
  | ``LeanQbe.T.OpCode.fptosi => do
    let f ← decodeFmt a0; let n ← decodeNat a1; return ⟨[.float f], [.bits n], .fptosi f n⟩
  | ``LeanQbe.T.OpCode.uitofp => do
    let n ← decodeNat a0; let f ← decodeFmt a1; return ⟨[.bits n], [.float f], .uitofp n f⟩
  | ``LeanQbe.T.OpCode.sitofp => do
    let n ← decodeNat a0; let f ← decodeFmt a1; return ⟨[.bits n], [.float f], .sitofp n f⟩
  | ``LeanQbe.T.OpCode.fcvt => do
    let f ← decodeFmt a0; let g ← decodeFmt a1; return ⟨[.float f], [.float g], .fcvt f g⟩
  | ``LeanQbe.T.OpCode.vfcvt => do
    let s ← decodeTy a0; let d ← decodeTy a1; return ⟨[s], [d], .vfcvt s d⟩
  | ``LeanQbe.T.OpCode.ternlog => do
    let t ← decodeTy a0; let i ← decodeBitVec 8 a1; return ⟨[t, t, t], [t], .ternlog t i⟩
  | ``LeanQbe.T.OpCode.shufd => do
    let t ← decodeTy a0; let i ← decodeBitVec 8 a1; return ⟨[t], [t], .shufd t i⟩
  | ``LeanQbe.T.OpCode.alignr => do
    let t ← decodeTy a0; let i ← decodeBitVec 8 a1; return ⟨[t, t], [t], .alignr t i⟩
  | ``LeanQbe.T.OpCode.blendw => do
    let t ← decodeTy a0; let i ← decodeBitVec 8 a1; return ⟨[t, t], [t], .blendw t i⟩
  | ``LeanQbe.T.OpCode.pcmpMask => do
    let o ← decodeConstFrom cmpOpTable a0; let t ← decodeTy a1; return ⟨[t, t], [t], .pcmpMask o t⟩
  | ``LeanQbe.T.OpCode.splat => do
    let s ← decodeTy a0; let v ← decodeTy a1; return ⟨[s], [v], .splat s v⟩
  | ``LeanQbe.T.OpCode.perm128 => do
    let t ← decodeTy a0; let i ← decodeBitVec 8 a1; return ⟨[t, t], [t], .perm128 t i⟩
  | ``LeanQbe.T.OpCode.permd => do
    let idxTy ← decodeTy a0; let t ← decodeTy a1; return ⟨[idxTy, t], [t], .permd idxTy t⟩
  | _ => none

private def decodeOpCode (e : Lean.Expr) : Option AnyOpCode :=
  let e := e.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.consumeMData, args.size with
  | .const ``LeanQbe.T.OpCode.sha256rnds2 [], 0 =>
    some ⟨[v4i32, v4i32, v4i32], [v4i32], .sha256rnds2⟩
  | .const ``LeanQbe.T.OpCode.sha256msg1 [], 0 => some ⟨[v4i32, v4i32], [v4i32], .sha256msg1⟩
  | .const ``LeanQbe.T.OpCode.sha256msg2 [], 0 => some ⟨[v4i32, v4i32], [v4i32], .sha256msg2⟩
  | .const ``LeanQbe.T.OpCode.prefetch [], 1 =>
    match args[0]!.consumeMData with
    | .const ``LeanQbe.T.PrefetchHint.t0 [] => some ⟨[i64], [], .prefetch .t0⟩
    | .const ``LeanQbe.T.PrefetchHint.t1 [] => some ⟨[i64], [], .prefetch .t1⟩
    | _ => none
  | .const nm [], 1 =>
    (decodeTy args[0]! >>= fun t => (tyOpTable.lookup nm).map (· t)) <|>
    (decodeNat args[0]! >>= fun n => (natOpTable.lookup nm).map (· n))
  | .const nm [], 2 => decodeOpCode2 nm args[0]! args[1]!
  | .const ``LeanQbe.T.OpCode.blend [], 3 => do
    let t ← decodeTy args[0]!; let m ← decodeTy args[1]!
    if h : m = t.mask then some ⟨[m, t, t], [t], .blend t m h⟩ else none
  | .const ``LeanQbe.T.OpCode.bitcast [], 3 => do
    let t ← decodeTy args[0]!; let u ← decodeTy args[1]!
    if h : t.size = u.size then some ⟨[t], [u], .bitcast t u h⟩ else none
  | .const ``LeanQbe.T.OpCode.insertLane [], 3 => do
    let v ← decodeTy args[0]!; let elem ← decodeTy args[1]!; let i ← decodeNat args[2]!
    some ⟨[v, elem], [v], .insertLane v elem i⟩
  | .const ``LeanQbe.T.OpCode.extractLane [], 3 => do
    let v ← decodeTy args[0]!; let elem ← decodeTy args[1]!; let i ← decodeNat args[2]!
    some ⟨[v], [elem], .extractLane v elem i⟩
  | .const ``LeanQbe.T.OpCode.cmp [], 4 => do
    let o ← decodeConstFrom cmpOpTable args[0]!
    let t ← decodeTy args[1]!; let m ← decodeTy args[2]!
    if h : m = t.mask then some ⟨[t, t], [m], .cmp o t m h⟩ else none
  | .const ``LeanQbe.T.OpCode.fcmp [], 4 => do
    let o ← decodeConstFrom fcmpOpTable args[0]!
    let t ← decodeTy args[1]!; let m ← decodeTy args[2]!
    if h : m = t.mask then some ⟨[t, t], [m], .fcmp o t m h⟩ else none
  | _, _ => none

private def decodeOpK (rs : List Ty) (e : Lean.Expr) : Option (Op K rs) := do
  let e := e.consumeMData
  if !e.isAppOfArity ``LeanQbe.T.Op.mk 5 then none
  let ⟨as, rs', code⟩ ← decodeOpCode (e.getArg! 3)
  if h : rs' = rs then
    let args ← decodeTupArgK as (e.getArg! 4)
    let code' : OpCode as rs := h ▸ code
    some ⟨code', args⟩
  else none

private partial def decodeStringList (env? : Option Lean.Environment) (e0 : Lean.Expr) :
    Option (List String) := do
  let e := e0.consumeMData
  if let .const nm [] := e then
    let env ← env?
    let ci ← env.find? nm
    decodeStringList env? (← ci.value?)
  else
    decodeList decodeString e

private partial def decodeCallTable (env? : Option Lean.Environment) (e0 : Lean.Expr) :
    Option CallTable := do
  let e := e0.consumeMData
  if e.isAppOfArity ``LeanQbe.T.CallTable.mk 2 then
    return ⟨← decodeString (e.getArg! 0), ← decodeStringList env? (e.getArg! 1)⟩
  else if let .const nm [] := e then
    let env ← env?
    let ci ← env.find? nm
    decodeCallTable env? (← ci.value?)
  else none

private partial def decodeInlineHint (e0 : Lean.Expr) : Option InlineHint :=
  let e := e0.consumeMData
  if e.isAppOfArity ``optParam 2 then decodeInlineHint (e.getArg! 1)
  else if e.isConstOf ``LeanQbe.T.InlineHint.auto then some .auto
  else if e.isConstOf ``LeanQbe.T.InlineHint.inline then some .inline
  else if e.isConstOf ``LeanQbe.T.InlineHint.noinline then some .noinline
  else if e.isConstOf ``LeanQbe.T.InlineHint.alwaysInline then some .alwaysInline
  else none

mutual
partial def decodeTFlatWithEnv (env? : Option Lean.Environment) (rs : List Ty) (e : Lean.Expr) :
    Option (TFlat rs) := do
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.TFlat.let_ 4 then
    let ts ← decodeList decodeTy (e.getArg! 1)
    return .let_ (← decodeOpK ts (e.getArg! 2)) (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.roAddr 3 then
    return .roAddr (← decodeString (e.getArg! 1)) (← decodeTFlatWithEnv env? rs (e.getArg! 2))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.load 4 then
    return .load (← decodeTy (e.getArg! 1)) (← decodeArgK i64 (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.store 5 then
    let t ← decodeTy (e.getArg! 1)
    return .store (← decodeArgK t (e.getArg! 2)) (← decodeArgK i64 (e.getArg! 3))
      (← decodeTFlatWithEnv env? rs (e.getArg! 4))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.call 7 then
    let as ← decodeList decodeTy (e.getArg! 2)
    let hint ← decodeInlineHint (e.getArg! 6)
    return .call (← decodeString (e.getArg! 1)) (← decodeList decodeTy (e.getArg! 3))
      (hint := hint) (← decodeTupArgK as (e.getArg! 4))
      (← decodeTFlatWithEnv env? rs (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.callTable 7 then
    let as ← decodeList decodeTy (e.getArg! 2)
    return .callTable (← decodeCallTable env? (e.getArg! 1)) (← decodeList decodeTy (e.getArg! 3))
      (← decodeArgK i32 (e.getArg! 4)) (← decodeTupArgK as (e.getArg! 5))
      (← decodeTFlatWithEnv env? rs (e.getArg! 6))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.stackalloc 6 then
    return .stackalloc (← decodeNat (e.getArg! 1)) (← decodeNat (e.getArg! 2))
      (← decodeList decodeTy (e.getArg! 3))
      (← decodeTFlatWithEnv env? rs (e.getArg! 4))
      (← decodeTFlatWithEnv env? rs (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.jnz 4 then
    return .jnz (← decodeArgK .bool (e.getArg! 1)) (← decodeTFlatWithEnv env? rs (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.jump 4 then
    let ts ← decodeList decodeTy (e.getArg! 1)
    return .jump (← decodeNat (e.getArg! 2)) (← decodeTupArgK ts (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.ret 2 then
    return .ret (← decodeTupArgK rs (e.getArg! 1))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.exit 4 then
    let as ← decodeList decodeTy (e.getArg! 2)
    return .exit (← decodeString (e.getArg! 1)) (← decodeTupArgK as (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.hlt 1 then return .hlt
  else if e.isAppOfArity ``LeanQbe.T.TFlat.group 4 then
    let sig ← decodeList (decodeList decodeTy) (e.getArg! 1)
    return .group (← decodeTBlocksWithEnv env? rs sig (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else none

partial def decodeTBlocksWithEnv (env? : Option Lean.Environment) (rs : List Ty) :
    (sig : List (List Ty)) → Lean.Expr → Option (TBlocks rs sig)
  | [], e => if e.consumeMData.isAppOfArity ``LeanQbe.T.TBlocks.nil 1 then some .nil else none
  | ts :: sig', e => do
    let e := e.consumeMData
    if !e.isAppOfArity ``LeanQbe.T.TBlocks.cons 5 then none
    if (← decodeList decodeTy (e.getArg! 1)) != ts then none
    return .cons (← decodeTFlatWithEnv env? rs (e.getArg! 3))
      (← decodeTBlocksWithEnv env? rs sig' (e.getArg! 4))
end

partial def decodeTFlat (rs : List Ty) (e : Lean.Expr) : Option (TFlat rs) :=
  decodeTFlatWithEnv none rs e

partial def decodeTBlocks (rs : List Ty) (sig : List (List Ty)) (e : Lean.Expr) :
    Option (TBlocks rs sig) :=
  decodeTBlocksWithEnv none rs sig e

private def decodeTFlatFnFields (env? : Option Lean.Environment) (nmE asE rsE bodyE : Lean.Expr) :
    Option TFlatFn := do
  let name ← decodeString nmE
  let as ← decodeList decodeTy asE
  let rs ← decodeList decodeTy rsE
  return { name, as, rs, body := ← decodeTFlatWithEnv env? rs bodyE }

private def c0TFlatFnMkName : Name := `LeanQbe.T.Frontend.C0.TFlatFn.mk
private def c0TFlatFnToFnName : Name := `LeanQbe.T.Frontend.C0.TFlatFn.toFn
private def c0TFlatFnToCoreName : Name := `LeanQbe.T.Frontend.C0.TFlatFn.toCoreFlat
private def c0TFlatFnsToFnsName : Name := `LeanQbe.T.Frontend.C0.tflatFnsToFns
private def lcnfProgModName : Name := `LeanQbe.T.LeanLCNF.lcnfProgMod
private def budgetModuleNm : Name := `LeanQbe.T.BudgetModule
private def budgetModuleMkName : Name := `LeanQbe.T.BudgetModule.mk
private def budgetModuleFnsName : Name := `LeanQbe.T.BudgetModule.fns
private def budgetFnNm : Name := `LeanQbe.T.BudgetFn
private def budgetFnMkName : Name := `LeanQbe.T.BudgetFn.mk
private def budgetFnToFnName : Name := `LeanQbe.T.BudgetFn.toFn
private def flatBudgetFnNm : Name := `LeanQbe.T.FlatBudgetFn
private def flatBudgetFnMkName : Name := `LeanQbe.T.FlatBudgetFn.mk
private def flatBudgetFnToBudgetFnName : Name := `LeanQbe.T.FlatBudgetFn.toBudgetFn
private def qbeUnitNm : Name := `LeanQbe.T.Native.QbeUnit
private def qbeUnitMkName : Name := `LeanQbe.T.Native.QbeUnit.mk
private def qbeUnitModName : Name := `LeanQbe.T.Native.QbeUnit.mod

private def findConstVal? (nm : Name) : OptionT MetaM Lean.Expr := do
  let some ci := (← getEnv).find? nm | failure
  let some v := ci.value? | failure
  return v

private partial def unfoldConstValue (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData
  if let .const nm [] := e then
    if let some ci := (← getEnv).find? nm then
      if let some v := ci.value? then
        return ← unfoldConstValue v
  return e

private partial def resolveQbeUnitMod (uE : Lean.Expr) (fuel : Nat := 16) :
    OptionT MetaM Lean.Expr := do
  match fuel with
  | 0 => failure
  | fuel' + 1 =>
    let u := uE.consumeMData
    if u.isAppOfArity qbeUnitMkName 3 then return u.getArg! 0
    else if let .const nm [] := u then
      resolveQbeUnitMod (← findConstVal? nm) fuel'
    else if let .const nm [] := u.getAppFn.consumeMData then
      let v ← findConstVal? nm
      if v.isLambda then resolveQbeUnitMod (v.beta u.getAppArgs) fuel'
      else failure
    else failure

private partial def resolveModFnsField (mkNm : Name) (allowLcnf : Bool)
    (modE : Lean.Expr) (fuel : Nat := 16) : OptionT MetaM Lean.Expr := do
  match fuel with
  | 0 => failure
  | fuel' + 1 =>
    let m := modE.consumeMData
    if m.isAppOfArity mkNm 4 then return m.getArg! 0
    else if allowLcnf && m.isAppOfArity lcnfProgModName 1 then
      return mkApp (Lean.mkConst c0TFlatFnsToFnsName) (m.getArg! 0)
    else if m.isAppOfArity qbeUnitModName 1 then
      resolveModFnsField mkNm allowLcnf (← resolveQbeUnitMod (m.getArg! 0) fuel') fuel'
    else if let .proj nm 0 uE := m then
      if nm == qbeUnitNm then
        resolveModFnsField mkNm allowLcnf (← resolveQbeUnitMod uE fuel') fuel'
      else failure
    else if let .const nm [] := m then
      resolveModFnsField mkNm allowLcnf (← findConstVal? nm) fuel'
    else if let .const nm [] := m.getAppFn.consumeMData then
      let v ← findConstVal? nm
      if v.isLambda then resolveModFnsField mkNm allowLcnf (v.beta m.getAppArgs) fuel'
      else failure
    else failure

private partial def resolveListExpr (wrapFn? : Option Name) (e0 : Lean.Expr) :
    OptionT MetaM (Array Lean.Expr) := do
  let mut cur := e0.consumeMData
  let mut acc : Array Lean.Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let hd := cur.getArg! 1
    acc := acc.push (match wrapFn? with | some w => mkApp (Lean.mkConst w) hd | none => hd)
    cur := (cur.getArg! 2).consumeMData
  if cur.isAppOfArity ``List.nil 1 then return acc
  let tail ←
    if let .const nm [] := cur then resolveListExpr wrapFn? (← findConstVal? nm)
    else if cur.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if wrapFn?.isSome then failure
      else resolveListExpr none (← resolveModFnsField ``LeanQbe.T.Module.mk true (cur.getArg! 0))
    else if cur.isAppOfArity budgetModuleFnsName 1 then
      if wrapFn?.isSome then failure
      else resolveListExpr none (← resolveModFnsField budgetModuleMkName false (cur.getArg! 0))
    else if let .proj ``LeanQbe.T.Module 0 modE := cur then
      if wrapFn?.isSome then failure
      else resolveListExpr none (← resolveModFnsField ``LeanQbe.T.Module.mk true modE)
    else if let .proj nm 0 modE := cur then
      if wrapFn?.isSome || nm != budgetModuleNm then failure
      else resolveListExpr none (← resolveModFnsField budgetModuleMkName false modE)
    else if cur.isAppOfArity ``List.append 3 then
      pure ((← resolveListExpr wrapFn? (cur.getArg! 1)) ++
        (← resolveListExpr wrapFn? (cur.getArg! 2)))
    else if cur.isAppOfArity ``HAppend.hAppend 6 then
      pure ((← resolveListExpr wrapFn? (cur.getArg! 4)) ++
        (← resolveListExpr wrapFn? (cur.getArg! 5)))
    else if cur.isAppOfArity ``List.drop 3 then
      let k ← decodeNatM (cur.getArg! 1)
      let xs ← resolveListExpr wrapFn? (cur.getArg! 2)
      pure (xs.extract k xs.size)
    else if cur.isAppOfArity ``List.take 3 then
      let k ← decodeNatM (cur.getArg! 1)
      let xs ← resolveListExpr wrapFn? (cur.getArg! 2)
      pure (xs.extract 0 (min k xs.size))
    else if wrapFn?.isNone && cur.isAppOfArity c0TFlatFnsToFnsName 1 then
      resolveListExpr (some c0TFlatFnToFnName) (cur.getArg! 0)
    else if cur.isAppOfArity ``List.map 4 then
      let fnArg := (cur.getArg! 2).consumeMData
      let listArg := cur.getArg! 3
      if wrapFn?.isNone && fnArg.isConstOf ``LeanQbe.T.TFlatFn.toFn then
        resolveListExpr (some ``LeanQbe.T.TFlatFn.toFn) listArg
      else if wrapFn?.isNone && fnArg.isConstOf c0TFlatFnToFnName then
        resolveListExpr (some c0TFlatFnToFnName) listArg
      else if wrapFn? == some ``LeanQbe.T.TFlatFn.toFn &&
          fnArg.isConstOf c0TFlatFnToCoreName then
        resolveListExpr (some c0TFlatFnToFnName) listArg
      else failure
    else failure
  return acc ++ tail

private partial def decodeFlatValue (flatE : Lean.Expr) : OptionT MetaM TFlatFn := do
  let e ← unfoldConstValue flatE
  if e.isAppOfArity c0TFlatFnToCoreName 1 then
    decodeFlatValue (e.getArg! 0)
  else if e.isAppOfArity ``LeanQbe.T.TFlatFn.mk 4 || e.isAppOfArity c0TFlatFnMkName 4 then
    let bodyE ← unfoldConstValue (e.getArg! 3)
    let some tf :=
      decodeTFlatFnFields (some (← getEnv)) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) bodyE
      | failure
    return tf
  else failure

private def decodeFlatElem (fnE : Lean.Expr) : OptionT MetaM (TFlatFn × Lean.Expr) := do
  let e ← unfoldConstValue fnE
  if e.isAppOfArity ``LeanQbe.T.TFlatFn.toFn 1 then
    let flatArg := (e.getArg! 0).consumeMData
    let tf ← decodeFlatValue flatArg
    let flatExpr := match flatArg with | .const flatNm [] => Lean.mkConst flatNm | _ => flatArg
    return (tf, flatExpr)
  else if e.isAppOfArity c0TFlatFnToFnName 1 then
    let flatArg := (e.getArg! 0).consumeMData
    let tf ← decodeFlatValue flatArg
    let flatExpr ←
      if (← getEnv).contains c0TFlatFnToCoreName then
        let argE := match flatArg with | .const flatNm [] => Lean.mkConst flatNm | _ => flatArg
        pure (mkApp (Lean.mkConst c0TFlatFnToCoreName) argE)
      else
        let v ← unfoldConstValue flatArg
        if !v.isAppOfArity c0TFlatFnMkName 4 then failure
        pure (mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
          (v.getArg! 0) (v.getArg! 1) (v.getArg! 2) (v.getArg! 3))
    return (tf, flatExpr)
  else if e.isAppOfArity ``LeanQbe.T.Fn.mk 4 then
    let nmE := e.getArg! 0; let asE := e.getArg! 1; let rsE := e.getArg! 2
    let bodyE := (e.getArg! 3).consumeMData
    if !bodyE.isAppOfArity ``LeanQbe.T.denoteFunc 3 then failure
    let tfE := (bodyE.getArg! 2).consumeMData
    let tfVal ← unfoldConstValue tfE
    let some tf := decodeTFlatFnFields (some (← getEnv)) nmE asE rsE tfVal | failure
    return (tf, mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk) nmE asE rsE tfE)
  else failure

private def mkFlatConsList (elemTy : Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  elems.foldr (fun fe acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) elemTy fe acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) elemTy)

private def mkListEqProof (eqLevel : Level) (listTy lhs rhs : Lean.Expr) : Lean.Expr :=
  let eqTy := mkApp3 (Lean.mkConst ``Eq [eqLevel]) listTy lhs rhs
  let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [eqLevel]) listTy rhs
  mkApp2 (Lean.mkConst ``id [.zero]) eqTy reflPf

/-- Resolve a `List Fn` expression `fnsE` (handling `Module.fns`, `QbeUnit.mod`, `List.append`,
`List.take`/`List.drop`, `List.map`, and constant aliases) into element `Lean.Expr`s without
running `whnf` on function bodies. -/
def resolveFnListExpr (fnsE : Lean.Expr) : MetaM (Option (Array Lean.Expr)) :=
  OptionT.run (resolveListExpr none fnsE)

/-- Decode a `List Fn` expression `fnsE` from exposed `.olean` definitions into
`(flatFns, flatListExpr, fnsFlatEqProof)` with `fnsE = flatListExpr.map TFlatFn.toFn`,
returning `none` when any element is not materialized as `TFlatFn` or `denoteFunc`. -/
def decodeFlatSliceExpr (fnsE : Lean.Expr) :
    MetaM (Option (List TFlatFn × Lean.Expr × Lean.Expr)) :=
  OptionT.run do
    let elems ← resolveListExpr none fnsE
    let decoded ← elems.mapM decodeFlatElem
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let fnTy := Lean.mkConst ``LeanQbe.T.Fn
    let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
    let flatListExpr := mkFlatConsList flatTy (decoded.map Prod.snd)
    let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatListExpr
    let l2 := Level.succ (.succ .zero)
    return ((decoded.map Prod.fst).toList, flatListExpr,
      mkListEqProof l2 listFnTy fnsE rhsE)

private def decodeFlatBudgetElem (bfnE : Lean.Expr) :
    OptionT MetaM ((TFlatFn × Nat × Nat) × (Lean.Expr × Lean.Expr)) := do
  let e ← unfoldConstValue bfnE
  if !e.isAppOfArity budgetFnMkName 3 then failure
  let (tf, tfExpr) ← decodeFlatElem (e.getArg! 0)
  let maxF ← decodeNatM (e.getArg! 1)
  let minE ← decodeNatM (e.getArg! 2)
  let flatBfnExpr :=
    mkApp3 (Lean.mkConst flatBudgetFnMkName) tfExpr (mkNatLit maxF) (mkNatLit minE)
  return ((tf, maxF, minE), (tfExpr, flatBfnExpr))

/-- Decode a `List BudgetFn` expression `bfsE` into
`(items, flatBfsExpr, bfsEqProof, flatFnsExpr, fnsEqProof)` with
`bfsE = flatBfsExpr.map FlatBudgetFn.toBudgetFn` and
`bfsE.map BudgetFn.toFn = flatFnsExpr.map TFlatFn.toFn`. -/
def decodeFlatBudgetSliceExpr (bfsE : Lean.Expr) :
    MetaM (Option (List (TFlatFn × Nat × Nat) ×
      Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) :=
  OptionT.run do
    if !(← getEnv).contains flatBudgetFnNm then failure
    let elems ← resolveListExpr none bfsE
    let decoded ← elems.mapM decodeFlatBudgetElem
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let fnTy := Lean.mkConst ``LeanQbe.T.Fn
    let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
    let flatBfnTy := Lean.mkConst flatBudgetFnNm
    let bfnTy := Lean.mkConst budgetFnNm
    let listBfnTy := mkApp (Lean.mkConst ``List [.one]) bfnTy
    let flatBfsExpr := mkFlatConsList flatBfnTy (decoded.map (·.2.2))
    let flatFnsExpr := mkFlatConsList flatTy (decoded.map (·.2.1))
    let l2 := Level.succ (.succ .zero)
    let bfsRhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatBfnTy bfnTy (Lean.mkConst flatBudgetFnToBudgetFnName) flatBfsExpr
    let fnsLhsE := mkApp4 (Lean.mkConst ``List.map [.one, .one])
      bfnTy fnTy (Lean.mkConst budgetFnToFnName) bfsE
    let fnsRhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnsExpr
    return ((decoded.map Prod.fst).toList, flatBfsExpr,
      mkListEqProof l2 listBfnTy bfsE bfsRhsE,
      flatFnsExpr, mkListEqProof l2 listFnTy fnsLhsE fnsRhsE)

end

end LeanQbe.T
