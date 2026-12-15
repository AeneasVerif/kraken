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

private partial def decodeNatE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option Nat :=
  let e := e0.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero [] => some 0
  | .app (.const ``Nat.succ []) x => (· + 1) <$> decodeNatE env? x fuel
  | .const nm [] =>
    match fuel, env? with
    | fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeNatE env? v fuel'
      | none => none
    | _, _ => none
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then decodeNatE env? (e.getArg! 1) fuel else none

private partial def decodeNat (e : Lean.Expr) : Option Nat :=
  decodeNatE none e

private def decodeNatM (e : Lean.Expr) : OptionT MetaM Nat :=
  OptionT.mk do
    match decodeNatE (some (← getEnv)) e with
    | some n => return some n
    | none => return decodeNat (← whnf e)

private partial def decodeIntE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option Int :=
  let e := e0.consumeMData
  if e.isAppOfArity ``Int.ofNat 1 then Int.ofNat <$> decodeNatE env? (e.getArg! 0) fuel
  else if e.isAppOfArity ``Int.negSucc 1 then Int.negSucc <$> decodeNatE env? (e.getArg! 0) fuel
  else if e.isAppOfArity ``OfNat.ofNat 3 then Int.ofNat <$> decodeNatE env? (e.getArg! 1) fuel
  else if e.isAppOfArity ``Neg.neg 3 then (- ·) <$> decodeIntE env? (e.getArg! 2) fuel
  else match e, fuel, env? with
    | .const nm [], fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeIntE env? v fuel'
      | none => none
    | _, _, _ => none

private partial def decodeBoolE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option Bool :=
  match e0.consumeMData with
  | .const ``Bool.true [] => some true
  | .const ``Bool.false [] => some false
  | .const nm [] =>
    match fuel, env? with
    | fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeBoolE env? v fuel'
      | none => none
    | _, _ => none
  | _ => none

private partial def decodeStringE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option String :=
  match e0.consumeMData with
  | .lit (.strVal s) => some s
  | .const nm [] =>
    match fuel, env? with
    | fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeStringE env? v fuel'
      | none => none
    | _, _ => none
  | _ => none

private partial def decodeBitVecE (env? : Option Lean.Environment) (n : Nat) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option (BitVec n) :=
  let e := e0.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then do
    let w ← decodeNatE env? (e.getArg! 0) fuel
    if w == n then BitVec.ofNat n <$> decodeNatE env? (e.getArg! 1) fuel else none
  else if e.isAppOfArity ``BitVec.ofInt 2 then do
    let w ← decodeNatE env? (e.getArg! 0) fuel
    if w == n then BitVec.ofInt n <$> decodeIntE env? (e.getArg! 1) fuel else none
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    BitVec.ofNat n <$> decodeNatE env? (e.getArg! 1) fuel
  else if e.isAppOfArity ``Neg.neg 3 then
    (- ·) <$> decodeBitVecE env? n (e.getArg! 2) fuel
  else match e, fuel, env? with
    | .const nm [], fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeBitVecE env? n v fuel'
      | none => none
    | _, _, _ => none

private partial def decodeFmtE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option Fmt :=
  match e0.consumeMData with
  | .const ``LeanQbe.T.Fmt.h [] => some .h | .const ``LeanQbe.T.Fmt.s [] => some .s
  | .const ``LeanQbe.T.Fmt.d [] => some .d | .const ``LeanQbe.T.Fmt.q [] => some .q
  | .const nm [] =>
    match fuel, env? with
    | fuel' + 1, some env =>
      match env.find? nm >>= ConstantInfo.value? with
      | some v => decodeFmtE env? v fuel'
      | none => none
    | _, _ => none
  | _ => none

private def tyAliasTable : List (Name × Ty) :=
  [ (``LeanQbe.T.Ty.bool, .bool), (``LeanQbe.T.i8, i8), (``LeanQbe.T.i16, i16)
  , (``LeanQbe.T.i32, i32), (``LeanQbe.T.i64, i64), (``LeanQbe.T.f16, f16)
  , (``LeanQbe.T.f32, f32), (``LeanQbe.T.f64, f64), (``LeanQbe.T.f128, f128)
  , (``LeanQbe.T.v16i8, v16i8), (``LeanQbe.T.v8i16, v8i16)
  , (``LeanQbe.T.v4i32, v4i32), (``LeanQbe.T.v2i64, v2i64)
  , (``LeanQbe.T.v32i8, v32i8), (``LeanQbe.T.v16i16, v16i16)
  , (``LeanQbe.T.v8i32, v8i32), (``LeanQbe.T.v4i64, v4i64)
  , (``LeanQbe.T.v4f32, v4f32), (``LeanQbe.T.v2f64, v2f64)
  , (``LeanQbe.T.v8f32, v8f32), (``LeanQbe.T.v4f64, v4f64) ]

private partial def decodeTyE (env? : Option Lean.Environment) (e0 : Lean.Expr)
    (fuel : Nat := 8) : Option Ty :=
  let e := e0.consumeMData
  match e with
  | .const nm [] =>
    match tyAliasTable.lookup nm with
    | some t => some t
    | none =>
      match fuel, env? with
      | fuel' + 1, some env =>
        match env.find? nm >>= ConstantInfo.value? with
        | some v => decodeTyE env? v fuel'
        | none => none
      | _, _ => none
  | _ =>
    if e.isAppOfArity ``LeanQbe.T.Ty.bits 1 then Ty.bits <$> decodeNatE env? (e.getArg! 0) fuel
    else if e.isAppOfArity ``LeanQbe.T.Ty.float 1 then
      Ty.float <$> decodeFmtE env? (e.getArg! 0) fuel
    else if e.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
      Ty.pair <$> decodeTyE env? (e.getArg! 0) fuel <*> decodeTyE env? (e.getArg! 1) fuel
    else if e.isAppOfArity ``LeanQbe.T.Ty.vec 2 then
      Ty.vec <$> decodeNatE env? (e.getArg! 0) fuel <*> decodeTyE env? (e.getArg! 1) fuel
    else if e.isAppOfArity ``LeanQbe.T.Ty.mask 1 then
      Ty.mask <$> decodeTyE env? (e.getArg! 0) fuel
    else none

private partial def decodeListE {α : Type} (env? : Option Lean.Environment)
    (elem : Lean.Expr → Option α) (e0 : Lean.Expr) (fuel : Nat := 8) : Option (List α) := Id.run do
  let mut cur := e0.consumeMData
  let mut acc : Array α := #[]
  let mut f := fuel
  while true do
    if cur.isAppOfArity ``List.cons 3 then
      let some v := elem (cur.getArg! 1) | return none
      acc := acc.push v
      cur := (cur.getArg! 2).consumeMData
    else if cur.isAppOfArity ``List.nil 1 then
      return some acc.toList
    else if let .const nm [] := cur then
      match f, env? with
      | f' + 1, some env =>
        let some v := env.find? nm >>= ConstantInfo.value? | return none
        f := f'
        cur := v.consumeMData
      | _, _ => return none
    else
      return none
  return none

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
private partial def decodeValE (env? : Option Lean.Environment) (t : Ty) (e : Lean.Expr)
    (fuel : Nat := 8) : Option (Val t) :=
  match t with
  | .bool => decodeBoolE env? e fuel
  | .bits n => decodeBitVecE env? n e fuel
  | .float f => decodeBitVecE env? f.width e fuel
  | .pair a b =>
    let e := e.consumeMData
    if e.isAppOfArity ``Prod.mk 4 then
      Prod.mk <$> decodeValE env? a (e.getArg! 2) fuel <*> decodeValE env? b (e.getArg! 3) fuel
    else match e, fuel, env? with
      | .const nm [], fuel' + 1, some env =>
        match env.find? nm >>= ConstantInfo.value? with
        | some v => decodeValE env? (.pair a b) v fuel'
        | none => none
      | _, _, _ => none
private def decodeArgKE (env? : Option Lean.Environment) (t : Ty) (e : Lean.Expr) :
    Option (Arg K t) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Arg.var 3 then Arg.var <$> decodeNatE env? (e.getArg! 2)
  else if e.isAppOfArity ``LeanQbe.T.Arg.imm 3 then Arg.imm <$> decodeValE env? t (e.getArg! 2)
  else none
private def decodeTupArgKE (env? : Option Lean.Environment) :
    (ts : List Ty) → Lean.Expr → Option (Tup (Arg K) ts)
  | [], e =>
    let c := e.consumeMData
    if c.isConstOf ``Unit.unit || c.isConstOf ``PUnit.unit then some () else none
  | t :: ts, e =>
    let e := e.consumeMData
    if e.isAppOfArity ``Prod.mk 4 then
      Prod.mk <$> decodeArgKE env? t (e.getArg! 2) <*> decodeTupArgKE env? ts (e.getArg! 3)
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

private def decodeOpCode2E (env? : Option Lean.Environment) (nm : Name) (a0 a1 : Lean.Expr) :
    Option AnyOpCode :=
  match nm with
  | ``LeanQbe.T.OpCode.zext => do
    let m ← decodeNatE env? a0; let n ← decodeNatE env? a1; return ⟨[.bits m], [.bits n], .zext m n⟩
  | ``LeanQbe.T.OpCode.sext => do
    let m ← decodeNatE env? a0; let n ← decodeNatE env? a1; return ⟨[.bits m], [.bits n], .sext m n⟩
  | ``LeanQbe.T.OpCode.trunc => do
    let m ← decodeNatE env? a0; let n ← decodeNatE env? a1
    return ⟨[.bits m], [.bits n], .trunc m n⟩
  | ``LeanQbe.T.OpCode.mkpair => do
    let a ← decodeTyE env? a0; let b ← decodeTyE env? a1; return ⟨[a, b], [.pair a b], .mkpair a b⟩
  | ``LeanQbe.T.OpCode.unpair => do
    let a ← decodeTyE env? a0; let b ← decodeTyE env? a1; return ⟨[.pair a b], [a, b], .unpair a b⟩
  | ``LeanQbe.T.OpCode.fptoui => do
    let f ← decodeFmtE env? a0; let n ← decodeNatE env? a1
    return ⟨[.float f], [.bits n], .fptoui f n⟩
  | ``LeanQbe.T.OpCode.fptosi => do
    let f ← decodeFmtE env? a0; let n ← decodeNatE env? a1
    return ⟨[.float f], [.bits n], .fptosi f n⟩
  | ``LeanQbe.T.OpCode.uitofp => do
    let n ← decodeNatE env? a0; let f ← decodeFmtE env? a1
    return ⟨[.bits n], [.float f], .uitofp n f⟩
  | ``LeanQbe.T.OpCode.sitofp => do
    let n ← decodeNatE env? a0; let f ← decodeFmtE env? a1
    return ⟨[.bits n], [.float f], .sitofp n f⟩
  | ``LeanQbe.T.OpCode.fcvt => do
    let f ← decodeFmtE env? a0; let g ← decodeFmtE env? a1
    return ⟨[.float f], [.float g], .fcvt f g⟩
  | ``LeanQbe.T.OpCode.vfcvt => do
    let s ← decodeTyE env? a0; let d ← decodeTyE env? a1; return ⟨[s], [d], .vfcvt s d⟩
  | ``LeanQbe.T.OpCode.ternlog => do
    let t ← decodeTyE env? a0; let i ← decodeBitVecE env? 8 a1
    return ⟨[t, t, t], [t], .ternlog t i⟩
  | ``LeanQbe.T.OpCode.shufd => do
    let t ← decodeTyE env? a0; let i ← decodeBitVecE env? 8 a1; return ⟨[t], [t], .shufd t i⟩
  | ``LeanQbe.T.OpCode.alignr => do
    let t ← decodeTyE env? a0; let i ← decodeBitVecE env? 8 a1; return ⟨[t, t], [t], .alignr t i⟩
  | ``LeanQbe.T.OpCode.blendw => do
    let t ← decodeTyE env? a0; let i ← decodeBitVecE env? 8 a1; return ⟨[t, t], [t], .blendw t i⟩
  | ``LeanQbe.T.OpCode.pcmpMask => do
    let o ← decodeConstFrom cmpOpTable a0; let t ← decodeTyE env? a1
    return ⟨[t, t], [t], .pcmpMask o t⟩
  | ``LeanQbe.T.OpCode.splat => do
    let s ← decodeTyE env? a0; let v ← decodeTyE env? a1; return ⟨[s], [v], .splat s v⟩
  | ``LeanQbe.T.OpCode.perm128 => do
    let t ← decodeTyE env? a0; let i ← decodeBitVecE env? 8 a1; return ⟨[t, t], [t], .perm128 t i⟩
  | ``LeanQbe.T.OpCode.permd => do
    let idxTy ← decodeTyE env? a0; let t ← decodeTyE env? a1
    return ⟨[idxTy, t], [t], .permd idxTy t⟩
  | _ => none

private def decodeOpCodeE (env? : Option Lean.Environment) (e : Lean.Expr) : Option AnyOpCode :=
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
    (decodeTyE env? args[0]! >>= fun t => (tyOpTable.lookup nm).map (· t)) <|>
    (decodeNatE env? args[0]! >>= fun n => (natOpTable.lookup nm).map (· n))
  | .const nm [], 2 => decodeOpCode2E env? nm args[0]! args[1]!
  | .const ``LeanQbe.T.OpCode.blend [], 3 => do
    let t ← decodeTyE env? args[0]!; let m ← decodeTyE env? args[1]!
    if h : m = t.mask then some ⟨[m, t, t], [t], .blend t m h⟩ else none
  | .const ``LeanQbe.T.OpCode.bitcast [], 3 => do
    let t ← decodeTyE env? args[0]!; let u ← decodeTyE env? args[1]!
    if h : t.size = u.size then some ⟨[t], [u], .bitcast t u h⟩ else none
  | .const ``LeanQbe.T.OpCode.insertLane [], 3 => do
    let v ← decodeTyE env? args[0]!; let elem ← decodeTyE env? args[1]!
    let i ← decodeNatE env? args[2]!
    some ⟨[v, elem], [v], .insertLane v elem i⟩
  | .const ``LeanQbe.T.OpCode.extractLane [], 3 => do
    let v ← decodeTyE env? args[0]!; let elem ← decodeTyE env? args[1]!
    let i ← decodeNatE env? args[2]!
    some ⟨[v], [elem], .extractLane v elem i⟩
  | .const ``LeanQbe.T.OpCode.cmp [], 4 => do
    let o ← decodeConstFrom cmpOpTable args[0]!
    let t ← decodeTyE env? args[1]!; let m ← decodeTyE env? args[2]!
    if h : m = t.mask then some ⟨[t, t], [m], .cmp o t m h⟩ else none
  | .const ``LeanQbe.T.OpCode.fcmp [], 4 => do
    let o ← decodeConstFrom fcmpOpTable args[0]!
    let t ← decodeTyE env? args[1]!; let m ← decodeTyE env? args[2]!
    if h : m = t.mask then some ⟨[t, t], [m], .fcmp o t m h⟩ else none
  | _, _ => none

private def decodeOpKE (env? : Option Lean.Environment) (rs : List Ty) (e : Lean.Expr) :
    Option (Op K rs) := do
  let e := e.consumeMData
  if !e.isAppOfArity ``LeanQbe.T.Op.mk 5 then none
  let ⟨as, rs', code⟩ ← decodeOpCodeE env? (e.getArg! 3)
  if h : rs' = rs then
    let args ← decodeTupArgKE env? as (e.getArg! 4)
    let code' : OpCode as rs := h ▸ code
    some ⟨code', args⟩
  else none

private partial def decodeStringList (env? : Option Lean.Environment) (e0 : Lean.Expr) :
    Option (List String) :=
  decodeListE env? (decodeStringE env?) e0

private partial def decodeCallTable (env? : Option Lean.Environment) (e0 : Lean.Expr) :
    Option CallTable := do
  let e := e0.consumeMData
  if e.isAppOfArity ``LeanQbe.T.CallTable.mk 2 then
    return ⟨← decodeStringE env? (e.getArg! 0), ← decodeStringList env? (e.getArg! 1)⟩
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
    let ts ← decodeListE env? (decodeTyE env?) (e.getArg! 1)
    return .let_ (← decodeOpKE env? ts (e.getArg! 2)) (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.roAddr 3 then
    return .roAddr (← decodeStringE env? (e.getArg! 1)) (← decodeTFlatWithEnv env? rs (e.getArg! 2))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.fnAddr 3 then
    return .fnAddr (← decodeStringE env? (e.getArg! 1)) (← decodeTFlatWithEnv env? rs (e.getArg! 2))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.load 4 then
    return .load (← decodeTyE env? (e.getArg! 1)) (← decodeArgKE env? i64 (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.store 5 then
    let t ← decodeTyE env? (e.getArg! 1)
    return .store (← decodeArgKE env? t (e.getArg! 2)) (← decodeArgKE env? i64 (e.getArg! 3))
      (← decodeTFlatWithEnv env? rs (e.getArg! 4))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.call 7 then
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 2)
    let hint ← decodeInlineHint (e.getArg! 6)
    return .call (← decodeStringE env? (e.getArg! 1))
      (← decodeListE env? (decodeTyE env?) (e.getArg! 3))
      (hint := hint) (← decodeTupArgKE env? as (e.getArg! 4))
      (← decodeTFlatWithEnv env? rs (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.callTable 7 then
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 2)
    return .callTable (← decodeCallTable env? (e.getArg! 1))
      (← decodeListE env? (decodeTyE env?) (e.getArg! 3))
      (← decodeArgKE env? i32 (e.getArg! 4)) (← decodeTupArgKE env? as (e.getArg! 5))
      (← decodeTFlatWithEnv env? rs (e.getArg! 6))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.callInd 6 then
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 2)
    return .callInd (← decodeArgKE env? i64 (e.getArg! 1))
      (← decodeListE env? (decodeTyE env?) (e.getArg! 3))
      (← decodeTupArgKE env? as (e.getArg! 4))
      (← decodeTFlatWithEnv env? rs (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.stackalloc 6 then
    return .stackalloc (← decodeNatE env? (e.getArg! 1)) (← decodeNatE env? (e.getArg! 2))
      (← decodeListE env? (decodeTyE env?) (e.getArg! 3))
      (← decodeTFlatWithEnv env? rs (e.getArg! 4))
      (← decodeTFlatWithEnv env? rs (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.jnz 4 then
    return .jnz (← decodeArgKE env? .bool (e.getArg! 1))
      (← decodeTFlatWithEnv env? rs (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.jump 4 then
    let ts ← decodeListE env? (decodeTyE env?) (e.getArg! 1)
    return .jump (← decodeNatE env? (e.getArg! 2)) (← decodeTupArgKE env? ts (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.ret 2 then
    return .ret (← decodeTupArgKE env? rs (e.getArg! 1))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.exit 4 then
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 2)
    return .exit (← decodeStringE env? (e.getArg! 1)) (← decodeTupArgKE env? as (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.TFlat.hlt 1 then return .hlt
  else if e.isAppOfArity ``LeanQbe.T.TFlat.group 4 then
    let sig ← decodeListE env? (decodeListE env? (decodeTyE env?)) (e.getArg! 1)
    return .group (← decodeTBlocksWithEnv env? rs sig (e.getArg! 2))
      (← decodeTFlatWithEnv env? rs (e.getArg! 3))
  else none

partial def decodeTBlocksWithEnv (env? : Option Lean.Environment) (rs : List Ty) :
    (sig : List (List Ty)) → Lean.Expr → Option (TBlocks rs sig)
  | [], e => if e.consumeMData.isAppOfArity ``LeanQbe.T.TBlocks.nil 1 then some .nil else none
  | ts :: sig', e => do
    let e := e.consumeMData
    if !e.isAppOfArity ``LeanQbe.T.TBlocks.cons 5 then none
    if (← decodeListE env? (decodeTyE env?) (e.getArg! 1)) != ts then none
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
  let name ← decodeStringE env? nmE
  let as ← decodeListE env? (decodeTyE env?) asE
  let rs ← decodeListE env? (decodeTyE env?) rsE
  return { name, as, rs, body := ← decodeTFlatWithEnv env? rs bodyE }

/-! ## Direct PHOAS `Func` Decoder & `TFlat` Expression Rebuilder -/

private inductive PhoasBinding where
  | single (lvl : Nat)
  | tuple (base len : Nat)

private structure PhoasCtx where
  env : Lean.Environment
  leanDepth : Nat
  nv : Nat
  nl : Nat
  vars : Std.HashMap Nat PhoasBinding
  lbls : Std.HashMap Nat PhoasBinding

private def peelProjChain (e0 : Lean.Expr) : Option (Nat × Option Nat) := Id.run do
  let e := e0.consumeMData
  if let .bvar db := e then
    return some (db, none)
  let firstInner? :=
    if e.isAppOfArity ``Prod.fst 3 then some (e.getArg! 2)
    else match e with
      | .proj ``Prod 0 inner => some inner
      | _ => none
  let some firstInner := firstInner? | return none
  let mut cur := firstInner.consumeMData
  let mut k : Nat := 0
  while true do
    if cur.isAppOfArity ``Prod.snd 3 then
      k := k + 1
      cur := (cur.getArg! 2).consumeMData
    else if let .proj ``Prod 1 next := cur then
      k := k + 1
      cur := next.consumeMData
    else
      break
  if let .bvar db := cur then return some (db, some k) else return none

private def resolvePhoasBinding (leanDepth depth : Nat)
    (tbl : Std.HashMap Nat PhoasBinding) (e : Lean.Expr) : Option Nat := do
  let (db, projIdx?) ← peelProjChain e
  if db >= leanDepth then none
  let leanLvl := leanDepth - 1 - db
  match tbl.get? leanLvl, projIdx? with
  | some (.single lvl), none =>
    if lvl < depth then some (depth - 1 - lvl) else none
  | some (.tuple base len), some k =>
    if k < len && base + k < depth then some (depth - 1 - (base + k)) else none
  | _, _ => none

private def decodePhoasArg (ctx : PhoasCtx) (t : Ty) (e0 : Lean.Expr) : Option (Arg K t) :=
  let e := e0.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Arg.var 3 then
    Arg.var <$> resolvePhoasBinding ctx.leanDepth ctx.nv ctx.vars (e.getArg! 2)
  else if e.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    Arg.imm <$> decodeValE (some ctx.env) t (e.getArg! 2)
  else none

private def decodePhoasTupArg (ctx : PhoasCtx) :
    (ts : List Ty) → Lean.Expr → Option (Tup (Arg K) ts)
  | [], e =>
    let c := e.consumeMData
    if c.isConstOf ``Unit.unit || c.isConstOf ``PUnit.unit then some () else none
  | t :: ts, e =>
    let e := e.consumeMData
    if e.isAppOfArity ``Prod.mk 4 then
      Prod.mk <$> decodePhoasArg ctx t (e.getArg! 2) <*> decodePhoasTupArg ctx ts (e.getArg! 3)
    else none

private def decodePhoasOp (ctx : PhoasCtx) (rs : List Ty) (e0 : Lean.Expr) :
    Option (Op K rs) := do
  let e := e0.consumeMData
  if !e.isAppOfArity ``LeanQbe.T.Op.mk 5 then none
  let ⟨as, rs', code⟩ ← decodeOpCodeE (some ctx.env) (e.getArg! 3)
  if h : rs' = rs then
    let args ← decodePhoasTupArg ctx as (e.getArg! 4)
    some ⟨h ▸ code, args⟩
  else none

private def peelPhoasLam (e0 : Lean.Expr) : Lean.Expr :=
  match e0.consumeMData with
  | .lam _ _ body _ => body
  | e => mkApp (e.liftLooseBVars 0 1) (.bvar 0)

private partial def unpackTupleCases (ctx : PhoasCtx) (isLbl : Bool) (body0 : Lean.Expr) :
    PhoasCtx × Lean.Expr :=
  let e := body0.consumeMData
  if e.isAppOfArity ``Prod.casesOn 5 then
    match (e.getArg! 3).consumeMData with
    | .bvar db =>
      if db < ctx.leanDepth then
        let leanLvl := ctx.leanDepth - 1 - db
        let tbl := if isLbl then ctx.lbls else ctx.vars
        match tbl.get? leanLvl with
        | some (.tuple base len) =>
          if len ≥ 1 then
            let inner := peelPhoasLam (peelPhoasLam (e.getArg! 4))
            let tbl' := tbl.insert ctx.leanDepth (.single base)
              |>.insert (ctx.leanDepth + 1) (.tuple (base + 1) (len - 1))
            let ctx' :=
              if isLbl then { ctx with leanDepth := ctx.leanDepth + 2, lbls := tbl' }
              else { ctx with leanDepth := ctx.leanDepth + 2, vars := tbl' }
            unpackTupleCases ctx' isLbl inner
          else (ctx, e)
        | _ => (ctx, e)
      else (ctx, e)
    | _ => (ctx, e)
  else if e.isAppOfArity ``PUnit.casesOn 3 then
    match (e.getArg! 1).consumeMData with
    | .bvar db =>
      if db < ctx.leanDepth then
        let leanLvl := ctx.leanDepth - 1 - db
        let tbl := if isLbl then ctx.lbls else ctx.vars
        match tbl.get? leanLvl with
        | some (.tuple _ 0) => unpackTupleCases ctx isLbl (e.getArg! 2)
        | _ => (ctx, e)
      else (ctx, e)
    | _ => (ctx, e)
  else (ctx, e)

private def enterPhoasVarSingle (ctx : PhoasCtx) (kE : Lean.Expr) : PhoasCtx × Lean.Expr :=
  let body := peelPhoasLam kE
  ({ ctx with
      leanDepth := ctx.leanDepth + 1
      nv := ctx.nv + 1
      vars := ctx.vars.insert ctx.leanDepth (.single ctx.nv) }, body)

private def enterPhoasVarTuple (ctx : PhoasCtx) (n : Nat) (kE : Lean.Expr) :
    PhoasCtx × Lean.Expr :=
  let body := peelPhoasLam kE
  let ctx' := {
    ctx with
    leanDepth := ctx.leanDepth + 1
    nv := ctx.nv + n
    vars := ctx.vars.insert ctx.leanDepth (.tuple ctx.nv n)
  }
  unpackTupleCases ctx' false body

private def enterPhoasLblTuple (ctx : PhoasCtx) (n : Nat) (kE : Lean.Expr) :
    PhoasCtx × Lean.Expr :=
  let body := peelPhoasLam kE
  let ctx' := {
    ctx with
    leanDepth := ctx.leanDepth + 1
    nl := ctx.nl + n
    lbls := ctx.lbls.insert ctx.leanDepth (.tuple ctx.nl n)
  }
  unpackTupleCases ctx' true body

private def unfoldPhoasHelper? (env : Lean.Environment) (e : Lean.Expr) : Option Lean.Expr := do
  let .const nm [] := e.getAppFn.consumeMData | none
  let ci ← env.find? nm
  let val ← ci.value?
  if val.getUsedConstants.contains nm then none
  let args := e.getAppArgs
  if args.isEmpty then some val
  else if val.isLambda then some (val.beta args)
  else none

mutual
private partial def decodePhoasExpr (ctx : PhoasCtx) (rs : List Ty) (e0 : Lean.Expr)
    (fuel : Nat) : Option (TFlat rs) := do
  let e := e0.consumeMData
  let env? := some ctx.env
  if let .letE _ _ v b _ := e then
    decodePhoasExpr ctx rs (b.instantiate1 v) fuel
  else if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
    let ts ← decodeListE env? (decodeTyE env?) (e.getArg! 3)
    let op ← decodePhoasOp ctx ts (e.getArg! 4)
    let (ctx', kBody) := enterPhoasVarTuple ctx ts.length (e.getArg! 5)
    return .let_ op (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    let sym ← decodeStringE env? (e.getArg! 3)
    let (ctx', kBody) := enterPhoasVarSingle ctx (e.getArg! 4)
    return .roAddr sym (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.fnAddr 5 then
    let sym ← decodeStringE env? (e.getArg! 3)
    let (ctx', kBody) := enterPhoasVarSingle ctx (e.getArg! 4)
    return .fnAddr sym (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    let t ← decodeTyE env? (e.getArg! 3)
    let addr ← decodePhoasArg ctx i64 (e.getArg! 4)
    let (ctx', kBody) := enterPhoasVarSingle ctx (e.getArg! 5)
    return .load t addr (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    let t ← decodeTyE env? (e.getArg! 3)
    let v ← decodePhoasArg ctx t (e.getArg! 4)
    let a ← decodePhoasArg ctx i64 (e.getArg! 5)
    return .store v a (← decodePhoasExpr ctx rs (e.getArg! 6) fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    let f ← decodeStringE env? (e.getArg! 3)
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 4)
    let bs ← decodeListE env? (decodeTyE env?) (e.getArg! 5)
    let args ← decodePhoasTupArg ctx as (e.getArg! 6)
    let hint ← decodeInlineHint (e.getArg! 8)
    let (ctx', kBody) := enterPhoasVarTuple ctx bs.length (e.getArg! 7)
    return .call f bs (hint := hint) args (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    let tbl ← decodeCallTable env? (e.getArg! 3)
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 4)
    let bs ← decodeListE env? (decodeTyE env?) (e.getArg! 5)
    let idx ← decodePhoasArg ctx i32 (e.getArg! 6)
    let args ← decodePhoasTupArg ctx as (e.getArg! 7)
    let (ctx', kBody) := enterPhoasVarTuple ctx bs.length (e.getArg! 8)
    return .callTable tbl bs idx args (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.callInd 8 then
    let fn ← decodePhoasArg ctx i64 (e.getArg! 3)
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 4)
    let bs ← decodeListE env? (decodeTyE env?) (e.getArg! 5)
    let args ← decodePhoasTupArg ctx as (e.getArg! 6)
    let (ctx', kBody) := enterPhoasVarTuple ctx bs.length (e.getArg! 7)
    return .callInd fn bs args (← decodePhoasExpr ctx' rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    let size ← decodeNatE env? (e.getArg! 3)
    let align ← decodeNatE env? (e.getArg! 4)
    let ts ← decodeListE env? (decodeTyE env?) (e.getArg! 5)
    let b1 := peelPhoasLam (e.getArg! 6)
    let b2 := peelPhoasLam b1
    let ctxBody : PhoasCtx := {
      env := ctx.env
      leanDepth := ctx.leanDepth + 2
      nv := ctx.nv + 1
      nl := 1
      vars := ctx.vars.insert ctx.leanDepth (.single ctx.nv)
      lbls := ({} : Std.HashMap Nat PhoasBinding).insert (ctx.leanDepth + 1) (.single 0)
    }
    let tfBody ← decodePhoasExpr ctxBody rs b2 fuel
    let (ctxK, kBody) := enterPhoasVarTuple ctx ts.length (e.getArg! 7)
    return .stackalloc size align ts tfBody (← decodePhoasExpr ctxK rs kBody fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
    let c ← decodePhoasArg ctx .bool (e.getArg! 3)
    return .jnz c (← decodePhoasExpr ctx rs (e.getArg! 4) fuel)
      (← decodePhoasExpr ctx rs (e.getArg! 5) fuel)
  else if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
    let ts ← decodeListE env? (decodeTyE env?) (e.getArg! 3)
    let j ← resolvePhoasBinding ctx.leanDepth ctx.nl ctx.lbls (e.getArg! 4)
    let args ← decodePhoasTupArg ctx ts (e.getArg! 5)
    return .jump j args
  else if e.isAppOfArity ``LeanQbe.T.Expr.ret 4 then
    return .ret (← decodePhoasTupArg ctx rs (e.getArg! 3))
  else if e.isAppOfArity ``LeanQbe.T.Expr.exit 6 then
    let f ← decodeStringE env? (e.getArg! 3)
    let as ← decodeListE env? (decodeTyE env?) (e.getArg! 4)
    return .exit f (← decodePhoasTupArg ctx as (e.getArg! 5))
  else if e.isAppOfArity ``LeanQbe.T.Expr.hlt 3 then
    return .hlt
  else if e.isAppOfArity ``LeanQbe.T.Expr.group 6 then
    let sig ← decodeListE env? (decodeListE env? (decodeTyE env?)) (e.getArg! 3)
    let (ctxB, bBody) := enterPhoasLblTuple ctx sig.length (e.getArg! 4)
    let (ctxK, kBody) := enterPhoasLblTuple ctx sig.length (e.getArg! 5)
    return .group (← decodePhoasBlocks ctxB rs sig bBody fuel)
      (← decodePhoasExpr ctxK rs kBody fuel)
  else match fuel with
    | 0 => none
    | fuel' + 1 =>
      let e' ← unfoldPhoasHelper? ctx.env e
      decodePhoasExpr ctx rs e' fuel'

private partial def decodePhoasBlocks (ctx : PhoasCtx) (rs : List Ty) :
    (sig : List (List Ty)) → Lean.Expr → Nat → Option (TBlocks rs sig)
  | [], e, _ =>
    if e.consumeMData.isAppOfArity ``LeanQbe.T.Blocks.nil 3 then some .nil else none
  | ts :: sig', e0, fuel => do
    let e := e0.consumeMData
    let env? := some ctx.env
    if !e.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then none
    if (← decodeListE env? (decodeTyE env?) (e.getArg! 3)) != ts then none
    let (ctxB, bBody) := enterPhoasVarTuple ctx ts.length (e.getArg! 5)
    return .cons (← decodePhoasExpr ctxB rs bBody fuel)
      (← decodePhoasBlocks ctx rs sig' (e.getArg! 6) fuel)
end

private def decodePhoasFunc (env : Lean.Environment) (as rs : List Ty) (bodyE : Lean.Expr) :
    Option (TFlat rs) := do
  let .lam _ _ e1 _ := bodyE.consumeMData | none
  let .lam _ _ e2 _ := e1.consumeMData | none
  let ctx0 : PhoasCtx := { env, leanDepth := 2, nv := 0, nl := 0, vars := {}, lbls := {} }
  let (ctx1, inner) := enterPhoasVarTuple ctx0 as.length e2
  decodePhoasExpr ctx1 rs inner 16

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

private def isNoncomputableExpr (env : Lean.Environment) (e0 : Lean.Expr) : Bool :=
  match e0.consumeMData with
  | .const nm [] => Lean.isNoncomputable env nm
  | _ => false

private def decodeFlatElem (allowComputablePhoas : Bool := false) (fnE : Lean.Expr) :
    OptionT MetaM (TFlatFn × Lean.Expr) := do
  let env ← getEnv
  let fnNoncomp := isNoncomputableExpr env fnE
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
      if env.contains c0TFlatFnToCoreName then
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
    if bodyE.isAppOfArity ``LeanQbe.T.denoteFunc 3 then
      let tfE := (bodyE.getArg! 2).consumeMData
      let tfVal ← unfoldConstValue tfE
      let some tf := decodeTFlatFnFields (some env) nmE asE rsE tfVal | failure
      return (tf, mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk) nmE asE rsE tfE)
    else
      if !allowComputablePhoas && !fnNoncomp && !isNoncomputableExpr env bodyE then failure
      let some name := decodeStringE (some env) nmE | failure
      let some as := decodeListE (some env) (decodeTyE (some env)) asE | failure
      let some rs := decodeListE (some env) (decodeTyE (some env)) rsE | failure
      let bodyVal ← unfoldConstValue bodyE
      let some body := decodePhoasFunc env as rs bodyVal | failure
      let tf : TFlatFn := { name, as, rs, body }
      if !tf.wfCheck then failure
      let tfBodyE := mkApp3 (Lean.mkConst ``LeanQbe.T.reifyFunc) asE rsE bodyE
      return (tf, mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk) nmE asE rsE tfBodyE)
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

/-- Decode a single `Fn` expression (materialized `TFlatFn`/`denoteFunc` OR exposed PHOAS
`<fn>_body`, computable or noncomputable) directly into `TFlatFn` without `evalExpr`. -/
def decodePhoasFnExpr (fnE : Lean.Expr) : MetaM (Option TFlatFn) :=
  OptionT.run do
    let (tf, _) ← decodeFlatElem (allowComputablePhoas := true) fnE
    return tf

/-- Decode a `List Fn` expression `fnsE` from exposed `.olean` definitions into
`(flatFns, flatListExpr, fnsFlatEqProof)` with `fnsE = flatListExpr.map TFlatFn.toFn`.
Handles materialized `TFlatFn`/`denoteFunc` elements and exposed noncomputable PHOAS `<fn>_body`
elements directly without `evalExpr`; pass `(allowComputablePhoas := true)` to also decode
computable PHOAS `<fn>_body` elements directly. -/
def decodeFlatSliceExpr (fnsE : Lean.Expr) (allowComputablePhoas : Bool := false) :
    MetaM (Option (List TFlatFn × Lean.Expr × Lean.Expr)) :=
  OptionT.run do
    let elems ← resolveListExpr none fnsE
    let decoded ← elems.mapM (decodeFlatElem allowComputablePhoas)
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let fnTy := Lean.mkConst ``LeanQbe.T.Fn
    let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
    let flatListExpr := mkFlatConsList flatTy (decoded.map Prod.snd)
    let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatListExpr
    let l2 := Level.succ (.succ .zero)
    return ((decoded.map Prod.fst).toList, flatListExpr,
      mkListEqProof l2 listFnTy fnsE rhsE)

private def decodeFlatBudgetElem (allowComputablePhoas : Bool := false) (bfnE : Lean.Expr) :
    OptionT MetaM ((TFlatFn × Nat × Nat) × (Lean.Expr × Lean.Expr)) := do
  let e ← unfoldConstValue bfnE
  if !e.isAppOfArity budgetFnMkName 3 then failure
  let (tf, tfExpr) ← decodeFlatElem allowComputablePhoas (e.getArg! 0)
  let maxF ← decodeNatM (e.getArg! 1)
  let minE ← decodeNatM (e.getArg! 2)
  let flatBfnExpr :=
    mkApp3 (Lean.mkConst flatBudgetFnMkName) tfExpr (mkNatLit maxF) (mkNatLit minE)
  return ((tf, maxF, minE), (tfExpr, flatBfnExpr))

/-- Decode a `List BudgetFn` expression `bfsE` into
`(items, flatBfsExpr, bfsEqProof, flatFnsExpr, fnsEqProof)` with
`bfsE = flatBfsExpr.map FlatBudgetFn.toBudgetFn` and
`bfsE.map BudgetFn.toFn = flatFnsExpr.map TFlatFn.toFn`. -/
def decodeFlatBudgetSliceExpr (bfsE : Lean.Expr) (allowComputablePhoas : Bool := false) :
    MetaM (Option (List (TFlatFn × Nat × Nat) ×
      Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) :=
  OptionT.run do
    if !(← getEnv).contains flatBudgetFnNm then failure
    let elems ← resolveListExpr none bfsE
    let decoded ← elems.mapM (decodeFlatBudgetElem allowComputablePhoas)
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
