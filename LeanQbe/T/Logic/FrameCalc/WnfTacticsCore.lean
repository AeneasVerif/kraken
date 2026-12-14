/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.WnfLemmas
import LeanQbe.T.Logic.FrameCalc.WnfAttr
public meta import LeanQbe.T.Logic.FrameCalc.WnfAttr
public meta import LeanQbe.T.Logic.FrameCalc.FastPropBv
public meta import LeanQbe.T.Logic.BvBitCoreTactics
meta import Lean.Meta.Tactic.Split

/-!
# `wnf` Interval, Discharger, & Tactic Engine (`FrameCalc.WnfTacticsCore`)

Internal `meta` implementation of `wnf`, `wnf_norm`, `wnf_omega`, interval arithmetic,
dischargers, and `FC.Wnf.*` helpers, imported via `public meta import` by `WnfSyntax` and
`WnfTactics` so compiled IR stays out of non-`meta` proof closures.
-/

set_option autoImplicit false

public meta section

namespace FC.Wnf

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

initialize registerTraceClass `wnf

/-! ## Retained Wrap Diagnostics -/

/-- Diagnostic record for a modular wrap that `wnf` could not discharge. -/
structure RetainedWrap where
  expr      : Expr
  missing   : Expr
  interval? : Option (Nat × Nat) := none
  limit?    : Option Nat := none
  hint      : String := ""
  rendered? : Option MessageData := none
  deriving Inhabited

/-- Render a single retained wrap inside the currently active local context. -/
def formatRetainedWrap (w : RetainedWrap) : MetaM MessageData := do
  let mut msg := m!"\n  expression:    {w.expr}\n  missing bound: {w.missing}"
  if let (some (lo, hi), some lim) := (w.interval?, w.limit?) then
    msg := msg ++ m!"\n  interval:      [{lo}, {hi}] (need ≤ {lim})"
  if !w.hint.isEmpty then
    msg := msg ++ m!"\n  hint:          {w.hint}"
  addMessageContext msg

/-- Render retained wraps as a concise, actionable diagnostic message. -/
def formatRetainedWraps (wraps : Array RetainedWrap) : MetaM MessageData := do
  let n := wraps.size
  let noun := if n == 1 then "wrap" else "wraps"
  let mut msg := m!"wnf: {n} {noun} retained (interval discharge failed)"
  for w in wraps do
    match w.rendered? with
    | some m => msg := msg ++ m
    | none => msg := msg ++ (← formatRetainedWrap w)
  return msg

/-! ## Ground `Nat` / `Int` / Pattern Recognizers -/

private def mkBoolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

mutual

/-- Evaluate a closed `BitVec w` literal expression to its `Nat` value `< 2 ^ w`. -/
partial def evalConstBvVal? (w : Nat) (v : Expr) : Option Nat := do
  if w > 256 then failure
  let v := v.consumeMData
  if v.isAppOfArity ``BitVec.ofNat 2 then
    return (← evalConstNat? (v.getArg! 1)) % (2 ^ w)
  if v.isAppOfArity ``OfNat.ofNat 3 then
    return (← evalConstNat? (v.getArg! 1)) % (2 ^ w)
  if v.isAppOfArity ``BitVec.allOnes 1 then return 2 ^ w - 1
  if v.isAppOfArity ``BitVec.signExtend 3 || v.isAppOfArity ``BitVec.setWidth 3 ||
      v.isAppOfArity ``BitVec.zeroExtend 3 || v.isAppOfArity ``BitVec.truncate 3 then
    let w1 ← evalConstNat? (v.getArg! 0); let w2 ← evalConstNat? (v.getArg! 1)
    if w1 ≤ 128 && w2 == w then
      let a ← evalConstBvVal? w1 (v.getArg! 2)
      return if v.isAppOfArity ``BitVec.signExtend 3 then
        ((BitVec.ofNat w1 a).signExtend w2).toNat else a % (2 ^ w)
  if v.isAppOfArity ``Complement.complement 3 then
    return (2 ^ w - 1) - (← evalConstBvVal? w (v.getArg! 2))
  if v.isAppOfArity ``Neg.neg 3 then
    return (2 ^ w - (← evalConstBvVal? w (v.getArg! 2))) % (2 ^ w)
  if v.isAppOfArity ``HAdd.hAdd 6 then
    return ((← evalConstBvVal? w (v.getArg! 4)) + (← evalConstBvVal? w (v.getArg! 5))) % (2 ^ w)
  if v.isAppOfArity ``HSub.hSub 6 then
    let a ← evalConstBvVal? w (v.getArg! 4); let b ← evalConstBvVal? w (v.getArg! 5)
    return (2 ^ w - b + a) % (2 ^ w)
  if v.isAppOfArity ``HMul.hMul 6 then
    return ((← evalConstBvVal? w (v.getArg! 4)) * (← evalConstBvVal? w (v.getArg! 5))) % (2 ^ w)
  if v.isAppOfArity ``HAnd.hAnd 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) &&& (← evalConstBvVal? w (v.getArg! 5))
  if v.isAppOfArity ``HOr.hOr 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) ||| (← evalConstBvVal? w (v.getArg! 5))
  if v.isAppOfArity ``HXor.hXor 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) ^^^ (← evalConstBvVal? w (v.getArg! 5))
  failure

/-- Evaluate a closed `UInt{8,16,32,64}` literal expression to its `Nat` value. -/
partial def evalConstUIntVal? (w : Nat) (tyNm : Name) (u : Expr) : Option Nat := do
  let u := u.consumeMData
  if u.isAppOfArity ``OfNat.ofNat 3 && (u.getArg! 0).isConstOf tyNm then
    return (← evalConstNat? (u.getArg! 1)) % (2 ^ w)
  if u.isAppOfArity (tyNm ++ `ofNat) 1 then
    return (← evalConstNat? u.appArg!) % (2 ^ w)
  if u.isAppOfArity ``Complement.complement 3 then
    return (2 ^ w - 1) - (← evalConstUIntVal? w tyNm (u.getArg! 2))
  if u.isAppOfArity ``Neg.neg 3 then
    return (2 ^ w - (← evalConstUIntVal? w tyNm (u.getArg! 2))) % (2 ^ w)
  failure

/-- Evaluate a closed `Nat` arithmetic expression (literals, `+`, `-`, `*`, `/`, `%`, `^`). -/
partial def evalConstNat? (e : Expr) : Option Nat := do
  if let some n := e.nat? <|> e.rawNatLit? then
    return n
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalConstNat? e.appArg!) + 1
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w ← evalConstNat? (e.getArg! 0)
    return ← evalConstBvVal? w (e.getArg! 1)
  if e.isAppOfArity ``UInt8.toNat 1 then
    return ← evalConstUIntVal? 8 ``UInt8 e.appArg!
  if e.isAppOfArity ``UInt16.toNat 1 then
    return ← evalConstUIntVal? 16 ``UInt16 e.appArg!
  if e.isAppOfArity ``UInt32.toNat 1 then
    return ← evalConstUIntVal? 32 ``UInt32 e.appArg!
  if e.isAppOfArity ``UInt64.toNat 1 then
    return ← evalConstUIntVal? 64 ``UInt64 e.appArg!
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 6 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat &&
      args[2]!.isConstOf ``Nat then
    let a ← evalConstNat? args[4]!
    let b ← evalConstNat? args[5]!
    if fn.isConstOf ``HAdd.hAdd then return a + b
    if fn.isConstOf ``HSub.hSub then return a - b
    if fn.isConstOf ``HMul.hMul then return a * b
    if fn.isConstOf ``HDiv.hDiv then return a / b
    if fn.isConstOf ``HMod.hMod then return a % b
    if fn.isConstOf ``HPow.hPow && b ≤ 256 then return a ^ b
    failure
  if args.size == 2 then
    let a ← evalConstNat? args[0]!
    let b ← evalConstNat? args[1]!
    if fn.isConstOf ``Nat.add then return a + b
    if fn.isConstOf ``Nat.sub then return a - b
    if fn.isConstOf ``Nat.mul then return a * b
    if fn.isConstOf ``Nat.div then return a / b
    if fn.isConstOf ``Nat.mod then return a % b
    if fn.isConstOf ``Nat.pow && b ≤ 256 then return a ^ b
  failure

end

/-- Evaluate a closed `Int` literal/negation/power expression. -/
partial def evalConstInt? (e : Expr) : Option Int := do
  if let some i := e.int? then return i
  if e.isAppOfArity ``Int.ofNat 1 then
    return Int.ofNat (← evalConstNat? e.appArg!)
  if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then
    return -(← evalConstInt? (e.getArg! 2))
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Int &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Int then
    let b ← evalConstInt? (e.getArg! 4)
    let k ← evalConstNat? (e.getArg! 5)
    if k ≤ 256 then return b ^ k
  failure

/-- If `n = 2 ^ k - 1` with `1 ≤ k ≤ 128`, return `some k`. -/
def maskExp? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let p := n + 1
    if p &&& (p - 1) == 0 then
      let k := p.log2
      if k ≥ 1 && k ≤ 128 && (2 ^ k) - 1 == n then some k else none
    else none

/-- If `n = 2 ^ w - 2 ^ k` with `1 ≤ k` and `k + 2 ≤ w ≤ 128`, return `some (w, k)`. -/
def highMaskExp? (n : Nat) : Option (Nat × Nat) := do
  if n == 0 then failure
  let k := (n ^^^ (n - 1)).log2
  if k < 1 || k > 128 then failure
  let len ← maskExp? (n >>> k)
  let w := k + len
  if len ≥ 2 && w ≤ 128 && (2 ^ w - 2 ^ k == n) then return (w, k) else failure

/-- Recognize `UInt{8,16,32,64}` type, returning `(width, toNatFn, eqThm, neThm, ltThm, leThm,
neZeroThm)`. -/
private def uintTypeInfo? (ty : Expr) :
    Option (Nat × Name × Name × Name × Name × Name × Name) :=
  if ty.isConstOf ``UInt8 then
    some (8, ``UInt8.toNat, ``LeanQbe.T.FC.Wnf.uint8_eq_toNat, ``LeanQbe.T.FC.Wnf.uint8_ne_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint8_lt_toNat, ``LeanQbe.T.FC.Wnf.nat_uint8_le_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint8_ne_zero_ge_one)
  else if ty.isConstOf ``UInt16 then
    some (16, ``UInt16.toNat, ``LeanQbe.T.FC.Wnf.uint16_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint16_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint16_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint16_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint16_ne_zero_ge_one)
  else if ty.isConstOf ``UInt32 then
    some (32, ``UInt32.toNat, ``LeanQbe.T.FC.Wnf.uint32_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint32_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint32_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint32_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint32_ne_zero_ge_one)
  else if ty.isConstOf ``UInt64 then
    some (64, ``UInt64.toNat, ``LeanQbe.T.FC.Wnf.uint64_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint64_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint64_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint64_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint64_ne_zero_ge_one)
  else none

/-- Recognize `2 ^ w` (returning `some w`) for concrete `w ≤ 256`. -/
def twoPowExp? (e : Expr) : Option Nat := do
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
    if evalConstNat? (e.getArg! 4) == some 2 then
      let w ← evalConstNat? (e.getArg! 5)
      if w ≤ 256 then return w
  if e.isAppOfArity ``Nat.pow 2 && evalConstNat? (e.getArg! 0) == some 2 then
    let w ← evalConstNat? (e.getArg! 1)
    if w ≤ 256 then return w
  failure

/-- Extract concrete width `w` from `BitVec w`. -/
def bvWidth? (ty : Expr) : Option Nat := do
  if ty.isAppOfArity ``BitVec 1 then
    let w ← evalConstNat? ty.appArg!
    if w ≤ 256 then return w
  failure

private def natBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 6 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else none

private def natRawBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 2 then some (e.getArg! 0, e.getArg! 1) else none

private def natAddArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HAdd.hAdd e <|> natRawBinArgs? ``Nat.add e

private def natSubArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HSub.hSub e <|> natRawBinArgs? ``Nat.sub e

private def natMulArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMul.hMul e <|> natRawBinArgs? ``Nat.mul e

private def natDivArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HDiv.hDiv e <|> natRawBinArgs? ``Nat.div e

private def natModArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMod.hMod e <|> natRawBinArgs? ``Nat.mod e

private def natAndArgs? (e : Expr) : Option (Expr × Expr) := natBinArgs? ``HAnd.hAnd e
private def natOrArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HOr.hOr e <|> natRawBinArgs? ``Nat.lor e
private def natXorArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HXor.hXor e <|> natRawBinArgs? ``Nat.xor e

private def natLeArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def natLtArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def intLeArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def intLtArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def bvLtArgs? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 3, e.getArg! 2)
  else none

private def bvLeArgs? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 3, e.getArg! 2)
  else none

private def intBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 6 && (e.getArg! 0).isConstOf ``Int &&
      (e.getArg! 1).isConstOf ``Int && (e.getArg! 2).isConstOf ``Int then
    some (e.getArg! 4, e.getArg! 5)
  else none

/-! ## Context Interval Environment (Tier 1 Fast Path) -/

/-- Relational edge `lhs + delta ≤ rhs` extracted from a local hypothesis. -/
structure RelEdge where
  lhs   : Expr
  rhs   : Expr
  delta : Nat
  pf    : Expr

/-- Cached interval bounds extracted once from the local context. -/
structure IntervalEnv where
  upper : Std.HashMap Expr (Nat × Expr) := {}
  lower : Std.HashMap Expr (Nat × Expr) := {}
  edges : Array RelEdge := #[]

private def IntervalEnv.addUpper (env : IntervalEnv) (e : Expr) (hi : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.upper[e]? with
  | some (old, _) => if hi < old then { env with upper := env.upper.insert e (hi, pf) } else env
  | none => { env with upper := env.upper.insert e (hi, pf) }

private def IntervalEnv.addLower (env : IntervalEnv) (e : Expr) (lo : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.lower[e]? with
  | some (old, _) => if lo > old then { env with lower := env.lower.insert e (lo, pf) } else env
  | none => { env with lower := env.lower.insert e (lo, pf) }

private def IntervalEnv.ingestNatIneq (env : IntervalEnv) (a b pf : Expr) (strict : Bool) :
    IntervalEnv := Id.run do
  let mut env := env
  if strict then
    env := { env with edges := env.edges.push { lhs := a, rhs := b, delta := 1, pf } }
    if let some nb := evalConstNat? b then
      if nb > 0 then
        let hi := nb - 1
        let pfPred := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_pred_of_lt) a b pf
        let pfHi := if b == mkNatLit nb then pfPred
          else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
            a (mkApp2 (mkConst ``Nat.sub) b (mkNatLit 1)) (mkNatLit hi) pfPred mkBoolTrueRefl
        env := env.addUpper a hi pfHi
    if let some na := evalConstNat? a then
      let lo := na + 1
      let pfSucc := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_succ_le_of_lt) a b pf
      let pfLo := if a == mkNatLit na then pfSucc
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
          b (mkApp2 (mkConst ``Nat.add) a (mkNatLit 1)) (mkNatLit lo) pfSucc mkBoolTrueRefl
      env := env.addLower b lo pfLo
  else
    env := { env with edges := env.edges.push { lhs := a, rhs := b, delta := 0, pf } }
    if let some nb := evalConstNat? b then
      let pfHi := if b == mkNatLit nb then pf
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
          a b (mkNatLit nb) pf mkBoolTrueRefl
      env := env.addUpper a nb pfHi
    if let some na := evalConstNat? a then
      let pfLo := if a == mkNatLit na then pf
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
          b a (mkNatLit na) pf mkBoolTrueRefl
      env := env.addLower b na pfLo
  return env

private partial def harvestHyp (env : IntervalEnv) (ty pf : Expr) (fuel : Nat := 8) :
    MetaM IntervalEnv := do
  if fuel == 0 then return env
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let p1 := ty.getArg! 0
    let p2 := ty.getArg! 1
    let env ← harvestHyp env p1 (mkApp3 (mkConst ``And.left) p1 p2 pf) (fuel - 1)
    return ← harvestHyp env p2 (mkApp3 (mkConst ``And.right) p1 p2 pf) (fuel - 1)
  if let some (a, b) := natLeArgs? ty then
    return env.ingestNatIneq a b pf false
  if let some (a, b) := natLtArgs? ty then
    return env.ingestNatIneq a b pf true
  if let some (w, x, y) := bvLtArgs? ty then
    let ax := mkApp2 (mkConst ``BitVec.toNat) w x
    let ay := mkApp2 (mkConst ``BitVec.toNat) w y
    let pf' := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_lt_toNat) w x y pf
    return env.ingestNatIneq ax ay pf' true
  if let some (w, x, y) := bvLeArgs? ty then
    let ax := mkApp2 (mkConst ``BitVec.toNat) w x
    let ay := mkApp2 (mkConst ``BitVec.toNat) w y
    let pf' := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_le_toNat) w x y pf
    return env.ingestNatIneq ax ay pf' false
  if ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GT.gt 4 then
    if let some (_, toNatFn, _, _, ltThm, _, _) := uintTypeInfo? (ty.getArg! 0) then
      let (x, y) :=
        if ty.isAppOfArity ``LT.lt 4 then (ty.getArg! 2, ty.getArg! 3)
        else (ty.getArg! 3, ty.getArg! 2)
      let ax := mkApp (mkConst toNatFn) x
      let ay := mkApp (mkConst toNatFn) y
      return env.ingestNatIneq ax ay (mkApp3 (mkConst ltThm) x y pf) true
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``GE.ge 4 then
    if let some (_, toNatFn, _, _, _, leThm, _) := uintTypeInfo? (ty.getArg! 0) then
      let (x, y) :=
        if ty.isAppOfArity ``LE.le 4 then (ty.getArg! 2, ty.getArg! 3)
        else (ty.getArg! 3, ty.getArg! 2)
      let ax := mkApp (mkConst toNatFn) x
      let ay := mkApp (mkConst toNatFn) y
      return env.ingestNatIneq ax ay (mkApp3 (mkConst leThm) x y pf) false
  if let some inner := ty.not? then
    if let some (a, b) := natLeArgs? inner then
      let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_not_le) b a pf
      return env.ingestNatIneq b a pf' true
    if let some (a, b) := natLtArgs? inner then
      let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_not_lt) b a pf
      return env.ingestNatIneq b a pf' false
    if let some (α, a, b) := inner.eq? then
      if α.isConstOf ``Nat && evalConstNat? b == some 0 then
        let pf' := mkApp2 (mkConst ``LeanQbe.T.FC.Wnf.nat_ne_zero_ge_one) a pf
        return env.addLower a 1 pf'
      if α.isAppOfArity ``BitVec 1 &&
          evalConstNat? (mkApp2 (mkConst ``BitVec.toNat) α.appArg! b) == some 0 then
        let w := α.appArg!
        let ax := mkApp2 (mkConst ``BitVec.toNat) w a
        if ← withNewMCtxDepth (isDefEq b (mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit 0))) then
          let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_ne_zero_ge_one) w a pf
          return env.addLower ax 1 pf'
      if let some (_, toNatFn, _, _, _, _, neZeroThm) := uintTypeInfo? α then
        if evalConstNat? (mkApp (mkConst toNatFn) b) == some 0 then
          let zeroU ← mkNumeral α 0
          if ← withNewMCtxDepth (isDefEq b zeroU) then
            let ax := mkApp (mkConst toNatFn) a
            return env.addLower ax 1 (mkApp2 (mkConst neZeroThm) a pf)
  if let some (α, a, b) := ty.eq? then
    if α.isConstOf ``Nat then
      let pfLe := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_eq) a b pf
      let pfGe := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_eq) a b pf
      let env := env.ingestNatIneq a b pfLe false
      return env.ingestNatIneq b a pfGe false
  return env

private def seedEnvBitVecBound (env : IntervalEnv) (term : Expr) : IntervalEnv :=
  let t := term.consumeMData
  if env.upper[t]?.isSome then env
  else if t.isAppOfArity ``BitVec.toNat 2 then
    if let some w := evalConstNat? (t.getArg! 0) then
      if w ≤ 256 then
        let hi := 2 ^ w - 1
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_toNat_le_const)
          (t.getArg! 0) (mkNatLit hi) (t.getArg! 1) mkBoolTrueRefl
        env.addUpper t hi pfHi
      else env
    else env
  else if t.isAppOfArity ``UInt8.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint8_toNat_le) t.appArg!
    env.addUpper t 255 pfHi
  else if t.isAppOfArity ``UInt16.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint16_toNat_le) t.appArg!
    env.addUpper t 65535 pfHi
  else if t.isAppOfArity ``UInt32.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint32_toNat_le) t.appArg!
    env.addUpper t 4294967295 pfHi
  else if t.isAppOfArity ``UInt64.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint64_toNat_le) t.appArg!
    env.addUpper t 18446744073709551615 pfHi
  else if t.isAppOfArity ``Bool.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_bool_toNat_le) t.appArg!
    env.addUpper t 1 pfHi
  else env

/-- Build `IntervalEnv` from the current local context and propagate concrete bounds. -/
def buildIntervalEnv : MetaM IntervalEnv := do
  let mut env : IntervalEnv := {}
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail || decl.isAuxDecl then continue
    let ty ← instantiateMVars decl.type
    if ← isProp ty then
      env ← harvestHyp env ty decl.toExpr
  if !env.edges.isEmpty then
    for e in env.edges do
      env := seedEnvBitVecBound env e.lhs
      env := seedEnvBitVecBound env e.rhs
    let lowerKeys := env.lower.toList.map (·.1)
    for k in lowerKeys do
      env := seedEnvBitVecBound env k
  for _ in [:4] do
    let mut changed := false
    for e in env.edges do
      if let some (hiR, pfR) := env.upper[e.rhs]? then
        if e.delta == 0 then
          let old? := env.upper[e.lhs]?.map (·.1)
          if old?.all (hiR < ·) then
            let pf := mkApp5 (mkConst ``Nat.le_trans) e.lhs e.rhs (mkNatLit hiR) e.pf pfR
            env := env.addUpper e.lhs hiR pf
            changed := true
        else if hiR > 0 then
          let hiL := hiR - 1
          let old? := env.upper[e.lhs]?.map (·.1)
          if old?.all (hiL < ·) then
            let pfLt := mkApp5 (mkConst ``Nat.lt_of_lt_of_le) e.lhs e.rhs (mkNatLit hiR) e.pf pfR
            let pfPred := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_pred_of_lt)
              e.lhs (mkNatLit hiR) pfLt
            let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
              e.lhs (mkApp2 (mkConst ``Nat.sub) (mkNatLit hiR) (mkNatLit 1))
              (mkNatLit hiL) pfPred mkBoolTrueRefl
            env := env.addUpper e.lhs hiL pf
            changed := true
      if let some (loL, pfL) := env.lower[e.lhs]? then
        if e.delta == 0 then
          let old? := env.lower[e.rhs]?.map (·.1)
          if old?.all (loL > ·) then
            let pf := mkApp5 (mkConst ``Nat.le_trans) (mkNatLit loL) e.lhs e.rhs pfL e.pf
            env := env.addLower e.rhs loL pf
            changed := true
        else
          let loR := loL + 1
          let old? := env.lower[e.rhs]?.map (·.1)
          if old?.all (loR > ·) then
            let pfLt := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit loL) e.lhs e.rhs pfL e.pf
            let pfSucc := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_succ_le_of_lt)
              (mkNatLit loL) e.rhs pfLt
            let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
              e.rhs (mkApp2 (mkConst ``Nat.add) (mkNatLit loL) (mkNatLit 1))
              (mkNatLit loR) pfSucc mkBoolTrueRefl
            env := env.addLower e.rhs loR pf
            changed := true
    if !changed then break
  return env

/-! ## Structural Interval Arithmetic (`Nat` and `Int`) -/

structure NatInterval where
  lo    : Nat
  pfLo  : Expr
  hi?   : Option (Nat × Expr) := none

private def tightenWithEnv (env : IntervalEnv) (e : Expr) (iv : NatInterval) :
    NatInterval := Id.run do
  let mut iv := iv
  if let some (loC, pfLoC) := env.lower[e]? then
    if loC > iv.lo then
      iv := { iv with lo := loC, pfLo := pfLoC }
  if let some (hiC, pfHiC) := env.upper[e]? then
    match iv.hi? with
    | some (hi, _) => if hiC < hi then iv := { iv with hi? := some (hiC, pfHiC) }
    | none => iv := { iv with hi? := some (hiC, pfHiC) }
  return iv

/-- Compute a sound certified `NatInterval` bottom-up from types, literals, and `env`. -/
partial def natIntervalOf (env : IntervalEnv) (e : Expr) (extended : Bool := false) :
    MetaM NatInterval := do
  let e := e.consumeMData
  let zeroLo : Expr := mkApp (mkConst ``Nat.zero_le) e
  if let some n := evalConstNat? e then
    let nLit := mkNatLit n
    let pfLo := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_ble) nLit e mkBoolTrueRefl
    let pfHi := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_ble) e nLit mkBoolTrueRefl
    return { lo := n, pfLo, hi? := some (n, pfHi) }
  if e.isAppOfArity ``BitVec.toNat 2 then
    if let some w := evalConstNat? (e.getArg! 0) then
      if w ≤ 256 then
        let hi := 2 ^ w - 1
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_toNat_le_const)
          (e.getArg! 0) (mkNatLit hi) (e.getArg! 1) mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (hi, pfHi) }
  if e.isAppOfArity ``UInt8.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint8_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (255, pfHi) }
  if e.isAppOfArity ``UInt16.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint16_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (65535, pfHi) }
  if e.isAppOfArity ``UInt32.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint32_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (4294967295, pfHi) }
  if e.isAppOfArity ``UInt64.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint64_toNat_le) e.appArg!
    return tightenWithEnv env e
      { lo := 0, pfLo := zeroLo, hi? := some (18446744073709551615, pfHi) }
  if e.isAppOfArity ``Bool.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_bool_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (1, pfHi) }
  if let some (a, b) := natAddArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let lo := ia.lo + ib.lo
    let pfLo := if lo == 0 then zeroLo else
      mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_add_ge_const)
        a b (mkNatLit ia.lo) (mkNatLit ib.lo) (mkNatLit lo) ia.pfLo ib.pfLo |>.app mkBoolTrueRefl
    let hi? := match ia.hi?, ib.hi? with
      | some (ha, pfa), some (hb, pfb) =>
        let hi := ha + hb
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_add_le_const)
          a b (mkNatLit ha) (mkNatLit hb) (mkNatLit hi) pfa pfb |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | _, _ => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, b) := natMulArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let lo := ia.lo * ib.lo
    let pfLo := if lo == 0 then zeroLo else
      mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_ge_const)
        a b (mkNatLit ia.lo) (mkNatLit ib.lo) (mkNatLit lo) ia.pfLo ib.pfLo |>.app mkBoolTrueRefl
    let hi? := match ia.hi?, ib.hi? with
      | some (ha, pfa), some (hb, pfb) =>
        let hi := ha * hb
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_le_const)
          a b (mkNatLit ha) (mkNatLit hb) (mkNatLit hi) pfa pfb |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | _, _ => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, b) := natSubArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let (lo, pfLo) := match ib.hi? with
      | some (hb, pfb) =>
        let lo := ia.lo - hb
        if lo == 0 then (0, zeroLo)
        else
          let pf := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_sub_ge_const)
            a b (mkNatLit ia.lo) (mkNatLit hb) (mkNatLit lo) ia.pfLo pfb |>.app mkBoolTrueRefl
          (lo, pf)
      | none => (0, zeroLo)
    let hi? := match ia.hi? with
      | some (ha, pfa) =>
        let hi := ha - ib.lo
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_sub_le_const)
          a b (mkNatLit ha) (mkNatLit ib.lo) (mkNatLit hi) pfa ib.pfLo |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | none => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, d) := natDivArgs? e then
    if let some dv := evalConstNat? d then
      if dv > 0 then
        let ia ← natIntervalOf env a extended
        let lo := ia.lo / dv
        let pfLo := if lo == 0 then zeroLo else
          mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_div_ge_const)
            a (mkNatLit ia.lo) d (mkNatLit lo) ia.pfLo mkBoolTrueRefl
        let hi? := ia.hi?.map fun (ha, pfa) =>
          let hi := ha / dv
          let pfHi := mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_div_le_const)
            a (mkNatLit ha) d (mkNatLit hi) pfa mkBoolTrueRefl
          (hi, pfHi)
        return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, m) := natModArgs? e then
    if let some mv := evalConstNat? m then
      if mv > 0 then
        let hi := mv - 1
        let pfHi := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_le_const)
          a m (mkNatLit hi) mkBoolTrueRefl mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (hi, pfHi) }
  if let some (a, b) := natAndArgs? e then
    if !extended then
      if let some bv := evalConstNat? b then
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_le_right_const)
          a b (mkNatLit bv) mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (bv, pfHi) }
    else
      let ia ← natIntervalOf env a true; let ib ← natIntervalOf env b true
      let mkAnd (thm : Name) (x : Expr) (hx : Nat) (px : Expr) :=
        (hx, mkApp5 (mkConst ``Nat.le_trans) e x (mkNatLit hx) (mkApp2 (mkConst thm) a b) px)
      let hi? := match ia.hi?, ib.hi? with
        | some (ha, pa), some (hb, pb) => some <|
          if ha ≤ hb then mkAnd ``Nat.and_le_left a ha pa else mkAnd ``Nat.and_le_right b hb pb
        | some (ha, pa), none => some (mkAnd ``Nat.and_le_left a ha pa)
        | none, some (hb, pb) => some (mkAnd ``Nat.and_le_right b hb pb)
        | none, none => none
      return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
  if extended then
    if let some (thmName, a, b) :=
        ((natOrArgs? e).map fun (a, b) => (``LeanQbe.T.FC.Wnf.nat_or_le_pow2_const, a, b)) <|>
        ((natXorArgs? e).map fun (a, b) => (``LeanQbe.T.FC.Wnf.nat_xor_le_pow2_const, a, b)) then
      let ia ← natIntervalOf env a true; let ib ← natIntervalOf env b true
      let hi? := (ia.hi?.bind fun (ha, pfa) => ib.hi?.bind fun (hb, pfb) =>
        let m := max ha hb; let k := if m == 0 then 0 else Nat.log2 m + 1
        if k ≤ 256 then let hi := 2 ^ k - 1; some (hi, mkAppN (mkConst thmName) #[a, b,
          mkNatLit ha, mkNatLit hb, mkNatLit k, mkNatLit hi, pfa, pfb,
          mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl]) else none)
      return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
  return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := none }

private partial def collectToNatAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``UInt8.toNat 1 ||
      e.isAppOfArity ``UInt16.toNat 1 || e.isAppOfArity ``UInt32.toNat 1 ||
      e.isAppOfArity ``UInt64.toNat 1 then
    if acc.contains e then acc else acc.push e
  else match e with
  | .app f a => collectToNatAtoms a (collectToNatAtoms f acc)
  | _ => acc

private def mkWrapHint (env : IntervalEnv) (t : Expr) (extended : Bool := false) :
    MetaM String := do
  let atoms := collectToNatAtoms t
  if atoms.isEmpty then
    return "add a linear bound hypothesis in context to eliminate this wrap"
  let mut parts : Array String := #[]
  for a in atoms[:3] do
    let iv ← natIntervalOf env a extended
    let aStr := (← ppExpr a).pretty
    match iv.hi? with
    | some (hi, _) => parts := parts.push s!"`{aStr}` is currently bounded to [{iv.lo}, {hi}]"
    | none => parts := parts.push s!"`{aStr}` has no upper bound in context"
  if parts.size == 1 then
    return "tighten context bounds: " ++ parts[0]!
  return "tighten context bounds:\n                 " ++
    "\n                 ".intercalate parts.toList

/-- Try to prove `b ≤ a` via Tier 1 (direct edge in `env` or interval `hi(b) ≤ lo(a)`). -/
private def proveLeTier1? (env : IntervalEnv) (b a : Expr) (extended : Bool := false) :
    MetaM (Option Expr) := do
  if b == a then
    return some (mkApp (mkConst ``Nat.le_refl) a)
  for edge in env.edges do
    if edge.lhs == b && edge.rhs == a then
      if edge.delta == 0 then
        return some edge.pf
      else
        return some (mkApp3 (mkConst ``Nat.le_of_lt) b a edge.pf)
  let ib ← natIntervalOf env b extended; let ia ← natIntervalOf env a extended
  if let some (hb, pfb) := ib.hi? then
    if hb ≤ ia.lo then
      return some (mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_hi_le_lo)
        b a (mkNatLit hb) (mkNatLit ia.lo) pfb ia.pfLo mkBoolTrueRefl)
  return none

structure IntInterval where
  lo   : Int
  hi   : Int
  pfLo : Expr
  pfHi : Expr

private def mkIntIntervalFromBounds (e pfLo0 pfHi0 : Expr) (lo hi : Int) : MetaM IntInterval := do
  let lo0 := (← inferType pfLo0).appFn!.appArg!
  let hi0 := (← inferType pfHi0).appArg!
  let pfLo := mkApp5 (mkConst ``Int.le_trans) (toExpr lo) lo0 e
    (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) (toExpr lo) lo0 mkBoolTrueRefl) pfLo0
  let pfHi := mkApp5 (mkConst ``Int.le_trans) e hi0 (toExpr hi) pfHi0
    (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) hi0 (toExpr hi) mkBoolTrueRefl)
  return { lo, hi, pfLo, pfHi }

private def mkIntIntervalFromPair (e h : Expr) (lo hi : Int) : MetaM IntInterval := do
  let ty ← inferType h
  let pLo := ty.getArg! 0; let pHi := ty.getArg! 1
  mkIntIntervalFromBounds e (mkApp3 (mkConst ``And.left) pLo pHi h)
    (mkApp3 (mkConst ``And.right) pLo pHi h) lo hi

/-- Compute a sound certified `IntInterval` for a signed `Int` expression `e`. -/
partial def intIntervalOf? (e : Expr) : MetaM (Option IntInterval) := do
  let e := e.consumeMData
  if let some v := evalConstInt? e then
    let vE := toExpr v
    let pfLo := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) vE e mkBoolTrueRefl
    let pfHi := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) e vE mkBoolTrueRefl
    return some { lo := v, hi := v, pfLo, pfHi }
  if e.isAppOfArity ``BitVec.toInt 2 then
    if let some w := evalConstNat? (e.getArg! 0) then
      if w > 0 && w ≤ 256 then
        let hw := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_ble)
          (mkNatLit 0) (e.getArg! 0) mkBoolTrueRefl
        let pfLo0 := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_bv_toInt_lo)
          (e.getArg! 0) (e.getArg! 1) hw
        let pfHi0 := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_bv_toInt_hi)
          (e.getArg! 0) (e.getArg! 1) hw
        return some (← mkIntIntervalFromBounds e pfLo0 pfHi0 (-(2 ^ (w - 1))) ((2 ^ (w - 1)) - 1))
  if let some (a, b) := intBinArgs? ``HAdd.hAdd e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_add_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi]
    return some (← mkIntIntervalFromPair e h (ia.lo + ib.lo) (ia.hi + ib.hi))
  if let some (a, b) := intBinArgs? ``HSub.hSub e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_sub_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi]
    return some (← mkIntIntervalFromPair e h (ia.lo - ib.hi) (ia.hi - ib.lo))
  if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then
    let a := e.getArg! 2
    let some ia ← intIntervalOf? a | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_neg_bounds)
      #[a, toExpr ia.lo, toExpr ia.hi, ia.pfLo, ia.pfHi]
    return some (← mkIntIntervalFromPair e h (-ia.hi) (-ia.lo))
  if let some (a, b) := intBinArgs? ``HMul.hMul e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let p1 := ia.lo * ib.lo
    let p2 := ia.lo * ib.hi
    let p3 := ia.hi * ib.lo
    let p4 := ia.hi * ib.hi
    let lo := min (min p1 p2) (min p3 p4)
    let hi := max (max p1 p2) (max p3 p4)
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_mul_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi, toExpr lo, toExpr hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi,
        mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl,
        mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl]
    let pLo := (← inferType h).getArg! 0
    let pHi := (← inferType h).getArg! 1
    return some {
      lo, hi
      pfLo := mkApp3 (mkConst ``And.left) pLo pHi h
      pfHi := mkApp3 (mkConst ``And.right) pLo pHi h
    }
  return none

/-! ## Minimal Targeted Simprocs (N3, N5, Canonical Scaling & Masks) -/

private partial def isWordAtomOrLit (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isFVar || e.isMVar || e.isConst then true
  else if e.isAppOfArity ``OfNat.ofNat 3 then true
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    (evalConstNat? (e.getArg! 1)).isSome
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    (evalConstInt? (e.getArg! 1)).isSome
  else if (e.isAppOfArity ``UInt8.ofNat 1 || e.isAppOfArity ``UInt16.ofNat 1 ||
      e.isAppOfArity ``UInt32.ofNat 1 || e.isAppOfArity ``UInt64.ofNat 1) then
    (evalConstNat? e.appArg!).isSome
  else
    let fn := e.getAppFn
    if fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HSub.hSub || fn.isConstOf ``HMul.hMul ||
        fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod || fn.isConstOf ``Neg.neg ||
        fn.isConstOf ``HShiftLeft.hShiftLeft || fn.isConstOf ``HShiftRight.hShiftRight ||
        fn.isConstOf ``BitVec.setWidth || fn.isConstOf ``BitVec.signExtend ||
        fn.isConstOf ``BitVec.zeroExtend || fn.isConstOf ``BitVec.ofBool ||
        fn.isConstOf ``UInt8.toUInt16 || fn.isConstOf ``UInt8.toUInt32 ||
        fn.isConstOf ``UInt8.toUInt64 || fn.isConstOf ``UInt16.toUInt8 ||
        fn.isConstOf ``UInt16.toUInt32 || fn.isConstOf ``UInt16.toUInt64 ||
        fn.isConstOf ``UInt32.toUInt8 || fn.isConstOf ``UInt32.toUInt16 ||
        fn.isConstOf ``UInt32.toUInt64 || fn.isConstOf ``UInt64.toUInt8 ||
        fn.isConstOf ``UInt64.toUInt16 || fn.isConstOf ``UInt64.toUInt32 ||
        fn.isConstOf ``UInt16.ofBitVec || fn.isConstOf ``UInt32.ofBitVec ||
        fn.isConstOf ``UInt64.ofBitVec || fn.isConstOf ``UInt16.toBitVec ||
        fn.isConstOf ``UInt32.toBitVec || fn.isConstOf ``UInt64.toBitVec then
      false
    else if fn.isConstOf ``HOr.hOr && e.getAppNumArgs == 6 then
      isWordAtomOrLit (e.getArg! 4) && isWordAtomOrLit (e.getArg! 5)
    else if fn.isConstOf ``HAnd.hAnd && e.getAppNumArgs == 6 then
      let α := e.getArg! 0
      let rhs := e.getArg! 5
      if let some w := bvWidth? α then
        match evalConstBvVal? w rhs with
        | some mv =>
          (maskExp? mv).isNone && ((highMaskExp? mv).filter (fun (hw, _) => hw == w)).isNone
        | none =>
          let r0 := rhs.consumeMData
          !(r0.isAppOfArity ``Complement.complement 3 || r0.isAppOfArity ``Neg.neg 3)
      else if let some (w, _, _, _, _, _, _) := uintTypeInfo? α then
        match evalConstUIntVal? w α.constName! rhs with
        | some mv =>
          (maskExp? mv).isNone && ((highMaskExp? mv).filter (fun (hw, _) => hw == w)).isNone
        | none => true
      else true
    else true

/-- Rule N5: evaluate closed ground terms while preserving large `2 ^ w` (`w > 8`) moduli and
never collapsing equalities/inequalities into `True`/`False`. -/
private def wnfEvalGround (evalDoubleOfNat : Bool := false) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
  if evalDoubleOfNat && e0.isAppOfArity ``OfNat.ofNat 3 && (e0.getArg! 0).isConstOf ``Nat &&
      (e0.getArg! 1).isAppOfArity ``OfNat.ofNat 3 then
    if let some v := evalConstNat? (e0.getArg! 1) then
      let vE ← Sym.share (mkNatLit v)
      if ← withDefault (isDefEq e0 vE) then
        return .step vE (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE) (done := true)
  if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
      e0.isAppOfArity ``LE.le 4 || e0.isAppOfArity ``LT.lt 4 ||
      e0.isAppOfArity ``GE.ge 4 || e0.isAppOfArity ``GT.gt 4 then
    return .rfl
  if let some w := twoPowExp? e0 then
    if w > 8 then return .rfl
  if let some (a, _) := natSubArgs? e0 then
    if (twoPowExp? a).any (· > 8) then return .rfl
  if e0.isAppOfArity ``BitVec.toInt 2 then
    if let some w := evalConstNat? (e0.getArg! 0) then
      if w > 0 && w ≤ 128 then
        if let some v := evalConstBvVal? w (e0.getArg! 1) then
          let z : Int := (BitVec.ofNat w v).toInt
          let zE ← Sym.share (toExpr z)
          if ← withDefault (isDefEq e0 zE) then
            let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Int) zE
            return .step zE pf (done := true)
  if e0.isAppOfArity ``BitVec.toNat 2 then
    let arg := (e0.getArg! 1).consumeMData
    if arg.isAppOfArity ``BitVec.signExtend 3 then
      if let some w1 := evalConstNat? (arg.getArg! 0) then
      if let some w2 := evalConstNat? (arg.getArg! 1) then
      if w1 ≤ 128 && w2 ≤ 128 then
        let toNatArg := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w1) (arg.getArg! 2)
        if let some k := evalConstNat? toNatArg then
          let res := ((BitVec.ofNat w1 k).signExtend w2).toNat
          let resE ← Sym.share (mkNatLit res)
          let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) resE
          return .step resE pf (done := true)
  if e0.isAppOfArity ``NatCast.natCast 3 && (e0.getArg! 0).isConstOf ``Int then
    if let some v := evalConstNat? (e0.getArg! 2) then
      let zE ← Sym.share (mkIntLit (v : Int))
      if !Sym.isSameExpr e zE then
        if ← withDefault (isDefEq e0 zE) then
          return .step zE (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Int) zE) (done := true)
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalConstNat? e0 then
      let vE ← Sym.share (mkNatLit v)
      if Sym.isSameExpr e vE then return .rfl
      let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE
      return .step vE pf (done := true)
  Sym.Simp.evalGround {} e0

/-- Rule N3: send non-atom `BitVec` / `UInt` equations to `.toNat` (or all `Eq`/`Ne` when
`atomEqs`). -/
private def wnfBvEq (atomEqs : Bool := false) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let resolveWordTy (α : Expr) : MetaM Expr := do
    if α.isAppOfArity ``BitVec 1 || (uintTypeInfo? α).isSome then return α
    if α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Bool || α.isSort then return α
    whnfR α
  let stepFor (isNe : Bool) (α0 lhs rhs : Expr) : Sym.SymM Sym.Simp.Result := do
    let α ← resolveWordTy α0
    let rel := if isNe then ``Ne else ``Eq
    if α.isAppOfArity ``BitVec 1 then
      if !atomEqs && (bvWidth? α).isNone then return .rfl
      let w := α.appArg!
      let thm := if isNe then ``LeanQbe.T.FC.Wnf.bv_ne_toNat else ``LeanQbe.T.FC.Wnf.bv_eq_toNat
      let lhsN ← Sym.share (mkApp2 (mkConst ``BitVec.toNat) w lhs)
      let rhsN ← Sym.share (mkApp2 (mkConst ``BitVec.toNat) w rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) (mkConst ``Nat) lhsN rhsN)
      return .step e' (mkApp3 (mkConst thm) w lhs rhs)
    if let some (_, toNatFn, eqThm, neThm, _, _, _) := uintTypeInfo? α then
      let thm := if isNe then neThm else eqThm
      let lhsN ← Sym.share (mkApp (mkConst toNatFn) lhs)
      let rhsN ← Sym.share (mkApp (mkConst toNatFn) rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) (mkConst ``Nat) lhsN rhsN)
      return .step e' (mkApp2 (mkConst thm) lhs rhs)
    return .rfl
  if let some (α, lhs, rhs) := e0.eq? then
    if !α.isConstOf ``Bool && α.isAppOf `LeanQbe.T.Val then
      if (← whnfR α).isConstOf ``Bool then
        let e' ← Sym.share (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs rhs)
        return .step e' (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkSort Level.zero) e')
    if !atomEqs && isWordAtomOrLit lhs && isWordAtomOrLit rhs then return .rfl
    return ← stepFor false α lhs rhs
  if atomEqs && e0.isAppOfArity ``Ne 3 then
    return ← stepFor true (e0.getArg! 0) (e0.getArg! 1) (e0.getArg! 2)
  return .rfl

/-- Build `2 ^ k` as a shared `Nat` term following Rule N5 (evaluated literal when `k ≤ 8`,
symbolic `2 ^ k` when `k > 8`). -/
private def mkTwoPowN5 (k : Nat) : Sym.SymM Expr := do
  if k ≤ 8 then
    Sym.share (mkNatLit (2 ^ k))
  else
    let kLit ← Sym.share (mkNatLit k)
    Sym.share (← mkAppM ``HPow.hPow #[mkNatLit 2, kLit])

/-- Syntactic 2-adic valuation: returns `(maxK, mkModZeroPf)` where `maxK ≥ 1` and `mkModZeroPf k`
constructs a kernel proof of `e % 2 ^ k = 0` for any `1 ≤ k ≤ maxK`. -/
private partial def natTwoAdicDiv? (e : Expr) : Option (Nat × (Nat → Expr)) := do
  let e0 := e.consumeMData
  if let some c := evalConstNat? e0 then
    if c == 0 then failure
    let k := (c ^^^ (c - 1)).log2
    if k ≥ 1 && k ≤ 128 && c % (2 ^ k) == 0 then
      return (k, fun k' =>
        mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_const) e (mkNatLit k') mkBoolTrueRefl)
    failure
  if let some (a, b) := natMulArgs? e0 then
    if let some n := twoPowExp? a then
      if n ≥ 1 then
        return (n, fun k' =>
          mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_pow_mul)
            (mkNatLit n) b (mkNatLit k') mkBoolTrueRefl)
    if let some (ka, mkA) := natTwoAdicDiv? a then
      return (ka, fun k' =>
        mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_mul_left)
          a b (mkNatLit k') (mkA k'))
    if let some (kb, mkB) := natTwoAdicDiv? b then
      return (kb, fun k' =>
        mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_mul_right)
          a b (mkNatLit k') (mkB k'))
    failure
  if let some (a, r) := natSubArgs? e0 then
    if let some (a', d) := natModArgs? r.consumeMData then
      if a == a' then
        if let some (kd, mkD) := natTwoAdicDiv? d then
          return (kd, fun k' =>
            mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_sub_mod)
              a d (mkNatLit k') (mkD k'))
    failure
  if let some (a, b) := natAddArgs? e0 then
    let (ka, mkA) ← natTwoAdicDiv? a
    let (kb, mkB) ← natTwoAdicDiv? b
    let km := min ka kb
    if km ≥ 1 then
      return (km, fun k' =>
        mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_add)
          a b (mkNatLit k') (mkA k') (mkB k'))
  failure

/-- Try to rewrite `a ||| b ↦ a + b` at `Nat` when one operand is divisible by `2 ^ k` and the
other is `< 2 ^ k` (discharged quietly without recording spurious wrap diagnostics). -/
private def natDisjointOrStep? (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (a b : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  if let some (ka, mkA) := natTwoAdicDiv? a then
    if let some pfHb ← quietProveLt? b ka then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_or_eq_add_of_mod_lt)
        (mkNatLit ka) a b (mkA ka) pfHb
      return some (sum, pf)
  if let some (kb, mkB) := natTwoAdicDiv? b then
    if let some pfHa ← quietProveLt? a kb then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod)
        (mkNatLit kb) a b pfHa (mkB kb)
      return some (sum, pf)
  return none

/-- Canonicalize literal scaling factors (`t * c ↦ c * t`, `c1 * (c2 * t) ↦ (c1 * c2) * t`),
low-bit masks (`a &&& (2^k - 1) ↦ a % 2^k`), high-bit masks (`a &&& (2^w - 2^k) ↦ a - a % 2^k`
when `a < 2^w`), and disjoint bitwise OR (`a ||| b ↦ a + b`). -/
private def wnfCanonScaleAndMask
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (disjointOr : Bool := true) : Sym.Simp.Simproc := fun e => do
  if let some (a, m) := natAndArgs? e then
    if let some mv := evalConstNat? m then
      if let some k := maskExp? mv then
        let twoPow ← mkTwoPowN5 k
        let e' ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPow])
        let hm := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) m
        let pf := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_mask) a m (mkNatLit k) hm
        return .step e' pf
      if disjointOr then
        if let some (w, k) := highMaskExp? mv then
          if let some pfHa ← quietProveLt? a w then
            let twoPowK ← mkTwoPowN5 k
            let modE ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPowK])
            let e' ← Sym.share (← mkAppM ``HSub.hSub #[a, modE])
            let hm := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) m
            let pf := mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_high_mask)
              a m (mkNatLit w) (mkNatLit k) pfHa hm
            return .step e' pf
  if disjointOr then
    if let some (a, b) := natOrArgs? e then
      if let some (e', pf) ← natDisjointOrStep? quietProveLt? a b then
        return .step e' pf
  if let some (a, b) := natMulArgs? e then
    if (evalConstNat? b).isSome && (evalConstNat? a).isNone then
      let e' ← Sym.share (← mkAppM ``HMul.hMul #[b, a])
      let pf := mkApp2 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_comm_const) a b
      return .step e' pf
    if let some c1 := evalConstNat? a then
      if let some (b1, b2) := natMulArgs? b then
        if let some c2 := evalConstNat? b1 then
          if (evalConstNat? b2).isNone then
            let prod ← Sym.share (mkNatLit (c1 * c2))
            let e' ← Sym.share (← mkAppM ``HMul.hMul #[prod, b2])
            let pf := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_assoc_const) a b1 b2
            return .step e' pf
  return .rfl

/-- In default `wnf` (`!atomEqs`), normalize `(x ||| y).toNat ↦ lhs' + rhs'` on `BitVec`/`UInt`
whenever `x` and `y` simplify to provably bit-disjoint `Nat` terms, while leaving non-disjoint
`(x ||| y).toNat` untouched. -/
private def wnfWordDisjointOr (methodsRef : IO.Ref Sym.Simp.Methods)
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr)) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let splitWordOr? : Option (Expr × Expr × Expr) :=
    if e0.isAppOfArity ``BitVec.toNat 2 then
      let wE := e0.getArg! 0
      let arg := (e0.getArg! 1).consumeMData
      if arg.isAppOfArity ``HOr.hOr 6 then
        let x := arg.getArg! 4; let y := arg.getArg! 5
        if isWordAtomOrLit x && isWordAtomOrLit y then none
        else
          some (mkApp2 (mkConst ``BitVec.toNat) wE x,
            mkApp2 (mkConst ``BitVec.toNat) wE y,
            mkApp3 (mkConst ``BitVec.toNat_or) wE x y)
      else none
    else
      let tryUInt (toNatFn orThm : Name) : Option (Expr × Expr × Expr) :=
        if e0.isAppOfArity toNatFn 1 then
          let arg := e0.appArg!.consumeMData
          if arg.isAppOfArity ``HOr.hOr 6 then
            let x := arg.getArg! 4; let y := arg.getArg! 5
            if isWordAtomOrLit x && isWordAtomOrLit y then none
            else
              some (mkApp (mkConst toNatFn) x, mkApp (mkConst toNatFn) y,
                mkApp2 (mkConst orThm) x y)
          else none
        else none
      tryUInt ``UInt16.toNat ``UInt16.toNat_or <|>
      tryUInt ``UInt32.toNat ``UInt32.toNat_or <|>
      tryUInt ``UInt64.toNat ``UInt64.toNat_or
  let some (lhs0, rhs0, pfOr) := splitWordOr? | return .rfl
  let methods ← methodsRef.get
  let lhsPre ← Sym.preprocessExpr lhs0
  let rhsPre ← Sym.preprocessExpr rhs0
  let resL ← Sym.simp lhsPre methods
  let resR ← Sym.simp rhsPre methods
  let (lhs', pfL) := match resL with
    | .rfl _ _ => (lhsPre, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) lhsPre)
    | .step e' h _ _ => (e', h)
  let (rhs', pfR) := match resR with
    | .rfl _ _ => (rhsPre, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rhsPre)
    | .step e' h _ _ => (e', h)
  let some (sumE, pfDisj) ← natDisjointOrStep? quietProveLt? lhs' rhs' | return .rfl
  let orRaw ← mkAppM ``HOr.hOr #[lhsPre, rhsPre]
  let orNorm ← mkAppM ``HOr.hOr #[lhs', rhs']
  let pfCongr ← mkCongr (← mkCongrArg (orRaw.appFn!.appFn!) pfL) pfR
  let pf1 := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) e0 orRaw orNorm pfOr pfCongr
  let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) e0 orNorm sumE pf1 pfDisj
  return .step sumE pfTotal

/-! ## Custom Interval + Bounded `SymM` `Grind` Discharger (`Sym.Simp.Discharger`) -/

/-- Restricted `Grind` config for Tier 2 bound discharge (congruence + ring + cutsat/lia; no
E-matching or case splits). -/
def wnfGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0
    branches := 0
    splits := 0
    splitIte := false
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

/-- Focused `Sym.Simp.Discharger` for `@[wnf_wrap]` conditional rules (Tier 1 structural intervals,
Tier 2 bounded `SymM` `grind`, and optional wrap diagnostics when `diagRefs?` is `some`). -/
private def mkWnfDischargerOpt (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (diagRefs? : Option (IO.Ref Expr × IO.Ref (Array RetainedWrap)))
    (extended : Bool := false) : Sym.Simp.Discharger := fun prop => do
  let recordDiag (mkW : Expr → MetaM RetainedWrap) : MetaM Unit := do
    if let some (curRedexRef, retainedRef) := diagRefs? then
      let redex ← curRedexRef.get; let w ← mkW redex
      retainedRef.modify fun arr => if arr.any (·.expr == redex) then arr else arr.push w
  let prop ← Sym.instantiateMVarsS prop
  if let some (t, m) := natLtArgs? prop then
    if let some mv := evalConstNat? m then
      let iv ← natIntervalOf env t extended
      if let some (hi, pfHi) := iv.hi? then
        if hi < mv then
          return .solved (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
            t (mkNatLit hi) m pfHi mkBoolTrueRefl) (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop, interval? := iv.hi?.map fun (hi, _) => (iv.lo, hi)
                 limit? := some (mv - 1), hint := ← mkWrapHint env t extended }
      return .failed (contextDependent := true)
  if let some (b, a) := natLeArgs? prop then
    if let some pf ← proveLeTier1? env b a extended then
      return .solved pf (contextDependent := true)
    if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
    recordDiag fun redex => do
      return { expr := redex, missing := prop
               hint := s!"cannot prove non-underflow `{← ppExpr b} ≤ {← ppExpr a}`" }
    return .failed (contextDependent := true)
  if let some (loE, t) := intLeArgs? prop then
    if let some loV := evalConstInt? loE then
      if let some iv ← intIntervalOf? t then
        if loV ≤ iv.lo then
          let pf := mkApp5 (mkConst ``Int.le_trans) loE (toExpr iv.lo) t
            (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide)
              loE (toExpr iv.lo) mkBoolTrueRefl) iv.pfLo
          return .solved pf (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed lower bound `{← ppExpr prop}` to eliminate signed wrap" }
      return .failed (contextDependent := true)
  if let some (t, hiE) := intLtArgs? prop then
    if let some hiV := evalConstInt? hiE then
      if let some iv ← intIntervalOf? t then
        if iv.hi < hiV then
          let pf := mkApp5 (mkConst ``Int.lt_of_le_of_lt) t (toExpr iv.hi) hiE iv.pfHi
            (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_lt_of_decide)
              (toExpr iv.hi) hiE mkBoolTrueRefl)
          return .solved pf (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed upper bound `{← ppExpr prop}` to eliminate signed wrap" }
      return .failed (contextDependent := true)
  if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
  return .failed (contextDependent := true)

def mkWnfDischarger (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (curRedexRef : IO.Ref Expr) (retainedRef : IO.Ref (Array RetainedWrap))
    (extended : Bool := false) : Sym.Simp.Discharger :=
  mkWnfDischargerOpt env tier2 (some (curRedexRef, retainedRef)) extended

private structure WnfTheoremTables where
  coreThms   : Sym.Simp.Simproc
  wrapThms   : Sym.Simp.Theorems
  orWrapThms : Option Sym.Simp.Theorems

private def mkWnfTheoremTables (atomEqs : Bool := false) (disjointOr : Bool := true) :
    CoreM WnfTheoremTables := do
  let wnfThms ← wnfExt.getTheorems
  let baseThms ← if disjointOr then
      pure (wnfThms.rewrite <|> (← wnfBitExt.getTheorems).rewrite)
    else pure wnfThms.rewrite
  let coreThms ← if atomEqs then
      pure (baseThms <|> (← wnfNormExt.getTheorems).rewrite)
    else pure baseThms
  let wrapThms ← wnfWrapExt.getTheorems
  let orWrapThms ← if disjointOr then some <$> wnfOrWrapExt.getTheorems else pure none
  return { coreThms, wrapThms, orWrapThms }

/-- Assemble `Sym.Simp.Methods` for `wnf` from pre-fetched `WnfTheoremTables` and
`mkWnfDischargerOpt`. -/
private def mkWnfMethodsFromTables (tables : WnfTheoremTables) (env : IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef? : Option (IO.Ref (Array RetainedWrap)))
    (atomEqs : Bool := false) (disjointOr : Bool := true) : MetaM Sym.Simp.Methods := do
  let diagRefs? ← retainedRef?.mapM fun r => return (← IO.mkRef (mkConst ``True), r)
  let disch := mkWnfDischargerOpt env tier2 diagRefs? atomEqs
  let quietDisch := mkWnfDischargerOpt env tier2 none atomEqs
  let quietProveLt? (t : Expr) (k : Nat) : Sym.SymM (Option Expr) := do
    if k > 256 then return none
    let twoPowE ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
    let iv ← natIntervalOf env t atomEqs
    if let some (hi, pfHi) := iv.hi? then
      if hi < 2 ^ k then
        return some (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
          t (mkNatLit hi) twoPowE pfHi mkBoolTrueRefl)
    tier2 (← mkAppM ``LT.lt #[t, twoPowE])
  let wrapProc : Sym.Simp.Simproc := match diagRefs? with
    | some (curRedexRef, _) => fun e => do curRedexRef.set e; tables.wrapThms.rewrite disch e
    | none => tables.wrapThms.rewrite disch
  let pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
  match disjointOr, tables.orWrapThms with
  | true, some orWrapThms =>
    let orWrapProc : Sym.Simp.Simproc := orWrapThms.rewrite quietDisch
    if atomEqs then
      return { pre, post := wnfEvalGround true <|> wnfBvEq true <|> tables.coreThms <|>
        wnfCanonScaleAndMask quietProveLt? true <|> wrapProc <|> orWrapProc }
    let methodsRef ← IO.mkRef ({} : Sym.Simp.Methods)
    let methods : Sym.Simp.Methods :=
      { pre, post := wnfEvalGround false <|> wnfBvEq false <|> tables.coreThms <|>
          wnfCanonScaleAndMask quietProveLt? true <|> wrapProc <|> orWrapProc <|>
          wnfWordDisjointOr methodsRef quietProveLt? }
    methodsRef.set methods; return methods
  | _, _ =>
    return { pre, post := wnfEvalGround atomEqs <|> wnfBvEq atomEqs <|> tables.coreThms <|>
      wnfCanonScaleAndMask quietProveLt? false <|> wrapProc }

private def mkWnfMethodsCore (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef : IO.Ref (Array RetainedWrap)) (atomEqs : Bool := false)
    (disjointOr : Bool := true) : MetaM Sym.Simp.Methods := do
  mkWnfMethodsFromTables (← mkWnfTheoremTables atomEqs disjointOr) env tier2
    (some retainedRef) atomEqs disjointOr

def mkWnfMethods (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef : IO.Ref (Array RetainedWrap)) (atomEqs : Bool := false) :
    MetaM Sym.Simp.Methods :=
  mkWnfMethodsCore env tier2 retainedRef atomEqs true

private def filterActiveWraps (e' : Expr) (wraps : Array RetainedWrap) : Array RetainedWrap :=
  wraps.filter fun w => (e'.find? (· == w.expr)).isSome

/-! ## Tier 2 Bounded `SymM` `Grind` Fallback -/

private def tryOmegaPropDisch? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasExprMVar then return none
  let saved ← Meta.saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar prop; let origLCtx ← getLCtx
    let some g ← mvar.mvarId!.falseOrByContra | do
      let pf ← instantiateMVars mvar
      return if pf.hasSyntheticSorry || pf.hasExprMVar then none else some pf
    g.withContext do
      let factsRef ← IO.mkRef (#[] : Array Expr)
      for d in ← getLCtx do
        if d.isImplementationDetail || d.isAuxDecl then continue
        let ty ← instantiateMVars d.type
        if !(← isProp ty) || (origLCtx.contains d.fvarId &&
            ((← FC.isSpatialHyp ty) || ty.isForall)) then continue
        factsRef.modify (·.push d.toExpr)
        if (ty.find? (·.isConstOf ``Int.ofNat)).isSome then ty.forEach fun sub => do
          if sub.isAppOfArity ``Int.ofNat 1 then
            let arg := sub.appArg!.consumeMData
            factsRef.modify (·.push (mkApp (mkConst ``Int.ofNat_eq_natCast) arg))
            if arg.isAppOfArity ``Int.natAbs 1 then
              factsRef.modify (·.push (mkApp (mkConst ``LeanQbe.T.FC.Wnf.int_ofNat_natAbs)
                arg.appArg!))
      Elab.Tactic.Omega.omega (← factsRef.get).toList g
    let pf ← instantiateMVars mvar
    if pf.hasSyntheticSorry || pf.hasExprMVar then saved.restore; return none
    return some pf
  catch _ => saved.restore; return none

/-- Run a single bounded `Grind` discharge on a fresh copy of `goal` (sharing `Sym.State`),
with a fast pure `Omega` fallback for linear `Int` bounds when `Int.natAbs` is present. -/
private def runBoundedGrindProve? (goal : Meta.Grind.Goal) (prop : Expr)
    (methods : Meta.Grind.MethodsRef) (ctx : Meta.Grind.Context) (st : Meta.Grind.State)
    (useOmegaInt : Bool := false) : Sym.SymM (Option Expr) := do
  let prop ← Sym.instantiateMVarsS prop
  if prop.hasExprMVar then return none
  let ctx' : Meta.Grind.Context := { ctx with config := wnfGrindConfig ctx.config }
  let savedIssues ← Sym.getIssues
  try
    let res ← (do
      let mvar ← mkFreshExprSyntheticOpaqueMVar prop
      let g ← Meta.Grind.processHypotheses { goal with mvarId := mvar.mvarId! }
      let some mvarContra ← g.mvarId.byContra? | return none
      let (_, mvarContra) ← mvarContra.intro1
      let g ← Meta.Grind.processHypotheses { g with mvarId := mvarContra }
      if (← Meta.Grind.solve g).isSome then return none
      let pf ← instantiateMVars mvar
      return if pf.hasSyntheticSorry || pf.hasExprMVar then none else some pf
      : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    if res.isSome then return res
    if useOmegaInt && ((intLeArgs? prop).isSome || (intLtArgs? prop).isSome) then
      if (← getLCtx).any (fun d => !d.isImplementationDetail && !d.isAuxDecl &&
          (d.type.find? (·.isConstOf ``Int.natAbs)).isSome) then
        return ← tryOmegaPropDisch? prop
    return none
  catch _ => return none
  finally modifyThe Sym.State fun s => { s with issues := savedIssues }

/-- Build a fresh `Grind.Goal` + `Grind.State` snapshot for `mvarId` inside `SymM`. -/
private def buildGrindGoalFor (mvarId : MVarId) (methods : Meta.Grind.MethodsRef)
    (ctx : Meta.Grind.Context) (st0 : Meta.Grind.State) :
    Sym.SymM (Meta.Grind.Goal × Meta.Grind.State) := do
  let decl ← mvarId.getDecl
  (do
    let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
    let g ← Meta.Grind.mkGoal pm.mvarId!
    let g ← g.internalizeAll
    return (g, ← get) : Meta.Grind.GrindM _) methods ctx |>.run' st0

private abbrev Tier2Cache :=
  MVarId × Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr)

private def mkGrindTier2Core (getEnv : Sym.SymM (Meta.Grind.MethodsRef × Meta.Grind.Context ×
    Meta.Grind.State)) (initGoal? : Option Meta.Grind.Goal := none)
    (useOmegaInt : Bool := false) : Sym.SymM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let cacheRef ← IO.mkRef (none : Option Tier2Cache)
  return fun curMVarId prop => do
    let (methods, ctx, st0) ← getEnv
    let rebuild : Sym.SymM Tier2Cache := do
      let (g', s') ← buildGrindGoalFor curMVarId methods ctx st0
      cacheRef.set (some (curMVarId, g', s', {})); return (curMVarId, g', s', {})
    let (_, goal, st, memo) ← match ← cacheRef.get with
      | some c => if c.1 == curMVarId then pure c else rebuild
      | none => match initGoal? with
        | some gInit =>
          if gInit.mvarId == curMVarId then
            let c := (curMVarId, gInit, st0, {}); cacheRef.set (some c); pure c
          else rebuild
        | none => rebuild
    if let some cached := memo[prop]? then return cached
    let res ← runBoundedGrindProve? goal prop methods ctx st useOmegaInt
    cacheRef.set (some (curMVarId, goal, st, memo.insert prop res))
    return res

/-- Lazily build an `MVarId`-keyed Tier 2 bounded `Grind` discharger inside `GrindM`. -/
def mkGrindTier2Factory (initGoal? : Option Meta.Grind.Goal := none) :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let env := (← Meta.Grind.getMethodsRef, ← readThe Meta.Grind.Context, ← get)
  mkGrindTier2Core (pure env) initGoal? false

/-! ## Core Expression & Location Entry Points -/

private def wnfExprSymWithMethods (e : Expr) (methods : Sym.Simp.Methods)
    (retainedRef? : Option (IO.Ref (Array RetainedWrap))) :
    Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  if let some r := retainedRef? then r.set #[]
  let e0 ← instantiateMVars e
  let res ← Sym.simp (← Sym.preprocessExpr e0) methods
  let (e', pf?) := match res with
    | .rfl _ _ => (e0, none) | .step e' h _ _ => (e', some h)
  let active ← match retainedRef? with
    | none => pure #[]
    | some retainedRef =>
      (filterActiveWraps e' (← retainedRef.get)).mapM fun w =>
        return { w with rendered? := some (← formatRetainedWrap w) }
  if !active.isEmpty then trace[wnf] "{← formatRetainedWraps active}"
  return (e', pf?, active)

private def wnfExprSymCore (e : Expr) (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (atomEqs : Bool := false) (disjointOr : Bool := true) :
    Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  let retainedRef ← IO.mkRef (#[] : Array RetainedWrap)
  let methods ← mkWnfMethodsCore env tier2 retainedRef atomEqs disjointOr
  wnfExprSymWithMethods e methods (some retainedRef)

/-- Normalize expression `e` in `SymM`, returning `(e', eqPf?, activeWraps)`. Preserves bitwise-OR
atoms when `atomEqs = false` (used by implicit `framecalc` index canonicalization). -/
def wnfExprSym (e : Expr) (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (atomEqs : Bool := false) : Sym.SymM (Expr × Option Expr × Array RetainedWrap) :=
  wnfExprSymCore e env tier2 atomEqs atomEqs

/-- Normalize `e` in `GrindM`, reusing `egoal` for Tier 2 bounded `grind` and an optional
`IntervalEnv` (preserving bitwise-OR atoms during `framecalc.canonAddr` index focusing). -/
def wnfExprOnSession (egoal : Meta.Grind.Goal) (e : Expr)
    (env? : Option IntervalEnv := none) :
    Meta.Grind.GrindM (Expr × Option Expr × IntervalEnv) := do
  let env ← match env? with | some env => pure env | none => buildIntervalEnv
  let tier2For ← mkGrindTier2Factory (some egoal)
  let retainedRef? ← if ← isTracingEnabledFor `wnf then
      some <$> IO.mkRef (#[] : Array RetainedWrap)
    else pure none
  let tables ← mkWnfTheoremTables false false
  let methods ← mkWnfMethodsFromTables tables env (tier2For egoal.mvarId) retainedRef? false false
  let (e', pf?, _) ← wnfExprSymWithMethods e methods retainedRef?
  return (e', pf?, env)

private def wnfAtLocationSymWithTables (tables : WnfTheoremTables) (mvarId : MVarId)
    (loc : Location) (strict : Bool)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) (atomEqs : Bool := false) :
    Sym.SymM MVarId := do
  let retainedRef? ← if ← pure strict <||> isTracingEnabledFor `wnf then
      some <$> IO.mkRef (#[] : Array RetainedWrap)
    else pure none
  let stateCacheRef ← IO.mkRef (none : Option (MVarId × Sym.Simp.Methods))
  let getMethods (cur : MVarId) : Sym.SymM Sym.Simp.Methods := do
    if let some (mid, methods) ← stateCacheRef.get then if mid == cur then return methods
    let methods ← cur.withContext do
      mkWnfMethodsFromTables tables (← buildIntervalEnv) (tier2For cur) retainedRef? atomEqs true
    stateCacheRef.set (some (cur, methods)); return methods
  let (cur, allWraps) ← FC.SymSimp.simpAtLocationSym "wnf" mvarId loc fun cur e => do
    wnfExprSymWithMethods e (← getMethods cur) retainedRef?
  if strict && !allWraps.isEmpty then
    cur.withContext do throwError "{← formatRetainedWraps allWraps}"
  return cur

/-- Run `wnf` over a `Location` on `mvarId` inside `SymM`, caching `WnfTheoremTables` for the call
and refreshing `IntervalEnv` / `Sym.Simp.Methods` / `Grind.Goal` when `cur` advances. -/
def wnfAtLocationSym (mvarId : MVarId) (loc : Location) (strict : Bool)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) (atomEqs : Bool := false) :
    Sym.SymM MVarId := do
  wnfAtLocationSymWithTables (← mkWnfTheoremTables atomEqs true) mvarId loc strict tier2For atomEqs

/-! ## Tactic Syntax (`by` mode and `sym =>` mode) -/

private def parseStrictFlag (optStx : Syntax) : Bool :=
  !optStx.isNone && optStx.getNumArgs ≥ 4 && optStx[3][0].getAtomVal == "true"

private def mkEmptyGrindParams (cfg : Grind.Config) : MetaM Meta.Grind.Params := do
  return { config := cfg, norm := ← Simp.mkContext, normProcs := #[] }

/-- Lazy `Sym.SymM` Tier 2 discharger: skips `Grind.mkParams` whenever Tier 1 discharges all. -/
private def mkLazyGrindTier2Factory (useOmegaInt : Bool := false) :
    Sym.SymM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let envRef ← IO.mkRef
    (none : Option (Meta.Grind.MethodsRef × Meta.Grind.Context × Meta.Grind.State))
  mkGrindTier2Core (do
    if let some v ← envRef.get then return v
    let params ← Meta.Grind.mkParams (wnfGrindConfig {}) #[]
    let v ← Meta.Grind.GrindM.run (params := params) do
      return (← Meta.Grind.getMethodsRef, ← readThe Meta.Grind.Context, ← get)
    envRef.set (some v); return v) none useOmegaInt

private def runTacWnf (strict atomEqs : Bool) (locStx : Syntax) : TacticM Unit := do
  let loc := expandOptLocation locStx; let mvarId ← getMainGoal
  let mvarId' ← Sym.SymM.run do
    wnfAtLocationSym mvarId loc strict (← mkLazyGrindTier2Factory atomEqs) atomEqs
  replaceMainGoal [mvarId']

end FC.Wnf

end

meta section

namespace FC.Wnf

open Lean Meta Elab Tactic Lean.Elab.Tactic.Grind

private def isWordConstName (n : Name) : Bool :=
  n == ``UInt8 || n == ``UInt8.toNat || n == ``UInt16 || n == ``UInt16.toNat ||
  n == ``UInt32 || n == ``UInt32.toNat || n == ``UInt64 || n == ``UInt64.toNat ||
  n == ``Int64 || n == ``Int64.ofBitVec || n == ``Int64.toBitVec || n == ``Int64.toUInt64 ||
  n == ``Int.ofNat || n == ``Int.negSucc || n == ``Int.natAbs || n == ``Int.bmod ||
  n == ``Int.tdiv || n == ``Int.tmod || n == ``Int.toBytes || n == ``Int.ofBytes ||
  n == ``Bool.toNat || n == ``HMod.hMod || n == ``HDiv.hDiv ||
  n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight ||
  n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor ||
  n == ``Nat.lor || n == ``Nat.xor || n == `LeanQbe.T.Val

public partial def exprNeedsWnfNorm (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2 then
    exprNeedsWnfNorm (e.getArg! 1)
  else if e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``Bool then
    (e.getArg! 1).isApp || (e.getArg! 2).isApp
  else if e.isAppOfArity ``HAppend.hAppend 6 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    true
  else match e with
  | .const n _ => isWordConstName n || n.getRoot == `BitVec
  | .app f a => exprNeedsWnfNorm f || exprNeedsWnfNorm a
  | .lam _ d b _ | .forallE _ d b _ => exprNeedsWnfNorm d || exprNeedsWnfNorm b
  | .letE _ t v b _ => exprNeedsWnfNorm t || exprNeedsWnfNorm v || exprNeedsWnfNorm b
  | .proj _ _ b => exprNeedsWnfNorm b
  | _ => false

private def exprHasWordTerm (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => isWordConstName n || n.getRoot == `BitVec
    | _ => false).isSome

private def isWpHeadConst (fn : Expr) : Bool :=
  fn.isConstOf `LeanQbe.T.wp || fn.isConstOf `LeanQbe.T.wpRo ||
  fn.isConstOf `LeanQbe.T.wpRoInd || fn.isConstOf `LeanQbe.T.Expr.wp ||
  fn.isConstOf `LeanQbe.T.Func.wp || fn.isConstOf `LeanQbe.T.Func.wpRo ||
  fn.isConstOf `LeanQbe.T.Func.wpRoInd

private def isContHeadExpr (fn : Expr) : MetaM Bool := do
  let fn0 := fn.consumeMData
  let fvar? : Option FVarId :=
    if fn0.isFVar then some fn0.fvarId!
    else if fn0.isAppOfArity ``Prod.fst 3 then
      let p := (fn0.getArg! 2).consumeMData
      if p.isAppOfArity ``Prod.mk 4 && (p.getArg! 2).consumeMData.isFVar then
        some (p.getArg! 2).consumeMData.fvarId!
      else none
    else none
  let some fid := fvar? | return false
  let ty := (← instantiateMVars (← fid.getType)).cleanupAnnotations
  return ty.isAppOf `LeanQbe.T.Cont || ty.isAppOf `LeanQbe.T.Post || ty.isConstOf `LeanQbe.T.XPost

public def isWpOrJoinHyp (ty : Expr) : MetaM Bool := do
  if !ty.isForall && !isWpHeadConst ty.getAppFn then
    if ← isContHeadExpr ty.getAppFn then return true
    return (← FC.spatialView? ty).isSome
  forallTelescope ty fun xs concl => do
    if (← FC.spatialView? concl).isSome then return true
    let fn := concl.getAppFn
    if isWpHeadConst fn then return true
    if ← isContHeadExpr fn then return true
    xs.anyM fun x => do
      let xTy ← instantiateMVars (← inferType x)
      FC.isSpatialHyp xTy

private partial def collectExprDataFVarsGo (lctx : LocalContext) (e : Expr)
    (seen : FVarIdSet) (out : Array FVarId) : MetaM (FVarIdSet × Array FVarId) := do
  let e := e.consumeMData
  if !e.hasFVar then return (seen, out)
  match e with
  | .fvar fid =>
    if seen.contains fid then return (seen, out)
    let mut s := seen.insert fid; let mut o := out.push fid
    if let some d := lctx.find? fid then
      if !d.type.isSort then (s, o) ← collectExprDataFVarsGo lctx d.type s o
      if let some v := d.value? then
        if !(← isProp d.type) then (s, o) ← collectExprDataFVarsGo lctx v s o
    return (s, o)
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
    let (s, o) ← collectExprDataFVarsGo lctx f seen out; collectExprDataFVarsGo lctx a s o
  | .letE _ t v b _ =>
    let (s, o) ← collectExprDataFVarsGo lctx t seen out
    let (s, o) ← collectExprDataFVarsGo lctx v s o; collectExprDataFVarsGo lctx b s o
  | .proj _ _ b => collectExprDataFVarsGo lctx b seen out
  | _ => return (seen, out)

private def collectExprDataFVars (lctx : LocalContext) (e : Expr) : MetaM (Array FVarId) :=
  (·.2) <$> collectExprDataFVarsGo lctx e {} #[]

private def isOmegaEqTy (α : Expr) : MetaM Bool := do
  let α := α.consumeMData
  if α.hasLooseBVars then return false
  let isBasic (t : Expr) := t.isConstOf ``Nat || t.isConstOf ``Int || t.isConstOf ``Bool ||
    t.isAppOf ``Fin || t.isSort
  if isBasic α then return true
  if α.isAppOf ``List || α.isAppOf ``Array || α.isAppOf ``BitVec ||
      α.isConstOf ``ByteArray || α.isConstOf ``String || (uintTypeInfo? α).isSome ||
      α.isAppOf `LeanQbe.T.Val || α.isAppOf `Kraken.Mem || α.isAppOf `LeanQbe.T.Mem then
    return false
  return isBasic (← whnfR α).consumeMData

private partial def isOmegaRelProp (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``False then return true
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
    return (← isOmegaRelProp (ty.getArg! 0)) || (← isOmegaRelProp (ty.getArg! 1))
  if let some inner := ty.not? then return ← isOmegaRelProp inner
  if ty.isAppOfArity ``Exists 2 then
    return ← match (ty.getArg! 1).consumeMData with
      | .lam _ _ b _ => isOmegaRelProp b | _ => pure true
  if let .forallE _ d b _ := ty then
    return !b.hasLooseBVars && ((← isOmegaRelProp d) || (← isOmegaRelProp b))
  if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 then return ← isOmegaEqTy (ty.getArg! 0)
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 ||
      ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``Dvd.dvd 4 then
    let α := (ty.getArg! 0).consumeMData
    return !(α.isAppOf ``BitVec || (uintTypeInfo? α).isSome)
  return false

private def closeRelFVars {α : Type} [Inhabited α] (init : FVarIdSet)
    (cands : Array (Array FVarId × α)) : Array α × FVarIdSet := Id.run do
  let mut rel := init; let mut taken := Array.replicate cands.size false; let mut changed := true
  while changed do
    changed := false
    for i in [:cands.size] do
      if !taken[i]! && cands[i]!.1.any rel.contains then
        taken := taken.set! i true; rel := cands[i]!.1.foldl (·.insert ·) rel; changed := true
  let mut out : Array α := #[]
  for i in [:cands.size] do if taken[i]! then out := out.push cands[i]!.2
  return (out, rel)

private def neArgs? (e : Expr) : Option (List Level × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if let .app (.app (.app (.const ``Ne lvls) α) a) b := e then some (lvls, α, a, b)
  else e.not?.bind fun inner =>
    if let .app (.app (.app (.const ``Eq lvls) α) a) b := inner.consumeMData then
      some (lvls, α, a, b)
    else none

private def proveEdge2Hop? (env : IntervalEnv) (a b : Expr) (strict : Bool) : Option Expr := do
  let toLe (x : RelEdge) :=
    if x.delta == 0 then x.pf else mkApp3 (mkConst ``Nat.le_of_lt) x.lhs x.rhs x.pf
  for e in env.edges do
    if e.lhs == a && e.rhs == b then
      if !strict then return toLe e else if e.delta == 1 then return e.pf
  if env.edges.size > 64 then failure
  for e1 in env.edges do
    if e1.lhs == a then
      for e2 in env.edges do
        if e2.lhs == e1.rhs && e2.rhs == b && (!strict || e1.delta == 1 || e2.delta == 1) then
          if !strict then return mkApp5 (mkConst ``Nat.le_trans) a e1.rhs b (toLe e1) (toLe e2)
          if e1.delta == 1 then
            return mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a e1.rhs b e1.pf (toLe e2)
          return mkApp5 (mkConst ``Nat.lt_of_le_of_lt) a e1.rhs b e1.pf e2.pf
  failure

private def proveLtTier1? (env : IntervalEnv) (a b : Expr) : MetaM (Option Expr) := do
  if let some pf := proveEdge2Hop? env a b true then return some pf
  let some (ha, pfa) := (← natIntervalOf env a true).hi? | return none
  if let some mb := evalConstNat? b then
    if ha < mb then
      return some (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
        a (mkNatLit ha) b pfa mkBoolTrueRefl)
  let ib ← natIntervalOf env b true
  if ha < ib.lo then
    let pfLt := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
      a (mkNatLit ha) (mkNatLit ib.lo) pfa mkBoolTrueRefl
    return some (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a (mkNatLit ib.lo) b pfLt ib.pfLo)
  return none

private structure Tier1HypIndex where
  exact  : Std.HashMap Expr Expr := {}
  symmNe : Std.HashMap (Expr × Expr × Expr) Expr := {}

private def buildTier1HypIndex : MetaM Tier1HypIndex := do
  let mut exact : Std.HashMap Expr Expr := {}
  let mut symmNe : Std.HashMap (Expr × Expr × Expr) Expr := {}
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let dty := (← instantiateMVars d.type).consumeMData
    if !exact.contains dty then
      exact := exact.insert dty d.toExpr
    if let some (_, α, b, a) := neArgs? dty then
      let key := (α, a, b)
      if !symmNe.contains key then
        symmNe := symmNe.insert key d.toExpr
  return { exact, symmNe }

private partial def provePropTier1? (getHypIdx : MetaM Tier1HypIndex)
    (getEnv : MetaM IntervalEnv) (prop : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let prop := prop.consumeMData
  if prop.hasExprMVar then return none
  if prop.isConstOf ``True then return some (mkConst ``True.intro)
  if let .app (.app (.app (.const ``Eq lvls) α) a) b := prop then
    if a == b then return some (mkApp2 (mkConst ``Eq.refl lvls) α a)
  let neProp? := neArgs? prop
  let hypIdx ← getHypIdx
  if let some pf := hypIdx.exact[prop]? then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if let some hSymm := hypIdx.symmNe[(α, a, b)]? then
      return some (mkApp4 (mkConst ``Ne.symm lvls) α b a hSymm)
  if let some inner := prop.not? then
    if let some (a, b) := intLtArgs? inner then
      if let some pfLe := hypIdx.exact[← mkAppM ``LE.le #[b, a]]? then
        return some (← mkAppM ``Iff.mpr #[← mkAppM ``Int.not_lt #[a, b], pfLe])
    if let some (a, b) := natLtArgs? inner then
      if let some pfLe := hypIdx.exact[← mkAppM ``LE.le #[b, a]]? then
        return some (← mkAppM ``Iff.mpr #[← mkAppM ``Nat.not_lt #[a, b], pfLe])
  if fuel > 0 && prop.isAppOfArity ``And 2 then
    let p1 := prop.getArg! 0; let p2 := prop.getArg! 1
    if let some pf1 ← provePropTier1? getHypIdx getEnv p1 (fuel - 1) then
      if let some pf2 ← provePropTier1? getHypIdx getEnv p2 (fuel - 1) then
        return some (mkApp4 (mkConst ``And.intro) p1 p2 pf1 pf2)
  if let some (b, a) := natLeArgs? prop then
    let env ← getEnv
    if let some pf ← proveLeTier1? env b a true then return some pf
    if let some pf := proveEdge2Hop? env b a false then return some pf
  if let some (a, b) := natLtArgs? prop then
    if let some pf ← proveLtTier1? (← getEnv) a b then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if α.isConstOf ``Nat then
      let env ← getEnv
      if let some pf ← proveLtTier1? env a b then return some (← mkAppM ``Nat.ne_of_lt #[pf])
      if let some pf ← proveLtTier1? env b a then
        return some (mkApp4 (mkConst ``Ne.symm lvls) α b a (← mkAppM ``Nat.ne_of_lt #[pf]))
  return none

/-- Close `mvarId` via Tier-1 (`rfl`, `assumption`, or interval proof) before `Omega.omega`. -/
public def tryCloseGoalTier1 (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let prop ← instantiateMVars (← mvarId.getType)
  if prop.hasExprMVar then return false
  let idxRef ← IO.mkRef (none : Option Tier1HypIndex)
  let getHypIdx : MetaM Tier1HypIndex := do
    if let some idx ← idxRef.get then return idx
    let idx ← buildTier1HypIndex; idxRef.set (some idx); return idx
  let envRef ← IO.mkRef (none : Option IntervalEnv)
  let getEnv : MetaM IntervalEnv := do
    if let some env ← envRef.get then return env
    let env ← buildIntervalEnv; envRef.set (some env); return env
  if let some pf ← provePropTier1? getHypIdx getEnv prop then mvarId.assign pf; return true
  withReducibleAndInstances mvarId.assumptionCore

private def mkWnfPureHypStages (tables : WnfTheoremTables) (mvarId : MVarId)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) :
    Sym.SymM (Array Hypothesis × Option (Sym.SymM (Option (Array Hypothesis)))) :=
  mvarId.withContext do
    let lctx ← getLCtx
    let mut pureDecls : Array (Expr × Expr × Array FVarId) := #[]
    let mut relCands : Array (Array FVarId × Unit) := #[]
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      let needsNorm := exprNeedsWnfNorm ty
      let isRel ← if !needsNorm then isOmegaRelProp ty else pure false
      if (!needsNorm && !isRel) || (← FC.isSpatialHyp ty) || (← isWpOrJoinHyp ty) then continue
      let fvs ← collectExprDataFVars lctx ty
      relCands := relCands.push (fvs, ())
      if needsNorm then pureDecls := pureDecls.push (d.toExpr, ty, fvs)
    if pureDecls.isEmpty then return (#[], none)
    let init ← collectExprDataFVars lctx (← instantiateMVars (← mvarId.getType))
    let relFVars? := if init.isEmpty then none else
      some (closeRelFVars (init.foldl (·.insert ·) {}) relCands).2
    let env ← buildIntervalEnv
    let retainedRef? ← if ← isTracingEnabledFor `wnf then
        some <$> IO.mkRef (#[] : Array RetainedWrap)
      else pure none
    let methods ← mkWnfMethodsFromTables tables env (tier2For mvarId) retainedRef? true true
    let normOne (hExpr ty : Expr) : Sym.SymM (Option (Expr × Expr)) := do
      let (ty', pf?, _) ← wnfExprSymWithMethods ty methods retainedRef?
      return pf?.map fun hEq => (ty', mkApp4 (mkConst ``Eq.mp [Level.zero]) ty ty' hEq hExpr)
    let mut slots : Array (Option (Expr × Expr)) := Array.replicate pureDecls.size none
    let mut skippedIdx : Array Nat := #[]
    let mut relHyps : Array Hypothesis := #[]
    for i in [:pureDecls.size] do
      let (hExpr, ty, fvs) := pureDecls[i]!
      let inRel := match relFVars? with
        | some rel => fvs.isEmpty || fvs.any rel.contains
        | none => true
      if inRel then
        if let some pair ← normOne hExpr ty then
          slots := slots.set! i (some pair)
          relHyps := relHyps.push {
            userName := Name.mkSimple s!"_wnf_h{relHyps.size}", type := pair.1, value := pair.2 }
      else
        skippedIdx := skippedIdx.push i
    if skippedIdx.isEmpty then return (relHyps, none)
    let mkAll : Sym.SymM (Option (Array Hypothesis)) := mvarId.withContext do
      let mut slots2 := slots; let mut addedNew := false
      for i in skippedIdx do
        let (hExpr, ty, _) := pureDecls[i]!
        if let some pair ← normOne hExpr ty then
          slots2 := slots2.set! i (some pair); addedNew := true
      if !addedNew then return none
      let mut allHyps : Array Hypothesis := #[]
      for slot in slots2 do
        if let some (ty', val) := slot then
          allHyps := allHyps.push {
            userName := Name.mkSimple s!"_wnf_h{allHyps.size}", type := ty', value := val }
      return some allHyps
    return (relHyps, some mkAll)

private partial def visitOmegaExpr (seenRef : IO.Ref ExprSet) (extraRef : IO.Ref (List Expr))
    (visitRef : IO.Ref ExprSet) (toNatRef toIntRef : IO.Ref (Array (Expr × Expr)))
    (e : Expr) : MetaM Unit := do
  let e := e.consumeMData
  if (← visitRef.get).contains e then return
  visitRef.modify (·.insert e)
  if !e.hasLooseBVars then
    let seen ← seenRef.get
    if !seen.contains e then
      let mkU (thm : Name) := some (mkApp (mkConst thm) e.appArg!)
      let pf? : Option Expr :=
        if e.isAppOfArity ``BitVec.toNat 2 then
          some (mkApp2 (mkConst ``BitVec.isLt) (e.getArg! 0) (e.getArg! 1))
        else if e.isAppOfArity ``BitVec.toInt 2 then
          some (mkApp2 (mkConst ``BitVec.le_two_mul_toInt) (e.getArg! 0) (e.getArg! 1))
        else if e.isAppOfArity ``Int.ofNat 1 &&
            !e.appArg!.isRawNatLit && e.appArg!.nat?.isNone then
          some (mkApp (mkConst ``Int.ofNat_eq_natCast) e.appArg!)
        else if e.isAppOfArity ``NatCast.natCast 3 && (e.getArg! 0).isConstOf ``Int then
          some (mkApp (mkConst ``LeanQbe.T.FC.Wnf.natCast_int_eq) (e.getArg! 2))
        else if e.isAppOfArity ``UInt8.toNat 1 then mkU ``UInt8.toNat_lt
        else if e.isAppOfArity ``UInt16.toNat 1 then mkU ``UInt16.toNat_lt
        else if e.isAppOfArity ``UInt32.toNat 1 then mkU ``UInt32.toNat_lt
        else if e.isAppOfArity ``UInt64.toNat 1 then mkU ``UInt64.toNat_lt
        else (natXorArgs? e).bind fun (a, b) =>
          if evalConstNat? b == some 1 then
            some (mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_xor_one_cases) a)
          else none
      if let some pf := pf? then
        seenRef.set (seen.insert e); extraRef.modify (pf :: ·)
        if e.isAppOfArity ``BitVec.toNat 2 then
          toNatRef.modify (·.push (e.getArg! 0, e.getArg! 1))
        else if e.isAppOfArity ``BitVec.toInt 2 then
          let (wE, xE) := (e.getArg! 0, e.getArg! 1)
          extraRef.modify (mkApp2 (mkConst ``BitVec.two_mul_toInt_lt) wE xE :: ·)
          toIntRef.modify (·.push (wE, xE))
        else if e.isAppOfArity ``Int.ofNat 1 then
          let arg := e.appArg!.consumeMData
          if arg.isAppOfArity ``Int.natAbs 1 then
            extraRef.modify (mkApp (mkConst ``LeanQbe.T.FC.Wnf.int_ofNat_natAbs) arg.appArg! :: ·)
  match e with
  | .app f a =>
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef f
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef a
  | .lam _ d b _ | .forallE _ d b _ =>
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef d
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef b
  | .letE _ t v b _ =>
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef t
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef v
    visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef b
  | .proj _ _ b | .mdata _ b => visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef b
  | _ => pure ()

private def collectOmegaBoundFacts (propTypes : Array Expr) : MetaM (List Expr) := do
  let seenRef ← IO.mkRef ({} : ExprSet); let extraRef ← IO.mkRef ([] : List Expr)
  let visitRef ← IO.mkRef ({} : ExprSet)
  let toNatRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let toIntRef ← IO.mkRef (#[] : Array (Expr × Expr))
  for ty in propTypes do
    if exprHasWordTerm ty then visitOmegaExpr seenRef extraRef visitRef toNatRef toIntRef ty
  let toNats ← toNatRef.get
  for (wE, xE) in ← toIntRef.get do
    if toNats.any (fun p => p.1 == wE && p.2 == xE) then
      extraRef.modify (mkApp2 (mkConst ``BitVec.toInt_eq_toNat_cond) wE xE :: ·)
  extraRef.get

private partial def hasExistsSubprop (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Exists 2 then true
  else if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
    hasExistsSubprop (ty.getArg! 0) || hasExistsSubprop (ty.getArg! 1)
  else if let some inner := ty.not? then hasExistsSubprop inner
  else if let .forallE _ d b _ := ty then
    !b.hasLooseBVars && (hasExistsSubprop d || hasExistsSubprop b)
  else false

private partial def hasBranchingExists (ty : Expr) (neg : Bool := false) : Bool :=
  let ty := ty.consumeMData
  if let some inner := ty.not? then
    hasBranchingExists inner (!neg)
  else if !neg then
    if ty.isAppOfArity ``And 2 then
      hasBranchingExists (ty.getArg! 0) false || hasBranchingExists (ty.getArg! 1) false
    else if ty.isAppOfArity ``Exists 2 then
      match (ty.getArg! 1).consumeMData with
      | .lam _ _ b _ => hasBranchingExists b false
      | _ => false
    else if ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
      hasExistsSubprop (ty.getArg! 0) || hasExistsSubprop (ty.getArg! 1)
    else if let .forallE _ d b _ := ty then
      !b.hasLooseBVars && (hasExistsSubprop d || hasExistsSubprop b)
    else false
  else
    if ty.isAppOfArity ``Or 2 then
      hasBranchingExists (ty.getArg! 0) true || hasBranchingExists (ty.getArg! 1) true
    else if let .forallE _ d b _ := ty then
      !b.hasLooseBVars && (hasBranchingExists d false || hasBranchingExists b true)
    else if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Iff 2 then
      hasExistsSubprop (ty.getArg! 0) || hasExistsSubprop (ty.getArg! 1)
    else false

private def isIgnoredOmegaHyp (ty : Expr) : MetaM Bool := do
  let fn := ty.getAppFn
  let maybeSpatial := ty.isApp && !fn.isConstOf ``LT.lt && !fn.isConstOf ``LE.le &&
    !fn.isConstOf ``GT.gt && !fn.isConstOf ``GE.ge && !fn.isConstOf ``Ne && !fn.isConstOf ``Eq
  if maybeSpatial && (← FC.isSpatialHyp ty) then return true
  isWpOrJoinHyp ty

private def runOmegaSafe (mkCorePrefix : MetaM (List Expr)) (coreFacts : List Expr)
    (mkExtraPrefix : MetaM (List Expr)) (extraFacts : List Expr) (g : MVarId) : MetaM Unit := do
  if extraFacts.isEmpty then
    Elab.Tactic.Omega.omega ((← mkCorePrefix) ++ coreFacts) g
    return
  let saved ← saveState
  try
    Elab.Tactic.Omega.omega ((← mkCorePrefix) ++ coreFacts) g
  catch coreErr =>
    saved.restore
    try
      -- Place branching-`Exists` hyps before `coreFacts` so Omega's LIFO `disjunctions` stack
      -- splits `coreFacts` and the negated goal first; discard any upstream Lean `Omega`
      -- `CanonM`/`Exists.choose` dangling-fvar failure so `coreErr` is preserved cleanly.
      Elab.Tactic.Omega.omega ((← mkExtraPrefix) ++ extraFacts ++ coreFacts) g
    catch _ =>
      saved.restore
      throw coreErr

/-- Close `mvarId` via Tier-1 fast-path, then FVar-relevance-filtered `Omega.omega`, with
full non-spatial `boundFacts ++ facts` fallback. -/
public def runOmegaWithBounds (mvarId : MVarId) : MetaM Unit := do
  if ← tryCloseGoalTier1 mvarId then return
  let (origLCtx, origTarget, initArr) ← mvarId.withContext do
    let lctx ← getLCtx; let tgt ← instantiateMVars (← mvarId.getType)
    pure (lctx, tgt, ← collectExprDataFVars lctx tgt)
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let lctx ← getLCtx
    let mut allCoreFacts : Array Expr := #[]
    let mut allCorePropTypes : Array Expr := #[origTarget]
    let mut allExtraFacts : Array Expr := #[]
    let mut allExtraPropTypes : Array Expr := #[]
    let mut groundHyps : Array (Expr × Expr) := #[]
    let mut goalHyps : Array (Expr × Expr) := #[]
    let mut candHyps : Array (Array FVarId × (Expr × Expr)) := #[]
    let mut relSeed : FVarIdSet := initArr.foldl (·.insert ·) {}
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      let isGoalHyp := !origLCtx.contains d.fvarId
      if !isGoalHyp && (← isIgnoredOmegaHyp ty) then continue
      if !isGoalHyp && hasBranchingExists ty then
        allExtraFacts := allExtraFacts.push d.toExpr
        allExtraPropTypes := allExtraPropTypes.push ty
        continue
      allCoreFacts := allCoreFacts.push d.toExpr
      allCorePropTypes := allCorePropTypes.push ty
      if isGoalHyp then
        let fvs ← collectExprDataFVars lctx ty
        relSeed := fvs.foldl (·.insert ·) relSeed
        goalHyps := goalHyps.push (d.toExpr, ty)
      else if ← isOmegaRelProp ty then
        let fvs ← collectExprDataFVars lctx ty
        if fvs.isEmpty then groundHyps := groundHyps.push (d.toExpr, ty)
        else candHyps := candHyps.push (fvs, (d.toExpr, ty))
    if !relSeed.isEmpty then
      let (relPicked, _) := closeRelFVars relSeed candHyps
      if groundHyps.size + relPicked.size + goalHyps.size < allCoreFacts.size then
        let mut relFacts : Array Expr := #[]
        let mut relPropTypes : Array Expr := #[origTarget]
        for (e, ty) in groundHyps ++ relPicked ++ goalHyps do
          relFacts := relFacts.push e; relPropTypes := relPropTypes.push ty
        let saved ← saveState
        try
          Elab.Tactic.Omega.omega ((← collectOmegaBoundFacts relPropTypes) ++ relFacts.toList) g
          return
        catch _ => saved.restore
    runOmegaSafe
      (collectOmegaBoundFacts allCorePropTypes) allCoreFacts.toList
      (collectOmegaBoundFacts (allCorePropTypes ++ allExtraPropTypes)) allExtraFacts.toList g

private def runRawOmegaMeta (mvarId : MVarId) : MetaM Unit := do
  if ← withReducibleAndInstances mvarId.assumptionCore then return
  recordExtraModUse (isMeta := false) `Init.Omega
  let origLCtx ← mvarId.withContext getLCtx
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let lctx ← getLCtx
    let mut coreFacts : Array Expr := #[]
    let mut extraFacts : Array Expr := #[]
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      if origLCtx.contains d.fvarId then
        if ← isIgnoredOmegaHyp ty then continue
        if hasBranchingExists ty then
          extraFacts := extraFacts.push d.toExpr; continue
      coreFacts := coreFacts.push d.toExpr
    runOmegaSafe (pure []) coreFacts.toList (pure []) extraFacts.toList g

private def tryCloseOmegaMeta (mvarId : MVarId) : MetaM (Option Exception) := do
  let saved ← Meta.saveState
  try
    runOmegaWithBounds mvarId
    unless ← mvarId.isAssigned do runRawOmegaMeta mvarId
    return none
  catch firstErr =>
    saved.restore
    try runRawOmegaMeta mvarId; return none
    catch _ => saved.restore; return some firstErr

private def tryCloseWithPureHyps (tables : WnfTheoremTables) (mvarId1 : MVarId)
    (t2 : MVarId → Expr → Sym.SymM (Option Expr)) (firstErr : Exception) :
    Sym.SymM (Option (MVarId × Exception)) := do
  let assertAndTry (hyps : Array Hypothesis) : Sym.SymM (Option (MVarId × Exception)) := do
    if hyps.isEmpty then return some (mvarId1, firstErr)
    let (_, m2) ← mvarId1.assertHypotheses hyps
    if (← tryCloseOmegaMeta m2).isNone then return none
    let m2' ← if exprNeedsWnfNorm (← m2.withContext (instantiateMVars (← m2.getType))) then
        wnfAtLocationSymWithTables tables m2 (.targets #[] true) false t2 true
      else pure m2
    return (← tryCloseOmegaMeta m2').map (m2', ·)
  let (relHyps, mkAll?) ← mkWnfPureHypStages tables mvarId1 t2
  let some mkAll := mkAll? | return ← assertAndTry relHyps
  if !relHyps.isEmpty then
    let savedRel ← Meta.saveState
    let (_, mRel) ← mvarId1.assertHypotheses relHyps
    if (← tryCloseOmegaMeta mRel).isNone then return none
    savedRel.restore
  let some allHyps ← mkAll | return ← assertAndTry relHyps
  assertAndTry allHyps

private def runGrindWnfCore (strict atomEqs : Bool) (loc : Location) : GrindTacticM Unit := do
  let goal ← Elab.Tactic.Grind.liftGrindM (← Elab.Tactic.Grind.getMainGoal).internalizeAll
  let mvarId' ← Elab.Tactic.Grind.liftGrindM do
    wnfAtLocationSym goal.mvarId loc strict (← mkGrindTier2Factory (some goal)) atomEqs
  let hypsTouched := match loc with | .targets hyps _ => !hyps.isEmpty | .wildcard => true
  let goal' ← if mvarId' == goal.mvarId then pure goal
    else if hypsTouched then
      Elab.Tactic.Grind.liftGrindM do (← Meta.Grind.mkGoal mvarId').internalizeAll
    else pure { goal with mvarId := mvarId' }
  Elab.Tactic.Grind.replaceMainGoal [goal']

public def evalTacWnfImpl : Tactic := fun stx =>
  runTacWnf (parseStrictFlag stx[1]) false stx[2]

public def evalTacWnfNormImpl : Tactic := fun stx => runTacWnf false true stx[1]

/-! ## V2.10 Tier-0 Modular Affine Fast Path, Tier-3 `BvBitCore`, & `wnf_bv` -/

/-- Kernel-sound pre-simproc decomposing closed `BitVec w` (`w ≤ 64`) mask `getLsbD` terms
for `wnf_omega` V2 / `wnf_bv` Tier-3 bit-extensional closure. -/
public def wnfBvLitGetLsbDSimprocImpl : Simp.Simproc :=
  LeanQbe.T.BvBitCore.bvLitGetLsbDSimprocCore LeanQbe.T.BvBitCore.c0GrindCoreLemmas true

private initialize wnfBitSimpKitRef :
    IO.Ref (Option LeanQbe.T.BvBitCore.SimpKitEntry) ← IO.mkRef none

private def unwrapBvEqOrNe? (ty : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  let check (isNe : Bool) (α a b : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
    let αR ← if α.isAppOfArity ``BitVec 1 then pure α else (·.consumeMData) <$> whnfR α
    return if αR.isAppOfArity ``BitVec 1 then some (isNe, αR.appArg!, a, b) else none
  if let some (α, a, b) ← LeanQbe.T.BvBitCore.unwrapEq? ty then return ← check false α a b
  if let some (_, α, a, b) := neArgs? ty then return ← check true α a b
  if let some (_, α, a, b) := neArgs? (← whnfR ty).consumeMData then return ← check true α a b
  return none

private def hasAffineBvOp (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``Neg.neg ||
        n == ``HMul.hMul || n == ``HShiftLeft.hShiftLeft || n == ``BitVec.ofNat ||
        n == ``BitVec.ofInt || n == ``BitVec.setWidth || n == ``BitVec.zeroExtend ||
        n == ``BitVec.truncate || n == ``OfNat.ofNat
    | _ => false).isSome

private def tryFastPropBv? (mvarId : MVarId) (initGoal? : Option Meta.Grind.Goal := none) :
    MetaM Bool := mvarId.withContext do
  let some (isNe, wE, a, b) ← unwrapBvEqOrNe? (← mvarId.getType) | return false
  let some w := evalConstNat? wE | return false
  if w == 0 || w > 128 then return false
  if !isNe && a == b then
    mvarId.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) wE) a)
    return true
  if initGoal?.isNone && !hasAffineBvOp a && !hasAffineBvOp b then return false
  let saved ← Meta.saveState
  try
    let params ← mkEmptyGrindParams (wnfGrindConfig {})
    let res? ← Meta.Grind.GrindM.run (params := params) do
      let g ← match initGoal? with
        | some g => pure g
        | none => Meta.Grind.mkGoal (← mkFreshExprMVar (mkConst ``False)).mvarId!
      let evalN : Expr → Meta.Grind.GoalM (Option (Nat × Option Expr)) :=
        fun e => return (evalConstNat? e).map (·, none)
      return (← StateRefT'.run (FC.FastPropBv.fastBitVecEqGoal? evalN w a b) g).1
    if let some (isEq, pf) := res? then
      if isEq == !isNe then
        if ← isDefEq (← inferType pf) (← mvarId.getType) then mvarId.assign pf; return true
    saved.restore; return false
  catch _ => saved.restore; return false

private def simpTargetConsts (g : MVarId) (cs : Array Name) (maxSteps : Nat := 5000) :
    MetaM (Option MVarId) := g.withContext do
  let mut thms : SimpTheorems := {}
  for c in cs do thms ← thms.addConst c
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps })
    (simpTheorems := #[thms])
  return (← simpGoal g ctx #[] (simplifyTarget := true) (fvarIdsToSimp := #[])).1.map (·.2)

private def peelBvAddSharedBase (mvarId : MVarId) : MetaM (MVarId × Bool × Bool) := do
  let some (false, wE, lhs0, rhs0) ← mvarId.withContext (unwrapBvEqOrNe? (← mvarId.getType))
    | return (mvarId, false, false)
  let hasAdd (e : Expr) := (e.find? (·.isConstOf ``HAdd.hAdd)).isSome
  if !hasAdd lhs0 || !hasAdd rhs0 then return (mvarId, false, false)
  let mut cur := mvarId; let mut peeled := false
  if !(lhs0.isAppOfArity ``HAdd.hAdd 6 && rhs0.isAppOfArity ``HAdd.hAdd 6 &&
      lhs0.getArg! 4 == rhs0.getArg! 4) then
    match ← simpTargetConsts cur #[``BitVec.add_assoc, ``BitVec.add_zero, ``BitVec.zero_add] 2000
      with | none => return (cur, true, true) | some g1 => cur := g1
  for _ in [:8] do
    let step? ← cur.withContext do
      let some (false, _, lhs, rhs) ← unwrapBvEqOrNe? (← cur.getType) | return none
      if lhs == rhs then
        cur.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) wE) lhs)
        return some (cur, true)
      if lhs.isAppOfArity ``HAdd.hAdd 6 && rhs.isAppOfArity ``HAdd.hAdd 6 &&
          lhs.getArg! 4 == rhs.getArg! 4 then
        let (c1, a1, a2) := (lhs.getArg! 4, lhs.getArg! 5, rhs.getArg! 5)
        let subM ← mkFreshExprSyntheticOpaqueMVar (← mkEq a1 a2)
        let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.bv_add_cancel_left) wE c1 a1 a2 subM
        if ← isDefEq (← inferType pf) (← cur.getType) then
          cur.assign pf; return some (subM.mvarId!, false)
      return none
    match step? with
    | some (next, true) => return (next, true, true)
    | some (next, false) => cur := next; peeled := true
    | none => break
  return (cur, false, peeled)

private partial def toModularOfNat? (wE e : Expr) (fuel : Nat := 16) :
    MetaM (Option (Expr × Expr × Bool)) := do
  if fuel == 0 then return none
  let e0 := e.consumeMData; let bvTy := mkApp (mkConst ``BitVec) wE
  if e0.isAppOfArity ``BitVec.ofNat 2 && e0.getArg! 0 == wE then
    return some (e0.getArg! 1, mkApp2 (mkConst ``Eq.refl [Level.one]) bvTy e0, true)
  if e0.isAppOfArity ``OfNat.ofNat 3 && (e0.getArg! 2).isAppOf ``BitVec.instOfNat then
    let n := e0.getArg! 1; let ofN := mkApp2 (mkConst ``BitVec.ofNat) wE n
    if ← withDefault (isDefEq e0 ofN) then
      return some (n, mkApp2 (mkConst ``Eq.refl [Level.one]) bvTy ofN, true)
  if (e0.isAppOfArity ``BitVec.setWidth 3 || e0.isAppOfArity ``BitVec.zeroExtend 3 ||
      e0.isAppOfArity ``BitVec.truncate 3) && e0.getArg! 1 == wE then
    let (vE, x) := (e0.getArg! 0, e0.getArg! 2)
    let thm := if e0.isAppOfArity ``BitVec.setWidth 3 then ``LeanQbe.T.FC.Wnf.bv_setWidth_eq_ofNat
      else if e0.isAppOfArity ``BitVec.zeroExtend 3 then ``LeanQbe.T.FC.Wnf.bv_zeroExtend_eq_ofNat
      else ``LeanQbe.T.FC.Wnf.bv_truncate_eq_ofNat
    return some (mkApp2 (mkConst ``BitVec.toNat) vE x, mkApp3 (mkConst thm) vE wE x, true)
  if e0.isAppOfArity ``HAdd.hAdd 6 || e0.isAppOfArity ``HMul.hMul 6 then
    let isAdd := e0.isAppOfArity ``HAdd.hAdd 6
    let some (na, pa, _) ← toModularOfNat? wE (e0.getArg! 4) (fuel - 1) | return none
    let some (nb, pb, _) ← toModularOfNat? wE (e0.getArg! 5) (fuel - 1) | return none
    let nOp ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[na, nb]
    let pfFold := mkApp3 (mkConst (if isAdd then ``LeanQbe.T.FC.Wnf.bv_ofNat_add
      else ``LeanQbe.T.FC.Wnf.bv_ofNat_mul)) wE na nb
    return some (nOp, ← mkEqTrans (← mkCongr (← mkCongrArg e0.appFn!.appFn! pa) pb) pfFold, true)
  if e0.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let (sTy, a, s) := (e0.getArg! 1, e0.getArg! 4, e0.getArg! 5)
    let some (na, pa, _) ← toModularOfNat? wE a (fuel - 1) | return none
    let pfCongr ← mkCongrFun (← mkCongrArg e0.appFn!.appFn! pa) s
    if sTy.isConstOf ``Nat then
      return some (← mkAppM ``HMul.hMul #[← mkAppM ``HPow.hPow #[mkNatLit 2, s], na],
        ← mkEqTrans pfCongr (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.bv_ofNat_shl_nat) wE na s), true)
    let sTyR ← whnfR sTy
    if sTyR.isAppOfArity ``BitVec 1 then
      let wsE := sTyR.appArg!
      return some (← mkAppM ``HMul.hMul #[← mkAppM ``HPow.hPow
          #[mkNatLit 2, mkApp2 (mkConst ``BitVec.toNat) wsE s], na],
        ← mkEqTrans pfCongr
          (mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.bv_ofNat_shl_bv) wE wsE na s), true)
    return none
  let fn := e0.getAppFn
  if fn.isConstOf ``HSub.hSub || fn.isConstOf ``Neg.neg || fn.isConstOf ``HShiftRight.hShiftRight ||
      fn.isConstOf ``HAnd.hAnd || fn.isConstOf ``HOr.hOr || fn.isConstOf ``HXor.hXor ||
      fn.isConstOf ``Complement.complement || fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod
  then return none
  return some (mkApp2 (mkConst ``BitVec.toNat) wE e0,
    mkApp2 (mkConst ``LeanQbe.T.FC.Wnf.bv_ofNat_toNat_eq) wE e0, false)

private def tryCloseModularOfNatEq? (mvarId : MVarId) : MetaM Bool := do
  let saved ← Meta.saveState
  try
    let some (false, wE, lhs, rhs) ← mvarId.withContext (unwrapBvEqOrNe? (← mvarId.getType))
      | return false
    let (natA, pfA, natB, pfB) ← mvarId.withContext do
      let some (na, pa, hasA) ← toModularOfNat? wE lhs | failure
      let some (nb, pb, hasB) ← toModularOfNat? wE rhs | failure
      unless hasA || hasB do failure
      return (na, pa, nb, pb)
    let natM ← mvarId.withContext (mkFreshExprSyntheticOpaqueMVar (← mkEq natA natB))
    let hasUInt (e : Expr) := (e.find? fun t => match t with
      | .const n _ => n.getRoot == `UInt8 || n.getRoot == `UInt16 || n.getRoot == `UInt32 ||
          n.getRoot == `UInt64 || n.getRoot == `Int64
      | _ => false).isSome
    let natM' ← if hasUInt natA || hasUInt natB then
        simpTargetConsts natM.mvarId! #[``UInt8.toNat_ofBitVec, ``UInt16.toNat_ofBitVec,
          ``UInt32.toNat_ofBitVec, ``UInt64.toNat_ofBitVec, ``UInt8.toNat_toBitVec,
          ``UInt16.toNat_toBitVec, ``UInt32.toNat_toBitVec, ``UInt64.toNat_toBitVec,
          ``LeanQbe.T.FC.Wnf.int64_toUInt64_toNat]
      else pure (some natM.mvarId!)
    if let some gNat := natM' then
      if (← tryCloseOmegaMeta gNat).isSome then saved.restore; return false
    let pfNat ← instantiateMVars natM
    if pfNat.hasExprMVar || pfNat.hasSyntheticSorry then saved.restore; return false
    let pfTotal ← mvarId.withContext do
      mkEqTrans pfA (← mkEqTrans (← mkCongrArg (mkApp (mkConst ``BitVec.ofNat) wE) pfNat)
        (← mkEqSymm pfB))
    if ← mvarId.withContext (isDefEq (← inferType pfTotal) (← mvarId.getType)) then
      mvarId.assign pfTotal; return true
    saved.restore; return false
  catch _ => saved.restore; return false

private def runGrindSolveMeta (mvarId : MVarId) (cfg : Grind.Config) : MetaM Bool := do
  return (← Meta.Grind.main mvarId (← Meta.Grind.mkParams cfg #[])).failure?.isNone

private def tryCloseBvRing? (mvarId : MVarId) : MetaM Bool := do
  let some (false, _, lhs, rhs) ← mvarId.withContext (unwrapBvEqOrNe? (← mvarId.getType))
    | return false
  let hasSub (e : Expr) :=
    (e.find? fun t => t.isConstOf ``HSub.hSub || t.isConstOf ``Neg.neg).isSome
  if !hasSub lhs && !hasSub rhs then return false
  let saved ← Meta.saveState
  try
    let mut gPruned ← LeanQbe.T.BvBitCore.pruneHeavyGoalCore mvarId
    if (lhs.find? (·.isConstOf ``BitVec.ofNat)).isSome ||
        (rhs.find? (·.isConstOf ``BitVec.ofNat)).isSome then
      match ← simpTargetConsts gPruned #[``BitVec.ofNat_toNat] with
      | none => return true | some g' => gPruned := g'
    if (← runGrindSolveMeta gPruned (wnfGrindConfig {})) && (← mvarId.isAssigned) then return true
    saved.restore; return false
  catch _ => saved.restore; return false

private def hasNamedWrapBoundHyp (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl || d.userName.toString.startsWith "_" then continue
    if let some (_, b) := natLtArgs? (← instantiateMVars d.type).consumeMData then
      if (twoPowExp? b).any (· ≥ 8) then return true
  return false

/-- Tier-0 modular affine fast path (`FastPropBv`, shared base pointer `congrArg`, unconditional
modular `BitVec.ofNat` ring). Heavyweight `BitVec` ring fallback runs only after `omega`. -/
public def tryTier0BvAffine (mvarId : MVarId) (initGoal? : Option Meta.Grind.Goal := none)
    (eagerModular : Bool := true) : MetaM (MVarId × Bool) := do
  if ← tryFastPropBv? mvarId initGoal? then return (mvarId, true)
  let (m1, closed, peeled) ← peelBvAddSharedBase mvarId
  if closed then return (m1, true)
  let doMod ← if eagerModular || peeled then pure true else (! ·) <$> hasNamedWrapBoundHyp m1
  if doMod then
    if ← tryCloseModularOfNatEq? m1 then return (m1, true)
  return (m1, false)

/-- Tier-3 bit-extensional closer (`BvBitCoreTactics`) for `BitVec`/`UInt*` eq/ne & `getLsbD`. -/
public def tryCloseTier3BitExt (simprocName : Name) (mvarId : MVarId) : MetaM Bool := do
  let ty ← mvarId.withContext (instantiateMVars (← mvarId.getType))
  let isBitCand ← mvarId.withContext do
    if (ty.find? (·.isConstOf ``BitVec.getLsbD)).isSome then return true
    let α? ← match ← LeanQbe.T.BvBitCore.unwrapEq? ty with
      | some (α, _, _) => pure (some α) | none => pure ((neArgs? ty).map (·.2.1))
    let some α := α? | return false
    let αR ← whnfR α
    return αR.isAppOfArity ``BitVec 1 || (LeanQbe.T.BvBitCore.uintEqOfToBitVec? αR).isSome
  if !isBitCand then return false
  let saved ← Meta.saveState
  try
    let thms := LeanQbe.T.BvBitCore.c0GrindCoreLemmas
    let g ← LeanQbe.T.BvBitCore.pruneHeavyGoalCore mvarId
    let (gPrep, hyps) ← match ← LeanQbe.T.BvBitCore.prepBvNeGoal thms "_wnf_bit" g with
      | some r => pure r
      | none => match ← LeanQbe.T.BvBitCore.prepBitExtGoal thms "_wnf_bit" g with
        | some r => pure r
        | none => LeanQbe.T.BvBitCore.injectBitHypsCore thms "_wnf_bit" g
    let some gS ← LeanQbe.T.BvBitCore.runSimpKitGoal gPrep wnfBitSimpKitRef
      LeanQbe.T.BvBitCore.bitGetLsbDCommonConsts simprocName false 100000 hyps | return true
    if (← tryCloseOmegaMeta gS).isNone then return true
    if (← runGrindSolveMeta gS { hom := true }) && (← mvarId.isAssigned) then return true
    saved.restore; return false
  catch _ => saved.restore; return false

private def tryPostOmegaFallbacks (simprocName : Name) (g : MVarId) : MetaM Bool := do
  if ← tryCloseModularOfNatEq? g then return true
  if ← tryCloseBvRing? g then return true
  tryCloseTier3BitExt simprocName g

private def runWnfOmegaGoal (simprocName : Name) (mvarId : MVarId) (loc? : Option Location)
    (initGoal? : Option Meta.Grind.Goal := none) (eagerModular : Bool := false) :
    MetaM (Option (MVarId × Exception)) := do
  if let some loc := loc? then
    let mvarId' ← Sym.SymM.run do
      wnfAtLocationSym mvarId loc false (← mkLazyGrindTier2Factory true) true
    let (mvarId', closed0) ← tryTier0BvAffine mvarId' initGoal? eagerModular
    if closed0 then return none
    if let some err ← tryCloseOmegaMeta mvarId' then
      if ← tryPostOmegaFallbacks simprocName mvarId' then return none
      return some (mvarId', err)
    return none
  let (mvar0, closed0) ← tryTier0BvAffine mvarId initGoal? eagerModular
  if closed0 then return none
  let needsNorm := exprNeedsWnfNorm (← mvar0.withContext (instantiateMVars (← mvar0.getType)))
  let mut preErr? : Option Exception := none
  if !needsNorm then
    match ← tryCloseOmegaMeta mvar0 with | none => return none | some err => preErr? := some err
  let savedNorm ← Meta.saveState
  let fail? ← Sym.SymM.run do
    let tables ← mkWnfTheoremTables true true; let t2 ← mkLazyGrindTier2Factory true
    if let some firstErr := preErr? then return ← tryCloseWithPureHyps tables mvar0 t2 firstErr
    let mvarId1 ← wnfAtLocationSymWithTables tables mvar0 (.targets #[] true) false t2 true
    if let some firstErr ← tryCloseOmegaMeta mvarId1 then
      return ← tryCloseWithPureHyps tables mvarId1 t2 firstErr
    return none
  if let some (gFail, err) := fail? then
    let savedFail ← Meta.saveState
    savedNorm.restore
    if ← tryPostOmegaFallbacks simprocName mvar0 then return none
    savedFail.restore
    return some (gFail, err)
  return none

public def evalTacWnfOmegaImpl (simprocName : Name) : Tactic := fun stx => do
  let loc? := if stx[1].isNone then none else some (expandOptLocation stx[1])
  if let some (gFail, err) ← runWnfOmegaGoal simprocName (← getMainGoal) loc? none false then
    replaceMainGoal [gFail]; throw err
  replaceMainGoal []

public def evalGrindWnfImpl : GrindTactic := fun stx =>
  runGrindWnfCore (parseStrictFlag stx[1]) false (expandOptLocation stx[2])

public def evalGrindWnfNormImpl : GrindTactic := fun stx =>
  runGrindWnfCore false true (expandOptLocation stx[1])

public def evalGrindWnfOmegaImpl (simprocName : Name) : GrindTactic := fun stx => do
  let liftG {α : Type} := @Elab.Tactic.Grind.liftGrindM α
  let goal ← Elab.Tactic.Grind.getMainGoal
  let loc? := if stx[1].isNone then none else some (expandOptLocation stx[1])
  let saved ← saveState
  let fail? ← liftG (runWnfOmegaGoal simprocName goal.mvarId loc? (some goal) false)
  if let some (gFail, firstErr) := fail? then
    let g2 ← liftG do (← Meta.Grind.mkGoal gFail).internalizeAll
    if (← liftG (Meta.Grind.solve g2)).isSome then restoreState saved; throw firstErr
  Elab.Tactic.Grind.replaceMainGoal []

private partial def splitWnfBvGoals (g : MVarId) (depth : Nat := 16) : MetaM (List MVarId) := do
  if depth == 0 then return [g]
  let ty0 := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty0.isLet then
    let g' ← g.replaceTargetDefEq (ty0.letBody!.instantiate1 ty0.letValue!)
    return ← splitWnfBvGoals g' depth
  let g ← LeanQbe.T.BvBitCore.introNonNeBinders g
  let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty.isLet then
    let g' ← g.replaceTargetDefEq (ty.letBody!.instantiate1 ty.letValue!)
    return ← splitWnfBvGoals g' depth
  if ty.isAppOfArity ``And 2 then
    if let [g1, g2] ← g.apply (mkConst ``And.intro) then
      return (← splitWnfBvGoals g1 (depth - 1)) ++ (← splitWnfBvGoals g2 (depth - 1))
  if ty.isAppOfArity ``Iff 2 then
    if let [g1, g2] ← g.apply (mkConst ``Iff.intro) then
      return (← splitWnfBvGoals g1 (depth - 1)) ++ (← splitWnfBvGoals g2 (depth - 1))
  if let some (α, lhs, rhs) := ty.eq? then
    if α.isConstOf ``Bool && !rhs.isConstOf ``Bool.true && !rhs.isConstOf ``Bool.false &&
        !lhs.isConstOf ``Bool.true && !lhs.isConstOf ``Bool.false then
      let hasCmp (e : Expr) := (e.find? fun t => match t with
        | .const n _ => n == ``BitVec.ult || n == ``BitVec.ule || n == ``BitVec.slt ||
            n == ``BitVec.sle || n == ``decide || n == ``BEq.beq || n == ``bne
        | _ => false).isSome
      if hasCmp lhs || hasCmp rhs then
        if let [gIff] ← g.apply (mkConst ``LeanQbe.T.FC.Wnf.bool_eq_of_iff) then
          return ← splitWnfBvGoals gIff (depth - 1)
  return [g]

private def solveWnfBvLeaf (simprocName : Name) (g : MVarId) (loc? : Option Location)
    (initGoal? : Option Meta.Grind.Goal := none) : TacticM Unit := do
  for lg in ← LeanQbe.T.BvBitCore.splitFiniteLitOrs g do
    if let some (gFail, err) ← runWnfOmegaGoal simprocName lg loc? initGoal? true then
      let s ← saveState
      let okSplit ← try
          let some sgs ← splitTarget? gFail | failure
          for sg in sgs do
            if (← runWnfOmegaGoal simprocName sg loc? none true).isSome then failure
          pure true
        catch _ => s.restore; pure false
      if !okSplit then replaceMainGoal [gFail]; throw err

/-- Unified pure-kernel word, pointer-affine & bitfield solver (`wnf_bv`). -/
public def evalTacWnfBvImpl (simprocName : Name) : Tactic := fun stx => do
  let loc? := if stx[2].isNone then none else some (expandOptLocation stx[2])
  if !stx[1].isNone && !stx[1][1].getSepArgs.isEmpty then
    let thms ← Elab.Tactic.simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
    let ctx0 ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let r ← elabSimpArgs stx[1] ctx0 #[← Simp.getSimprocs] false .simp
    try discard <| simpLocation r.ctx r.simprocs none .wildcard catch _ => pure ()
  for sg in ← splitWnfBvGoals (← getMainGoal) do
    setGoals [sg]; solveWnfBvLeaf simprocName sg loc? none
  setGoals []

/-- `wnf_bv` in `sym =>` mode: shares the ambient E-graph for Tier-0 affine & `wnf_omega` V2. -/
public def evalGrindWnfBvImpl (simprocName : Name) : GrindTactic := fun stx => do
  let liftG {α : Type} := @Elab.Tactic.Grind.liftGrindM α
  let goal ← Elab.Tactic.Grind.getMainGoal
  let loc? := if stx[2].isNone then none else some (expandOptLocation stx[2])
  for sg in ← liftG (splitWnfBvGoals goal.mvarId) do
    for lg in ← liftG (LeanQbe.T.BvBitCore.splitFiniteLitOrs sg) do
      if let some (_, err) ← liftG (runWnfOmegaGoal simprocName lg loc? (some goal) true) then
        throw err
  Elab.Tactic.Grind.replaceMainGoal []

end FC.Wnf

end
