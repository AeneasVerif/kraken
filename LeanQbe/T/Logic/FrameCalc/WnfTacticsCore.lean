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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

public meta section

namespace FC.Wnf

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

/-! ## Public Structures -/

/-- Diagnostic record for a modular wrap that `wnf` could not discharge. -/
structure RetainedWrap where
  expr      : Expr
  missing   : Expr
  interval? : Option (Nat × Nat) := none
  limit?    : Option Nat := none
  hint      : String := ""
  rendered? : Option MessageData := none

instance instInhabitedRetainedWrap : Inhabited RetainedWrap :=
  ⟨{ expr := default, missing := default }⟩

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

structure NatInterval where
  lo    : Nat
  pfLo  : Expr
  hi?   : Option (Nat × Expr) := none

structure IntInterval where
  lo   : Int
  hi   : Int
  pfLo : Expr
  pfHi : Expr

end FC.Wnf

end

meta section

namespace FC.Wnf

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

initialize registerTraceClass `wnf

/-! ## Compact Monomorphic Helpers & Structural Loops -/

@[noinline] private def wnfPfx : Name := `LeanQbe.T.FC.Wnf
@[noinline] private def wnfN (s : String) : Name := .str wnfPfx s
@[noinline] private def wnfC (s : String) : Expr := mkConst (.str wnfPfx s)
@[noinline] private def mkNatE : Expr := mkConst ``Nat
@[noinline] private def mkIntE : Expr := mkConst ``Int
@[noinline] private def mkBvTy (w : Expr) : Expr := mkApp (mkConst ``BitVec) w
@[noinline] private def mkBvToNat (w x : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) w x
@[noinline] private def isNatTy (e : Expr) : Bool := e.isConstOf ``Nat
@[noinline] private def isIntTy (e : Expr) : Bool := e.isConstOf ``Int
@[noinline] private def isBvTy (e : Expr) : Bool := e.isAppOfArity ``BitVec 1
@[noinline] private def intToExpr (i : Int) : Expr := toExpr i
@[noinline] private def instExpr (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := instantiateMVarsCore (← getMCtx) e
  setMCtx mctx'; return e'
@[noinline] private def mvarType (g : MVarId) : MetaM Expr := do instExpr (← g.getType)
@[noinline] private def isAssignedMVar (g : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? g).isSome
@[noinline] private def assignMVar (g : MVarId) (val : Expr) : MetaM Unit :=
  modifyMCtx fun m => Lean.assignExp m g val
@[noinline] private def mkBoolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
@[noinline] private def mkEqRefl1 (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
@[noinline] private def mkNatEqRefl (e : Expr) : Expr := mkEqRefl1 mkNatE e
@[noinline] private def mkIntDecLe (a b : Expr) : Expr :=
  mkApp3 (wnfC "int_le_of_decide") a b mkBoolTrueRefl
@[noinline] private def mkApp7Ble (s : String) (a b c d e f g : Expr) : Expr :=
  (mkApp7 (wnfC s) a b c d e f g).app mkBoolTrueRefl
@[noinline] private def throwWnfMeta {α : Type} (msg : MessageData) : MetaM α := throwError msg
@[noinline] private def withSavedMetaBool (k : MetaM Bool) : MetaM Bool := do
  let saved ← Meta.saveState
  try if ← k then return true else saved.restore; return false
  catch _ => saved.restore; return false
private def foldArrGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) : Nat → β → β
  | 0, acc => acc
  | r + 1, acc => if h : i < xs.size then foldArrGo xs f (i + 1) r (f acc xs[i]) else acc
@[noinline] private def foldArr {α β : Type} (xs : Array α) (init : β) (f : β → α → β) : β :=
  foldArrGo xs f 0 xs.size init
private def findArrGo {α β : Type} (xs : Array α) (f : α → Option β) (i : Nat) : Nat → Option β
  | 0 => none
  | r + 1 =>
    if h : i < xs.size then
      match f xs[i] with | some v => some v | none => findArrGo xs f (i + 1) r
    else none
@[noinline] private def findArr? {α β : Type} (xs : Array α) (f : α → Option β) : Option β :=
  findArrGo xs f 0 xs.size
@[noinline] private def anyArr {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  (findArr? xs fun x => if p x then some () else none).isSome
private def foldArrMetaGo {α β : Type} (xs : Array α) (f : β → α → MetaM β) (i : Nat) :
    Nat → β → MetaM β
  | 0, acc => pure acc
  | r + 1, acc => do
    if h : i < xs.size then foldArrMetaGo xs f (i + 1) r (← f acc xs[i]) else pure acc
@[noinline] private def foldArrMeta {α β : Type} (xs : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β := foldArrMetaGo xs f 0 xs.size init
private def foldArrSymGo {α β : Type} (xs : Array α) (f : β → α → Sym.SymM β) (i : Nat) :
    Nat → β → Sym.SymM β
  | 0, acc => pure acc
  | r + 1, acc => do
    if h : i < xs.size then foldArrSymGo xs f (i + 1) r (← f acc xs[i]) else pure acc
@[noinline] private def foldArrSym {α β : Type} (xs : Array α) (init : β)
    (f : β → α → Sym.SymM β) : Sym.SymM β := foldArrSymGo xs f 0 xs.size init
private def foldLCtxNodeM {α : Type} (f : α → LocalDecl → MetaM α) :
    Nat → PersistentArrayNode (Option LocalDecl) → α → MetaM α
  | 0, _, acc => pure acc
  | fuel + 1, .node cs, acc => foldArrMeta cs acc fun a c => foldLCtxNodeM f fuel c a
  | _, .leaf vs, acc =>
    foldArrMeta vs acc fun a opt =>
      match opt with
      | some d => if d.isImplementationDetail || d.isAuxDecl then pure a else f a d
      | none => pure a
@[noinline] private def foldLCtxM {α : Type} (lctx : LocalContext) (init : α)
    (f : α → LocalDecl → MetaM α) : MetaM α := do
  let acc ← foldLCtxNodeM f 16 lctx.decls.root init
  foldLCtxNodeM f 1 (.leaf lctx.decls.tail) acc
private def anyArrMetaGo {α : Type} (xs : Array α) (p : α → MetaM Bool) (i : Nat) :
    Nat → MetaM Bool
  | 0 => pure false
  | r + 1 => do
    if h : i < xs.size then if ← p xs[i] then pure true else anyArrMetaGo xs p (i + 1) r
    else pure false

/-! ## Retained Wrap Diagnostics -/

/-- Render a single retained wrap inside the currently active local context. -/
public def formatRetainedWrap (w : RetainedWrap) : MetaM MessageData := do
  let mut msg := m!"\n  expression:    {w.expr}\n  missing bound: {w.missing}"
  if let (some (lo, hi), some lim) := (w.interval?, w.limit?) then
    msg := msg ++ m!"\n  interval:      [{lo}, {hi}] (need ≤ {lim})"
  if !w.hint.isEmpty then msg := msg ++ m!"\n  hint:          {w.hint}"
  addMessageContext msg

/-- Render retained wraps as a concise, actionable diagnostic message. -/
public def formatRetainedWraps (wraps : Array RetainedWrap) : MetaM MessageData := do
  let n := wraps.size
  let init := m!"wnf: {n} {if n == 1 then "wrap" else "wraps"} retained (interval discharge failed)"
  foldArrMeta wraps init fun msg w => do
    match w.rendered? with
    | some m => pure (msg ++ m)
    | none => pure (msg ++ (← formatRetainedWrap w))

/-! ## Ground `Nat` / `Int` / Pattern Recognizers -/

@[noinline] private def evalConstBvStep (evalNat : Expr → Option Nat)
    (evalBv : Nat → Expr → Option Nat) (w : Nat) (v : Expr) : Option Nat := do
  if w > 256 then failure
  let v := v.consumeMData; let fn := v.getAppFn; let args := v.getAppArgs
  let .const (.str (.str .anonymous p) s) _ := fn | failure
  let k := args.size
  if k == 2 && p == "BitVec" && s == "ofNat" || k == 3 && p == "OfNat" && s == "ofNat" then
    return (← evalNat args[1]!) % (2 ^ w)
  if k == 1 && p == "BitVec" && s == "allOnes" then return 2 ^ w - 1
  if k == 3 && p == "BitVec" &&
      (s == "signExtend" || s == "setWidth" || s == "zeroExtend" || s == "truncate") then
    let w1 ← evalNat args[0]!; let w2 ← evalNat args[1]!
    if w1 ≤ 128 && w2 == w then
      let a ← evalBv w1 args[2]!
      return if s == "signExtend" then ((BitVec.ofNat w1 a).signExtend w2).toNat else a % (2 ^ w)
    failure
  if k == 3 && p == "Complement" && s == "complement" then
    return (2 ^ w - 1) - (← evalBv w args[2]!)
  if k == 3 && p == "Neg" && s == "neg" then return (2 ^ w - (← evalBv w args[2]!)) % (2 ^ w)
  if k == 6 then
    let a ← evalBv w args[4]!; let b ← evalBv w args[5]!
    if p == "HAdd" && s == "hAdd" then return (a + b) % (2 ^ w)
    if p == "HSub" && s == "hSub" then return (2 ^ w - b + a) % (2 ^ w)
    if p == "HMul" && s == "hMul" then return (a * b) % (2 ^ w)
    if p == "HAnd" && s == "hAnd" then return a &&& b
    if p == "HOr" && s == "hOr" then return a ||| b
    if p == "HXor" && s == "hXor" then return a ^^^ b
  failure
private def evalConstBvGo (evalNat : Expr → Option Nat) : Nat → Nat → Expr → Option Nat
  | 0, _, _ => none
  | fuel + 1, w, v => evalConstBvStep evalNat (evalConstBvGo evalNat fuel) w v
private def evalConstUIntGo (evalNat : Expr → Option Nat) : Nat → Nat → Name → Expr → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, w, tyNm, u => do
    let u := u.consumeMData
    if u.isAppOfArity ``OfNat.ofNat 3 && (u.getArg! 0).isConstOf tyNm then
      return (← evalNat (u.getArg! 1)) % (2 ^ w)
    if u.isAppOfArity (tyNm ++ `ofNat) 1 then return (← evalNat u.appArg!) % (2 ^ w)
    if u.isAppOfArity ``Complement.complement 3 then
      return (2 ^ w - 1) - (← evalConstUIntGo evalNat fuel w tyNm (u.getArg! 2))
    if u.isAppOfArity ``Neg.neg 3 then
      return (2 ^ w - (← evalConstUIntGo evalNat fuel w tyNm (u.getArg! 2))) % (2 ^ w)
    failure
@[noinline] private def evalConstNatStep (recNat : Expr → Option Nat)
    (evalBv : Nat → Expr → Option Nat) (evalU : Nat → Name → Expr → Option Nat)
    (e : Expr) : Option Nat := do
  if let some n := e.nat? <|> e.rawNatLit? then return n
  let fn := e.getAppFn; let args := e.getAppArgs
  let .const (.str (.str .anonymous p) s) _ := fn | failure
  let k := args.size
  if k == 1 && p == "Nat" && s == "succ" then return (← recNat args[0]!) + 1
  if k == 2 && p == "BitVec" && s == "toNat" then return ← evalBv (← recNat args[0]!) args[1]!
  if k == 1 && s == "toNat" then
    if p == "UInt8" then return ← evalU 8 ``UInt8 args[0]!
    if p == "UInt16" then return ← evalU 16 ``UInt16 args[0]!
    if p == "UInt32" then return ← evalU 32 ``UInt32 args[0]!
    if p == "UInt64" then return ← evalU 64 ``UInt64 args[0]!
  if k == 6 && isNatTy args[0]! && isNatTy args[1]! && isNatTy args[2]! then
    let a ← recNat args[4]!; let b ← recNat args[5]!
    if p == "HAdd" && s == "hAdd" then return a + b
    if p == "HSub" && s == "hSub" then return a - b
    if p == "HMul" && s == "hMul" then return a * b
    if p == "HDiv" && s == "hDiv" then return a / b
    if p == "HMod" && s == "hMod" then return a % b
    if p == "HPow" && s == "hPow" && b ≤ 256 then return a ^ b
    failure
  if k == 2 && p == "Nat" then
    let a ← recNat args[0]!; let b ← recNat args[1]!
    if s == "add" then return a + b
    if s == "sub" then return a - b
    if s == "mul" then return a * b
    if s == "div" then return a / b
    if s == "mod" then return a % b
    if s == "pow" && b ≤ 256 then return a ^ b
  failure
private def evalConstNatGo : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    evalConstNatStep (evalConstNatGo fuel) (evalConstBvGo (evalConstNatGo fuel) fuel)
      (evalConstUIntGo (evalConstNatGo fuel) fuel) e

/-- Evaluate a closed `Nat` arithmetic expression (literals, `+`, `-`, `*`, `/`, `%`, `^`). -/
public def evalConstNat? (e : Expr) : Option Nat := evalConstNatGo 256 e

/-- Evaluate a closed `BitVec w` literal expression to its `Nat` value `< 2 ^ w`. -/
public def evalConstBvVal? (w : Nat) (v : Expr) : Option Nat :=
  evalConstBvGo (evalConstNatGo 256) 256 w v

/-- Evaluate a closed `UInt{8,16,32,64}` literal expression to its `Nat` value. -/
public def evalConstUIntVal? (w : Nat) (tyNm : Name) (u : Expr) : Option Nat :=
  evalConstUIntGo (evalConstNatGo 256) 256 w tyNm u
private def evalConstIntGo : Nat → Expr → Option Int
  | 0, _ => none
  | fuel + 1, e => do
    if let some i := e.int? then return i
    if e.isAppOfArity ``Int.ofNat 1 then return Int.ofNat (← evalConstNat? e.appArg!)
    if e.isAppOfArity ``Neg.neg 3 && isIntTy (e.getArg! 0) then
      return -(← evalConstIntGo fuel (e.getArg! 2))
    if e.isAppOfArity ``HPow.hPow 6 && isIntTy (e.getArg! 0) &&
        isNatTy (e.getArg! 1) && isIntTy (e.getArg! 2) then
      let b ← evalConstIntGo fuel (e.getArg! 4); let k ← evalConstNat? (e.getArg! 5)
      if k ≤ 256 then return b ^ k
    failure

/-- Evaluate a closed `Int` literal/negation/power expression. -/
public def evalConstInt? (e : Expr) : Option Int := evalConstIntGo 256 e

/-- If `n = 2 ^ k - 1` with `1 ≤ k ≤ 128`, return `some k`. -/
public def maskExp? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let p := n + 1
    if p &&& (p - 1) == 0 then
      let k := p.log2
      if k ≥ 1 && k ≤ 128 && (2 ^ k) - 1 == n then some k else none
    else none

/-- If `n = 2 ^ w - 2 ^ k` with `1 ≤ k` and `k + 2 ≤ w ≤ 128`, return `some (w, k)`. -/
public def highMaskExp? (n : Nat) : Option (Nat × Nat) := do
  if n == 0 then failure
  let k := (n ^^^ (n - 1)).log2
  if k < 1 || k > 128 then failure
  let len ← maskExp? (n >>> k)
  let w := k + len
  if len ≥ 2 && w ≤ 128 && (2 ^ w - 2 ^ k == n) then return (w, k) else failure

/-- Recognize `UInt{8,16,32,64}` type, returning `(width, toNatFn, eqThm, neThm, ltThm, leThm,
neZeroThm)`. -/
@[noinline] private def uintTypeInfo? (ty : Expr) :
    Option (Nat × Name × Name × Name × Name × Name × Name) :=
  match ty with
  | .const (.str .anonymous s) _ =>
    let mk (w : Nat) (p u : String) :=
      some (w, .str (.str .anonymous p) "toNat", wnfN (u ++ "_eq_toNat"), wnfN (u ++ "_ne_toNat"),
        wnfN ("nat_" ++ u ++ "_lt_toNat"), wnfN ("nat_" ++ u ++ "_le_toNat"),
        wnfN ("nat_" ++ u ++ "_ne_zero_ge_one"))
    if s == "UInt8" then mk 8 "UInt8" "uint8"
    else if s == "UInt16" then mk 16 "UInt16" "uint16"
    else if s == "UInt32" then mk 32 "UInt32" "uint32"
    else if s == "UInt64" then mk 64 "UInt64" "uint64"
    else none
  | _ => none

/-- Recognize `2 ^ w` (returning `some w`) for concrete `w ≤ 256`. -/
public def twoPowExp? (e : Expr) : Option Nat := do
  if e.isAppOfArity ``HPow.hPow 6 && isNatTy (e.getArg! 0) then
    if evalConstNat? (e.getArg! 4) == some 2 then
      let w ← evalConstNat? (e.getArg! 5)
      if w ≤ 256 then return w
  if e.isAppOfArity ``Nat.pow 2 && evalConstNat? (e.getArg! 0) == some 2 then
    let w ← evalConstNat? (e.getArg! 1)
    if w ≤ 256 then return w
  failure

/-- Extract concrete width `w` from `BitVec w`. -/
public def bvWidth? (ty : Expr) : Option Nat := do
  if isBvTy ty then
    let w ← evalConstNat? ty.appArg!
    if w ≤ 256 then return w
  failure
@[noinline] private def tyBinArgs? (tyNm fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 6 && (e.getArg! 0).isConstOf tyNm &&
      (e.getArg! 1).isConstOf tyNm && (e.getArg! 2).isConstOf tyNm then
    some (e.getArg! 4, e.getArg! 5)
  else none
private def natBin2? (fnName rawName : Name) (e : Expr) : Option (Expr × Expr) :=
  match tyBinArgs? ``Nat fnName e with
  | some p => some p
  | none => if e.isAppOfArity rawName 2 then some (e.getArg! 0, e.getArg! 1) else none
private def natAddArgs? (e : Expr) := natBin2? ``HAdd.hAdd ``Nat.add e
private def natSubArgs? (e : Expr) := natBin2? ``HSub.hSub ``Nat.sub e
private def natMulArgs? (e : Expr) := natBin2? ``HMul.hMul ``Nat.mul e
private def natDivArgs? (e : Expr) := natBin2? ``HDiv.hDiv ``Nat.div e
private def natModArgs? (e : Expr) := natBin2? ``HMod.hMod ``Nat.mod e
private def natAndArgs? (e : Expr) := tyBinArgs? ``Nat ``HAnd.hAnd e
private def natOrArgs? (e : Expr) := natBin2? ``HOr.hOr ``Nat.lor e
private def natXorArgs? (e : Expr) := natBin2? ``HXor.hXor ``Nat.xor e
private def intBinArgs? (fnName : Name) (e : Expr) := tyBinArgs? ``Int fnName e
@[noinline] private def relArgs? (tyNm lo hi : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity lo 4 && (e.getArg! 0).isConstOf tyNm then some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity hi 4 && (e.getArg! 0).isConstOf tyNm then some (e.getArg! 3, e.getArg! 2)
  else none
private def natLeArgs? (e : Expr) := relArgs? ``Nat ``LE.le ``GE.ge e
private def natLtArgs? (e : Expr) := relArgs? ``Nat ``LT.lt ``GT.gt e
private def intLeArgs? (e : Expr) := relArgs? ``Int ``LE.le ``GE.ge e
private def intLtArgs? (e : Expr) := relArgs? ``Int ``LT.lt ``GT.gt e
@[noinline] private def bvRelArgs? (lo hi : Name) (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity lo 4 && isBvTy (e.getArg! 0) then
    some ((e.getArg! 0).appArg!, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity hi 4 && isBvTy (e.getArg! 0) then
    some ((e.getArg! 0).appArg!, e.getArg! 3, e.getArg! 2)
  else none
private def bvLtArgs? (e : Expr) := bvRelArgs? ``LT.lt ``GT.gt e
private def bvLeArgs? (e : Expr) := bvRelArgs? ``LE.le ``GE.ge e

/-! ## Context Interval Environment (Tier 1 Fast Path) -/

@[noinline] private def IntervalEnv.addUpper (env : IntervalEnv) (e : Expr) (hi : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.upper[e]? with
  | some (old, _) => if hi < old then { env with upper := env.upper.insert e (hi, pf) } else env
  | none => { env with upper := env.upper.insert e (hi, pf) }
@[noinline] private def IntervalEnv.addLower (env : IntervalEnv) (e : Expr) (lo : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.lower[e]? with
  | some (old, _) => if lo > old then { env with lower := env.lower.insert e (lo, pf) } else env
  | none => { env with lower := env.lower.insert e (lo, pf) }
@[noinline] private def IntervalEnv.ingestNatIneq (env : IntervalEnv) (a b pf : Expr)
    (strict : Bool) : IntervalEnv :=
  let env := { env with
    edges := env.edges.push { lhs := a, rhs := b, delta := if strict then 1 else 0, pf } }
  let env := match evalConstNat? b with
    | none => env
    | some nb =>
      if strict then
        if nb > 0 then
          let hi := nb - 1
          let pfPred := mkApp3 (wnfC "nat_le_pred_of_lt") a b pf
          let pfHi := if b == mkNatLit nb then pfPred
            else mkApp5 (wnfC "nat_le_of_le_of_ble")
              a (mkApp2 (mkConst ``Nat.sub) b (mkNatLit 1)) (mkNatLit hi) pfPred mkBoolTrueRefl
          env.addUpper a hi pfHi
        else env
      else
        let pfHi := if b == mkNatLit nb then pf
          else mkApp5 (wnfC "nat_le_of_le_of_ble") a b (mkNatLit nb) pf mkBoolTrueRefl
        env.addUpper a nb pfHi
  match evalConstNat? a with
  | none => env
  | some na =>
    if strict then
      let lo := na + 1
      let pfSucc := mkApp3 (wnfC "nat_succ_le_of_lt") a b pf
      let pfLo := if a == mkNatLit na then pfSucc
        else mkApp5 (wnfC "nat_ge_of_ge_of_ble")
          b (mkApp2 (mkConst ``Nat.add) a (mkNatLit 1)) (mkNatLit lo) pfSucc mkBoolTrueRefl
      env.addLower b lo pfLo
    else
      let pfLo := if a == mkNatLit na then pf
        else mkApp5 (wnfC "nat_ge_of_ge_of_ble") b a (mkNatLit na) pf mkBoolTrueRefl
      env.addLower b na pfLo
@[noinline] private def harvestHypStep
    (recH : IntervalEnv → Expr → Expr → MetaM IntervalEnv)
    (env : IntervalEnv) (ty pf : Expr) : MetaM IntervalEnv := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let p1 := ty.getArg! 0; let p2 := ty.getArg! 1
    let env ← recH env p1 (mkApp3 (mkConst ``And.left) p1 p2 pf)
    return ← recH env p2 (mkApp3 (mkConst ``And.right) p1 p2 pf)
  if let some (a, b) := natLeArgs? ty then return env.ingestNatIneq a b pf false
  if let some (a, b) := natLtArgs? ty then return env.ingestNatIneq a b pf true
  if let some (w, x, y) := bvLtArgs? ty then
    return env.ingestNatIneq (mkBvToNat w x) (mkBvToNat w y)
      (mkApp4 (wnfC "nat_bv_lt_toNat") w x y pf) true
  if let some (w, x, y) := bvLeArgs? ty then
    return env.ingestNatIneq (mkBvToNat w x) (mkBvToNat w y)
      (mkApp4 (wnfC "nat_bv_le_toNat") w x y pf) false
  let isLt := ty.isAppOfArity ``LT.lt 4; let isGt := ty.isAppOfArity ``GT.gt 4
  let isLe := ty.isAppOfArity ``LE.le 4; let isGe := ty.isAppOfArity ``GE.ge 4
  if isLt || isGt || isLe || isGe then
    if let some (_, toNatFn, _, _, ltThm, leThm, _) := uintTypeInfo? (ty.getArg! 0) then
      let strict := isLt || isGt
      let (x, y) := if isLt || isLe then (ty.getArg! 2, ty.getArg! 3)
        else (ty.getArg! 3, ty.getArg! 2)
      let c := mkConst toNatFn
      return env.ingestNatIneq (mkApp c x) (mkApp c y)
        (mkApp3 (mkConst (if strict then ltThm else leThm)) x y pf) strict
  if let some inner := ty.not? then
    if let some (a, b) := natLeArgs? inner then
      return env.ingestNatIneq b a (mkApp3 (wnfC "nat_lt_of_not_le") b a pf) true
    if let some (a, b) := natLtArgs? inner then
      return env.ingestNatIneq b a (mkApp3 (wnfC "nat_le_of_not_lt") b a pf) false
    if let some (α, a, b) := inner.eq? then
      if isNatTy α && evalConstNat? b == some 0 then
        return env.addLower a 1 (mkApp2 (wnfC "nat_ne_zero_ge_one") a pf)
      if isBvTy α && evalConstNat? (mkBvToNat α.appArg! b) == some 0 then
        let w := α.appArg!
        if ← withNewMCtxDepth (isDefEq b (mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit 0))) then
          return env.addLower (mkBvToNat w a) 1 (mkApp3 (wnfC "nat_bv_ne_zero_ge_one") w a pf)
      if let some (_, toNatFn, _, _, _, _, neZeroThm) := uintTypeInfo? α then
        if evalConstNat? (mkApp (mkConst toNatFn) b) == some 0 then
          let zeroU ← mkNumeral α 0
          if ← withNewMCtxDepth (isDefEq b zeroU) then
            return env.addLower (mkApp (mkConst toNatFn) a) 1 (mkApp2 (mkConst neZeroThm) a pf)
  if let some (α, a, b) := ty.eq? then
    if isNatTy α then
      let env := env.ingestNatIneq a b (mkApp3 (wnfC "nat_le_of_eq") a b pf) false
      return env.ingestNatIneq b a (mkApp3 (wnfC "nat_ge_of_eq") a b pf) false
  return env
private def harvestHypGo : Nat → IntervalEnv → Expr → Expr → MetaM IntervalEnv
  | 0, env, _, _ => pure env
  | fuel + 1, env, ty, pf => harvestHypStep (harvestHypGo fuel) env ty pf
@[noinline] private def wordToNatUpper? (t : Expr) : Option (Nat × Expr) :=
  if t.isAppOfArity ``BitVec.toNat 2 then
    match evalConstNat? (t.getArg! 0) with
    | some w =>
      if w ≤ 256 then
        let hi := 2 ^ w - 1
        some (hi, mkApp4 (wnfC "nat_bv_toNat_le_const")
          (t.getArg! 0) (mkNatLit hi) (t.getArg! 1) mkBoolTrueRefl)
      else none
    | none => none
  else if t.isAppOfArity ``UInt8.toNat 1 then
    some (255, mkApp (wnfC "nat_uint8_toNat_le") t.appArg!)
  else if t.isAppOfArity ``UInt16.toNat 1 then
    some (65535, mkApp (wnfC "nat_uint16_toNat_le") t.appArg!)
  else if t.isAppOfArity ``UInt32.toNat 1 then
    some (4294967295, mkApp (wnfC "nat_uint32_toNat_le") t.appArg!)
  else if t.isAppOfArity ``UInt64.toNat 1 then
    some (18446744073709551615, mkApp (wnfC "nat_uint64_toNat_le") t.appArg!)
  else if t.isAppOfArity ``Bool.toNat 1 then some (1, mkApp (wnfC "nat_bool_toNat_le") t.appArg!)
  else none
@[noinline] private def seedEnvBitVecBound (env : IntervalEnv) (term : Expr) : IntervalEnv :=
  let t := term.consumeMData
  if env.upper[t]?.isSome then env
  else match wordToNatUpper? t with
    | some (hi, pfHi) => env.addUpper t hi pfHi
    | none => env
private def propagateEdgeStep (st : IntervalEnv × Bool) (e : RelEdge) : IntervalEnv × Bool :=
  let (env, changed) := st
  let (env, changed) := match env.upper[e.rhs]? with
    | some (hiR, pfR) =>
      if e.delta == 0 then
        if (env.upper[e.lhs]?.map Prod.fst).all (hiR < ·) then
          (env.addUpper e.lhs hiR
            (mkApp5 (mkConst ``Nat.le_trans) e.lhs e.rhs (mkNatLit hiR) e.pf pfR), true)
        else (env, changed)
      else if hiR > 0 then
        let hiL := hiR - 1
        if (env.upper[e.lhs]?.map Prod.fst).all (hiL < ·) then
          let pfLt := mkApp5 (mkConst ``Nat.lt_of_lt_of_le) e.lhs e.rhs (mkNatLit hiR) e.pf pfR
          let pfPred := mkApp3 (wnfC "nat_le_pred_of_lt") e.lhs (mkNatLit hiR) pfLt
          let pf := mkApp5 (wnfC "nat_le_of_le_of_ble")
            e.lhs (mkApp2 (mkConst ``Nat.sub) (mkNatLit hiR) (mkNatLit 1))
            (mkNatLit hiL) pfPred mkBoolTrueRefl
          (env.addUpper e.lhs hiL pf, true)
        else (env, changed)
      else (env, changed)
    | none => (env, changed)
  match env.lower[e.lhs]? with
  | some (loL, pfL) =>
    if e.delta == 0 then
      if (env.lower[e.rhs]?.map Prod.fst).all (loL > ·) then
        (env.addLower e.rhs loL
          (mkApp5 (mkConst ``Nat.le_trans) (mkNatLit loL) e.lhs e.rhs pfL e.pf), true)
      else (env, changed)
    else
      let loR := loL + 1
      if (env.lower[e.rhs]?.map Prod.fst).all (loR > ·) then
        let pfLt := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit loL) e.lhs e.rhs pfL e.pf
        let pfSucc := mkApp3 (wnfC "nat_succ_le_of_lt") (mkNatLit loL) e.rhs pfLt
        let pf := mkApp5 (wnfC "nat_ge_of_ge_of_ble")
          e.rhs (mkApp2 (mkConst ``Nat.add) (mkNatLit loL) (mkNatLit 1))
          (mkNatLit loR) pfSucc mkBoolTrueRefl
        (env.addLower e.rhs loR pf, true)
      else (env, changed)
  | none => (env, changed)
private def propagateEdges : Nat → IntervalEnv → IntervalEnv
  | 0, env => env
  | k + 1, env =>
    let (env', changed) := foldArr env.edges (env, false) propagateEdgeStep
    if changed then propagateEdges k env' else env'

/-- Build `IntervalEnv` from the current local context and propagate concrete bounds. -/
public def buildIntervalEnv : MetaM IntervalEnv := do
  let env ← foldLCtxM (← getLCtx) ({} : IntervalEnv) fun env decl => do
    let ty ← instExpr decl.type
    if ← isProp ty then harvestHypGo 8 env ty decl.toExpr else pure env
  let env := if env.edges.isEmpty then env else
    let env := foldArr env.edges env fun acc e =>
      seedEnvBitVecBound (seedEnvBitVecBound acc e.lhs) e.rhs
    env.lower.fold (fun acc k _ => seedEnvBitVecBound acc k) env
  return propagateEdges 4 env

/-! ## Structural Interval Arithmetic (`Nat` and `Int`) -/

@[noinline] private def tightenWithEnv (env : IntervalEnv) (e : Expr) (iv : NatInterval) :
    NatInterval :=
  let iv := match env.lower[e]? with
    | some (loC, pfLoC) => if loC > iv.lo then { iv with lo := loC, pfLo := pfLoC } else iv
    | none => iv
  match env.upper[e]? with
  | some (hiC, pfHiC) =>
    match iv.hi? with
    | some (hi, _) => if hiC < hi then { iv with hi? := some (hiC, pfHiC) } else iv
    | none => { iv with hi? := some (hiC, pfHiC) }
  | none => iv
@[noinline] private def combineMonoNatIv (env : IntervalEnv) (e a b zeroLo : Expr)
    (ia ib : NatInterval) (op : Nat → Nat → Nat) (geThm leThm : String) : NatInterval :=
  let lo := op ia.lo ib.lo
  let pfLo := if lo == 0 then zeroLo else
    mkApp7Ble geThm a b (mkNatLit ia.lo) (mkNatLit ib.lo) (mkNatLit lo) ia.pfLo ib.pfLo
  let hi? := match ia.hi?, ib.hi? with
    | some (ha, pfa), some (hb, pfb) =>
      let hi := op ha hb
      some (hi, mkApp7Ble leThm a b (mkNatLit ha) (mkNatLit hb) (mkNatLit hi) pfa pfb)
    | _, _ => none
  tightenWithEnv env e { lo, pfLo, hi? }
@[noinline] private def natIntervalStep
    (recIv : Expr → Bool → NatInterval) (env : IntervalEnv) (e : Expr)
    (extended : Bool) : NatInterval :=
  let e := e.consumeMData
  let zeroLo : Expr := mkApp (mkConst ``Nat.zero_le) e
  if let some n := evalConstNat? e then
    let nLit := mkNatLit n
    { lo := n, pfLo := mkApp3 (wnfC "nat_le_of_ble") nLit e mkBoolTrueRefl
      hi? := some (n, mkApp3 (wnfC "nat_le_of_ble") e nLit mkBoolTrueRefl) }
  else if let some hi := wordToNatUpper? e then
    tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some hi }
  else if let some (a, b) := natAddArgs? e then
    combineMonoNatIv env e a b zeroLo (recIv a extended) (recIv b extended)
      (· + ·) "nat_add_ge_const" "nat_add_le_const"
  else if let some (a, b) := natMulArgs? e then
    combineMonoNatIv env e a b zeroLo (recIv a extended) (recIv b extended)
      (· * ·) "nat_mul_ge_const" "nat_mul_le_const"
  else if let some (a, b) := natSubArgs? e then
    let ia := recIv a extended; let ib := recIv b extended
    let (lo, pfLo) := match ib.hi? with
      | some (hb, pfb) =>
        let lo := ia.lo - hb
        if lo == 0 then (0, zeroLo)
        else (lo, mkApp7Ble "nat_sub_ge_const" a b
          (mkNatLit ia.lo) (mkNatLit hb) (mkNatLit lo) ia.pfLo pfb)
      | none => (0, zeroLo)
    let hi? := ia.hi?.map fun (ha, pfa) =>
      let hi := ha - ib.lo
      (hi, mkApp7Ble "nat_sub_le_const" a b
        (mkNatLit ha) (mkNatLit ib.lo) (mkNatLit hi) pfa ib.pfLo)
    tightenWithEnv env e { lo, pfLo, hi? }
  else
    let fallback (_ : Unit) := tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := none }
    if let some (a, d) := natDivArgs? e then
      match evalConstNat? d with
      | some dv =>
        if dv > 0 then
          let ia := recIv a extended; let lo := ia.lo / dv
          let pfLo := if lo == 0 then zeroLo else
            mkApp6 (wnfC "nat_div_ge_const") a (mkNatLit ia.lo) d (mkNatLit lo)
              ia.pfLo mkBoolTrueRefl
          let hi? := ia.hi?.map fun (ha, pfa) =>
            let hi := ha / dv
            (hi, mkApp6 (wnfC "nat_div_le_const") a (mkNatLit ha) d (mkNatLit hi)
              pfa mkBoolTrueRefl)
          tightenWithEnv env e { lo, pfLo, hi? }
        else fallback ()
      | none => fallback ()
    else if let some (a, m) := natModArgs? e then
      match evalConstNat? m with
      | some mv =>
        if mv > 0 then
          let hi := mv - 1
          let pfHi := mkApp5 (wnfC "nat_mod_le_const") a m (mkNatLit hi)
            mkBoolTrueRefl mkBoolTrueRefl
          tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (hi, pfHi) }
        else fallback ()
      | none => fallback ()
    else if let some (a, b) := natAndArgs? e then
      if !extended then
        match evalConstNat? b with
        | some bv =>
          let pfHi := mkApp4 (wnfC "nat_and_le_right_const") a b (mkNatLit bv) mkBoolTrueRefl
          tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (bv, pfHi) }
        | none => fallback ()
      else
        let ia := recIv a true; let ib := recIv b true
        let mkAnd (thm : Name) (x : Expr) (hx : Nat) (px : Expr) :=
          (hx, mkApp5 (mkConst ``Nat.le_trans) e x (mkNatLit hx) (mkApp2 (mkConst thm) a b) px)
        let hi? := match ia.hi?, ib.hi? with
          | some (ha, pa), some (hb, pb) => some <|
            if ha ≤ hb then mkAnd ``Nat.and_le_left a ha pa else mkAnd ``Nat.and_le_right b hb pb
          | some (ha, pa), none => some (mkAnd ``Nat.and_le_left a ha pa)
          | none, some (hb, pb) => some (mkAnd ``Nat.and_le_right b hb pb)
          | none, none => none
        tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
    else if extended then
      match ((natOrArgs? e).map fun (a, b) => ("nat_or_le_pow2_const", a, b)) <|>
            ((natXorArgs? e).map fun (a, b) => ("nat_xor_le_pow2_const", a, b)) with
      | some (thmS, a, b) =>
        let ia := recIv a true; let ib := recIv b true
        let hi? := ia.hi?.bind fun (ha, pfa) => ib.hi?.bind fun (hb, pfb) =>
          let m := max ha hb; let k := if m == 0 then 0 else Nat.log2 m + 1
          if k ≤ 256 then
            let hi := 2 ^ k - 1
            let pf := mkApp4 (mkApp7 (wnfC thmS) a b
              (mkNatLit ha) (mkNatLit hb) (mkNatLit k) (mkNatLit hi) pfa)
              pfb mkBoolTrueRefl mkBoolTrueRefl mkBoolTrueRefl
            some (hi, pf)
          else none
        tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
      | none => fallback ()
    else fallback ()
private def natIntervalGo : Nat → IntervalEnv → Expr → Bool → NatInterval
  | 0, env, e, _ => tightenWithEnv env e { lo := 0, pfLo := mkApp (mkConst ``Nat.zero_le) e }
  | fuel + 1, env, e, extended => natIntervalStep (natIntervalGo fuel env) env e extended
private def natIntervalPure (env : IntervalEnv) (e : Expr) (extended : Bool := false) :
    NatInterval := natIntervalGo 512 env e extended

/-- Compute a sound certified `NatInterval` bottom-up from types, literals, and `env`. -/
public def natIntervalOf (env : IntervalEnv) (e : Expr) (extended : Bool := false) :
    MetaM NatInterval := pure (natIntervalPure env e extended)
private def collectToNatAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``UInt8.toNat 1 ||
      e.isAppOfArity ``UInt16.toNat 1 || e.isAppOfArity ``UInt32.toNat 1 ||
      e.isAppOfArity ``UInt64.toNat 1 then
    if acc.contains e then acc else acc.push e
  else match e with
  | .app f a => collectToNatAtoms a (collectToNatAtoms f acc)
  | _ => acc
private def mkWrapHintGo (env : IntervalEnv) (extended : Bool) (atoms : Array Expr) (i : Nat) :
    Nat → Array String → MetaM (Array String)
  | 0, parts => pure parts
  | r + 1, parts => do
    if h : i < atoms.size then
      let a := atoms[i]; let iv := natIntervalPure env a extended
      let aStr := (← ppExpr a).pretty
      let part := match iv.hi? with
        | some (hi, _) => s!"`{aStr}` is currently bounded to [{iv.lo}, {hi}]"
        | none => s!"`{aStr}` has no upper bound in context"
      mkWrapHintGo env extended atoms (i + 1) r (parts.push part)
    else pure parts
private def mkWrapHint (env : IntervalEnv) (t : Expr) (extended : Bool := false) :
    MetaM String := do
  let atoms := collectToNatAtoms t
  if atoms.isEmpty then
    return "add a linear bound hypothesis in context to eliminate this wrap"
  let parts ← mkWrapHintGo env extended atoms 0 (min 3 atoms.size) #[]
  if parts.size == 1 then return "tighten context bounds: " ++ parts[0]!
  return "tighten context bounds:\n                 " ++
    "\n                 ".intercalate parts.toList

/-- Try to prove `b ≤ a` via Tier 1 (direct edge in `env` or interval `hi(b) ≤ lo(a)`). -/
@[noinline] private def proveLeTier1? (env : IntervalEnv) (b a : Expr) (extended : Bool := false) :
    Option Expr :=
  if b == a then some (mkApp (mkConst ``Nat.le_refl) a)
  else match findArr? env.edges fun edge =>
      if edge.lhs == b && edge.rhs == a then
        some (if edge.delta == 0 then edge.pf else mkApp3 (mkConst ``Nat.le_of_lt) b a edge.pf)
      else none with
  | some pf => some pf
  | none =>
    let ib := natIntervalPure env b extended; let ia := natIntervalPure env a extended
    match ib.hi? with
    | some (hb, pfb) =>
      if hb ≤ ia.lo then
        some (mkApp7 (wnfC "nat_le_of_hi_le_lo")
          b a (mkNatLit hb) (mkNatLit ia.lo) pfb ia.pfLo mkBoolTrueRefl)
      else none
    | none => none
@[noinline] private def mkIntIntervalFromBounds (e pfLo0 pfHi0 : Expr) (lo hi : Int) :
    MetaM IntInterval := do
  let lo0 := (← inferType pfLo0).appFn!.appArg!
  let hi0 := (← inferType pfHi0).appArg!
  let loE := intToExpr lo; let hiE := intToExpr hi
  let pfLo := mkApp5 (mkConst ``Int.le_trans) loE lo0 e (mkIntDecLe loE lo0) pfLo0
  let pfHi := mkApp5 (mkConst ``Int.le_trans) e hi0 hiE pfHi0 (mkIntDecLe hi0 hiE)
  return { lo, hi, pfLo, pfHi }
@[noinline] private def mkIntIntervalFromPair (e h : Expr) (lo hi : Int) : MetaM IntInterval := do
  let ty ← inferType h
  let pLo := ty.getArg! 0; let pHi := ty.getArg! 1
  mkIntIntervalFromBounds e (mkApp3 (mkConst ``And.left) pLo pHi h)
    (mkApp3 (mkConst ``And.right) pLo pHi h) lo hi
@[noinline] private def intBinInterval (e a b : Expr) (ia ib : IntInterval)
    (thm : String) (lo hi : Int) : MetaM IntInterval :=
  let h := mkApp4 (mkApp6 (wnfC thm)
    a b (intToExpr ia.lo) (intToExpr ia.hi) (intToExpr ib.lo) (intToExpr ib.hi))
    ia.pfLo ia.pfHi ib.pfLo ib.pfHi
  mkIntIntervalFromPair e h lo hi
@[noinline] private def intIntervalStep (recInt : Expr → MetaM (Option IntInterval))
    (e : Expr) : MetaM (Option IntInterval) := do
  let e := e.consumeMData
  if let some v := evalConstInt? e then
    let vE := intToExpr v
    return some { lo := v, hi := v, pfLo := mkIntDecLe vE e, pfHi := mkIntDecLe e vE }
  if e.isAppOfArity ``BitVec.toInt 2 then
    if let some w := evalConstNat? (e.getArg! 0) then
      if w > 0 && w ≤ 256 then
        let hw := mkApp3 (wnfC "nat_lt_of_ble") (mkNatLit 0) (e.getArg! 0) mkBoolTrueRefl
        let pfLo0 := mkApp3 (wnfC "int_bv_toInt_lo") (e.getArg! 0) (e.getArg! 1) hw
        let pfHi0 := mkApp3 (wnfC "int_bv_toInt_hi") (e.getArg! 0) (e.getArg! 1) hw
        return some (← mkIntIntervalFromBounds e pfLo0 pfHi0 (-(2 ^ (w - 1))) ((2 ^ (w - 1)) - 1))
  if let some (a, b) := intBinArgs? ``HAdd.hAdd e then
    let some ia ← recInt a | return none
    let some ib ← recInt b | return none
    return some (← intBinInterval e a b ia ib "int_add_bounds" (ia.lo + ib.lo) (ia.hi + ib.hi))
  if let some (a, b) := intBinArgs? ``HSub.hSub e then
    let some ia ← recInt a | return none
    let some ib ← recInt b | return none
    return some (← intBinInterval e a b ia ib "int_sub_bounds" (ia.lo - ib.hi) (ia.hi - ib.lo))
  if e.isAppOfArity ``Neg.neg 3 && isIntTy (e.getArg! 0) then
    let a := e.getArg! 2
    let some ia ← recInt a | return none
    let h := mkApp5 (wnfC "int_neg_bounds") a (intToExpr ia.lo) (intToExpr ia.hi) ia.pfLo ia.pfHi
    return some (← mkIntIntervalFromPair e h (-ia.hi) (-ia.lo))
  if let some (a, b) := intBinArgs? ``HMul.hMul e then
    let some ia ← recInt a | return none
    let some ib ← recInt b | return none
    let p1 := ia.lo * ib.lo; let p2 := ia.lo * ib.hi
    let p3 := ia.hi * ib.lo; let p4 := ia.hi * ib.hi
    let lo := min (min p1 p2) (min p3 p4); let hi := max (max p1 p2) (max p3 p4)
    let h1 := mkApp8 (wnfC "int_mul_bounds")
      a b (intToExpr ia.lo) (intToExpr ia.hi) (intToExpr ib.lo) (intToExpr ib.hi)
      (intToExpr lo) (intToExpr hi)
    let r := mkBoolTrueRefl
    let h := mkApp4 (mkApp4 (mkApp4 h1 ia.pfLo ia.pfHi ib.pfLo ib.pfHi) r r r r) r r r r
    let ty ← inferType h; let pLo := ty.getArg! 0; let pHi := ty.getArg! 1
    return some {
      lo, hi, pfLo := mkApp3 (mkConst ``And.left) pLo pHi h
      pfHi := mkApp3 (mkConst ``And.right) pLo pHi h
    }
  return none
private def intIntervalGo : Nat → Expr → MetaM (Option IntInterval)
  | 0, _ => return none
  | fuel + 1, e => intIntervalStep (intIntervalGo fuel) e

/-- Compute a sound certified `IntInterval` for a signed `Int` expression `e`. -/
public def intIntervalOf? (e : Expr) : MetaM (Option IntInterval) := intIntervalGo 256 e

/-! ## Minimal Targeted Simprocs (N3, N5, Canonical Scaling & Masks) -/

@[noinline] private def isNonAtomWordHead (n : Name) : Bool :=
  match n with
  | .str (.str .anonymous p) s =>
    (p == "HAdd" && s == "hAdd") || (p == "HSub" && s == "hSub") ||
    (p == "HMul" && s == "hMul") || (p == "HDiv" && s == "hDiv") ||
    (p == "HMod" && s == "hMod") || (p == "Neg" && s == "neg") ||
    (p == "HShiftLeft" && s == "hShiftLeft") || (p == "HShiftRight" && s == "hShiftRight") ||
    (p == "BitVec" && (s == "setWidth" || s == "signExtend" || s == "zeroExtend" ||
      s == "ofBool")) ||
    (p == "UInt8" && (s == "toUInt16" || s == "toUInt32" || s == "toUInt64")) ||
    (p == "UInt16" && (s == "toUInt8" || s == "toUInt32" || s == "toUInt64" ||
      s == "ofBitVec" || s == "toBitVec")) ||
    (p == "UInt32" && (s == "toUInt8" || s == "toUInt16" || s == "toUInt64" ||
      s == "ofBitVec" || s == "toBitVec")) ||
    (p == "UInt64" && (s == "toUInt8" || s == "toUInt16" || s == "toUInt32" ||
      s == "ofBitVec" || s == "toBitVec"))
  | _ => false
private def isWordAtomOrLitGo : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.isFVar || e.isMVar || e.isConst then true
    else if e.isAppOfArity ``OfNat.ofNat 3 then true
    else if e.isAppOfArity ``BitVec.ofNat 2 then (evalConstNat? (e.getArg! 1)).isSome
    else if e.isAppOfArity ``BitVec.ofInt 2 then (evalConstInt? (e.getArg! 1)).isSome
    else if (e.isAppOfArity ``UInt8.ofNat 1 || e.isAppOfArity ``UInt16.ofNat 1 ||
        e.isAppOfArity ``UInt32.ofNat 1 || e.isAppOfArity ``UInt64.ofNat 1) then
      (evalConstNat? e.appArg!).isSome
    else
      match e.getAppFn with
      | .const fnNm _ =>
        if isNonAtomWordHead fnNm then false
        else if fnNm == ``HOr.hOr && e.getAppNumArgs == 6 then
          isWordAtomOrLitGo fuel (e.getArg! 4) && isWordAtomOrLitGo fuel (e.getArg! 5)
        else if fnNm == ``HAnd.hAnd && e.getAppNumArgs == 6 then
          let α := e.getArg! 0; let rhs := e.getArg! 5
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
      | _ => true
private def isWordAtomOrLit (e : Expr) : Bool := isWordAtomOrLitGo 256 e
@[noinline] private def stepDefEqRefl (e0 ty val : Expr) : Sym.SymM (Option Sym.Simp.Result) := do
  let vE ← Sym.share val
  if ← withDefault (isDefEq e0 vE) then return some (.step vE (mkEqRefl1 ty vE) (done := true))
  return none
@[noinline] private def wnfEvalGround (evalDoubleOfNat : Bool := false) : Sym.Simp.Simproc :=
  fun e => do
    let e0 := e.consumeMData
    if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
    if evalDoubleOfNat && e0.isAppOfArity ``OfNat.ofNat 3 && isNatTy (e0.getArg! 0) &&
        (e0.getArg! 1).isAppOfArity ``OfNat.ofNat 3 then
      if let some v := evalConstNat? (e0.getArg! 1) then
        if let some r ← stepDefEqRefl e0 mkNatE (mkNatLit v) then return r
    if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
        e0.isAppOfArity ``LE.le 4 || e0.isAppOfArity ``LT.lt 4 ||
        e0.isAppOfArity ``GE.ge 4 || e0.isAppOfArity ``GT.gt 4 then
      return .rfl
    if let some w := twoPowExp? e0 then if w > 8 then return .rfl
    if let some (a, _) := natSubArgs? e0 then if (twoPowExp? a).any (· > 8) then return .rfl
    if e0.isAppOfArity ``BitVec.toInt 2 then
      if let some w := evalConstNat? (e0.getArg! 0) then
        if w > 0 && w ≤ 128 then
          if let some v := evalConstBvVal? w (e0.getArg! 1) then
            if let some r ← stepDefEqRefl e0 mkIntE (intToExpr (BitVec.ofNat w v).toInt) then
              return r
    if e0.isAppOfArity ``BitVec.toNat 2 then
      let arg := (e0.getArg! 1).consumeMData
      if arg.isAppOfArity ``BitVec.signExtend 3 then
        if let some w1 := evalConstNat? (arg.getArg! 0) then
        if let some w2 := evalConstNat? (arg.getArg! 1) then
        if w1 ≤ 128 && w2 ≤ 128 then
          if let some k := evalConstNat? (mkBvToNat (mkNatLit w1) (arg.getArg! 2)) then
            let resE ← Sym.share (mkNatLit ((BitVec.ofNat w1 k).signExtend w2).toNat)
            return .step resE (mkNatEqRefl resE) (done := true)
    if e0.isAppOfArity ``NatCast.natCast 3 && isIntTy (e0.getArg! 0) then
      if let some v := evalConstNat? (e0.getArg! 2) then
        let zE ← Sym.share (mkIntLit (v : Int))
        if !Sym.isSameExpr e zE then
          if ← withDefault (isDefEq e0 zE) then return .step zE (mkEqRefl1 mkIntE zE) (done := true)
    if !e0.isRawNatLit && isNatTy (← inferType e0) then
      if let some v := evalConstNat? e0 then
        let vE ← Sym.share (mkNatLit v)
        if Sym.isSameExpr e vE then return .rfl
        return .step vE (mkNatEqRefl vE) (done := true)
    Sym.Simp.evalGround {} e0
@[noinline] private def wnfBvEq (atomEqs : Bool := false) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let resolveWordTy (α : Expr) : MetaM Expr := do
    if isBvTy α || (uintTypeInfo? α).isSome then return α
    if isNatTy α || isIntTy α || α.isConstOf ``Bool || α.isSort then return α
    whnfR α
  let stepFor (isNe : Bool) (α0 lhs rhs : Expr) : Sym.SymM Sym.Simp.Result := do
    let α ← resolveWordTy α0; let rel := if isNe then ``Ne else ``Eq
    if isBvTy α then
      if !atomEqs && (bvWidth? α).isNone then return .rfl
      let w := α.appArg!
      let lhsN ← Sym.share (mkBvToNat w lhs); let rhsN ← Sym.share (mkBvToNat w rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) mkNatE lhsN rhsN)
      return .step e' (mkApp3 (wnfC (if isNe then "bv_ne_toNat" else "bv_eq_toNat")) w lhs rhs)
    if let some (_, toNatFn, eqThm, neThm, _, _, _) := uintTypeInfo? α then
      let lhsN ← Sym.share (mkApp (mkConst toNatFn) lhs)
      let rhsN ← Sym.share (mkApp (mkConst toNatFn) rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) mkNatE lhsN rhsN)
      return .step e' (mkApp2 (mkConst (if isNe then neThm else eqThm)) lhs rhs)
    return .rfl
  if let some (α, lhs, rhs) := e0.eq? then
    if !α.isConstOf ``Bool && α.isAppOf `LeanQbe.T.Val then
      if (← whnfR α).isConstOf ``Bool then
        let e' ← Sym.share (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs rhs)
        return .step e' (mkEqRefl1 (mkSort Level.zero) e')
    if !atomEqs && isWordAtomOrLit lhs && isWordAtomOrLit rhs then return .rfl
    return ← stepFor false α lhs rhs
  if atomEqs && e0.isAppOfArity ``Ne 3 then
    return ← stepFor true (e0.getArg! 0) (e0.getArg! 1) (e0.getArg! 2)
  return .rfl
private def mkTwoPowN5 (k : Nat) : Sym.SymM Expr := do
  if k ≤ 8 then Sym.share (mkNatLit (2 ^ k))
  else
    let kLit ← Sym.share (mkNatLit k)
    Sym.share (← mkAppM ``HPow.hPow #[mkNatLit 2, kLit])
@[noinline] private def natTwoAdicDivStep (recD : Expr → Option (Nat × (Nat → Expr)))
    (e : Expr) : Option (Nat × (Nat → Expr)) := do
  let e0 := e.consumeMData
  if let some c := evalConstNat? e0 then
    if c == 0 then failure
    let k := (c ^^^ (c - 1)).log2
    if k ≥ 1 && k ≤ 128 && c % (2 ^ k) == 0 then
      return (k, fun k' => mkApp3 (wnfC "nat_mod_two_pow_const") e (mkNatLit k') mkBoolTrueRefl)
    failure
  if let some (a, b) := natMulArgs? e0 then
    if let some n := twoPowExp? a then
      if n ≥ 1 then
        return (n, fun k' =>
          mkApp4 (wnfC "nat_mod_two_pow_pow_mul") (mkNatLit n) b (mkNatLit k') mkBoolTrueRefl)
    if let some (ka, mkA) := recD a then
      return (ka, fun k' => mkApp4 (wnfC "nat_mod_two_pow_mul_left") a b (mkNatLit k') (mkA k'))
    if let some (kb, mkB) := recD b then
      return (kb, fun k' => mkApp4 (wnfC "nat_mod_two_pow_mul_right") a b (mkNatLit k') (mkB k'))
    failure
  if let some (a, r) := natSubArgs? e0 then
    if let some (a', d) := natModArgs? r.consumeMData then
      if a == a' then
        if let some (kd, mkD) := recD d then
          return (kd, fun k' => mkApp4 (wnfC "nat_mod_two_pow_sub_mod") a d (mkNatLit k') (mkD k'))
    failure
  if let some (a, b) := natAddArgs? e0 then
    let (ka, mkA) ← recD a; let (kb, mkB) ← recD b
    let km := min ka kb
    if km ≥ 1 then
      return (km, fun k' =>
        mkApp5 (wnfC "nat_mod_two_pow_add") a b (mkNatLit k') (mkA k') (mkB k'))
  failure
private def natTwoAdicDivGo : Nat → Expr → Option (Nat × (Nat → Expr))
  | 0, _ => none
  | fuel + 1, e => natTwoAdicDivStep (natTwoAdicDivGo fuel) e
private def natTwoAdicDiv? (e : Expr) : Option (Nat × (Nat → Expr)) := natTwoAdicDivGo 256 e
@[noinline] private def natDisjointOrStep? (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (a b : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  if let some (ka, mkA) := natTwoAdicDiv? a then
    if let some pfHb ← quietProveLt? b ka then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      return some (sum, mkApp5 (wnfC "nat_or_eq_add_of_mod_lt") (mkNatLit ka) a b (mkA ka) pfHb)
  if let some (kb, mkB) := natTwoAdicDiv? b then
    if let some pfHa ← quietProveLt? a kb then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      return some (sum, mkApp5 (wnfC "nat_or_eq_add_of_lt_mod") (mkNatLit kb) a b pfHa (mkB kb))
  return none
@[noinline] private def wnfCanonScaleAndMask
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (disjointOr : Bool := true) : Sym.Simp.Simproc := fun e => do
  if let some (a, m) := natAndArgs? e then
    if let some mv := evalConstNat? m then
      if let some k := maskExp? mv then
        let twoPow ← mkTwoPowN5 k
        let e' ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPow])
        return .step e' (mkApp4 (wnfC "nat_and_mask") a m (mkNatLit k) (mkNatEqRefl m))
      if disjointOr then
        if let some (w, k) := highMaskExp? mv then
          if let some pfHa ← quietProveLt? a w then
            let twoPowK ← mkTwoPowN5 k
            let modE ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPowK])
            let e' ← Sym.share (← mkAppM ``HSub.hSub #[a, modE])
            return .step e' (mkApp6 (wnfC "nat_and_high_mask")
              a m (mkNatLit w) (mkNatLit k) pfHa (mkNatEqRefl m))
  if disjointOr then
    if let some (a, b) := natOrArgs? e then
      if let some (e', pf) ← natDisjointOrStep? quietProveLt? a b then return .step e' pf
  if let some (a, b) := natMulArgs? e then
    if (evalConstNat? b).isSome && (evalConstNat? a).isNone then
      let e' ← Sym.share (← mkAppM ``HMul.hMul #[b, a])
      return .step e' (mkApp2 (wnfC "nat_mul_comm_const") a b)
    if let some c1 := evalConstNat? a then
      if let some (b1, b2) := natMulArgs? b then
        if let some c2 := evalConstNat? b1 then
          if (evalConstNat? b2).isNone then
            let prod ← Sym.share (mkNatLit (c1 * c2))
            let e' ← Sym.share (← mkAppM ``HMul.hMul #[prod, b2])
            return .step e' (mkApp3 (wnfC "nat_mul_assoc_const") a b1 b2)
  return .rfl
@[noinline] private def wnfWordDisjointOr (methodsRef : IO.Ref Sym.Simp.Methods)
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr)) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let splitWordOr? : Option (Expr × Expr × Expr) :=
    if e0.isAppOfArity ``BitVec.toNat 2 then
      let wE := e0.getArg! 0; let arg := (e0.getArg! 1).consumeMData
      if arg.isAppOfArity ``HOr.hOr 6 then
        let x := arg.getArg! 4; let y := arg.getArg! 5
        if isWordAtomOrLit x && isWordAtomOrLit y then none
        else some (mkBvToNat wE x, mkBvToNat wE y, mkApp3 (mkConst ``BitVec.toNat_or) wE x y)
      else none
    else
      let tryUInt (toNatFn orThm : Name) : Option (Expr × Expr × Expr) :=
        if e0.isAppOfArity toNatFn 1 then
          let arg := e0.appArg!.consumeMData
          if arg.isAppOfArity ``HOr.hOr 6 then
            let x := arg.getArg! 4; let y := arg.getArg! 5
            if isWordAtomOrLit x && isWordAtomOrLit y then none
            else some (mkApp (mkConst toNatFn) x, mkApp (mkConst toNatFn) y,
              mkApp2 (mkConst orThm) x y)
          else none
        else none
      tryUInt ``UInt16.toNat ``UInt16.toNat_or <|>
      tryUInt ``UInt32.toNat ``UInt32.toNat_or <|>
      tryUInt ``UInt64.toNat ``UInt64.toNat_or
  let some (lhs0, rhs0, pfOr) := splitWordOr? | return .rfl
  let methods ← methodsRef.get
  let lhsPre ← Sym.preprocessExpr lhs0; let rhsPre ← Sym.preprocessExpr rhs0
  let resL ← Sym.simp lhsPre methods; let resR ← Sym.simp rhsPre methods
  let (lhs', pfL) := match resL with
    | .rfl _ _ => (lhsPre, mkNatEqRefl lhsPre) | .step e' h _ _ => (e', h)
  let (rhs', pfR) := match resR with
    | .rfl _ _ => (rhsPre, mkNatEqRefl rhsPre) | .step e' h _ _ => (e', h)
  let some (sumE, pfDisj) ← natDisjointOrStep? quietProveLt? lhs' rhs' | return .rfl
  let orRaw ← mkAppM ``HOr.hOr #[lhsPre, rhsPre]; let orNorm ← mkAppM ``HOr.hOr #[lhs', rhs']
  let pfCongr ← mkCongr (← mkCongrArg (orRaw.appFn!.appFn!) pfL) pfR
  let pf1 := mkApp6 (mkConst ``Eq.trans [Level.one]) mkNatE e0 orRaw orNorm pfOr pfCongr
  let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) mkNatE e0 orNorm sumE pf1 pfDisj
  return .step sumE pfTotal

/-! ## Custom Interval + Bounded `SymM` `Grind` Discharger (`Sym.Simp.Discharger`) -/

/-- Restricted `Grind` config for Tier 2 bound discharge (congruence + ring + cutsat/lia; no
E-matching or case splits). -/
public def wnfGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0, branches := 0, splits := 0, splitIte := false, splitMatch := false,
    splitIndPred := false, splitImp := false, ext := false, funext := false, mbtc := false }
@[noinline] private def mkWnfDischargerOpt (env : IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr))
    (diagRefs? : Option (IO.Ref Expr × IO.Ref (Array RetainedWrap)))
    (extended : Bool := false) : Sym.Simp.Discharger := fun prop => do
  let failOrTier2 (mkW : Expr → MetaM RetainedWrap) : Sym.SymM Sym.Simp.DischargeResult := do
    if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
    if let some (curRedexRef, retainedRef) := diagRefs? then
      let redex ← curRedexRef.get; let w ← mkW redex
      retainedRef.modify fun arr => if arr.any (·.expr == redex) then arr else arr.push w
    return .failed (contextDependent := true)
  let prop ← Sym.instantiateMVarsS prop
  if let some (t, m) := natLtArgs? prop then
    if let some mv := evalConstNat? m then
      let iv := natIntervalPure env t extended
      if let some (hi, pfHi) := iv.hi? then
        if hi < mv then
          return .solved (mkApp5 (wnfC "nat_lt_of_le_of_ble")
            t (mkNatLit hi) m pfHi mkBoolTrueRefl) (contextDependent := true)
      return ← failOrTier2 fun redex => do
        return { expr := redex, missing := prop, interval? := iv.hi?.map fun (hi, _) => (iv.lo, hi)
                 limit? := some (mv - 1), hint := ← mkWrapHint env t extended }
  if let some (b, a) := natLeArgs? prop then
    if let some pf := proveLeTier1? env b a extended then
      return .solved pf (contextDependent := true)
    return ← failOrTier2 fun redex => do
      return { expr := redex, missing := prop
               hint := s!"cannot prove non-underflow `{← ppExpr b} ≤ {← ppExpr a}`" }
  if let some (loE, t) := intLeArgs? prop then
    if let some loV := evalConstInt? loE then
      if let some iv ← intIntervalOf? t then
        if loV ≤ iv.lo then
          let loIv := intToExpr iv.lo
          return .solved (mkApp5 (mkConst ``Int.le_trans) loE loIv t (mkIntDecLe loE loIv) iv.pfLo)
            (contextDependent := true)
      return ← failOrTier2 fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed lower bound `{← ppExpr prop}` to eliminate signed wrap" }
  if let some (t, hiE) := intLtArgs? prop then
    if let some hiV := evalConstInt? hiE then
      if let some iv ← intIntervalOf? t then
        if iv.hi < hiV then
          let hiIv := intToExpr iv.hi
          return .solved (mkApp5 (mkConst ``Int.lt_of_le_of_lt) t hiIv hiE iv.pfHi
            (mkApp3 (wnfC "int_lt_of_decide") hiIv hiE mkBoolTrueRefl)) (contextDependent := true)
      return ← failOrTier2 fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed upper bound `{← ppExpr prop}` to eliminate signed wrap" }
  if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
  return .failed (contextDependent := true)

public def mkWnfDischarger (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (curRedexRef : IO.Ref Expr) (retainedRef : IO.Ref (Array RetainedWrap))
    (extended : Bool := false) : Sym.Simp.Discharger :=
  mkWnfDischargerOpt env tier2 (some (curRedexRef, retainedRef)) extended
private structure WnfTheoremTables where
  coreThms   : Sym.Simp.Simproc
  wrapThms   : Sym.Simp.Theorems
  orWrapThms : Option Sym.Simp.Theorems
@[noinline] private def runSimprocsOr (ss : List Sym.Simp.Simproc) (e : Expr) :
    Sym.Simp.SimpM Sym.Simp.Result :=
  match ss with
  | [] => return .rfl
  | [s] => s e
  | s :: rest => (s <|> runSimprocsOr rest) e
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
@[noinline] private def mkWnfMethodsFromTables (tables : WnfTheoremTables) (env : IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef? : Option (IO.Ref (Array RetainedWrap)))
    (atomEqs : Bool := false) (disjointOr : Bool := true) : MetaM Sym.Simp.Methods := do
  let diagRefs? ← retainedRef?.mapM fun r => return (← IO.mkRef (mkConst ``True), r)
  let disch := mkWnfDischargerOpt env tier2 diagRefs? atomEqs
  let quietDisch := mkWnfDischargerOpt env tier2 none atomEqs
  let quietProveLt? (t : Expr) (k : Nat) : Sym.SymM (Option Expr) := do
    if k > 256 then return none
    let twoPowE ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
    let iv := natIntervalPure env t atomEqs
    if let some (hi, pfHi) := iv.hi? then
      if hi < 2 ^ k then
        return some (mkApp5 (wnfC "nat_lt_of_le_of_ble")
          t (mkNatLit hi) twoPowE pfHi mkBoolTrueRefl)
    tier2 (← mkAppM ``LT.lt #[t, twoPowE])
  let wrapProc : Sym.Simp.Simproc := match diagRefs? with
    | some (curRedexRef, _) => fun e => do curRedexRef.set e; tables.wrapThms.rewrite disch e
    | none => tables.wrapThms.rewrite disch
  let pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
  let common : List Sym.Simp.Simproc :=
    [wnfEvalGround atomEqs, wnfBvEq atomEqs, tables.coreThms,
     wnfCanonScaleAndMask quietProveLt? disjointOr, wrapProc]
  match disjointOr, tables.orWrapThms with
  | true, some orWrapThms =>
    let orWrapProc : Sym.Simp.Simproc := orWrapThms.rewrite quietDisch
    if atomEqs then return { pre, post := runSimprocsOr (common ++ [orWrapProc]) }
    let methodsRef ← IO.mkRef ({} : Sym.Simp.Methods)
    let methods : Sym.Simp.Methods :=
      { pre, post := runSimprocsOr
          (common ++ [orWrapProc, wnfWordDisjointOr methodsRef quietProveLt?]) }
    methodsRef.set methods; return methods
  | _, _ => return { pre, post := runSimprocsOr common }

public def mkWnfMethods (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef : IO.Ref (Array RetainedWrap)) (atomEqs : Bool := false) :
    MetaM Sym.Simp.Methods := do
  mkWnfMethodsFromTables (← mkWnfTheoremTables atomEqs true) env tier2
    (some retainedRef) atomEqs true
private def filterActiveWraps (e' : Expr) (wraps : Array RetainedWrap) : Array RetainedWrap :=
  foldArr wraps #[] fun acc w => if (e'.find? (· == w.expr)).isSome then acc.push w else acc

/-! ## Tier 2 Bounded `SymM` `Grind` Fallback -/

private def collectIntOfNatFacts (e : Expr) (acc : List Expr) : List Expr :=
  let acc := if e.isAppOfArity ``Int.ofNat 1 then
      let arg := e.appArg!.consumeMData
      let acc := mkApp (mkConst ``Int.ofNat_eq_natCast) arg :: acc
      if arg.isAppOfArity ``Int.natAbs 1 then
        mkApp (wnfC "int_ofNat_natAbs") arg.appArg! :: acc
      else acc
    else acc
  match e with
  | .app f a => collectIntOfNatFacts a (collectIntOfNatFacts f acc)
  | .lam _ d b _ | .forallE _ d b _ => collectIntOfNatFacts b (collectIntOfNatFacts d acc)
  | .letE _ t v b _ =>
    collectIntOfNatFacts b (collectIntOfNatFacts v (collectIntOfNatFacts t acc))
  | .proj _ _ b | .mdata _ b => collectIntOfNatFacts b acc
  | _ => acc
private def tryOmegaPropDisch? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instExpr prop
  if prop.hasExprMVar then return none
  let saved ← Meta.saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar prop; let origLCtx ← getLCtx
    let some g ← mvar.mvarId!.falseOrByContra | do
      let pf ← instExpr mvar
      return if pf.hasSyntheticSorry || pf.hasExprMVar then none else some pf
    g.withContext do
      let facts ← foldLCtxM (← getLCtx) ([] : List Expr) fun acc d => do
        let ty ← instExpr d.type
        if !(← isProp ty) || (origLCtx.contains d.fvarId &&
            ((← FC.isSpatialHyp ty) || ty.isForall)) then return acc
        let acc := d.toExpr :: acc
        if (ty.find? (·.isConstOf ``Int.ofNat)).isSome then return collectIntOfNatFacts ty acc
        return acc
      Elab.Tactic.Omega.omega facts.reverse g
    let pf ← instExpr mvar
    if pf.hasSyntheticSorry || pf.hasExprMVar then saved.restore; return none
    return some pf
  catch _ => saved.restore; return none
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
      let pf ← instExpr mvar
      return if pf.hasSyntheticSorry || pf.hasExprMVar then none else some pf
      : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    if res.isSome then return res
    if useOmegaInt && ((intLeArgs? prop).isSome || (intLtArgs? prop).isSome) then
      if ← foldLCtxM (← getLCtx) false (fun ok d =>
          if ok then pure true else pure (d.type.find? (·.isConstOf ``Int.natAbs)).isSome) then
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
  MVarId × Meta.Grind.Goal × Meta.Grind.State × Array (Expr × Option Expr)
private def mkGrindTier2Core (getEnv : Sym.SymM (Meta.Grind.MethodsRef × Meta.Grind.Context ×
    Meta.Grind.State)) (initGoal? : Option Meta.Grind.Goal := none)
    (useOmegaInt : Bool := false) : Sym.SymM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let cacheRef ← IO.mkRef (none : Option Tier2Cache)
  return fun curMVarId prop => do
    let (methods, ctx, st0) ← getEnv
    let rebuild : Sym.SymM Tier2Cache := do
      let (g', s') ← buildGrindGoalFor curMVarId methods ctx st0
      cacheRef.set (some (curMVarId, g', s', #[])); return (curMVarId, g', s', #[])
    let (_, goal, st, memo) ← match ← cacheRef.get with
      | some c => if c.1 == curMVarId then pure c else rebuild
      | none => match initGoal? with
        | some gInit =>
          if gInit.mvarId == curMVarId then
            let c := (curMVarId, gInit, st0, #[]); cacheRef.set (some c); pure c
          else rebuild
        | none => rebuild
    if let some cached := findArr? memo (fun p => if p.1 == prop then some p.2 else none) then
      return cached
    let res ← runBoundedGrindProve? goal prop methods ctx st useOmegaInt
    cacheRef.set (some (curMVarId, goal, st, memo.push (prop, res)))
    return res

/-- Lazily build an `MVarId`-keyed Tier 2 bounded `Grind` discharger inside `GrindM`. -/
public def mkGrindTier2Factory (initGoal? : Option Meta.Grind.Goal := none) :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let env := (← Meta.Grind.getMethodsRef, ← readThe Meta.Grind.Context, ← get)
  mkGrindTier2Core (pure env) initGoal? false

/-! ## Core Expression & Location Entry Points -/

@[noinline] private def wnfExprSymWithMethods (e : Expr) (methods : Sym.Simp.Methods)
    (retainedRef? : Option (IO.Ref (Array RetainedWrap))) :
    Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  if let some r := retainedRef? then r.set #[]
  let e0 ← instExpr e
  let res ← Sym.simp (← Sym.preprocessExpr e0) methods
  let (e', pf?) := match res with | .rfl _ _ => (e0, none) | .step e' h _ _ => (e', some h)
  let active ← match retainedRef? with
    | none => pure #[]
    | some r => foldArrMeta (filterActiveWraps e' (← r.get)) #[] fun acc w => do
        return acc.push { w with rendered? := some (← formatRetainedWrap w) }
  if !active.isEmpty then trace[wnf] "{← formatRetainedWraps active}"
  return (e', pf?, active)

/-- Normalize expression `e` in `SymM`, returning `(e', eqPf?, activeWraps)`. Preserves bitwise-OR
atoms when `atomEqs = false` (used by implicit `framecalc` index canonicalization). -/
public def wnfExprSym (e : Expr) (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (atomEqs : Bool := false) : Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  let retainedRef ← IO.mkRef (#[] : Array RetainedWrap)
  let tables ← mkWnfTheoremTables atomEqs atomEqs
  let methods ← mkWnfMethodsFromTables tables env tier2 (some retainedRef) atomEqs atomEqs
  wnfExprSymWithMethods e methods (some retainedRef)

/-- Normalize `e` in `GrindM`, reusing `egoal` for Tier 2 bounded `grind` and an optional
`IntervalEnv` (preserving bitwise-OR atoms during `framecalc.canonAddr` index focusing). -/
public def wnfExprOnSession (egoal : Meta.Grind.Goal) (e : Expr)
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
    cur.withContext do throwWnfMeta (← formatRetainedWraps allWraps)
  return cur

/-- Run `wnf` over a `Location` on `mvarId` inside `SymM`, caching `WnfTheoremTables` for the call
and refreshing `IntervalEnv` / `Sym.Simp.Methods` / `Grind.Goal` when `cur` advances. -/
public def wnfAtLocationSym (mvarId : MVarId) (loc : Location) (strict : Bool)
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
@[noinline] private def isWordConstName (n : Name) : Bool :=
  match n with
  | .str .anonymous s =>
    s == "UInt8" || s == "UInt16" || s == "UInt32" || s == "UInt64" || s == "Int64"
  | .str (.str .anonymous p) s =>
    ((p == "UInt8" || p == "UInt16" || p == "UInt32" || p == "UInt64" || p == "Bool") &&
      s == "toNat") ||
    (p == "Int64" && (s == "ofBitVec" || s == "toBitVec" || s == "toUInt64")) ||
    (p == "Int" && (s == "ofNat" || s == "negSucc" || s == "natAbs" || s == "bmod" ||
      s == "tdiv" || s == "tmod" || s == "toBytes" || s == "ofBytes")) ||
    (p == "HMod" && s == "hMod") || (p == "HDiv" && s == "hDiv") ||
    (p == "HShiftLeft" && s == "hShiftLeft") || (p == "HShiftRight" && s == "hShiftRight") ||
    (p == "HAnd" && s == "hAnd") || (p == "HOr" && s == "hOr") || (p == "HXor" && s == "hXor") ||
    (p == "Nat" && (s == "lor" || s == "xor"))
  | .str (.str (.str .anonymous a) b) c => a == "LeanQbe" && b == "T" && c == "Val"
  | _ => false
private def exprNeedsWnfNormGo : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2 then
      exprNeedsWnfNormGo fuel (e.getArg! 1)
    else if e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``Bool then
      (e.getArg! 1).isApp || (e.getArg! 2).isApp
    else if e.isAppOfArity ``HAppend.hAppend 6 && isBvTy (e.getArg! 0) then true
    else match e with
    | .const n _ => isWordConstName n || n.getRoot == `BitVec
    | .app f a => exprNeedsWnfNormGo fuel f || exprNeedsWnfNormGo fuel a
    | .lam _ d b _ | .forallE _ d b _ => exprNeedsWnfNormGo fuel d || exprNeedsWnfNormGo fuel b
    | .letE _ t v b _ =>
      exprNeedsWnfNormGo fuel t || exprNeedsWnfNormGo fuel v || exprNeedsWnfNormGo fuel b
    | .proj _ _ b => exprNeedsWnfNormGo fuel b
    | _ => false

public def exprNeedsWnfNorm (e : Expr) : Bool := exprNeedsWnfNormGo 1024 e

private def exprHasWordTerm (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => isWordConstName n || n.getRoot == `BitVec
    | _ => false).isSome
@[noinline] private def isWpHeadConst (fn : Expr) : Bool :=
  match fn with
  | .const (.str (.str (.str .anonymous a) b) s) _ =>
    a == "LeanQbe" && b == "T" && (s == "wp" || s == "wpRo" || s == "wpRoInd")
  | .const (.str (.str (.str (.str .anonymous a) b) p) s) _ =>
    a == "LeanQbe" && b == "T" &&
      ((p == "Expr" && s == "wp") ||
       (p == "Func" && (s == "wp" || s == "wpRo" || s == "wpRoInd")))
  | _ => false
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
  let ty := (← instExpr (← fid.getType)).cleanupAnnotations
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
    anyArrMetaGo xs (fun x => do FC.isSpatialHyp (← instExpr (← inferType x))) 0 xs.size
private def collectExprDataFVarsGo (lctx : LocalContext) :
    Nat → Expr → FVarIdSet → Array FVarId → MetaM (FVarIdSet × Array FVarId)
  | 0, _, seen, out => pure (seen, out)
  | fuel + 1, e, seen, out => do
    let e := e.consumeMData
    if !e.hasFVar then return (seen, out)
    match e with
    | .fvar fid =>
      if seen.contains fid then return (seen, out)
      let mut s := seen.insert fid; let mut o := out.push fid
      if let some d := lctx.find? fid then
        if !d.type.isSort then (s, o) ← collectExprDataFVarsGo lctx fuel d.type s o
        if let some v := d.value? then
          if !(← isProp d.type) then (s, o) ← collectExprDataFVarsGo lctx fuel v s o
      return (s, o)
    | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      let (s, o) ← collectExprDataFVarsGo lctx fuel f seen out
      collectExprDataFVarsGo lctx fuel a s o
    | .letE _ t v b _ =>
      let (s, o) ← collectExprDataFVarsGo lctx fuel t seen out
      let (s, o) ← collectExprDataFVarsGo lctx fuel v s o
      collectExprDataFVarsGo lctx fuel b s o
    | .proj _ _ b => collectExprDataFVarsGo lctx fuel b seen out
    | _ => return (seen, out)
private def collectExprDataFVars (lctx : LocalContext) (e : Expr) : MetaM (Array FVarId) :=
  (·.2) <$> collectExprDataFVarsGo lctx 1024 e {} #[]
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
private def isOmegaRelPropGo : Nat → Expr → MetaM Bool
  | 0, _ => pure false
  | fuel + 1, ty => do
    let ty := ty.consumeMData
    if ty.isConstOf ``False then return true
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
      return (← isOmegaRelPropGo fuel (ty.getArg! 0)) || (← isOmegaRelPropGo fuel (ty.getArg! 1))
    if let some inner := ty.not? then return ← isOmegaRelPropGo fuel inner
    if ty.isAppOfArity ``Exists 2 then
      return ← match (ty.getArg! 1).consumeMData with
        | .lam _ _ b _ => isOmegaRelPropGo fuel b | _ => pure true
    if let .forallE _ d b _ := ty then
      return !b.hasLooseBVars && ((← isOmegaRelPropGo fuel d) || (← isOmegaRelPropGo fuel b))
    if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 then return ← isOmegaEqTy (ty.getArg! 0)
    if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 ||
        ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``Dvd.dvd 4 then
      let α := (ty.getArg! 0).consumeMData
      return !(α.isAppOf ``BitVec || (uintTypeInfo? α).isSome)
    return false
private def isOmegaRelProp (ty : Expr) : MetaM Bool := isOmegaRelPropGo 256 ty
private def insertFVars (rel : FVarIdSet) (fvs : Array FVarId) : FVarIdSet :=
  foldArr fvs rel fun s fv => s.insert fv
private def closeRelPass {α : Type} (cands : Array (Array FVarId × α)) (i : Nat) :
    Nat → FVarIdSet → Array Bool → Bool → FVarIdSet × Array Bool × Bool
  | 0, rel, taken, ch => (rel, taken, ch)
  | r + 1, rel, taken, ch =>
    if h : i < cands.size then
      if !(taken.getD i false) && anyArr cands[i].1 rel.contains then
        closeRelPass cands (i + 1) r (insertFVars rel cands[i].1) (taken.set! i true) true
      else closeRelPass cands (i + 1) r rel taken ch
    else (rel, taken, ch)
private def closeRelLoop {α : Type} (cands : Array (Array FVarId × α)) :
    Nat → FVarIdSet → Array Bool → FVarIdSet × Array Bool
  | 0, rel, taken => (rel, taken)
  | k + 1, rel, taken =>
    let (rel', taken', ch) := closeRelPass cands 0 cands.size rel taken false
    if ch then closeRelLoop cands k rel' taken' else (rel', taken')
private def collectTaken {α : Type} (cands : Array (Array FVarId × α)) (taken : Array Bool)
    (i : Nat) : Nat → Array α → Array α
  | 0, out => out
  | r + 1, out =>
    if h : i < cands.size then
      collectTaken cands taken (i + 1) r (if taken.getD i false then out.push cands[i].2 else out)
    else out
@[noinline] private def closeRelFVars {α : Type} (init : FVarIdSet)
    (cands : Array (Array FVarId × α)) : Array α × FVarIdSet :=
  let (rel, taken) := closeRelLoop cands (cands.size + 1) init (Array.replicate cands.size false)
  (collectTaken cands taken 0 cands.size #[], rel)
private def neArgs? (e : Expr) : Option (List Level × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if let .app (.app (.app (.const ``Ne lvls) α) a) b := e then some (lvls, α, a, b)
  else e.not?.bind fun inner =>
    if let .app (.app (.app (.const ``Eq lvls) α) a) b := inner.consumeMData then
      some (lvls, α, a, b)
    else none
private def edgeToLe (x : RelEdge) : Expr :=
  if x.delta == 0 then x.pf else mkApp3 (mkConst ``Nat.le_of_lt) x.lhs x.rhs x.pf
private def proveEdge2Hop? (env : IntervalEnv) (a b : Expr) (strict : Bool) : Option Expr :=
  let h1 := findArr? env.edges fun e =>
    if e.lhs == a && e.rhs == b then
      if !strict then some (edgeToLe e) else if e.delta == 1 then some e.pf else none
    else none
  match h1 with
  | some pf => some pf
  | none =>
    if env.edges.size > 64 then none
    else findArr? env.edges fun e1 =>
      if e1.lhs != a then none
      else findArr? env.edges fun e2 =>
        if e2.lhs == e1.rhs && e2.rhs == b && (!strict || e1.delta == 1 || e2.delta == 1) then
          if !strict then
            some (mkApp5 (mkConst ``Nat.le_trans) a e1.rhs b (edgeToLe e1) (edgeToLe e2))
          else if e1.delta == 1 then
            some (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a e1.rhs b e1.pf (edgeToLe e2))
          else some (mkApp5 (mkConst ``Nat.lt_of_le_of_lt) a e1.rhs b e1.pf e2.pf)
        else none
@[noinline] private def proveLtTier1? (env : IntervalEnv) (a b : Expr) : Option Expr :=
  match proveEdge2Hop? env a b true with
  | some pf => some pf
  | none =>
    match (natIntervalPure env a true).hi? with
    | none => none
    | some (ha, pfa) =>
      let byConst := (evalConstNat? b).bind fun mb =>
        if ha < mb then
          some (mkApp5 (wnfC "nat_lt_of_le_of_ble") a (mkNatLit ha) b pfa mkBoolTrueRefl)
        else none
      match byConst with
      | some pf => some pf
      | none =>
        let ib := natIntervalPure env b true
        if ha < ib.lo then
          let pfLt := mkApp5 (wnfC "nat_lt_of_le_of_ble")
            a (mkNatLit ha) (mkNatLit ib.lo) pfa mkBoolTrueRefl
          some (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a (mkNatLit ib.lo) b pfLt ib.pfLo)
        else none
private structure Tier1HypIndex where
  exact  : Std.HashMap Expr Expr := {}
  symmNe : Array (Expr × Expr × Expr × Expr) := #[]
private def lookupSymmNe? (xs : Array (Expr × Expr × Expr × Expr)) (α a b : Expr) : Option Expr :=
  findArr? xs fun (α', a', b', pf) => if α' == α && a' == a && b' == b then some pf else none
private def buildTier1HypIndex : MetaM Tier1HypIndex := do
  foldLCtxM (← getLCtx) ({} : Tier1HypIndex) fun idx d => do
    let dty := (← instExpr d.type).consumeMData
    let exact := if idx.exact.contains dty then idx.exact else idx.exact.insert dty d.toExpr
    let symmNe := match neArgs? dty with
      | some (_, α, b, a) =>
        if (lookupSymmNe? idx.symmNe α a b).isSome then idx.symmNe
        else idx.symmNe.push (α, a, b, d.toExpr)
      | none => idx.symmNe
    return { exact, symmNe }
@[noinline] private def provePropTier1Step (getHypIdx : MetaM Tier1HypIndex)
    (getEnv : MetaM IntervalEnv) (recAnd? : Option (Expr → MetaM (Option Expr)))
    (prop : Expr) : MetaM (Option Expr) := do
  let prop := prop.consumeMData
  if prop.hasExprMVar then return none
  if prop.isConstOf ``True then return some (mkConst ``True.intro)
  if let .app (.app (.app (.const ``Eq lvls) α) a) b := prop then
    if a == b then return some (mkApp2 (mkConst ``Eq.refl lvls) α a)
  let neProp? := neArgs? prop
  let hypIdx ← getHypIdx
  if let some pf := hypIdx.exact[prop]? then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if let some hSymm := lookupSymmNe? hypIdx.symmNe α a b then
      return some (mkApp4 (mkConst ``Ne.symm lvls) α b a hSymm)
  if let some inner := prop.not? then
    if let some (a, b) := intLtArgs? inner then
      if let some pfLe := hypIdx.exact[← mkAppM ``LE.le #[b, a]]? then
        return some (← mkAppM ``Iff.mpr #[← mkAppM ``Int.not_lt #[a, b], pfLe])
    if let some (a, b) := natLtArgs? inner then
      if let some pfLe := hypIdx.exact[← mkAppM ``LE.le #[b, a]]? then
        return some (← mkAppM ``Iff.mpr #[← mkAppM ``Nat.not_lt #[a, b], pfLe])
  if let some recP := recAnd? then
    if prop.isAppOfArity ``And 2 then
      let p1 := prop.getArg! 0; let p2 := prop.getArg! 1
      if let some pf1 ← recP p1 then
        if let some pf2 ← recP p2 then
          return some (mkApp4 (mkConst ``And.intro) p1 p2 pf1 pf2)
  if let some (b, a) := natLeArgs? prop then
    let env ← getEnv
    if let some pf := proveLeTier1? env b a true then return some pf
    if let some pf := proveEdge2Hop? env b a false then return some pf
  if let some (a, b) := natLtArgs? prop then
    if let some pf := proveLtTier1? (← getEnv) a b then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if isNatTy α then
      let env ← getEnv
      if let some pf := proveLtTier1? env a b then return some (← mkAppM ``Nat.ne_of_lt #[pf])
      if let some pf := proveLtTier1? env b a then
        return some (mkApp4 (mkConst ``Ne.symm lvls) α b a (← mkAppM ``Nat.ne_of_lt #[pf]))
  return none
private def provePropTier1Go (getHypIdx : MetaM Tier1HypIndex)
    (getEnv : MetaM IntervalEnv) : Nat → Expr → MetaM (Option Expr)
  | 0, prop => provePropTier1Step getHypIdx getEnv none prop
  | f + 1, prop =>
    provePropTier1Step getHypIdx getEnv (some (provePropTier1Go getHypIdx getEnv f)) prop

/-- Close `mvarId` via Tier-1 (`rfl`, `assumption`, or interval proof) before `Omega.omega`. -/
public def tryCloseGoalTier1 (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let prop ← mvarType mvarId
  if prop.hasExprMVar then return false
  let idxRef ← IO.mkRef (none : Option Tier1HypIndex)
  let getHypIdx : MetaM Tier1HypIndex := do
    if let some idx ← idxRef.get then return idx
    let idx ← buildTier1HypIndex; idxRef.set (some idx); return idx
  let envRef ← IO.mkRef (none : Option IntervalEnv)
  let getEnv : MetaM IntervalEnv := do
    if let some env ← envRef.get then return env
    let env ← buildIntervalEnv; envRef.set (some env); return env
  if let some pf ← provePropTier1Go getHypIdx getEnv 8 prop then
    assignMVar mvarId pf; return true
  withReducibleAndInstances mvarId.assumptionCore
private def normPureDeclsRelGo (pureDecls : Array (Expr × Expr × Array FVarId))
    (relFVars? : Option FVarIdSet) (normOne : Expr → Expr → Sym.SymM (Option (Expr × Expr)))
    (i : Nat) :
    Nat → Array (Option (Expr × Expr)) → Array Nat → Array Hypothesis →
    Sym.SymM (Array (Option (Expr × Expr)) × Array Nat × Array Hypothesis)
  | 0, slots, skipped, relHyps => pure (slots, skipped, relHyps)
  | r + 1, slots, skipped, relHyps => do
    if h : i < pureDecls.size then
      let (hExpr, ty, fvs) := pureDecls[i]
      let inRel := match relFVars? with
        | some rel => fvs.isEmpty || anyArr fvs rel.contains
        | none => true
      if inRel then
        if let some pair ← normOne hExpr ty then
          let hyp : Hypothesis :=
            { userName := Name.mkSimple s!"_wnf_h{relHyps.size}", type := pair.1, value := pair.2 }
          normPureDeclsRelGo pureDecls relFVars? normOne (i + 1) r
            (slots.set! i (some pair)) skipped (relHyps.push hyp)
        else normPureDeclsRelGo pureDecls relFVars? normOne (i + 1) r slots skipped relHyps
      else normPureDeclsRelGo pureDecls relFVars? normOne (i + 1) r slots (skipped.push i) relHyps
    else pure (slots, skipped, relHyps)
private def mkWnfPureHypStages (tables : WnfTheoremTables) (mvarId : MVarId)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) :
    Sym.SymM (Array Hypothesis × Option (Sym.SymM (Option (Array Hypothesis)))) :=
  mvarId.withContext do
    let lctx ← getLCtx
    let (pureDecls, relCands) ← foldLCtxM lctx
        ((#[] : Array (Expr × Expr × Array FVarId)), (#[] : Array (Array FVarId × Unit)))
        fun (pds, rcs) d => do
          let ty ← instExpr d.type
          if !(← isProp ty) then return (pds, rcs)
          let needsNorm := exprNeedsWnfNorm ty
          let isRel ← if !needsNorm then isOmegaRelProp ty else pure false
          if (!needsNorm && !isRel) || (← FC.isSpatialHyp ty) || (← isWpOrJoinHyp ty) then
            return (pds, rcs)
          let fvs ← collectExprDataFVars lctx ty
          let rcs := rcs.push (fvs, ())
          return (if needsNorm then pds.push (d.toExpr, ty, fvs) else pds, rcs)
    if pureDecls.isEmpty then return (#[], none)
    let init ← collectExprDataFVars lctx (← mvarType mvarId)
    let relFVars? := if init.isEmpty then none else
      some (closeRelFVars (insertFVars {} init) relCands).2
    let env ← buildIntervalEnv
    let retainedRef? ← if ← isTracingEnabledFor `wnf then
        some <$> IO.mkRef (#[] : Array RetainedWrap)
      else pure none
    let methods ← mkWnfMethodsFromTables tables env (tier2For mvarId) retainedRef? true true
    let normOne (hExpr ty : Expr) : Sym.SymM (Option (Expr × Expr)) := do
      let (ty', pf?, _) ← wnfExprSymWithMethods ty methods retainedRef?
      return pf?.map fun hEq => (ty', mkApp4 (mkConst ``Eq.mp [Level.zero]) ty ty' hEq hExpr)
    let (slots, skippedIdx, relHyps) ← normPureDeclsRelGo pureDecls relFVars? normOne 0
      pureDecls.size (Array.replicate pureDecls.size none) #[] #[]
    if skippedIdx.isEmpty then return (relHyps, none)
    let mkAll : Sym.SymM (Option (Array Hypothesis)) := mvarId.withContext do
      let (slots2, addedNew) ← foldArrSym skippedIdx (slots, false) fun (sl, ch) idx => do
        let (hExpr, ty, _) := pureDecls[idx]!
        match ← normOne hExpr ty with
        | some pair => return (sl.set! idx (some pair), true)
        | none => return (sl, ch)
      if !addedNew then return none
      let allHyps := foldArr slots2 (#[] : Array Hypothesis) fun hs slot =>
        match slot with
        | some (ty', val) =>
          hs.push { userName := Name.mkSimple s!"_wnf_h{hs.size}", type := ty', value := val }
        | none => hs
      return some allHyps
    return (relHyps, some mkAll)
private structure OmegaBoundAcc where
  seen  : ExprSet := {}
  visit : ExprSet := {}
  extra : List Expr := []
  toNat : Array (Expr × Expr) := #[]
  toInt : Array (Expr × Expr) := #[]
@[noinline] private def visitOmegaExprStep (recV : Expr → OmegaBoundAcc → OmegaBoundAcc)
    (e : Expr) (acc : OmegaBoundAcc) : OmegaBoundAcc :=
  let e := e.consumeMData
  if acc.visit.contains e then acc
  else
    let acc := { acc with visit := acc.visit.insert e }
    let acc := if !e.hasLooseBVars && !acc.seen.contains e then
        let mkU (thm : Name) := some (mkApp (mkConst thm) e.appArg!)
        let pf? : Option Expr :=
          if e.isAppOfArity ``BitVec.toNat 2 then
            some (mkApp2 (mkConst ``BitVec.isLt) (e.getArg! 0) (e.getArg! 1))
          else if e.isAppOfArity ``BitVec.toInt 2 then
            some (mkApp2 (mkConst ``BitVec.le_two_mul_toInt) (e.getArg! 0) (e.getArg! 1))
          else if e.isAppOfArity ``Int.ofNat 1 &&
              !e.appArg!.isRawNatLit && e.appArg!.nat?.isNone then
            some (mkApp (mkConst ``Int.ofNat_eq_natCast) e.appArg!)
          else if e.isAppOfArity ``NatCast.natCast 3 && isIntTy (e.getArg! 0) then
            some (mkApp (wnfC "natCast_int_eq") (e.getArg! 2))
          else if e.isAppOfArity ``UInt8.toNat 1 then mkU ``UInt8.toNat_lt
          else if e.isAppOfArity ``UInt16.toNat 1 then mkU ``UInt16.toNat_lt
          else if e.isAppOfArity ``UInt32.toNat 1 then mkU ``UInt32.toNat_lt
          else if e.isAppOfArity ``UInt64.toNat 1 then mkU ``UInt64.toNat_lt
          else (natXorArgs? e).bind fun (a, b) =>
            if evalConstNat? b == some 1 then some (mkApp (wnfC "nat_xor_one_cases") a) else none
        match pf? with
        | none => acc
        | some pf =>
          let acc := { acc with seen := acc.seen.insert e, extra := pf :: acc.extra }
          if e.isAppOfArity ``BitVec.toNat 2 then
            { acc with toNat := acc.toNat.push (e.getArg! 0, e.getArg! 1) }
          else if e.isAppOfArity ``BitVec.toInt 2 then
            let (wE, xE) := (e.getArg! 0, e.getArg! 1)
            { acc with
              extra := mkApp2 (mkConst ``BitVec.two_mul_toInt_lt) wE xE :: acc.extra
              toInt := acc.toInt.push (wE, xE) }
          else if e.isAppOfArity ``Int.ofNat 1 then
            let arg := e.appArg!.consumeMData
            if arg.isAppOfArity ``Int.natAbs 1 then
              { acc with extra := mkApp (wnfC "int_ofNat_natAbs") arg.appArg! :: acc.extra }
            else acc
          else acc
      else acc
    match e with
    | .app f a => recV a (recV f acc)
    | .lam _ d b _ | .forallE _ d b _ => recV b (recV d acc)
    | .letE _ t v b _ => recV b (recV v (recV t acc))
    | .proj _ _ b => recV b acc
    | _ => acc
private def visitOmegaExprGo : Nat → Expr → OmegaBoundAcc → OmegaBoundAcc
  | 0, _, acc => acc
  | fuel + 1, e, acc => visitOmegaExprStep (visitOmegaExprGo fuel) e acc
@[noinline] private def collectOmegaBoundFacts (propTypes : Array Expr) : MetaM (List Expr) := do
  let acc := foldArr propTypes ({} : OmegaBoundAcc) fun a ty =>
    if exprHasWordTerm ty then visitOmegaExprGo 1024 ty a else a
  let extra := foldArr acc.toInt acc.extra fun ex (wE, xE) =>
    if anyArr acc.toNat (fun p => p.1 == wE && p.2 == xE) then
      mkApp2 (mkConst ``BitVec.toInt_eq_toNat_cond) wE xE :: ex
    else ex
  return extra
private def hasExistsSubpropGo : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    let ty := ty.consumeMData
    if ty.isAppOfArity ``Exists 2 then true
    else if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
      hasExistsSubpropGo fuel (ty.getArg! 0) || hasExistsSubpropGo fuel (ty.getArg! 1)
    else if let some inner := ty.not? then hasExistsSubpropGo fuel inner
    else if let .forallE _ d b _ := ty then
      !b.hasLooseBVars && (hasExistsSubpropGo fuel d || hasExistsSubpropGo fuel b)
    else false
private def hasBranchingExistsGo : Nat → Expr → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, ty, neg =>
    let ty := ty.consumeMData
    if let some inner := ty.not? then hasBranchingExistsGo fuel inner (!neg)
    else if !neg then
      if ty.isAppOfArity ``And 2 then
        hasBranchingExistsGo fuel (ty.getArg! 0) false ||
          hasBranchingExistsGo fuel (ty.getArg! 1) false
      else if ty.isAppOfArity ``Exists 2 then
        match (ty.getArg! 1).consumeMData with
        | .lam _ _ b _ => hasBranchingExistsGo fuel b false
        | _ => false
      else if ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
        hasExistsSubpropGo fuel (ty.getArg! 0) || hasExistsSubpropGo fuel (ty.getArg! 1)
      else if let .forallE _ d b _ := ty then
        !b.hasLooseBVars && (hasExistsSubpropGo fuel d || hasExistsSubpropGo fuel b)
      else false
    else
      if ty.isAppOfArity ``Or 2 then
        hasBranchingExistsGo fuel (ty.getArg! 0) true ||
          hasBranchingExistsGo fuel (ty.getArg! 1) true
      else if let .forallE _ d b _ := ty then
        !b.hasLooseBVars &&
          (hasBranchingExistsGo fuel d false || hasBranchingExistsGo fuel b true)
      else if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Iff 2 then
        hasExistsSubpropGo fuel (ty.getArg! 0) || hasExistsSubpropGo fuel (ty.getArg! 1)
      else false
private def hasBranchingExists (ty : Expr) : Bool := hasBranchingExistsGo 256 ty false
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
private structure OmegaScanState where
  allCoreFacts     : Array Expr := #[]
  allCorePropTypes : Array Expr := #[]
  allExtraFacts    : Array Expr := #[]
  allExtraPropTypes : Array Expr := #[]
  groundHyps       : Array (Expr × Expr) := #[]
  goalHyps         : Array (Expr × Expr) := #[]
  candHyps         : Array (Array FVarId × (Expr × Expr)) := #[]
  relSeed          : FVarIdSet := {}

/-- Close `mvarId` via Tier-1 fast-path, then FVar-relevance-filtered `Omega.omega`, with
full non-spatial `boundFacts ++ facts` fallback. -/
public def runOmegaWithBounds (mvarId : MVarId) : MetaM Unit := do
  if ← tryCloseGoalTier1 mvarId then return
  let (origLCtx, origTarget, initArr) ← mvarId.withContext do
    let lctx ← getLCtx; let tgt ← mvarType mvarId
    pure (lctx, tgt, ← collectExprDataFVars lctx tgt)
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let lctx ← getLCtx
    let st0 : OmegaScanState :=
      { allCorePropTypes := #[origTarget], relSeed := insertFVars {} initArr }
    let st ← foldLCtxM lctx st0 fun st d => do
      let ty ← instExpr d.type
      if !(← isProp ty) then return st
      let isGoalHyp := !origLCtx.contains d.fvarId
      if !isGoalHyp && (← isIgnoredOmegaHyp ty) then return st
      if !isGoalHyp && hasBranchingExists ty then
        return { st with
          allExtraFacts := st.allExtraFacts.push d.toExpr
          allExtraPropTypes := st.allExtraPropTypes.push ty }
      let st := { st with
        allCoreFacts := st.allCoreFacts.push d.toExpr
        allCorePropTypes := st.allCorePropTypes.push ty }
      if isGoalHyp then
        let fvs ← collectExprDataFVars lctx ty
        return { st with
          relSeed := insertFVars st.relSeed fvs
          goalHyps := st.goalHyps.push (d.toExpr, ty) }
      else if ← isOmegaRelProp ty then
        let fvs ← collectExprDataFVars lctx ty
        if fvs.isEmpty then return { st with groundHyps := st.groundHyps.push (d.toExpr, ty) }
        else return { st with candHyps := st.candHyps.push (fvs, (d.toExpr, ty)) }
      return st
    if !st.relSeed.isEmpty then
      let (relPicked, _) := closeRelFVars st.relSeed st.candHyps
      if st.groundHyps.size + relPicked.size + st.goalHyps.size < st.allCoreFacts.size then
        let addPair (acc : Array Expr × Array Expr) (p : Expr × Expr) :=
          (acc.1.push p.1, acc.2.push p.2)
        let (relFacts, relPropTypes) :=
          foldArr st.goalHyps
            (foldArr relPicked (foldArr st.groundHyps (#[], #[origTarget]) addPair) addPair)
            addPair
        let saved ← saveState
        try
          Elab.Tactic.Omega.omega ((← collectOmegaBoundFacts relPropTypes) ++ relFacts.toList) g
          return
        catch _ => saved.restore
    runOmegaSafe
      (collectOmegaBoundFacts st.allCorePropTypes) st.allCoreFacts.toList
      (collectOmegaBoundFacts (st.allCorePropTypes ++ st.allExtraPropTypes))
      st.allExtraFacts.toList g
private def runRawOmegaMeta (mvarId : MVarId) : MetaM Unit := do
  if ← withReducibleAndInstances mvarId.assumptionCore then return
  (recordExtraModUse (isMeta := false) `Init.Omega : CoreM Unit)
  let origLCtx ← mvarId.withContext getLCtx
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let (coreFacts, extraFacts) ←
      foldLCtxM (← getLCtx) ((#[] : Array Expr), (#[] : Array Expr)) fun (cf, ef) d => do
          let ty ← instExpr d.type
          if !(← isProp ty) then return (cf, ef)
          if origLCtx.contains d.fvarId then
            if ← isIgnoredOmegaHyp ty then return (cf, ef)
            if hasBranchingExists ty then return (cf, ef.push d.toExpr)
          return (cf.push d.toExpr, ef)
    runOmegaSafe (pure []) coreFacts.toList (pure []) extraFacts.toList g
private def tryCloseOmegaMeta (mvarId : MVarId) : MetaM (Option Exception) := do
  let saved ← Meta.saveState
  try
    runOmegaWithBounds mvarId
    unless ← isAssignedMVar mvarId do runRawOmegaMeta mvarId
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
    let m2' ← if exprNeedsWnfNorm (← m2.withContext (mvarType m2)) then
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
  let ty := (← instExpr ty).consumeMData
  let check (isNe : Bool) (α a b : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
    let αR ← if isBvTy α then pure α else (·.consumeMData) <$> whnfR α
    return if isBvTy αR then some (isNe, αR.appArg!, a, b) else none
  if let some (α, a, b) ← LeanQbe.T.BvBitCore.unwrapEq? ty then return ← check false α a b
  if let some (_, α, a, b) := neArgs? ty then return ← check true α a b
  if let some (_, α, a, b) := neArgs? (← whnfR ty).consumeMData then return ← check true α a b
  return none
@[noinline] private def hasAffineBvOp (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .const (.str (.str .anonymous p) s) _ =>
      (p == "HAdd" && s == "hAdd") || (p == "HSub" && s == "hSub") ||
      (p == "Neg" && s == "neg") || (p == "HMul" && s == "hMul") ||
      (p == "HShiftLeft" && s == "hShiftLeft") || (p == "OfNat" && s == "ofNat") ||
      (p == "BitVec" && (s == "ofNat" || s == "ofInt" || s == "setWidth" ||
        s == "zeroExtend" || s == "truncate"))
    | _ => false).isSome
private def tryFastPropBv? (mvarId : MVarId) (initGoal? : Option Meta.Grind.Goal := none) :
    MetaM Bool := mvarId.withContext do
  let some (isNe, wE, a, b) ← unwrapBvEqOrNe? (← mvarId.getType) | return false
  let some w := evalConstNat? wE | return false
  if w == 0 || w > 128 then return false
  if !isNe && a == b then assignMVar mvarId (mkEqRefl1 (mkBvTy wE) a); return true
  if initGoal?.isNone && !hasAffineBvOp a && !hasAffineBvOp b then return false
  withSavedMetaBool do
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
        if ← isDefEq (← inferType pf) (← mvarId.getType) then
          assignMVar mvarId pf; return true
    return false
@[noinline] private def simpTargetConsts (g : MVarId) (cs : Array Name)
    (maxSteps : Nat := 5000) : MetaM (Option MVarId) := g.withContext do
  let thms ← foldArrMeta cs ({} : SimpTheorems) fun t c => t.addConst c
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps })
    (simpTheorems := #[thms])
  return (← simpGoal g ctx #[] (simplifyTarget := true) (fvarIdsToSimp := #[])).1.map (·.2)
private def peelBvAddGo (wE : Expr) : Nat → MVarId → Bool → MetaM (MVarId × Bool × Bool)
  | 0, cur, peeled => pure (cur, false, peeled)
  | k + 1, cur, peeled => do
    let step? ← cur.withContext do
      let some (false, _, lhs, rhs) ← unwrapBvEqOrNe? (← cur.getType) | return none
      if lhs == rhs then
        assignMVar cur (mkEqRefl1 (mkBvTy wE) lhs); return some (cur, true)
      if lhs.isAppOfArity ``HAdd.hAdd 6 && rhs.isAppOfArity ``HAdd.hAdd 6 &&
          lhs.getArg! 4 == rhs.getArg! 4 then
        let (c1, a1, a2) := (lhs.getArg! 4, lhs.getArg! 5, rhs.getArg! 5)
        let subM ← mkFreshExprSyntheticOpaqueMVar (← mkEq a1 a2)
        let pf := mkApp5 (wnfC "bv_add_cancel_left") wE c1 a1 a2 subM
        if ← isDefEq (← inferType pf) (← cur.getType) then
          assignMVar cur pf; return some (subM.mvarId!, false)
      return none
    match step? with
    | some (next, true) => return (next, true, true)
    | some (next, false) => peelBvAddGo wE k next true
    | none => return (cur, false, peeled)
private def peelBvAddSharedBase (mvarId : MVarId) : MetaM (MVarId × Bool × Bool) := do
  let some (false, wE, lhs0, rhs0) ← mvarId.withContext (unwrapBvEqOrNe? (← mvarId.getType))
    | return (mvarId, false, false)
  let hasAdd (e : Expr) := (e.find? (·.isConstOf ``HAdd.hAdd)).isSome
  if !hasAdd lhs0 || !hasAdd rhs0 then return (mvarId, false, false)
  let cur ← if !(lhs0.isAppOfArity ``HAdd.hAdd 6 && rhs0.isAppOfArity ``HAdd.hAdd 6 &&
      lhs0.getArg! 4 == rhs0.getArg! 4) then
      match ← simpTargetConsts mvarId
        #[``BitVec.add_assoc, ``BitVec.add_zero, ``BitVec.zero_add] 2000
      with | none => return (mvarId, true, true) | some g1 => pure g1
    else pure mvarId
  peelBvAddGo wE 8 cur false
@[noinline] private def isNonModularBvHead (n : Name) : Bool :=
  match n with
  | .str (.str .anonymous p) s =>
    (p == "HSub" && s == "hSub") || (p == "Neg" && s == "neg") ||
    (p == "HShiftRight" && s == "hShiftRight") || (p == "HAnd" && s == "hAnd") ||
    (p == "HOr" && s == "hOr") || (p == "HXor" && s == "hXor") ||
    (p == "Complement" && s == "complement") || (p == "HDiv" && s == "hDiv") ||
    (p == "HMod" && s == "hMod")
  | _ => false
@[noinline] private def toModularOfNatStep
    (recMod : Expr → MetaM (Option (Expr × Expr × Bool)))
    (wE e : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let e0 := e.consumeMData; let bvTy := mkBvTy wE
  let fn := e0.getAppFn; let args := e0.getAppArgs; let k := args.size
  if let .const fnNm _ := fn then
    if isNonModularBvHead fnNm then return none
    if let .str (.str .anonymous p) s := fnNm then
      if k == 2 && p == "BitVec" && s == "ofNat" && args[0]! == wE then
        return some (args[1]!, mkEqRefl1 bvTy e0, true)
      if k == 3 && p == "OfNat" && s == "ofNat" && args[2]!.isAppOf ``BitVec.instOfNat then
        let n := args[1]!; let ofN := mkApp2 (mkConst ``BitVec.ofNat) wE n
        if ← withDefault (isDefEq e0 ofN) then return some (n, mkEqRefl1 bvTy ofN, true)
      if k == 3 && p == "BitVec" && args[1]! == wE &&
          (s == "setWidth" || s == "zeroExtend" || s == "truncate") then
        let thm := if s == "setWidth" then "bv_setWidth_eq_ofNat"
          else if s == "zeroExtend" then "bv_zeroExtend_eq_ofNat" else "bv_truncate_eq_ofNat"
        return some (mkBvToNat args[0]! args[2]!, mkApp3 (wnfC thm) args[0]! wE args[2]!, true)
      if k == 6 && ((p == "HAdd" && s == "hAdd") || (p == "HMul" && s == "hMul")) then
        let isAdd := p == "HAdd"
        let some (na, pa, _) ← recMod args[4]! | return none
        let some (nb, pb, _) ← recMod args[5]! | return none
        let nOp ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[na, nb]
        let pfFold := mkApp3 (wnfC (if isAdd then "bv_ofNat_add" else "bv_ofNat_mul")) wE na nb
        let pfEq ← mkEqTrans (← mkCongr (← mkCongrArg e0.appFn!.appFn! pa) pb) pfFold
        return some (nOp, pfEq, true)
      if k == 6 && p == "HShiftLeft" && s == "hShiftLeft" then
        let (sTy, a, sh) := (args[1]!, args[4]!, args[5]!)
        let some (na, pa, _) ← recMod a | return none
        let pfCongr ← mkCongrFun (← mkCongrArg e0.appFn!.appFn! pa) sh
        if isNatTy sTy then
          return some (← mkAppM ``HMul.hMul #[← mkAppM ``HPow.hPow #[mkNatLit 2, sh], na],
            ← mkEqTrans pfCongr (mkApp3 (wnfC "bv_ofNat_shl_nat") wE na sh), true)
        let sTyR ← whnfR sTy
        if isBvTy sTyR then
          let wsE := sTyR.appArg!
          let shN ← mkAppM ``HPow.hPow #[mkNatLit 2, mkBvToNat wsE sh]
          return some (← mkAppM ``HMul.hMul #[shN, na],
            ← mkEqTrans pfCongr (mkApp4 (wnfC "bv_ofNat_shl_bv") wE wsE na sh), true)
        return none
  return some (mkBvToNat wE e0, mkApp2 (wnfC "bv_ofNat_toNat_eq") wE e0, false)
private def toModularOfNatGo (wE : Expr) : Nat → Expr → MetaM (Option (Expr × Expr × Bool))
  | 0, _ => return none
  | fuel + 1, e => toModularOfNatStep (toModularOfNatGo wE fuel) wE e
private def tryCloseModularOfNatEq? (mvarId : MVarId) : MetaM Bool :=
  withSavedMetaBool <| mvarId.withContext do
    let some (false, wE, lhs, rhs) ← unwrapBvEqOrNe? (← mvarId.getType) | return false
    let some (natA, pfA, hasA) ← toModularOfNatGo wE 16 lhs | return false
    let some (natB, pfB, hasB) ← toModularOfNatGo wE 16 rhs | return false
    unless hasA || hasB do return false
    let natM ← mkFreshExprSyntheticOpaqueMVar (← mkEq natA natB)
    let hasUInt (e : Expr) := (e.find? fun t => match t with
      | .const n _ => n.getRoot == `UInt8 || n.getRoot == `UInt16 || n.getRoot == `UInt32 ||
          n.getRoot == `UInt64 || n.getRoot == `Int64
      | _ => false).isSome
    let natM' ← if hasUInt natA || hasUInt natB then
        simpTargetConsts natM.mvarId! #[``UInt8.toNat_ofBitVec, ``UInt16.toNat_ofBitVec,
          ``UInt32.toNat_ofBitVec, ``UInt64.toNat_ofBitVec, ``UInt8.toNat_toBitVec,
          ``UInt16.toNat_toBitVec, ``UInt32.toNat_toBitVec, ``UInt64.toNat_toBitVec,
          wnfN "int64_toUInt64_toNat"]
      else pure (some natM.mvarId!)
    if let some gNat := natM' then
      if (← tryCloseOmegaMeta gNat).isSome then return false
    let pfNat ← instExpr natM
    if pfNat.hasExprMVar || pfNat.hasSyntheticSorry then return false
    let pfTotal ← mkEqTrans pfA
      (← mkEqTrans (← mkCongrArg (mkApp (mkConst ``BitVec.ofNat) wE) pfNat) (← mkEqSymm pfB))
    if ← isDefEq (← inferType pfTotal) (← mvarId.getType) then
      assignMVar mvarId pfTotal; return true
    return false
private def runGrindSolveMeta (mvarId : MVarId) (cfg : Grind.Config) : MetaM Bool := do
  return (← Meta.Grind.main mvarId (← Meta.Grind.mkParams cfg #[])).failure?.isNone
private def tryCloseBvRing? (mvarId : MVarId) : MetaM Bool := do
  let some (false, _, lhs, rhs) ← mvarId.withContext (unwrapBvEqOrNe? (← mvarId.getType))
    | return false
  let hasSub (e : Expr) :=
    (e.find? fun t => t.isConstOf ``HSub.hSub || t.isConstOf ``Neg.neg).isSome
  if !hasSub lhs && !hasSub rhs then return false
  withSavedMetaBool do
    let gPruned0 ← LeanQbe.T.BvBitCore.pruneHeavyGoalCore mvarId
    let gPruned ← if (lhs.find? (·.isConstOf ``BitVec.ofNat)).isSome ||
        (rhs.find? (·.isConstOf ``BitVec.ofNat)).isSome then
        match ← simpTargetConsts gPruned0 #[``BitVec.ofNat_toNat] with
        | none => return true | some g' => pure g'
      else pure gPruned0
    return (← runGrindSolveMeta gPruned (wnfGrindConfig {})) && (← isAssignedMVar mvarId)
private def hasNamedWrapBoundHyp (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  foldLCtxM (← getLCtx) false fun ok d => do
    if ok || d.userName.toString.startsWith "_" then return ok
    if let some (_, b) := natLtArgs? (← instExpr d.type).consumeMData then
      return (twoPowExp? b).any (· ≥ 8)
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
  let isBitCand ← mvarId.withContext do
    let ty ← mvarType mvarId
    if (ty.find? (·.isConstOf ``BitVec.getLsbD)).isSome then return true
    let α? ← match ← LeanQbe.T.BvBitCore.unwrapEq? ty with
      | some (α, _, _) => pure (some α) | none => pure ((neArgs? ty).map (·.2.1))
    let some α := α? | return false
    let αR ← whnfR α
    return isBvTy αR || (LeanQbe.T.BvBitCore.uintEqOfToBitVec? αR).isSome
  if !isBitCand then return false
  withSavedMetaBool do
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
    return (← runGrindSolveMeta gS { hom := true }) && (← isAssignedMVar mvarId)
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
  let needsNorm := exprNeedsWnfNorm (← mvar0.withContext (mvarType mvar0))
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
private def peelTargetLets : Nat → MVarId → MetaM MVarId
  | 0, g => pure g
  | k + 1, g => do
    let ty := (← g.withContext (mvarType g)).consumeMData
    if ty.isLet then
      peelTargetLets k (← g.replaceTargetDefEq (ty.letBody!.instantiate1 ty.letValue!))
    else pure g
private def splitWnfBvGoalsGo : Nat → MVarId → MetaM (List MVarId)
  | 0, g => return [g]
  | depth + 1, g => do
    let g ← peelTargetLets 16 g
    let g ← LeanQbe.T.BvBitCore.introNonNeBinders g
    let g ← peelTargetLets 16 g
    let ty := (← g.withContext (mvarType g)).consumeMData
    if ty.isAppOfArity ``And 2 then
      if let [g1, g2] ← g.apply (mkConst ``And.intro) then
        return (← splitWnfBvGoalsGo depth g1) ++ (← splitWnfBvGoalsGo depth g2)
    if ty.isAppOfArity ``Iff 2 then
      if let [g1, g2] ← g.apply (mkConst ``Iff.intro) then
        return (← splitWnfBvGoalsGo depth g1) ++ (← splitWnfBvGoalsGo depth g2)
    if let some (α, lhs, rhs) := ty.eq? then
      if α.isConstOf ``Bool && !rhs.isConstOf ``Bool.true && !rhs.isConstOf ``Bool.false &&
          !lhs.isConstOf ``Bool.true && !lhs.isConstOf ``Bool.false then
        let hasCmp (e : Expr) := (e.find? fun t => match t with
          | .const n _ => n == ``BitVec.ult || n == ``BitVec.ule || n == ``BitVec.slt ||
              n == ``BitVec.sle || n == ``decide || n == ``BEq.beq || n == ``bne
          | _ => false).isSome
        if hasCmp lhs || hasCmp rhs then
          if let [gIff] ← g.apply (wnfC "bool_eq_of_iff") then
            return ← splitWnfBvGoalsGo depth gIff
    return [g]
private def runBvLeavesTac (simprocName : Name) (loc? : Option Location)
    (initGoal? : Option Meta.Grind.Goal) : List MVarId → TacticM Unit
  | [] => pure ()
  | lg :: rest => do
    if let some (gFail, err) ← runWnfOmegaGoal simprocName lg loc? initGoal? true then
      let okSplit ← withSavedMetaBool do
        let some sgs ← splitTarget? gFail | return false
        let rec allOk : List MVarId → MetaM Bool
          | [] => pure true
          | sg :: rs => do
            if (← runWnfOmegaGoal simprocName sg loc? none true).isSome then return false
            allOk rs
        allOk sgs
      if !okSplit then replaceMainGoal [gFail]; throw err
    runBvLeavesTac simprocName loc? initGoal? rest

/-- Unified pure-kernel word, pointer-affine & bitfield solver (`wnf_bv`). -/
public def evalTacWnfBvImpl (simprocName : Name) : Tactic := fun stx => do
  let loc? := if stx[2].isNone then none else some (expandOptLocation stx[2])
  if !stx[1].isNone && !stx[1][1].getSepArgs.isEmpty then
    let rec addAll (thms : SimpTheorems) : List Name → MetaM SimpTheorems
      | [] => pure thms | c :: rs => do addAll (← thms.addConst c) rs
    let thms ← addAll ({} : SimpTheorems) Elab.Tactic.simpOnlyBuiltins
    let ctx0 ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let r ← elabSimpArgs stx[1] ctx0 #[← Simp.getSimprocs] false .simp
    try discard <| simpLocation r.ctx r.simprocs none .wildcard catch _ => pure ()
  let rec goSplits : List MVarId → TacticM Unit
    | [] => pure ()
    | sg :: rs => do
      setGoals [sg]
      runBvLeavesTac simprocName loc? none (← LeanQbe.T.BvBitCore.splitFiniteLitOrs sg)
      goSplits rs
  goSplits (← splitWnfBvGoalsGo 16 (← getMainGoal))
  setGoals []

/-- `wnf_bv` in `sym =>` mode: shares the ambient E-graph for Tier-0 affine & `wnf_omega` V2. -/
public def evalGrindWnfBvImpl (simprocName : Name) : GrindTactic := fun stx => do
  let goal ← Elab.Tactic.Grind.getMainGoal
  let loc? := if stx[2].isNone then none else some (expandOptLocation stx[2])
  let rec goLeaves : List MVarId → GrindTacticM Unit
    | [] => pure ()
    | lg :: rs => do
      if let some (_, err) ←
          Elab.Tactic.Grind.liftGrindM (runWnfOmegaGoal simprocName lg loc? (some goal) true) then
        throw err
      goLeaves rs
  let rec goSplits : List MVarId → GrindTacticM Unit
    | [] => pure ()
    | sg :: rs => do
      goLeaves (← Elab.Tactic.Grind.liftGrindM (LeanQbe.T.BvBitCore.splitFiniteLitOrs sg))
      goSplits rs
  goSplits (← Elab.Tactic.Grind.liftGrindM (splitWnfBvGoalsGo 16 goal.mvarId))
  Elab.Tactic.Grind.replaceMainGoal []

end FC.Wnf

end
