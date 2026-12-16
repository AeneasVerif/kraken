module

public import LeanQbe.T.Logic.FrameCalc.HeadRules
public meta import Lean.Elab.Tactic

/-!
# `FrameCalc.HeadExpr`: Shallow `O(1)` Head Normalization & Operand Helpers

Pure head-expression and literal-inspection helpers (`0` legacy `C0Step*`/`Kraken.SeparationTactics`
imports) for `FrameCalc.HeadLet`, `FrameCalc.HeadCore`, `FrameCalc.C0Stepper`, and `TailrecLoop`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false

namespace FC.Head

open Lean Meta Elab Tactic

public meta section

/-- Discriminator for the three `WP` goal heads (`wp`, `wpRo`, `wpRoInd`). -/
inductive WpKind where
  | wp
  | wpRo
  | wpRoInd
  deriving BEq, DecidableEq

end

set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

public meta section

/-- Unified view over `LeanQbe.T.wp` (arity 6), `LeanQbe.T.wpRo` (arity 7), and
`LeanQbe.T.wpRoInd` (arity 8). -/
structure WpView where
  kind : WpKind
  ro? : Option Lean.Expr
  Γ : Lean.Expr
  Ψ? : Option Lean.Expr
  rs : Lean.Expr
  Q : Lean.Expr
  X : Lean.Expr
  e : Lean.Expr
  m : Lean.Expr
  exprIdx : Nat

end

meta section

@[noinline] private def failMeta {α : Type} (msg : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def instMeta (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (g : MVarId) (v : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline, nospecialize] private def withMVarCtxTac {α : Type} (g : MVarId) (k : TacticM α) :
    TacticM α := g.withContext k

private def qbeTStr? : Name → Option String
  | .str (.str (.str .anonymous "LeanQbe") "T") s => some s
  | _ => none

private def exprCtorStr? : Name → Option String
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") "Expr") s => some s
  | _ => none

private def isReduceSmallOp : Name → Bool
  | .str (.str .anonymous "BitVec") s =>
    s == "setWidth" || s == "signExtend" ||
      s == "ult" || s == "ule" || s == "slt" || s == "sle"
  | .str (.str .anonymous "HAdd") "hAdd"
  | .str (.str .anonymous "HSub") "hSub"
  | .str (.str .anonymous "HMul") "hMul"
  | .str (.str .anonymous "HAnd") "hAnd"
  | .str (.str .anonymous "HOr") "hOr"
  | .str (.str .anonymous "HXor") "hXor"
  | .str (.str .anonymous "HShiftLeft") "hShiftLeft"
  | .str (.str .anonymous "HShiftRight") "hShiftRight"
  | .str (.str .anonymous "BEq") "beq"
  | .str .anonymous "bne" => true
  | _ => false

private def isArgCtor (e : Lean.Expr) : Bool :=
  match e.getAppFn.constName? with
  | some (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Arg") s) =>
    (s == "var" || s == "imm") && e.getAppNumArgs ≥ 1
  | _ => false

private def mapExprArrGo (f : Lean.Expr → Lean.Expr) (arr : Array Lean.Expr) :
    Nat → Nat → Array Lean.Expr → Array Lean.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => mapExprArrGo f arr rem (i + 1) (acc.push (f arr[i]!))

private def reduceSmallGo : Nat → Lean.Expr → Lean.Expr
  | 0, x => x
  | fuel + 1, x =>
    let x := x.consumeMData.headBeta
    match x with
    | .proj ``Prod 0 arg =>
      let arg' := reduceSmallGo fuel arg
      if arg'.isAppOfArity ``Prod.mk 4 then reduceSmallGo fuel (arg'.getArg! 2)
      else .proj ``Prod 0 arg'
    | .proj ``Prod 1 arg =>
      let arg' := reduceSmallGo fuel arg
      if arg'.isAppOfArity ``Prod.mk 4 then reduceSmallGo fuel (arg'.getArg! 3)
      else .proj ``Prod 1 arg'
    | .app .. =>
      let fn := x.getAppFn.consumeMData
      let args := x.getAppArgs
      if fn.isProj then
        let fn' := reduceSmallGo fuel fn
        if fn' != fn then reduceSmallGo fuel (Lean.mkAppN fn' args) else x
      else match fn.constName? with
      | some ``Prod.fst =>
        if args.size ≥ 3 then
          let p := reduceSmallGo fuel args[2]!
          if p.isAppOfArity ``Prod.mk 4 then
            reduceSmallGo fuel (Lean.mkAppN (p.getArg! 2) (args.extract 3 args.size))
          else Lean.mkAppN fn (args.set! 2 p)
        else x
      | some ``Prod.snd =>
        if args.size ≥ 3 then
          let p := reduceSmallGo fuel args[2]!
          if p.isAppOfArity ``Prod.mk 4 then
            reduceSmallGo fuel (Lean.mkAppN (p.getArg! 3) (args.extract 3 args.size))
          else Lean.mkAppN fn (args.set! 2 p)
        else x
      | some ``LeanQbe.T.Arg.val =>
        if args.size ≥ 2 then
          let a := reduceSmallGo fuel args.back!
          if isArgCtor a then reduceSmallGo fuel a.appArg!
          else Lean.mkAppN fn (args.set! (args.size - 1) a)
        else x
      | some ``LeanQbe.T.vals =>
        if args.size == 2 then
          let ts := args[0]!.consumeMData
          let xs := reduceSmallGo fuel args[1]!
          if ts.isAppOf ``List.nil then Lean.mkConst ``Unit.unit
          else if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
            let t := ts.getArg! 1; let restTs := ts.getArg! 2
            let hd := reduceSmallGo fuel
              (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) t (xs.getArg! 2))
            let tl := reduceSmallGo fuel
              (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.vals) restTs (xs.getArg! 3))
            let valT := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Val) t
            let tupTl := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Tup)
              (Lean.mkConst ``LeanQbe.T.Ty) (Lean.mkConst ``LeanQbe.T.Val) restTs
            Lean.mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) valT tupTl hd tl
          else Lean.mkAppN fn #[ts, xs]
        else x
      | some ``Prod.mk =>
        if args.size == 4 then
          let a2 := reduceSmallGo fuel args[2]!
          let a3 := reduceSmallGo fuel args[3]!
          Lean.mkAppN fn ((args.set! 2 a2).set! 3 a3)
        else x
      | some ``LeanQbe.T.Arg.var | some ``LeanQbe.T.Arg.imm =>
        if args.size ≥ 1 then
          Lean.mkAppN fn (args.set! (args.size - 1) (reduceSmallGo fuel args.back!))
        else x
      | some nm =>
        if isReduceSmallOp nm then
          let args' := mapExprArrGo (reduceSmallGo fuel) args args.size 0 (Array.mkEmpty args.size)
          Lean.mkAppN fn args'
        else x
      | none => x
    | _ => x

private def peelBlocksGetGo : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta.consumeMData
    if e.isAppOfArity ``LeanQbe.T.Blocks.get 8 then
      let bs := (e.getArg! 5).consumeMData.headBeta
      let idx := (e.getArg! 6).consumeMData.headBeta
      if bs.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
        if idx.isAppOf ``LeanQbe.T.Member.here then
          peelBlocksGetGo fuel (Lean.mkApp (bs.getArg! 5) (e.getArg! 7))
        else if idx.isAppOfArity ``LeanQbe.T.Member.there 4 then
          peelBlocksGetGo fuel <| Lean.mkAppN e.getAppFn
            #[e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3,
              bs.getArg! 4, bs.getArg! 6, idx.getArg! 3, e.getArg! 7]
        else e
      else e
    else e

private def updOneArg (e fn : Lean.Expr) (args : Array Lean.Expr) (idx : Nat) : Lean.Expr :=
  let v' := reduceSmallGo 65536 args[idx]!
  if v' != args[idx]! then Lean.mkAppN fn (args.set! idx v') else e

private def updTwoArgs (e fn : Lean.Expr) (args : Array Lean.Expr) (i j : Nat) : Lean.Expr :=
  let a' := reduceSmallGo 65536 args[i]!
  let b' := reduceSmallGo 65536 args[j]!
  if a' != args[i]! || b' != args[j]! then
    Lean.mkAppN fn ((args.set! i a').set! j b')
  else e

private def pureNatGo : Nat → Lean.Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    match e with
    | .lit (.natVal n) => some n
    | _ =>
      if e.isAppOfArity ``OfNat.ofNat 3 then pureNatGo fuel (e.getArg! 1)
      else if e.isConstOf ``Nat.zero then some 0
      else if e.isAppOfArity ``Nat.succ 1 then
        match pureNatGo fuel (e.getArg! 0) with
        | some n => some (n + 1)
        | none => none
      else e.nat?

private def sepClausesGo : Nat → List Lean.Expr → Array Lean.Expr → List Lean.Expr
  | _, [], acc => acc.toList
  | 0, ws, acc => acc.toList ++ ws
  | fuel + 1, e :: rest, acc =>
    let e := e.consumeMData
    let n := e.getAppNumArgs
    if e.isAppOf ``Std.ExtHashMap.sep && n ≥ 2 then
      sepClausesGo fuel (e.getArg! (n - 2) :: e.getArg! (n - 1) :: rest) acc
    else
      sepClausesGo fuel rest (acc.push e)

private def getConstType (lem : Name) : MetaM Lean.Expr := do
  match (← getEnv).find? lem with
  | some cinfo => pure cinfo.type
  | none => failMeta ("FC.Head: unknown constant " ++ toString lem)

end

public meta section

/-- Reduce scalar projections (`Prod.fst`/`snd`, `Arg.val`, `vals`) ONLY on a small
operand/value expression; never traverses continuation lambdas `k`. -/
def reduceSmall (e : Lean.Expr) : Lean.Expr := reduceSmallGo 65536 e

/-- Peel `Blocks.get (Blocks.cons b bs) .here/.there xs` and head beta-redexes in `O(1)`
without mutating the goal or walking continuations. -/
def peelBlocksGet (e : Lean.Expr) : Lean.Expr := peelBlocksGetGo 65536 e

/-- Shallow `O(1)` head normalization of an `Expr Val Cont rs` term: ONLY peels `Blocks.get`,
strips `mdata`, head-betas, and reduces immediate head operands (never walks continuations `k`). -/
def reduceHeadExpr (e : Lean.Expr) : Lean.Expr :=
  let e := peelBlocksGetGo 65536 e
  let fn := e.getAppFn.consumeMData
  match fn.constName?.bind exprCtorStr? with
  | none => e
  | some s =>
    let args := e.getAppArgs
    match s with
    | "let_" =>
      if args.size == 6 then
        let op := args[4]!.consumeMData.headBeta
        let op' :=
          if op.isAppOfArity ``LeanQbe.T.Op.mk 5 || op.isAppOfArity ``LeanQbe.T.op1 5 then
            Lean.mkAppN op.getAppFn (op.getAppArgs.set! 4 (reduceSmallGo 65536 (op.getArg! 4)))
          else if op.isAppOfArity ``LeanQbe.T.op2 7 then
            let oa := op.getAppArgs
            Lean.mkAppN op.getAppFn
              ((oa.set! 5 (reduceSmallGo 65536 oa[5]!)).set! 6 (reduceSmallGo 65536 oa[6]!))
          else if op.isAppOfArity ``LeanQbe.T.op3 9 then
            let oa := op.getAppArgs
            Lean.mkAppN op.getAppFn
              (((oa.set! 6 (reduceSmallGo 65536 oa[6]!)).set! 7 (reduceSmallGo 65536 oa[7]!)).set! 8
                (reduceSmallGo 65536 oa[8]!))
          else op
        if op' != args[4]! then Lean.mkAppN fn (args.set! 4 op') else e
      else e
    | "load" => if args.size == 6 then updOneArg e fn args 4 else e
    | "store" => if args.size == 7 then updTwoArgs e fn args 4 5 else e
    | "jnz" => if args.size == 6 then updOneArg e fn args 3 else e
    | "jump" | "exit" => if args.size == 6 then updOneArg e fn args 5 else e
    | "call" => if args.size == 9 then updOneArg e fn args 6 else e
    | "callTable" => if args.size == 9 then updTwoArgs e fn args 6 7 else e
    | "callInd" => if args.size == 8 then updTwoArgs e fn args 3 6 else e
    | "ret" => if args.size == 4 then updOneArg e fn args 3 else e
    | _ => e

/-- Is `e` already headed by an `Expr` constructor? -/
def isExprHead (e : Lean.Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some nm =>
    match exprCtorStr? nm with
    | some s =>
      s == "let_" || s == "roAddr" || s == "fnAddr" || s == "load" || s == "store" ||
        s == "jnz" || s == "jump" || s == "ret" || s == "exit" || s == "group" ||
        s == "call" || s == "callTable" || s == "callInd" || s == "stackalloc" || s == "hlt"
    | none => false
  | none => false

/-- Parse `ty` as a `wp`, `wpRo`, or `wpRoInd` application. -/
def wpView? (ty : Lean.Expr) : Option WpView :=
  let ty := ty.consumeMData.headBeta.consumeMData
  match ty.getAppFn.constName? with
  | none => none
  | some nm =>
    match qbeTStr? nm with
    | none => none
    | some s =>
      let n := ty.getAppNumArgs
      if s == "wp" && n == 6 then
        let a := ty.getAppArgs
        some { kind := .wp, ro? := none, Γ := a[0]!, Ψ? := none,
               rs := a[1]!, Q := a[2]!, X := a[3]!, e := a[4]!, m := a[5]!, exprIdx := 4 }
      else if s == "wpRo" && n == 7 then
        let a := ty.getAppArgs
        some { kind := .wpRo, ro? := some a[0]!, Γ := a[1]!, Ψ? := none,
               rs := a[2]!, Q := a[3]!, X := a[4]!, e := a[5]!, m := a[6]!, exprIdx := 5 }
      else if s == "wpRoInd" && n == 8 then
        let a := ty.getAppArgs
        some { kind := .wpRoInd, ro? := some a[0]!, Γ := a[1]!, Ψ? := some a[2]!,
               rs := a[3]!, Q := a[4]!, X := a[5]!, e := a[6]!, m := a[7]!, exprIdx := 6 }
      else none

/-- Reconstruct a `wp` / `wpRo` / `wpRoInd` application with updated `(e', m')`. -/
def WpView.mkApp (v : WpView) (e' m' : Lean.Expr) : Lean.Expr :=
  let head := match v.kind, v.ro?, v.Ψ? with
    | .wpRo, some ro, _ => Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.wpRo) ro v.Γ
    | .wpRoInd, some ro, some Ψ => Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.wpRoInd) ro v.Γ Ψ
    | _, _, _ => Lean.mkApp (Lean.mkConst ``LeanQbe.T.wp) v.Γ
  Lean.mkApp5 head v.rs v.Q v.X e' m'

/-- Expose the head `Expr` constructor in `O(1)`: first runs pure `peelBlocksGet`, and only calls
`whnfCore` when a tuple pattern-matching lambda (`fun (x, ()) => ...`) sits at the head. -/
def whnfHeadExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := peelBlocksGetGo 65536 e
  if isExprHead e then return e
  let e' ← whnfCore e
  return peelBlocksGetGo 65536 e'

/-- Expose the head constructor of a stopped goal (`mdata`, head beta, `Blocks.get`, matchers)
ONCE right before returning control to the user (never called during straight-line stepping). -/
def normStoppedGoal (g : MVarId) : TacticM MVarId :=
  withMVarCtxTac g do
    let ty0 ← instMeta (← g.getType)
    let ty := ty0.consumeMData.headBeta.consumeMData
    match wpView? ty with
    | some v =>
      let e' ← whnfHeadExpr v.e
      if e' != v.e || ty != ty0 then
        let ty' := Lean.mkAppN ty.getAppFn (ty.getAppArgs.set! v.exprIdx e')
        g.change ty' (checkDefEq := false)
      else return g
    | none =>
      if ty != ty0 then g.change ty (checkDefEq := false) else return g

def reduceArgVal (tyExpr a : Lean.Expr) : Lean.Expr :=
  let a := a.consumeMData.headBeta
  if isArgCtor a then reduceSmallGo 65536 a.appArg!
  else reduceSmallGo 65536 (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) tyExpr a)

def pureNat? (e : Lean.Expr) : Option Nat := pureNatGo 65536 e

def tyBitsWidthExpr? (t : Lean.Expr) : Option (Lean.Expr × Option Nat) :=
  let t := t.consumeMData.headBeta
  if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
    let arg := t.getArg! 0
    some (arg, pureNatGo 65536 arg)
  else match t.constName? with
    | some nm =>
      match qbeTStr? nm with
      | some "i8"  => some (mkNatLit 8, some 8)
      | some "i16" => some (mkNatLit 16, some 16)
      | some "i32" => some (mkNatLit 32, some 32)
      | some "i64" => some (mkNatLit 64, some 64)
      | _ => none
    | none => none

def bvTypeWidth? (ty : Lean.Expr) : Option Nat :=
  let ty := ty.consumeMData.headBeta
  if ty.isAppOfArity ``BitVec 1 then pureNatGo 65536 (ty.getArg! 0)
  else if ty.isAppOfArity ``LeanQbe.T.Val 1 then
    match tyBitsWidthExpr? (ty.getArg! 0) with
    | some (_, w?) => w?
    | none => none
  else none

end

meta section

private def bvLitValGo : Nat → Lean.Expr → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    if isArgCtor e then bvLitValGo fuel e.appArg!
    else if e.isAppOfArity ``BitVec.ofNat 2 then
      match pureNatGo 65536 (e.getArg! 0), pureNatGo 65536 (e.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      match bvTypeWidth? (e.getArg! 0), pureNatGo 65536 (e.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else if e.isAppOfArity ``BitVec.setWidth 3 then
      match pureNatGo 65536 (e.getArg! 1), bvLitValGo fuel (e.getArg! 2) with
      | some w', some (_, v) => some (w', v % (2 ^ w'))
      | _, _ => none
    else if e.isAppOfArity ``BitVec.signExtend 3 then
      match pureNatGo 65536 (e.getArg! 1), bvLitValGo fuel (e.getArg! 2) with
      | some w', some (w0, v) => some (w', ((BitVec.ofNat w0 v).signExtend w').toNat)
      | _, _ => none
    else none

end

public meta section

/-- Extract `(width, unsignedVal)` from a concrete `BitVec` literal (including `setWidth` and
`signExtend` of literals, e.g. C0's `sext 32 64 1#32`). -/
def bvLitVal? (e : Lean.Expr) : Option (Nat × Nat) := bvLitValGo 65536 e

def mkRefl0 (ty x : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [Level.succ Level.zero]) ty x
def mkBvTy (n : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``BitVec) n
def mkValTy (t : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Val) t
def mkOfNatLit (n : Nat) : Lean.Expr := mkNatLit n
def mkBvLit (w v : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit v)

def assignHead1 (g : MVarId) (lem : Name) (prefixArgs : Array Lean.Expr) : MetaM MVarId := do
  let ty ← getConstType lem
  let .forallE _ hkTy _ _ ← instantiateForall ty prefixArgs
    | failMeta ("FC.Head.assignHead1: unexpected type for " ++ toString lem)
  let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
  assignMV g (Lean.mkAppN (Lean.mkConst lem) (prefixArgs.push hk))
  return hk.mvarId!

def assignHead2 (g : MVarId) (lem : Name) (prefixArgs : Array Lean.Expr) :
    MetaM (MVarId × MVarId) := do
  let ty ← getConstType lem
  let .forallE _ sTy body1 _ ← instantiateForall ty prefixArgs
    | failMeta ("FC.Head.assignHead2: unexpected first binder for " ++ toString lem)
  let hSide ← mkFreshExprSyntheticOpaqueMVar sTy
  let .forallE _ hkTy _ _ := body1.instantiate1 hSide
    | failMeta ("FC.Head.assignHead2: unexpected second binder for " ++ toString lem)
  let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
  assignMV g (Lean.mkAppN (Lean.mkConst lem) ((prefixArgs.push hSide).push hk))
  return (hSide.mvarId!, hk.mvarId!)

def proveClosedDecide? (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  try
    let p ← instMeta p
    if p.hasMVar then return none
    if let some (_, a, b) := p.eq? then
      if ← isDefEq a b then return some (← mkEqRefl a)
    let p ← if p.hasFVar then zetaReduce p else pure p
    if p.hasFVar then return none
    let pf ← mkDecideProof p
    if ← isTypeCorrect pf then return some pf
    return none
  catch _ => return none

/-- Unwrap outer `MData` from `g`'s target with zero `isDefEq` overhead. -/
def unwrapOuterMData (g : MVarId) : TacticM (MVarId × Lean.Expr) := do
  let rawTy ← instMeta (← g.getType)
  let ty := rawTy.consumeMData
  if rawTy.isMData then
    return (← g.change ty (checkDefEq := false), ty)
  return (g, ty)

/-- Unwrap outer `MData` and any `MData` on the `Expr` argument of `wp`/`wpRo`/`wpRoInd` with zero
`isDefEq` overhead, leaving goals without `MData` untouched. -/
def unwrapGoalMData (g : MVarId) : TacticM (MVarId × Lean.Expr) :=
  withMVarCtxTac g do
    let ty0 ← instMeta (← g.getType)
    let outerMData := ty0.isMData
    let ty1 := if outerMData then ty0.consumeMData.headBeta.consumeMData else ty0.headBeta
    let innerIdx? := match wpView? ty1 with
      | some v => if (ty1.getArg! v.exprIdx).headBeta.isMData then some v.exprIdx else none
      | none => none
    if !outerMData && innerIdx?.isNone then
      return (g, ty0)
    let ty2 := match innerIdx? with
      | some idx =>
        let e' := (ty1.getArg! idx).consumeMData.headBeta.consumeMData
        Lean.mkAppN ty1.getAppFn (ty1.getAppArgs.set! idx e')
      | none => ty1
    if ty2 != ty0 then
      return (← g.change ty2 (checkDefEq := false), ty2)
    return (g, ty2)

/-- Check if `ty` (with outer `MData` stripped) is `wp`/`wpRo`/`wpRoInd` on head expr `headName`. -/
def isWpHeadExpr (ty : Lean.Expr) (headName : Name) : Bool :=
  match wpView? ty with
  | some v => (v.e.consumeMData.headBeta.consumeMData).isAppOf headName
  | none => false

/-- Split a nested `Std.ExtHashMap.sep` expression into flat clauses. -/
def sepClauses (e : Lean.Expr) : List Lean.Expr := sepClausesGo 65536 [e] #[]

end

end FC.Head
