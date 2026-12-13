module

public import LeanQbe.T.Logic.FrameCalc.HeadRules
public meta import Lean.Elab.Tactic

/-!
# `FrameCalc.HeadExpr`: Shallow `O(1)` Head Normalization & Operand Helpers

Pure head-expression and literal-inspection helpers (`0` legacy `C0Step*`/`Kraken.SeparationTactics`
imports) for `FrameCalc.HeadLet`, `FrameCalc.HeadCore`, `FrameCalc.C0Stepper`, and `TailrecLoop`.
-/

set_option autoImplicit false

public meta section

namespace FC.Head

open Lean Meta Elab Tactic

/-- Reduce scalar projections (`Prod.fst`/`snd`, `Arg.val`, `vals`) ONLY on a small
operand/value expression; never traverses continuation lambdas `k`. -/
partial def reduceSmall (e : Lean.Expr) : Lean.Expr :=
  let rec go (x : Lean.Expr) : Lean.Expr :=
    let x := x.consumeMData.headBeta
    match x with
    | .proj ``Prod 0 arg =>
      let arg' := go arg
      if arg'.isAppOfArity ``Prod.mk 4 then go (arg'.getArg! 2) else .proj ``Prod 0 arg'
    | .proj ``Prod 1 arg =>
      let arg' := go arg
      if arg'.isAppOfArity ``Prod.mk 4 then go (arg'.getArg! 3) else .proj ``Prod 1 arg'
    | .app .. =>
      let fn := x.getAppFn.consumeMData
      let args := x.getAppArgs
      if fn.isProj then
        let fn' := go fn
        if fn' != fn then go (Lean.mkAppN fn' args)
        else x
      else match fn.constName? with
      | some ``Prod.fst =>
        if args.size ≥ 3 then
          let p := go args[2]!
          if p.isAppOfArity ``Prod.mk 4 then
            go (Lean.mkAppN (p.getArg! 2) (args.extract 3 args.size))
          else Lean.mkAppN fn (args.set! 2 p)
        else x
      | some ``Prod.snd =>
        if args.size ≥ 3 then
          let p := go args[2]!
          if p.isAppOfArity ``Prod.mk 4 then
            go (Lean.mkAppN (p.getArg! 3) (args.extract 3 args.size))
          else Lean.mkAppN fn (args.set! 2 p)
        else x
      | some ``LeanQbe.T.Arg.val =>
        if args.size ≥ 2 then
          let a := go args.back!
          if (a.isAppOf ``LeanQbe.T.Arg.var || a.isAppOf ``LeanQbe.T.Arg.imm) &&
              a.getAppNumArgs ≥ 1 then go a.appArg!
          else Lean.mkAppN fn (args.set! (args.size - 1) a)
        else x
      | some ``LeanQbe.T.vals =>
        if args.size == 2 then
          let ts := args[0]!.consumeMData
          let xs := go args[1]!
          if ts.isAppOf ``List.nil then Lean.mkConst ``Unit.unit
          else if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
            let t := ts.getArg! 1; let restTs := ts.getArg! 2
            let hd := go (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) t (xs.getArg! 2))
            let tl := go (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.vals) restTs (xs.getArg! 3))
            let valT := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Val) t
            let tupTl := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Tup)
              (Lean.mkConst ``LeanQbe.T.Ty) (Lean.mkConst ``LeanQbe.T.Val) restTs
            Lean.mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) valT tupTl hd tl
          else Lean.mkAppN fn #[ts, xs]
        else x
      | some ``Prod.mk =>
        if args.size == 4 then Lean.mkAppN fn ((args.set! 2 (go args[2]!)).set! 3 (go args[3]!))
        else x
      | some ``LeanQbe.T.Arg.var | some ``LeanQbe.T.Arg.imm =>
        if args.size ≥ 1 then Lean.mkAppN fn (args.set! (args.size - 1) (go args.back!)) else x
      | _ =>
        if fn.constName? == some ``HAdd.hAdd || fn.constName? == some ``HSub.hSub ||
           fn.constName? == some ``HMul.hMul || fn.constName? == some ``HAnd.hAnd ||
           fn.constName? == some ``HOr.hOr || fn.constName? == some ``HXor.hXor ||
           fn.constName? == some ``HShiftLeft.hShiftLeft ||
           fn.constName? == some ``HShiftRight.hShiftRight ||
           fn.constName? == some ``BitVec.setWidth ||
           fn.constName? == some ``BitVec.signExtend ||
           fn.constName? == some ``BitVec.ult || fn.constName? == some ``BitVec.ule ||
           fn.constName? == some ``BitVec.slt || fn.constName? == some ``BitVec.sle ||
           fn.constName? == some ``BEq.beq || fn.constName? == some ``bne then
          Lean.mkAppN fn (args.map go)
        else x
    | _ => x
  go e

/-- Peel `Blocks.get (Blocks.cons b bs) .here/.there xs` and head beta-redexes in `O(1)`
without mutating the goal or walking continuations. -/
partial def peelBlocksGet (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData.headBeta.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Blocks.get 8 then
    let bs := (e.getArg! 5).consumeMData.headBeta
    let idx := (e.getArg! 6).consumeMData.headBeta
    if bs.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
      if idx.isAppOf ``LeanQbe.T.Member.here then
        peelBlocksGet (Lean.mkApp (bs.getArg! 5) (e.getArg! 7))
      else if idx.isAppOfArity ``LeanQbe.T.Member.there 4 then
        peelBlocksGet <| Lean.mkAppN e.getAppFn
          #[e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3,
            bs.getArg! 4, bs.getArg! 6, idx.getArg! 3, e.getArg! 7]
      else e
    else e
  else e

/-- Shallow `O(1)` head normalization of an `Expr Val Cont rs` term: ONLY peels `Blocks.get`,
strips `mdata`, head-betas, and reduces immediate head operands (never walks continuations `k`). -/
partial def reduceHeadExpr (e : Lean.Expr) : Lean.Expr :=
  let e := peelBlocksGet e
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  let updArg (idx : Nat) : Lean.Expr :=
    let v' := reduceSmall args[idx]!
    if v' != args[idx]! then Lean.mkAppN fn (args.set! idx v') else e
  match fn.constName? with
  | some ``LeanQbe.T.Expr.let_ =>
    if args.size == 6 then
      let op := args[4]!.consumeMData.headBeta
      let op' :=
        if op.isAppOfArity ``LeanQbe.T.Op.mk 5 || op.isAppOfArity ``LeanQbe.T.op1 5 then
          Lean.mkAppN op.getAppFn (op.getAppArgs.set! 4 (reduceSmall (op.getArg! 4)))
        else if op.isAppOfArity ``LeanQbe.T.op2 7 then
          let oa := op.getAppArgs
          Lean.mkAppN op.getAppFn ((oa.set! 5 (reduceSmall oa[5]!)).set! 6 (reduceSmall oa[6]!))
        else if op.isAppOfArity ``LeanQbe.T.op3 9 then
          let oa := op.getAppArgs
          Lean.mkAppN op.getAppFn
            (((oa.set! 6 (reduceSmall oa[6]!)).set! 7 (reduceSmall oa[7]!)).set! 8
              (reduceSmall oa[8]!))
        else op
      if op' != args[4]! then Lean.mkAppN fn (args.set! 4 op') else e
    else e
  | some ``LeanQbe.T.Expr.load => if args.size == 6 then updArg 4 else e
  | some ``LeanQbe.T.Expr.store =>
    if args.size == 7 then
      let v' := reduceSmall args[4]!; let a' := reduceSmall args[5]!
      if v' != args[4]! || a' != args[5]! then
        Lean.mkAppN fn ((args.set! 4 v').set! 5 a')
      else e
    else e
  | some ``LeanQbe.T.Expr.jnz => if args.size == 6 then updArg 3 else e
  | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.exit =>
    if args.size == 6 then updArg 5 else e
  | some ``LeanQbe.T.Expr.call => if args.size == 9 then updArg 6 else e
  | some ``LeanQbe.T.Expr.callTable =>
    if args.size == 9 then
      let i' := reduceSmall args[6]!; let a' := reduceSmall args[7]!
      if i' != args[6]! || a' != args[7]! then
        Lean.mkAppN fn ((args.set! 6 i').set! 7 a')
      else e
    else e
  | some ``LeanQbe.T.Expr.callInd =>
    if args.size == 8 then
      let f' := reduceSmall args[3]!; let a' := reduceSmall args[6]!
      if f' != args[3]! || a' != args[6]! then
        Lean.mkAppN fn ((args.set! 3 f').set! 6 a')
      else e
    else e
  | some ``LeanQbe.T.Expr.roAddr | some ``LeanQbe.T.Expr.fnAddr
  | some ``LeanQbe.T.Expr.stackalloc => e
  | some ``LeanQbe.T.Expr.ret => if args.size == 4 then updArg 3 else e
  | _ => e

/-- Is `e` already headed by an `Expr` constructor? -/
def isExprHead (e : Lean.Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some ``LeanQbe.T.Expr.let_ | some ``LeanQbe.T.Expr.roAddr | some ``LeanQbe.T.Expr.fnAddr
  | some ``LeanQbe.T.Expr.load | some ``LeanQbe.T.Expr.store
  | some ``LeanQbe.T.Expr.jnz | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.ret
  | some ``LeanQbe.T.Expr.exit | some ``LeanQbe.T.Expr.group | some ``LeanQbe.T.Expr.call
  | some ``LeanQbe.T.Expr.callTable | some ``LeanQbe.T.Expr.callInd
  | some ``LeanQbe.T.Expr.stackalloc | some ``LeanQbe.T.Expr.hlt => true
  | _ => false

/-- Discriminator for the three `WP` goal heads (`wp`, `wpRo`, `wpRoInd`). -/
inductive WpKind where
  | wp
  | wpRo
  | wpRoInd
  deriving BEq, DecidableEq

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

/-- Parse `ty` as a `wp`, `wpRo`, or `wpRoInd` application. -/
def wpView? (ty : Lean.Expr) : Option WpView :=
  let ty := ty.consumeMData.headBeta.consumeMData
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let a := ty.getAppArgs
    some { kind := .wp, ro? := none, Γ := a[0]!, Ψ? := none,
           rs := a[1]!, Q := a[2]!, X := a[3]!, e := a[4]!, m := a[5]!, exprIdx := 4 }
  else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then
    let a := ty.getAppArgs
    some { kind := .wpRo, ro? := some a[0]!, Γ := a[1]!, Ψ? := none,
           rs := a[2]!, Q := a[3]!, X := a[4]!, e := a[5]!, m := a[6]!, exprIdx := 5 }
  else if ty.isAppOfArity ``LeanQbe.T.wpRoInd 8 then
    let a := ty.getAppArgs
    some { kind := .wpRoInd, ro? := some a[0]!, Γ := a[1]!, Ψ? := some a[2]!,
           rs := a[3]!, Q := a[4]!, X := a[5]!, e := a[6]!, m := a[7]!, exprIdx := 6 }
  else none

/-- Reconstruct a `wp` / `wpRo` / `wpRoInd` application with updated `(e', m')`. -/
def WpView.mkApp (v : WpView) (e' m' : Lean.Expr) : Lean.Expr :=
  match v.kind, v.ro?, v.Ψ? with
  | .wp, _, _ => Lean.mkAppN (Lean.mkConst ``LeanQbe.T.wp) #[v.Γ, v.rs, v.Q, v.X, e', m']
  | .wpRo, some ro, _ =>
    Lean.mkAppN (Lean.mkConst ``LeanQbe.T.wpRo) #[ro, v.Γ, v.rs, v.Q, v.X, e', m']
  | .wpRoInd, some ro, some Ψ =>
    Lean.mkAppN (Lean.mkConst ``LeanQbe.T.wpRoInd) #[ro, v.Γ, Ψ, v.rs, v.Q, v.X, e', m']
  | _, _, _ => Lean.mkAppN (Lean.mkConst ``LeanQbe.T.wp) #[v.Γ, v.rs, v.Q, v.X, e', m']

/-- Expose the head `Expr` constructor in `O(1)`: first runs pure `peelBlocksGet`, and only calls
`whnfCore` when a tuple pattern-matching lambda (`fun (x, ()) => ...`) sits at the head. -/
def whnfHeadExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := peelBlocksGet e
  if isExprHead e then return e
  let e' ← whnfCore e
  return peelBlocksGet e'

/-- Expose the head constructor of a stopped goal (`mdata`, head beta, `Blocks.get`, matchers)
ONCE right before returning control to the user (never called during straight-line stepping). -/
def normStoppedGoal (g : MVarId) : TacticM MVarId :=
  g.withContext do
    let ty0 ← instantiateMVars (← g.getType)
    let ty := ty0.consumeMData.headBeta.consumeMData
    if let some v := wpView? ty then
      let e' ← whnfHeadExpr v.e
      if e' != v.e || ty != ty0 then
        let ty' := Lean.mkAppN ty.getAppFn (ty.getAppArgs.set! v.exprIdx e')
        return ← g.change ty' (checkDefEq := false)
    else if ty != ty0 then
      return ← g.change ty (checkDefEq := false)
    return g

def reduceArgVal (tyExpr a : Lean.Expr) : Lean.Expr :=
  let a := a.consumeMData.headBeta
  if (a.isAppOf ``LeanQbe.T.Arg.var || a.isAppOf ``LeanQbe.T.Arg.imm) && a.getAppNumArgs ≥ 1 then
    reduceSmall a.appArg!
  else reduceSmall (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) tyExpr a)

partial def pureNat? (e : Lean.Expr) : Option Nat :=
  let e := e.consumeMData.headBeta
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then pureNat? (e.getArg! 1)
    else if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (· + 1) <$> pureNat? (e.getArg! 0)
    else e.nat?

def tyBitsWidthExpr? (t : Lean.Expr) : Option (Lean.Expr × Option Nat) :=
  let t := t.consumeMData.headBeta
  if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then some (t.getArg! 0, pureNat? (t.getArg! 0))
  else match t.constName? with
    | some ``LeanQbe.T.i8  => some (mkNatLit 8, some 8)
    | some ``LeanQbe.T.i16 => some (mkNatLit 16, some 16)
    | some ``LeanQbe.T.i32 => some (mkNatLit 32, some 32)
    | some ``LeanQbe.T.i64 => some (mkNatLit 64, some 64)
    | _ => none

def bvTypeWidth? (ty : Lean.Expr) : Option Nat :=
  let ty := ty.consumeMData.headBeta
  if ty.isAppOfArity ``BitVec 1 then pureNat? (ty.getArg! 0)
  else if ty.isAppOfArity ``LeanQbe.T.Val 1 then (tyBitsWidthExpr? (ty.getArg! 0)).bind (·.2)
  else none

/-- Extract `(width, unsignedVal)` from a concrete `BitVec` literal (including `setWidth` and
`signExtend` of literals, e.g. C0's `sext 32 64 1#32`). -/
partial def bvLitVal? (e : Lean.Expr) : Option (Nat × Nat) := do
  let e := e.consumeMData.headBeta
  if (e.isAppOf ``LeanQbe.T.Arg.imm || e.isAppOf ``LeanQbe.T.Arg.var) && e.getAppNumArgs ≥ 1 then
    return ← bvLitVal? e.appArg!
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let w ← pureNat? (e.getArg! 0); let v ← pureNat? (e.getArg! 1); return (w, v % (2 ^ w))
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let w ← bvTypeWidth? (e.getArg! 0); let v ← pureNat? (e.getArg! 1); return (w, v % (2 ^ w))
  if e.isAppOfArity ``BitVec.setWidth 3 then
    let w' ← pureNat? (e.getArg! 1); let (_, v) ← bvLitVal? (e.getArg! 2); return (w', v % (2 ^ w'))
  if e.isAppOfArity ``BitVec.signExtend 3 then
    let w' ← pureNat? (e.getArg! 1); let (w0, v) ← bvLitVal? (e.getArg! 2)
    return (w', ((BitVec.ofNat w0 v).signExtend w').toNat)
  none

def mkRefl0 (ty x : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [Level.succ Level.zero]) ty x
def mkBvTy (n : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``BitVec) n
def mkValTy (t : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Val) t
def mkOfNatLit (n : Nat) : Lean.Expr :=
  let lit := mkNatLit n
  Lean.mkApp3 (Lean.mkConst ``OfNat.ofNat [Level.zero]) (Lean.mkConst ``Nat) lit
    (Lean.mkApp (Lean.mkConst ``instOfNatNat) lit)
def mkBvLit (w v : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (mkOfNatLit w) (mkOfNatLit v)

def assignHead1 (g : MVarId) (lem : Name) (prefixArgs : Array Lean.Expr) : MetaM MVarId := do
  let cinfo ← getConstInfo lem
  let .forallE _ hkTy _ _ ← instantiateForall cinfo.type prefixArgs
    | throwError "FC.Head.assignHead1: unexpected type for {lem}"
  let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
  g.assign (Lean.mkAppN (Lean.mkConst lem) (prefixArgs.push hk))
  return hk.mvarId!

def assignHead2 (g : MVarId) (lem : Name) (prefixArgs : Array Lean.Expr) :
    MetaM (MVarId × MVarId) := do
  let cinfo ← getConstInfo lem
  let .forallE _ sTy body1 _ ← instantiateForall cinfo.type prefixArgs
    | throwError "FC.Head.assignHead2: unexpected first binder for {lem}"
  let hSide ← mkFreshExprSyntheticOpaqueMVar sTy
  let .forallE _ hkTy _ _ := body1.instantiate1 hSide
    | throwError "FC.Head.assignHead2: unexpected second binder for {lem}"
  let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
  g.assign (Lean.mkAppN (Lean.mkConst lem) ((prefixArgs.push hSide).push hk))
  return (hSide.mvarId!, hk.mvarId!)

def proveClosedDecide? (p : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let s ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar p
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| first | rfl | decide))
    if (← getUnsolvedGoals).isEmpty then return some (← instantiateMVars m)
    s.restore; return none
  catch _ => s.restore; return none

/-- Unwrap outer `MData` from `g`'s target with zero `isDefEq` overhead. -/
def unwrapOuterMData (g : MVarId) : TacticM (MVarId × Lean.Expr) := do
  let rawTy ← instantiateMVars (← g.getType)
  let ty := rawTy.consumeMData
  if rawTy.isMData then
    return (← g.change ty (checkDefEq := false), ty)
  return (g, ty)

/-- Unwrap outer `MData` and any `MData` on the `Expr` argument of `wp`/`wpRo`/`wpRoInd` with zero
`isDefEq` overhead, leaving goals without `MData` untouched. -/
def unwrapGoalMData (g : MVarId) : TacticM (MVarId × Lean.Expr) :=
  g.withContext do
    let ty0 ← instantiateMVars (← g.getType)
    let outerMData := ty0.isMData
    let ty1 := if outerMData then ty0.consumeMData.headBeta.consumeMData else ty0.headBeta
    let innerIdx? := (wpView? ty1).bind fun v =>
      if (ty1.getArg! v.exprIdx).headBeta.isMData then some v.exprIdx else none
    if !outerMData && innerIdx?.isNone then
      return (g, ty0)
    let ty2 :=
      if let some idx := innerIdx? then
        let e' := (ty1.getArg! idx).consumeMData.headBeta.consumeMData
        Lean.mkAppN ty1.getAppFn (ty1.getAppArgs.set! idx e')
      else ty1
    if ty2 != ty0 then
      return (← g.change ty2 (checkDefEq := false), ty2)
    return (g, ty2)

/-- Check if `ty` (with outer `MData` stripped) is `wp`/`wpRo`/`wpRoInd` on head expr `headName`. -/
def isWpHeadExpr (ty : Lean.Expr) (headName : Name) : Bool :=
  match wpView? ty with
  | some v => (v.e.consumeMData.headBeta.consumeMData).isAppOf headName
  | none => false

/-- Split a nested `Std.ExtHashMap.sep` expression into flat clauses. -/
partial def sepClauses (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    sepClauses (e.getArg! (e.getAppNumArgs - 2)) ++
      sepClauses (e.getArg! (e.getAppNumArgs - 1))
  else [e]

end FC.Head

end
