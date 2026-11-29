module

public import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import Lean.Meta

/-!
# `framecalc` AC context and proof builder

Builds linear associative-commutative equality proofs over `⋆` and `emp`.
Provides `SepCtx`, `Pf`, `toCanon`, `bringFront`, `permute`, `atomsCongr`, and `castHeap`.
Builds on `LeanQbe.T.Logic.FrameCalc.Lemmas`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta

/-! ## `⋆` context and proof combinators -/

/-- Partial applications of Kraken's `⋆` lemmas at one memory type. -/
structure SepCtx where
  memTy     : Expr
  sepFn     : Expr
  sepArity  : Nat
  empE      : Expr
  assocPre  : Expr
  commPre   : Expr
  commLPre  : Expr
  empSepPre : Expr
  sepEmpPre : Expr
  deriving Inhabited

private def stripArgs (e : Expr) (k : Nat) : Expr :=
  let args := e.getAppArgs
  mkAppN e.getAppFn (args.extract 0 (args.size - k))

def mkSepCtx (memTy : Expr) : MetaM SepCtx := do
  let p0 := Expr.lam `m memTy (mkConst ``True) .default
  let s ← mkAppM ``Std.ExtHashMap.sep #[p0, p0]
  let sepFn := stripArgs s 2
  let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
  let some (_, lhs, _) := (← inferType se).eq? | throwError "framecalc: unexpected `sep_emp`"
  return {
    memTy, sepFn, sepArity := sepFn.getAppNumArgs
    empE := lhs.appArg!
    assocPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_assoc #[p0, p0, p0]) 3
    commPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_comm #[p0, p0]) 2
    commLPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_comm_l #[p0, p0, p0]) 3
    empSepPre := stripArgs (← mkAppM ``Std.ExtHashMap.emp_sep #[p0]) 1
    sepEmpPre := stripArgs se 1 }

def SepCtx.isSep? (sc : SepCtx) (e : Expr) : Option (Expr × Expr) :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs == sc.sepArity + 2 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

def SepCtx.isEmp (sc : SepCtx) (e : Expr) : Bool :=
  e.getAppFn.isConstOf ``Std.ExtHashMap.emp && e.getAppNumArgs == sc.empE.getAppNumArgs

def SepCtx.mkSep (sc : SepCtx) (p q : Expr) : Expr := mkApp2 sc.sepFn p q

/-- `a₁ ⋆ (a₂ ⋆ (… ⋆ aₙ))`; `emp` for no atoms. -/
def SepCtx.canon (sc : SepCtx) (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then sc.empE else
  atoms.pop.foldr (fun a acc => sc.mkSep a acc) atoms.back!

/-- Proofs are `Option Expr`; `none` stands for `rfl`. -/
abbrev Pf := Option Expr

def pTrans : Pf → Pf → MetaM Pf
  | none, h => pure h
  | h, none => pure h
  | some a, some b => some <$> mkEqTrans a b

def pSymm : Pf → MetaM Pf
  | none => pure none
  | some h => some <$> mkEqSymm h

def pGet (h : Pf) (lhs : Expr) : MetaM Expr := match h with
  | some h => pure h
  | none => mkEqRefl lhs

def SepCtx.congrSep (sc : SepCtx) (p q : Expr) (hp hq : Pf) : MetaM Pf := do
  match hp, hq with
  | none, none => return none
  | some hp, none => return some (← mkCongrFun (← mkCongrArg sc.sepFn hp) q)
  | none, some hq => return some (← mkCongrArg (mkApp sc.sepFn p) hq)
  | some hp, some hq => return some (← mkCongr (← mkCongrArg sc.sepFn hp) hq)

/-- `canon L ⋆ canon R = canon (L ++ R)`. -/
partial def SepCtx.appendCanon (sc : SepCtx) (L R : Array Expr) : MetaM Pf := do
  if L.isEmpty then return some (mkApp sc.empSepPre (sc.canon R))
  if R.isEmpty then return some (mkApp sc.sepEmpPre (sc.canon L))
  if L.size == 1 then return none
  let a := L[0]!
  let L' := L.extract 1 L.size
  let h1 := mkApp3 sc.assocPre a (sc.canon L') (sc.canon R)
  let h2 ← sc.appendCanon L' R
  match h2 with
  | none => return some h1
  | some h2 => return some (← mkEqTrans h1 (← mkCongrArg (mkApp sc.sepFn a) h2))

/-- Flatten a `⋆`-tree: atoms and a proof `e = canon atoms`. -/
partial def SepCtx.toCanon (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e
  if sc.isEmp e then return (#[], none)
  if let some (p, q) := sc.isSep? e then
    let (L, hp) ← sc.toCanon p
    let (R, hq) ← sc.toCanon q
    let h1 ← sc.congrSep p q hp hq
    let h2 ← sc.appendCanon L R
    return (L ++ R, ← pTrans h1 h2)
  return (#[e], none)

/-- `canon L = canon (L[i] :: L.eraseIdx i)`. -/
partial def SepCtx.bringFront (sc : SepCtx) (L : Array Expr) (i : Nat) : MetaM Pf := do
  if i == 0 then return none
  let a := L[0]!
  let L1 := L.extract 1 L.size
  let h1 ← sc.bringFront L1 (i - 1)
  let x := L1[i - 1]!
  let rest1 := L1.eraseIdx! (i - 1)
  let h1' ← match h1 with
    | none => pure none
    | some h => pure (some (← mkCongrArg (mkApp sc.sepFn a) h))
  let h2 := if rest1.isEmpty then mkApp2 sc.commPre a x
    else mkApp3 sc.commLPre a x (sc.canon rest1)
  pTrans h1' (some h2)

/-- `canon L = canon (order.map (L[·]))` for a permutation `order`. -/
partial def SepCtx.permute (sc : SepCtx) (L : Array Expr) (order : Array Nat) : MetaM Pf := do
  if L.size ≤ 1 then return none
  let j := order[0]!
  let h1 ← sc.bringFront L j
  let x := L[j]!
  let rest := L.eraseIdx! j
  let order' := (order.extract 1 order.size).map fun k => if k > j then k - 1 else k
  let h2 ← sc.permute rest order'
  let h2' ← match h2 with
    | none => pure none
    | some h => pure (some (← mkCongrArg (mkApp sc.sepFn x) h))
  pTrans h1 h2'

/-- `canon L = canon L'` from pointwise atom equalities. -/
partial def SepCtx.atomsCongr (sc : SepCtx) (L L' : Array Expr) (hs : Array Pf) : MetaM Pf := do
  if hs.all Option.isNone then return none
  if L.size == 1 then return hs[0]!
  let hTail ← sc.atomsCongr (L.extract 1 L.size) (L'.extract 1 L'.size) (hs.extract 1 hs.size)
  sc.congrSep L[0]! (sc.canon (L.extract 1 L.size)) hs[0]! hTail

/-- Transport a heap fact `P m` along `P = Q`. -/
def castHeap (h : Expr) (eq : Pf) (mem : Expr) : MetaM Expr := do
  match eq with
  | none => return h
  | some eq => mkEqMP (← mkCongrFun eq mem) h


end FC
