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
  memTy       : Expr
  predTy      : Expr
  sepFn       : Expr
  sepArity    : Nat
  empE        : Expr
  assocPre    : Expr
  commPre     : Expr
  commLPre    : Expr
  empSepPre   : Expr
  sepEmpPre   : Expr
  treePermPre : Expr
  treeFlatPre : Expr
  exprPermPre : Expr
  deriving Inhabited

private def stripArgs (e : Expr) (k : Nat) : Expr :=
  let args := e.getAppArgs
  mkAppN e.getAppFn (args.extract 0 (args.size - k))

def mkSepCtx (memTy : Expr) : MetaM SepCtx := do
  let predTy := Expr.forallE `m memTy (mkSort .zero) .default
  let p0 := Expr.lam `m memTy (mkConst ``True) .default
  let s ← mkAppM ``Std.ExtHashMap.sep #[p0, p0]
  let sepFn := stripArgs s 2
  let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
  let some (_, lhs, _) := (← inferType se).eq? | throwError "framecalc: unexpected `sep_emp`"
  let emptyTree := mkApp (mkConst ``LeanQbe.T.FC.SepTree.empty) predTy
  let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let empExpr := mkConst ``LeanQbe.T.FC.SepExpr.emp
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let tpApp ← mkAppM ``LeanQbe.T.FC.sepTreePick_eq_of_perm #[emptyTree, nilNat, nilNat, hTrue]
  let tfApp ← mkAppM ``LeanQbe.T.FC.sepExpr_to_treePick #[emptyTree, empExpr]
  let epApp ← mkAppM ``LeanQbe.T.FC.sepExpr_eq_of_perm #[emptyTree, empExpr, empExpr, hTrue]
  return {
    memTy, predTy, sepFn, sepArity := sepFn.getAppNumArgs
    empE := lhs.appArg!
    assocPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_assoc #[p0, p0, p0]) 3
    commPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_comm #[p0, p0]) 2
    commLPre := stripArgs (← mkAppM ``Std.ExtHashMap.sep_comm_l #[p0, p0, p0]) 3
    empSepPre := stripArgs (← mkAppM ``Std.ExtHashMap.emp_sep #[p0]) 1
    sepEmpPre := stripArgs se 1
    treePermPre := stripArgs tpApp 4
    treeFlatPre := stripArgs tfApp 2
    exprPermPre := stripArgs epApp 4 }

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

private def mkExprList0 (elemTy : Expr) (xs : Array Expr) : Expr :=
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) elemTy
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) elemTy
  xs.foldr (fun x acc => mkApp2 consFn x acc) nilE

private def mkNatIdxList (idxs : Array Nat) : Expr :=
  mkExprList0 (mkConst ``Nat) (idxs.map mkRawNatLit)

/-- Build a balanced `SepTree predTy` expression over `atoms[lo..hi)`. -/
private partial def mkSepTreeExpr (predTy : Expr) (atoms : Array Expr) (lo hi : Nat) : Expr :=
  let len := hi - lo
  if len == 0 then
    mkApp (mkConst ``LeanQbe.T.FC.SepTree.empty) predTy
  else if len == 1 then
    mkApp2 (mkConst ``LeanQbe.T.FC.SepTree.leaf) predTy atoms[lo]!
  else
    let half := len / 2
    let mid := lo + half
    let lE := mkSepTreeExpr predTy atoms lo mid
    let rE := mkSepTreeExpr predTy atoms mid hi
    mkApp4 (mkConst ``LeanQbe.T.FC.SepTree.node) predTy (mkRawNatLit half) lE rE

/-- Flatten `e` syntactically into `(atoms, reflectedSepExpr, isAlreadyCanon)`. -/
private partial def reflectSepTree (sc : SepCtx) (e0 : Expr) (atoms0 : Array Expr) :
    MetaM (Array Expr × Expr × Bool) := do
  let e ← instantiateMVars e0
  if sc.isEmp e then
    return (atoms0, mkConst ``LeanQbe.T.FC.SepExpr.emp, atoms0.isEmpty)
  if let some (p, q) := sc.isSep? e then
    let startSz := atoms0.size
    let (atoms1, lRefl, _) ← reflectSepTree sc p atoms0
    let singleLeft := atoms1.size == startSz + 1 && !sc.isEmp (← instantiateMVars p) &&
      (sc.isSep? (← instantiateMVars p)).isNone
    let (atoms2, rRefl, rCanon) ← reflectSepTree sc q atoms1
    let nonEmptyRight := atoms2.size > atoms1.size
    let sepRefl := mkApp2 (mkConst ``LeanQbe.T.FC.SepExpr.sep) lRefl rRefl
    return (atoms2, sepRefl, singleLeft && nonEmptyRight && rCanon)
  let idx := atoms0.size
  let atomRefl := mkApp (mkConst ``LeanQbe.T.FC.SepExpr.atom) (mkRawNatLit idx)
  return (atoms0.push e, atomRefl, true)

/-- Zero-allocation atom counter capped at `cap` so small trees avoid allocating `SepExpr`. -/
private partial def countSepAtomsCap (sc : SepCtx) (cap : Nat) (e : Expr) : Nat :=
  if cap == 0 then 0
  else if sc.isEmp e then 0
  else if let some (p, q) := sc.isSep? e then
    let cL := countSepAtomsCap sc cap p
    if cL ≥ cap then cap else min cap (cL + countSepAtomsCap sc (cap - cL) q)
  else 1

/-- Small-tree `toCanon` fast path using `sep_assoc` / `emp_sep` / `sep_emp`. -/
private partial def SepCtx.toCanonSmall (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e
  if sc.isEmp e then return (#[], none)
  if let some (p, q) := sc.isSep? e then
    let (L, hp) ← sc.toCanonSmall p
    let (R, hq) ← sc.toCanonSmall q
    let h1 ← sc.congrSep p q hp hq
    let h2 ← sc.appendCanon L R
    return (L ++ R, ← pTrans h1 h2)
  return (#[e], none)

/-- Flatten a `⋆`-tree: atoms and a proof `e = canon atoms` (zero-allocation small-tree path below
`22` atoms; `O(N)` reflective `sepExpr_to_treePick` proof for `≥ 22` non-canonical atoms). -/
partial def SepCtx.toCanon (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e
  if countSepAtomsCap sc 22 e < 22 then
    return ← sc.toCanonSmall e
  let (atoms, reflE, isCanon) ← reflectSepTree sc e #[]
  if isCanon then
    return (atoms, none)
  if atoms.size < 22 then
    return ← sc.toCanonSmall e
  let treeE := mkSepTreeExpr sc.predTy atoms 0 atoms.size
  let rawPf := mkApp2 sc.treeFlatPre treeE reflE
  let eqTy ← mkEq e (sc.canon atoms)
  return (atoms, some (mkApp2 (mkConst ``id [Level.zero]) eqTy rawPf))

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

/-- `canon L = canon (order.map (L[·]))` for a permutation `order`. Uses `comm`/`commL` below `22`
atoms and reflective `O(N)` `sepTreePick_eq_of_perm` for `L.size ≥ 22`. -/
partial def SepCtx.permute (sc : SepCtx) (L : Array Expr) (order : Array Nat) : MetaM Pf := do
  if L.size ≤ 1 then return none
  if order.size == L.size && (Id.run do
      for i in [:order.size] do
        if order[i]! != i then return false
      return true) then
    return none
  if L.size < 22 then
    let j := order[0]!
    let h1 ← sc.bringFront L j
    let x := L[j]!
    let rest := L.eraseIdx! j
    let order' := (order.extract 1 order.size).map fun k => if k > j then k - 1 else k
    let h2 ← sc.permute rest order'
    let h2' ← match h2 with
      | none => pure none
      | some h => pure (some (← mkCongrArg (mkApp sc.sepFn x) h))
    return ← pTrans h1 h2'
  let treeE := mkSepTreeExpr sc.predTy L 0 L.size
  let lE := mkNatIdxList (Array.range L.size)
  let rE := mkNatIdxList order
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let rawPf := mkApp4 sc.treePermPre treeE lE rE hTrue
  let eqTy ← mkEq (sc.canon L) (sc.canon (order.map (L[·]!)))
  return some (mkApp2 (mkConst ``id [Level.zero]) eqTy rawPf)

private partial def reflectSepTreeReducible (sc : SepCtx) (e0 : Expr) (atoms0 : Array Expr) :
    MetaM (Array Expr × Expr × Bool) := do
  let e ← instantiateMVars e0
  let eClean := e.cleanupAnnotations.headBeta
  let step (cur : Expr) (peeled : Bool) : MetaM (Option (Array Expr × Expr × Bool)) := do
    if sc.isEmp cur then
      return some (atoms0, mkConst ``LeanQbe.T.FC.SepExpr.emp, atoms0.isEmpty && !peeled)
    if let some (p, q) := sc.isSep? cur then
      let startSz := atoms0.size
      let (atoms1, lRefl, lCan) ← reflectSepTreeReducible sc p atoms0
      let singleLeft := atoms1.size == startSz + 1 && lCan
      let (atoms2, rRefl, rCan) ← reflectSepTreeReducible sc q atoms1
      let nonEmptyRight := atoms2.size > atoms1.size
      let sepRefl := mkApp2 (mkConst ``LeanQbe.T.FC.SepExpr.sep) lRefl rRefl
      return some (atoms2, sepRefl, !peeled && singleLeft && nonEmptyRight && rCan)
    return none
  if let some res ← step eClean (eClean != e) then return res
  let eW := (← whnfR eClean).cleanupAnnotations.headBeta
  if eW != eClean then
    if let some res ← step eW true then return res
  let idx := atoms0.size
  let atomRefl := mkApp (mkConst ``LeanQbe.T.FC.SepExpr.atom) (mkRawNatLit idx)
  return (atoms0.push e, atomRefl, true)

/-- Flatten a `⋆`-tree, additionally unfolding `@[reducible]` wrappers whose `whnfR` exposes `⋆` or
`emp` at the head (while keeping atomic predicates intact). -/
partial def SepCtx.toCanonReducible (sc : SepCtx) (e0 : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e0
  let (atoms, reflE, isCanon) ← reflectSepTreeReducible sc e #[]
  if isCanon then return (atoms, none)
  if atoms.size ≥ 22 then
    let treeE := mkSepTreeExpr sc.predTy atoms 0 atoms.size
    let rawPf := mkApp2 sc.treeFlatPre treeE reflE
    let eqTy ← mkEq e (sc.canon atoms)
    return (atoms, some (mkApp2 (mkConst ``id [Level.zero]) eqTy rawPf))
  let eClean := e.cleanupAnnotations.headBeta
  let step (cur : Expr) : MetaM (Option (Array Expr × Pf)) := do
    if sc.isEmp cur then return some (#[], none)
    if let some (p, q) := sc.isSep? cur then
      let (L, hp) ← sc.toCanonReducible p
      let (R, hq) ← sc.toCanonReducible q
      let h1 ← sc.congrSep p q hp hq
      let h2 ← sc.appendCanon L R
      return some (L ++ R, ← pTrans h1 h2)
    return none
  if let some (atoms, h) ← step eClean then
    if eClean == e then return (atoms, h)
    let h0 ← mkExpectedTypeHint (← mkEqRefl eClean) (← mkEq e eClean)
    return (atoms, ← pTrans (some h0) h)
  let eW := (← whnfR eClean).cleanupAnnotations.headBeta
  if eW != eClean then
    if let some (atoms, h) ← step eW then
      let h0 ← mkExpectedTypeHint (← mkEqRefl eW) (← mkEq e eW)
      return (atoms, ← pTrans (some h0) h)
  return (#[e], none)

/-- `canon L = canon L'` from pointwise atom equalities. -/
partial def SepCtx.atomsCongr (sc : SepCtx) (L L' : Array Expr) (hs : Array Pf) : MetaM Pf := do
  if L.isEmpty || hs.all Option.isNone then return none
  if L.size == 1 then return hs[0]!
  let hTail ← sc.atomsCongr (L.extract 1 L.size) (L'.extract 1 L'.size) (hs.extract 1 hs.size)
  sc.congrSep L[0]! (sc.canon (L.extract 1 L.size)) hs[0]! hTail

private def matchPermAtoms? (L R : Array Expr) : MetaM (Option (Array Nat × Array Pf)) := do
  if L.size != R.size then return none
  let n := L.size
  let mut used := Array.replicate n false
  let mut order : Array (Option Nat) := Array.replicate n none
  let mut eqs : Array Pf := Array.replicate n none
  for j in [:n] do
    let rj := R[j]!
    for i in [:n] do
      if !used[i]! && L[i]! == rj then
        used := used.set! i true
        order := order.set! j (some i)
        break
  for j in [:n] do
    if order[j]!.isSome then continue
    let rj := R[j]!
    let mut found := false
    for i in [:n] do
      if used[i]! then continue
      let li := L[i]!
      if ← withNewMCtxDepth (isDefEq li rj) then
        used := used.set! i true
        order := order.set! j (some i)
        if li != rj then
          eqs := eqs.set! j (some (← mkExpectedTypeHint (← mkEqRefl rj) (← mkEq li rj)))
        found := true
        break
    unless found do return none
  return some (order.map (·.get!), eqs)

/-- Reflect `rhs` against a pre-indexed `L` array if every atom of `rhs` is syntactically equal to
an unused atom of `L`. -/
private partial def reflectRhsAgainst (sc : SepCtx) (L : Array Expr) (e0 : Expr)
    (used0 : Array Bool) : MetaM (Option (Expr × Array Bool × Nat)) := do
  let e ← instantiateMVars e0
  if sc.isEmp e then
    return some (mkConst ``LeanQbe.T.FC.SepExpr.emp, used0, 0)
  if let some (p, q) := sc.isSep? e then
    let some (lRefl, used1, c1) ← reflectRhsAgainst sc L p used0 | return none
    let some (rRefl, used2, c2) ← reflectRhsAgainst sc L q used1 | return none
    return some (mkApp2 (mkConst ``LeanQbe.T.FC.SepExpr.sep) lRefl rRefl, used2, c1 + c2)
  for i in [:L.size] do
    if !used0[i]! && L[i]! == e then
      let atomE := mkApp (mkConst ``LeanQbe.T.FC.SepExpr.atom) (mkRawNatLit i)
      return some (atomE, used0.set! i true, 1)
  return none

/-- Prove `lhs = rhs` as an AC permutation over `⋆` and `emp` in `O(N)`. -/
def SepCtx.provePermEq? (sc : SepCtx) (lhs rhs : Expr) (allowReducible : Bool := true) :
    MetaM (Option Pf) := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then return some none
  -- Fast single-term reflective path when ≥ 4 atoms match syntactically
  let (atomsL, lhsRefl, _) ← reflectSepTree sc lhs #[]
  if atomsL.size ≥ 4 then
    if let some (rhsRefl, _, cntR) ←
        reflectRhsAgainst sc atomsL rhs (Array.replicate atomsL.size false) then
      if cntR == atomsL.size then
        let treeE := mkSepTreeExpr sc.predTy atomsL 0 atomsL.size
        let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        let rawPf := mkApp4 sc.exprPermPre treeE lhsRefl rhsRefl hTrue
        let eqTy ← mkEq lhs rhs
        return some (some (mkApp2 (mkConst ``id [Level.zero]) eqTy rawPf))
  let tryWith (canonFn : Expr → MetaM (Array Expr × Pf)) : MetaM (Option Pf) := do
    let (L, hL) ← canonFn lhs
    let (R, hR) ← canonFn rhs
    let some (order, atomEqs) ← matchPermAtoms? L R | return none
    let hPerm ← sc.permute L order
    let L' := order.map (L[·]!)
    let hCongr ← sc.atomsCongr L' R atomEqs
    let pf? ← pTrans hL (← pTrans hPerm (← pTrans hCongr (← pSymm hR)))
    match pf? with
    | some pf => return some (some (← mkExpectedTypeHint pf (← mkEq lhs rhs)))
    | none =>
      if lhs == rhs then return some none
      return some (some (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)))
  if let some res ← tryWith sc.toCanon then return some res
  if allowReducible then
    if let some res ← tryWith sc.toCanonReducible then return some res
  return none

/-- Transport a heap fact `P m` along `P = Q`. -/
def castHeap (h : Expr) (eq : Pf) (mem : Expr) : MetaM Expr := do
  match eq with
  | none => return h
  | some eq => mkEqMP (← mkCongrFun eq mem) h


end FC
