module

public import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import Lean.Meta

/-!
# `framecalc` AC context and proof builder

Builds linear associative-commutative equality proofs over `⋆` and `emp`.
Provides `SepCtx`, `Pf`, `toCanon`, `bringFront`, `permute`, `atomsCongr`, `provePermEq?`,
`provePermEqWithDiag?`, `matchAtomsCore`, `unfoldExplicitTargets`, and `castHeap`.
Builds on `LeanQbe.T.Logic.FrameCalc.Lemmas`.

Key safety invariants:
1. **Kernel-safe reflective proofs**: every reflective `SepTree`/`SepExpr` proof term
   (`sepExpr_eq_of_perm`, `sepTreePick_eq_of_perm`, `sepExpr_to_treePick`) lambda-abstracts
   all concrete spatial atoms into opaque De Bruijn `.bvar`s and applies the real atoms once
   on the outside. This prevents Lean's kernel `lazy_delta_reduction_step` from unfolding
   high-height user spatial predicates (`mapSlotArray`, `AllocHeapInv`, `HashMap.At`, ...)
   before low-height `SepTree.get` (`regular(5)`), eliminating multi-GiB RSS spikes AND avoiding
   3× duplication of atom terms in `.olean.private`.
2. **Two-phase transparency-guarded atom matching**: matches syntactically (`==`) first, then
   under head-filtered `reducible + zetaDelta` (peeling `abbrev` aliases like `mapHdr`/`mapTail`
   and local `let` bindings without unfolding semireducible `def`s), then head-filtered
   `reducible + instances + zetaDelta` for numeral/instance spellings. Never triggers unbounded
   `.default`-transparency `isDefEq` on opaque spatial wrappers; callers opt in explicitly via
   `unfoldConsts` / `unfoldLets`.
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

/-! ## Bounded transparency helpers & explicit opt-in unfolding -/

/-- Run `x` at `.reducible` transparency with local `let`-binding (`zetaDelta`) enabled.
Unfolds `abbrev`s (`mapHdr`, `mapTail`, `Ws.At`, `PairWrap`) and local `let`s (`idx`, `R_tail`),
while keeping all semireducible `def`s (`bytes`, `region`, `AllocHeapInv`, `mapSlotArray`, ...)
strictly opaque. -/
def withReducibleZeta {α : Type} (x : MetaM α) : MetaM α :=
  withReducible <| withConfig (fun c => { c with zeta := true, zetaDelta := true }) x

/-- Run `x` at `.instances` transparency with local `let`-binding (`zetaDelta`) enabled.
Additionally reduces numeral/typeclass instances (e.g. `0#64` vs `BitVec.ofNat 64 0`), while
keeping user spatial `def`s strictly opaque. -/
def withReducibleInstancesZeta {α : Type} (x : MetaM α) : MetaM α :=
  withReducibleAndInstances <| withConfig (fun c => { c with zeta := true, zetaDelta := true }) x

/-- Weak-head normal form at `.reducible` transparency with `zetaDelta := true`. -/
def whnfRZeta (e : Expr) : MetaM Expr :=
  withReducibleZeta (whnf e)

/-- Bounded targeted unfolding of explicitly requested constant names and/or local `let` fvars.
Never unfolds any definition outside `(constNames, letFVars)` and checks heartbeats each pass. -/
def unfoldExplicitTargets (e : Expr) (constNames : Array Name) (letFVars : Array FVarId)
    (maxPasses : Nat := 32) : MetaM Expr := do
  if constNames.isEmpty && letFVars.isEmpty then return e
  let mut cur ← instantiateMVars e
  for _ in [:maxPasses] do
    Core.checkSystem "framecalc.fperm.unfold"
    let mut next := cur
    if !letFVars.isEmpty then
      let lctx ← getLCtx
      next ← Meta.transform next (pre := fun sub => do
        if let .fvar id := sub then
          if letFVars.contains id then
            if let some d := lctx.find? id then
              if let some val := d.value? then
                return .visit val.headBeta
        return .continue)
    if !constNames.isEmpty then
      next ← Meta.deltaExpand next (fun n => constNames.contains n)
    next := next.headBeta
    if next == cur then break
    cur := next
  return cur

/-! ## Meta-level reflected `⋆`-trees and kernel-safe lambda abstraction -/

/-- Meta-level syntax tree of a `⋆`/`emp` expression over atom indices. -/
private inductive RTree where
  | emp
  | atom (idx : Nat)
  | sep (l r : RTree)
  deriving Inhabited

private def RTree.toSepExpr : RTree → Expr
  | .emp => mkConst ``LeanQbe.T.FC.SepExpr.emp
  | .atom i => mkApp (mkConst ``LeanQbe.T.FC.SepExpr.atom) (mkRawNatLit i)
  | .sep l r => mkApp2 (mkConst ``LeanQbe.T.FC.SepExpr.sep) l.toSepExpr r.toSepExpr

private def RTree.toPredExpr (sc : SepCtx) (atoms : Array Expr) : RTree → Expr
  | .emp => sc.empE
  | .atom i => atoms[i]!
  | .sep l r => sc.mkSep (l.toPredExpr sc atoms) (r.toPredExpr sc atoms)

private def RTree.mapIdx (f : Nat → Nat) : RTree → RTree
  | .emp => .emp
  | .atom i => .atom (f i)
  | .sep l r => .sep (l.mapIdx f) (r.mapIdx f)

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

/-- True when `e` could be unfolded by Lean's kernel `lazy_delta_reduction_step` (any compound
expression or `let`-bound fvar). Bare non-`let` `.fvar`s are already kernel-opaque and 1 object,
so they need no lambda wrapper. -/
private def needsKernelAbstraction (lctx : LocalContext) (e : Expr) : Bool :=
  match e with
  | .fvar id =>
    match lctx.find? id with
    | some d => d.isLet
    | none => true
  | _ => true

/-- Abstract compound and `let`-bound `atoms` (deduplicating identical expressions) into De Bruijn
`.bvar`s inside a closed lambda `fun a … a => mkBody bvars`, then apply to the unique concrete
atoms once. Bare non-`let` `.fvar`s are left unabstracted (zero `.lam`/`.app` overhead).

Inside `mkBody bvars`, every atom is either an opaque `.bvar` or an opaque non-`let` `.fvar`, so
Lean's kernel NEVER unfolds user spatial definitions (which have higher definition height than
`SepTree.get` / `SepExpr.eval`) during `lazy_delta_reduction_step`, and each distinct compound atom
appears only once in the proof term. -/
private def mkAbstractedAtomsApp (lctx : LocalContext) (predTy : Expr) (atoms : Array Expr)
    (mkBody : Array Expr → Expr) : Expr := Id.run do
  let mut uniq : Array Expr := #[]
  let mut slotMap : Array (Option Nat) := Array.mkEmpty atoms.size
  for a in atoms do
    if !needsKernelAbstraction lctx a then
      slotMap := slotMap.push none
    else
      let mut found? : Option Nat := none
      for u in [:uniq.size] do
        if uniq[u]! == a then
          found? := some u
          break
      match found? with
      | some u => slotMap := slotMap.push (some u)
      | none =>
        slotMap := slotMap.push (some uniq.size)
        uniq := uniq.push a
  let k := uniq.size
  if k == 0 then
    return mkBody atoms
  let mut bodyAtoms : Array Expr := Array.mkEmpty atoms.size
  for i in [:atoms.size] do
    match slotMap[i]! with
    | some u => bodyAtoms := bodyAtoms.push (Expr.bvar (k - 1 - u))
    | none => bodyAtoms := bodyAtoms.push atoms[i]!
  let mut lam := mkBody bodyAtoms
  for _ in [:k] do
    lam := Expr.lam `a predTy lam .default
  return mkAppN lam uniq

private def mkPredEqExpr (sc : SepCtx) (lhs rhs : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) sc.predTy lhs rhs

/-- Build a kernel-safe lambda-abstracted proof of `rt.toPredExpr sc atoms = sc.canon atoms`. -/
private def mkReflToCanonPf (lctx : LocalContext) (sc : SepCtx) (atoms : Array Expr)
    (rt : RTree) : Expr :=
  let reflE := rt.toSepExpr
  mkAbstractedAtomsApp lctx sc.predTy atoms fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp2 sc.treeFlatPre treeAbs reflE
    let eqTyAbs := mkPredEqExpr sc (rt.toPredExpr sc bvars) (sc.canon bvars)
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

/-- Build a kernel-safe lambda-abstracted proof of `sc.canon L = sc.canon (order.map (L[·]))`. -/
private def mkReflPermutePf (lctx : LocalContext) (sc : SepCtx) (L : Array Expr)
    (order : Array Nat) : Expr :=
  let lE := mkNatIdxList (Array.range L.size)
  let rE := mkNatIdxList order
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkAbstractedAtomsApp lctx sc.predTy L fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp4 sc.treePermPre treeAbs lE rE hTrue
    let eqTyAbs := mkPredEqExpr sc (sc.canon bvars) (sc.canon (order.map (bvars[·]!)))
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

/-- Build a kernel-safe lambda-abstracted single-term proof of
`rtL.toPredExpr sc atomsL = rtR.toPredExpr sc atomsL`. -/
private def mkReflExprPermPf (lctx : LocalContext) (sc : SepCtx) (atomsL : Array Expr)
    (rtL rtR : RTree) : Expr :=
  let lhsRefl := rtL.toSepExpr
  let rhsRefl := rtR.toSepExpr
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkAbstractedAtomsApp lctx sc.predTy atomsL fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp4 sc.exprPermPre treeAbs lhsRefl rhsRefl hTrue
    let eqTyAbs := mkPredEqExpr sc (rtL.toPredExpr sc bvars) (rtR.toPredExpr sc bvars)
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

/-- Flatten `e` syntactically into `(atoms, rt, isAlreadyCanon)`. -/
private partial def reflectSepTree (sc : SepCtx) (e0 : Expr) (atoms0 : Array Expr := #[]) :
    MetaM (Array Expr × RTree × Bool) := do
  let e ← instantiateMVars e0
  if sc.isEmp e then
    return (atoms0, .emp, atoms0.isEmpty)
  if let some (p, q) := sc.isSep? e then
    let startSz := atoms0.size
    let (atoms1, lRt, _) ← reflectSepTree sc p atoms0
    let pI ← instantiateMVars p
    let singleLeft := atoms1.size == startSz + 1 && !sc.isEmp pI && (sc.isSep? pI).isNone
    let (atoms2, rRt, rCanon) ← reflectSepTree sc q atoms1
    let nonEmptyRight := atoms2.size > atoms1.size
    return (atoms2, .sep lRt rRt, singleLeft && nonEmptyRight && rCanon)
  let idx := atoms0.size
  return (atoms0.push e, .atom idx, true)

/-- Zero-allocation atom counter capped at `cap` so small trees avoid allocating `RTree`. -/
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
`8` atoms; `O(N)` kernel-safe lambda-abstracted reflective proof for `≥ 8` non-canonical). -/
partial def SepCtx.toCanon (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e
  if countSepAtomsCap sc 8 e < 8 then
    return ← sc.toCanonSmall e
  let (atoms, rt, isCanon) ← reflectSepTree sc e #[]
  if isCanon then
    return (atoms, none)
  if atoms.size < 8 then
    return ← sc.toCanonSmall e
  let pf0 := mkReflToCanonPf (← getLCtx) sc atoms rt
  let lhsTree := rt.toPredExpr sc atoms
  let pf ← if lhsTree == e then pure pf0
    else mkExpectedTypeHint pf0 (← mkEq e (sc.canon atoms))
  return (atoms, some pf)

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

/-- Count inversions of `order` up to `cap` in `O(N^2)` for small `order.size`. -/
private def countInversionsCap (order : Array Nat) (cap : Nat) : Nat := Id.run do
  let mut inv := 0
  for i in [:order.size] do
    let oi := order[i]!
    for j in [i + 1 : order.size] do
      if oi > order[j]! then
        inv := inv + 1
        if inv ≥ cap then return inv
  return inv

/-- `canon L = canon (order.map (L[·]))` for a permutation `order`. Uses `comm`/`commL` for
few-inversion small permutations and kernel-safe lambda-abstracted reflective `O(N)`
`sepTreePick_eq_of_perm` once `L.size ≥ 12` or `L.size ≥ 5` with `≥ 5` inversions. -/
partial def SepCtx.permute (sc : SepCtx) (L : Array Expr) (order : Array Nat) : MetaM Pf := do
  if L.size ≤ 1 then return none
  if order.size == L.size && (Id.run do
      for i in [:order.size] do
        if order[i]! != i then return false
      return true) then
    return none
  let useReflective := L.size ≥ 12 || (L.size ≥ 5 && countInversionsCap order 5 ≥ 5)
  if !useReflective then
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
  return some (mkReflPermutePf (← getLCtx) sc L order)

/-- Flatten `e` into `(atoms, rt, isAlreadyCanon)`, additionally peeling `@[reducible]` wrappers
and local `let` definitions whose `whnfRZeta` exposes `⋆` or `emp` at the head (while keeping
atomic predicates intact). -/
private partial def reflectSepTreeReducible (sc : SepCtx) (e0 : Expr) (atoms0 : Array Expr := #[]) :
    MetaM (Array Expr × RTree × Bool) := do
  let e ← instantiateMVars e0
  let eClean := e.cleanupAnnotations.headBeta
  let step (cur : Expr) (peeled : Bool) : MetaM (Option (Array Expr × RTree × Bool)) := do
    if sc.isEmp cur then
      return some (atoms0, .emp, atoms0.isEmpty && !peeled)
    if let some (p, q) := sc.isSep? cur then
      let startSz := atoms0.size
      let (atoms1, lRt, lCan) ← reflectSepTreeReducible sc p atoms0
      let singleLeft := atoms1.size == startSz + 1 && lCan
      let (atoms2, rRt, rCan) ← reflectSepTreeReducible sc q atoms1
      let nonEmptyRight := atoms2.size > atoms1.size
      return some (atoms2, .sep lRt rRt, !peeled && singleLeft && nonEmptyRight && rCan)
    return none
  if let some res ← step eClean (eClean != e) then return res
  let eW := (← whnfRZeta eClean).cleanupAnnotations.headBeta
  if eW != eClean then
    if let some res ← step eW true then return res
  let idx := atoms0.size
  return (atoms0.push e, .atom idx, true)

/-- Flatten a `⋆`-tree, additionally unfolding `@[reducible]` wrappers and local `let` definitions
whose `whnfRZeta` exposes `⋆` or `emp` at the head (while keeping atomic predicates intact). -/
partial def SepCtx.toCanonReducible (sc : SepCtx) (e0 : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instantiateMVars e0
  let (atoms, rt, isCanon) ← reflectSepTreeReducible sc e #[]
  if isCanon then return (atoms, none)
  if atoms.size ≥ 22 then
    let pf0 := mkReflToCanonPf (← getLCtx) sc atoms rt
    let lhsTree := rt.toPredExpr sc atoms
    let pf ← if lhsTree == e then pure pf0
      else mkExpectedTypeHint pf0 (← mkEq e (sc.canon atoms))
    return (atoms, some pf)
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
  let eW := (← whnfRZeta eClean).cleanupAnnotations.headBeta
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

/-- Flatten `e` into its `⋆`-atoms, peeling `@[reducible]` wrappers and local `let` definitions
whose `whnfRZeta` exposes `⋆` or `emp` at the head. -/
def SepCtx.flattenAtomsReducible (sc : SepCtx) (e : Expr) : MetaM (Array Expr) :=
  return (← reflectSepTreeReducible sc e #[]).1

/-- Tree-shaped congruence `rt.toPredExpr sc L' = rt.toPredExpr sc R` from pointwise equalities
`hs[j] : L'[j] = R[j]`, emitting zero proof nodes for branches with all-`none` equalities. -/
private partial def SepCtx.treeCongr (sc : SepCtx) (L' R : Array Expr) (hs : Array Pf) :
    RTree → MetaM Pf
  | .emp => return none
  | .atom j => return hs[j]!
  | .sep l r => do
    let hl ← sc.treeCongr L' R hs l
    let hr ← sc.treeCongr L' R hs r
    sc.congrSep (l.toPredExpr sc L') (r.toPredExpr sc L') hl hr

/-! ## Two-phase transparency-guarded atom matching -/

/-- Cheap reducible-head discriminator to reject incompatible atoms in `O(1)` before `isDefEq`. -/
private inductive AtomHeadKey where
  | const (name : Name) (arity : Nat)
  | fvar (id : FVarId) (arity : Nat)
  | other
  deriving BEq, Inhabited

private def atomHeadKey (e0 : Expr) : MetaM AtomHeadKey := do
  let e := (← whnfRZeta e0).cleanupAnnotations.headBeta
  match e.getAppFn with
  | .const n _ => return .const n e.getAppNumArgs
  | .fvar id => return .fvar id e.getAppNumArgs
  | _ => return .other

private def AtomHeadKey.compatible : AtomHeadKey → AtomHeadKey → Bool
  | .other, _ | _, .other => true
  | a, b => a == b

/-- Result of matching target atoms `R` against source atoms `L`. -/
structure AtomMatchResult where
  /-- For `j < R.size`, `some (i, eqPf?)` when `R[j]` matches `L[i]` (`eqPf? : L[i] = R[j]`). -/
  matched : Array (Option (Nat × Pf))
  /-- Marks which indices of `L` were consumed. -/
  usedL   : Array Bool

/-- Check whether `e` is an assignable bare metavariable (a frame hole `?F`). -/
private def isBareFrameMVar (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  match e.cleanupAnnotations with
  | .mvar id => id.isAssignable
  | _ => return false

/-- Find the unique bare assignable frame metavariable index in `R`, if any.
Returns `some none` if no bare frame mvar is present, `some (some j)` if a unique one is at `j`
(and does not occur elsewhere in `L` or `R`), or `none` if multiple/aliased frame mvars occur. -/
def findUniqueFrameMVar? (L R : Array Expr) : MetaM (Option (Option Nat)) := do
  let mut frame? : Option (Nat × MVarId) := none
  for j in [:R.size] do
    let rj := (← instantiateMVars R[j]!).cleanupAnnotations
    if let .mvar id := rj then
      if ← id.isAssignable then
        if frame?.isSome then return none
        frame? := some (j, id)
  let some (fIdx, fId) := frame? | return some none
  for a in L do
    if (← instantiateMVars a).hasMVar then
      if (← getMVarsNoDelayed (← instantiateMVars a)).contains fId then return none
  for j in [:R.size] do
    if j == fIdx then continue
    if (← instantiateMVars R[j]!).hasMVar then
      if (← getMVarsNoDelayed (← instantiateMVars R[j]!)).contains fId then return none
  return some (some fIdx)

private def isHeapPredTyQuick (ty : Expr) : MetaM Bool := do
  if let .forallE _ d b _ := (← whnfR ty) then
    return !b.hasLooseBVars && b.isProp && (← whnfR d).isAppOf ``Std.ExtHashMap
  return false

/-- Run a boolean `MetaM` check under a tight local heartbeat budget so a failing `.default`
argument comparison can never spin or spike memory. -/
private def withBoundedHeartbeatsBool (budget : Nat) (x : MetaM Bool) : MetaM Bool := do
  let saved ← saveState
  let cur ← IO.getNumHeartbeats
  let c ← readThe Core.Context
  let rem := if c.maxHeartbeats == 0 then budget
    else c.maxHeartbeats - min c.maxHeartbeats (cur - c.initHeartbeats)
  let cap := min rem budget
  if cap == 0 then return false
  tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := cur, maxHeartbeats := cap }) x)
    (fun e => do
      restoreState saved
      if e.isMaxHeartbeat || e.isMaxRecDepth then return false
      let msg ← e.toMessageData.toString
      if (msg.splitOn "maximum number of heartbeats").length > 1 then return false
      throw e)

/-- Head-locked argument-by-argument defeq check between two spatial atoms sharing the exact same
`whnfRZeta` head and arity. Never unfolds the spatial predicate head itself (nor any `Mem → Prop`
sub-argument at `.default` transparency, recursing structurally on nested `Mem → Prop` wrappers
like `WithDom` / `OptDom` up to `depth`); only pure value arguments (e.g. `id (id pk)` vs `pk`,
`BitVec.toNat 1` vs `1`, `(Ws6.lens …).set` vs `Ws6.set`) may use a heartbeat-bounded `.default`
check. -/
private partial def sameHeadArgsDefEqBounded? (li rj : Expr) (argBudget : Nat := 10000)
    (depth : Nat := 4) : MetaM Bool := do
  let lW := (← whnfRZeta li).cleanupAnnotations.headBeta
  let rW := (← whnfRZeta rj).cleanupAnnotations.headBeta
  let fnL := lW.getAppFn
  let fnR := rW.getAppFn
  unless (fnL.isConst && fnR.isConst && fnL.constName! == fnR.constName!) ||
      (fnL.isFVar && fnL == fnR) do
    return false
  let argsL := lW.getAppArgs
  let argsR := rW.getAppArgs
  unless argsL.size == argsR.size do return false
  unless ← withNewMCtxDepth (withReducibleZeta (isDefEq fnL fnR)) do return false
  for k in [:argsL.size] do
    let a := argsL[k]!
    let b := argsR[k]!
    if a == b then continue
    if ← withNewMCtxDepth (withReducibleZeta (isDefEq a b)) then continue
    if ← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq a b)) then continue
    if ← isHeapPredTyQuick (← inferType a) then
      if depth == 0 then return false
      unless ← sameHeadArgsDefEqBounded? a b argBudget (depth - 1) do return false
      continue
    let ok ← withBoundedHeartbeatsBool argBudget (withNewMCtxDepth (withDefault (isDefEq a b)))
    unless ok do return false
  return true

/-- Two-phase, transparency-guarded atom matcher (`L` source atoms vs `R` target atoms):
- Phase 0: exact syntactic/pointer `==` (0 MetaM reductions).
- Phase 1a: head-filtered `reducible + zetaDelta` `isDefEq` (never unfolds semireducible `def`s).
- Phase 1b: head-filtered `reducible + instances + zetaDelta` `isDefEq` (numeral/instance spelling).
- Phase 1c: head-locked, heartbeat-bounded argument comparison for pure value arguments (e.g.
  `id (id x)` vs `x`, `(Ws.lens …).set` vs `Ws.set`) without ever unfolding the spatial head.
- Phase 2 (when `allowTargetMVars := true`): unambiguous head-filtered `reducible + zetaDelta`
  unification for non-frame target atoms containing metavariables (e.g. `HashMap.At ?mPtr ...`).

Never executes unbounded `.default`-transparency `isDefEq` on spatial predicates. -/
def matchAtomsCore (L R : Array Expr) (skipRIdx? : Option Nat := none)
    (allowTargetMVars : Bool := false)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) :
    MetaM AtomMatchResult := do
  let nL := L.size
  let nR := R.size
  let mut usedL := Array.replicate nL false
  let mut matched : Array (Option (Nat × Pf)) := Array.replicate nR none
  let mut unmatchedCount := 0
  -- Phase 0: pure syntactic `==`
  for j in [:nR] do
    if skipRIdx? == some j then continue
    let rj ← instantiateMVars R[j]!
    if rj.hasExprMVar then
      unmatchedCount := unmatchedCount + 1
      continue
    let mut hit := false
    for i in [:nL] do
      if !usedL[i]! && L[i]! == rj then
        usedL := usedL.set! i true
        matched := matched.set! j (some (i, none))
        hit := true
        break
    unless hit do
      unmatchedCount := unmatchedCount + 1
  if unmatchedCount == 0 then
    return { matched, usedL }
  -- Lazy head keys only for atoms still unmatched after Phase 0
  let mut hkL : Array (Option AtomHeadKey) := Array.replicate nL none
  for i in [:nL] do
    if !usedL[i]! then
      hkL := hkL.set! i (some (← atomHeadKey L[i]!))
  let mut hkR : Array (Option AtomHeadKey) := Array.replicate nR none
  for j in [:nR] do
    if skipRIdx? == some j || matched[j]!.isSome then continue
    let rj ← instantiateMVars R[j]!
    hkR := hkR.set! j (some (← atomHeadKey rj))
  -- Ground matching helper shared across Tiers 1a, 1b, 1c
  let runGroundTier (exactHeadOnly : Bool) (cmp : Expr → Expr → MetaM Bool)
      (st : Array Bool × Array (Option (Nat × Pf)) × Nat) :
      MetaM (Array Bool × Array (Option (Nat × Pf)) × Nat) := do
    let mut usedL := st.1
    let mut matched := st.2.1
    let mut rem := st.2.2
    if rem == 0 then return (usedL, matched, rem)
    for j in [:nR] do
      if skipRIdx? == some j || matched[j]!.isSome then continue
      let rj ← instantiateMVars R[j]!
      if rj.hasExprMVar then continue
      let keyR := hkR[j]!.get!
      if exactHeadOnly && keyR == .other then continue
      for i in [:nL] do
        if usedL[i]! then continue
        let keyL := hkL[i]!.get!
        unless (if exactHeadOnly then keyL == keyR else keyL.compatible keyR) do continue
        let li := L[i]!
        if ← cmp li rj then
          usedL := usedL.set! i true
          let eqPf ← if li == rj then pure none
            else pure (some (← mkExpectedTypeHint (← mkEqRefl rj) (← mkEq li rj)))
          matched := matched.set! j (some (i, eqPf))
          rem := rem - 1
          break
    return (usedL, matched, rem)
  let st1 ← runGroundTier false (fun li rj => withNewMCtxDepth (withReducibleZeta (isDefEq li rj)))
    (usedL, matched, unmatchedCount)
  let st2 ← runGroundTier false
    (fun li rj => withNewMCtxDepth (withReducibleInstancesZeta (isDefEq li rj))) st1
  (usedL, matched, unmatchedCount) := st2
  -- Tier 1c-fast: optional extra ground atom matcher (e.g. `FastPropBv` affine pointer congruence)
  if unmatchedCount > 0 then
    if let some extraMatch := extraAtomMatch? then
      for j in [:nR] do
        if skipRIdx? == some j || matched[j]!.isSome then continue
        let rj ← instantiateMVars R[j]!
        if rj.hasExprMVar then continue
        for i in [:nL] do
          if usedL[i]! then continue
          let saved ← saveState
          if let some eqPf ← extraMatch L[i]! rj then
            usedL := usedL.set! i true
            matched := matched.set! j (some (i, eqPf))
            unmatchedCount := unmatchedCount - 1
            break
          else
            restoreState saved
  -- Tier 1d: head-locked bounded default-defeq fallback for pure value args
  let st3 ← runGroundTier true sameHeadArgsDefEqBounded? (usedL, matched, unmatchedCount)
  (usedL, matched, unmatchedCount) := st3
  if unmatchedCount == 0 || !allowTargetMVars then
    return { matched, usedL }
  -- Phase 2: unambiguous head-filtered `reducible + zetaDelta` unification for mvar targets
  let mut progress := true
  let mut iter := 0
  while progress && unmatchedCount > 0 && iter < nR do
    progress := false
    iter := iter + 1
    for j in [:nR] do
      if skipRIdx? == some j || matched[j]!.isSome then continue
      let rj ← instantiateMVars R[j]!
      if ← isBareFrameMVar rj then continue
      let keyR ← atomHeadKey rj
      let mut cand? : Option (Nat × UInt8) := none -- 0=redZeta, 1=redInstZeta, 2=extra
      let mut ambig := false
      for i in [:nL] do
        if usedL[i]! then continue
        let mut mode? : Option UInt8 := none
        if hkL[i]!.get!.compatible keyR then
          let s0 ← saveState
          let ok0 ← withReducibleZeta (isDefEq L[i]! rj)
          restoreState s0
          if ok0 then mode? := some 0
          else
            let s1 ← saveState
            let ok1 ← withReducibleInstancesZeta (isDefEq L[i]! rj)
            restoreState s1
            if ok1 then mode? := some 1
        if mode?.isNone then
          if let some extraMatch := extraAtomMatch? then
            let s2 ← saveState
            let ok2 := (← extraMatch L[i]! rj).isSome
            restoreState s2
            if ok2 then mode? := some 2
        if let some m := mode? then
          if cand?.isSome then ambig := true; break
          cand? := some (i, m)
      if !ambig then
        if let some (i, mode) := cand? then
          let li := L[i]!
          if mode == 2 then
            if let some extraMatch := extraAtomMatch? then
              if let some eqPf ← extraMatch li rj then
                usedL := usedL.set! i true
                matched := matched.set! j (some (i, eqPf))
                unmatchedCount := unmatchedCount - 1
                progress := true
          else
            let ok ← if mode == 0 then withReducibleZeta (isDefEq li rj)
              else withReducibleInstancesZeta (isDefEq li rj)
            if ok then
              let rj' ← instantiateMVars rj
              usedL := usedL.set! i true
              let eqPf ← if li == rj' then pure none
                else pure (some (← mkExpectedTypeHint (← mkEqRefl rj') (← mkEq li rj')))
              matched := matched.set! j (some (i, eqPf))
              unmatchedCount := unmatchedCount - 1
              progress := true
  return { matched, usedL }

/-! ## Structured permutation mismatch diagnostics -/

/-- Diagnostic payload explaining why two `⋆`-predicates failed permutation matching. -/
structure PermDiag where
  unmatchedL  : Array Expr := #[]
  unmatchedR  : Array Expr := #[]
  opaqueHeads : Array Name := #[]
  deriving Inhabited

private def isPrimitiveSpatialHead (n : Name) : Bool :=
  n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp || n == ``Eq ||
  n == ``ite || n == ``dite ||
  n == `LeanQbe.T.bytes || n == `LeanQbe.T.region || n == `LeanQbe.T.cell ||
  n == `LeanQbe.T.cell64 || n == `LeanQbe.T.array || n == `LeanQbe.T.array64

/-- Collect semireducible non-primitive constant heads from unmatched atoms (for unfold hints). -/
private def collectOpaqueHeads (atoms : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut heads : Array Name := #[]
  for a in atoms do
    let aw := (← whnfRZeta a).cleanupAnnotations.headBeta
    if let some n := aw.getAppFn.constName? then
      if !isPrimitiveSpatialHead n && !heads.contains n then
        if let some (.defnInfo _) := env.find? n then
          heads := heads.push n
  return heads

def formatPermDiag (diag : PermDiag) (tacticName : String) (hypHint : String := "") :
    MessageData :=
  let fmtAtoms (xs : Array Expr) : MessageData :=
    if xs.isEmpty then m!"(none)"
    else MessageData.joinSep (xs.toList.map fun e => m!"{e}") "\n"
  let base :=
    m!"\n  unmatched on left:{indentD (fmtAtoms diag.unmatchedL)}\
       \n  unmatched on right:{indentD (fmtAtoms diag.unmatchedR)}"
  if diag.opaqueHeads.isEmpty then base
  else
    let headList := ", ".intercalate (diag.opaqueHeads.toList.map (·.toString))
    let suffix := if hypHint.isEmpty then "" else s!" {hypHint}"
    base ++ m!"\n  hint: try unfolding opaque wrapper(s): `{tacticName} [{headList}]{suffix}`"

/-! ## Main `O(N)` kernel-safe `⋆`-permutation prover -/

/-- Reflect `rhs` against a pre-indexed `L` array if every atom of `rhs` is syntactically equal to
an unused atom of `L`. -/
private partial def reflectRhsAgainst (sc : SepCtx) (L : Array Expr) (e0 : Expr)
    (used0 : Array Bool) : MetaM (Option (RTree × Array Bool × Nat)) := do
  let e ← instantiateMVars e0
  if sc.isEmp e then
    return some (.emp, used0, 0)
  if let some (p, q) := sc.isSep? e then
    let some (lRt, used1, c1) ← reflectRhsAgainst sc L p used0 | return none
    let some (rRt, used2, c2) ← reflectRhsAgainst sc L q used1 | return none
    return some (.sep lRt rRt, used2, c1 + c2)
  for i in [:L.size] do
    if !used0[i]! && L[i]! == e then
      return some (.atom i, used0.set! i true, 1)
  return none

/-- Prove `lhsUnf = rhsUnf` given already-reflected trees `(L, rtL)` and `(R, rtR)` and a full
bijection `order`/`atomEqs` (`R[j]` matches `L[order[j]]` via `atomEqs[j]`).
Uses a single kernel-safe lambda-abstracted `sepExpr_eq_of_perm` + sparse `treeCongr` for `≥ 4`
atoms, and small `toCanonSmall` + `permute` + `atomsCongr` below `4` atoms. -/
private def buildPermProofFromMatch (sc : SepCtx) (lhsOrig rhsOrig lhsUnf rhsUnf : Expr)
    (L R : Array Expr) (rtL rtR : RTree) (order : Array Nat) (atomEqs : Array Pf)
    (reducibleMode : Bool) : MetaM Pf := do
  let pfCore? ←
    if L.size ≥ 4 then do
      let rtRInL := rtR.mapIdx fun j => order[j]!
      let pfPerm := mkReflExprPermPf (← getLCtx) sc L rtL rtRInL
      let L' := order.map (L[·]!)
      let pfCongr? ← if atomEqs.all Option.isNone then pure none
        else sc.treeCongr L' R atomEqs rtR
      let pfMain ← match pfCongr? with
        | none => pure pfPerm
        | some hc => mkEqTrans pfPerm hc
      pure (some pfMain)
    else do
      let canonFn := if reducibleMode then sc.toCanonReducible else sc.toCanon
      let (_, hL) ← canonFn lhsUnf
      let (_, hR) ← canonFn rhsUnf
      let hPerm ← sc.permute L order
      let L' := order.map (L[·]!)
      let hCongr ← sc.atomsCongr L' R atomEqs
      pTrans hL (← pTrans hPerm (← pTrans hCongr (← pSymm hR)))
  match pfCore? with
  | some pf =>
    let lhsTree := rtL.toPredExpr sc L
    let rhsTree := rtR.toPredExpr sc R
    if lhsOrig == lhsTree && rhsOrig == rhsTree && L.size ≥ 4 then
      return some pf
    return some (← mkExpectedTypeHint pf (← mkEq lhsOrig rhsOrig))
  | none =>
    if lhsOrig == rhsOrig then return none
    return some (← mkExpectedTypeHint (← mkEqRefl rhsOrig) (← mkEq lhsOrig rhsOrig))

/-- Prove `lhs = rhs` as an AC permutation over `⋆` and `emp` in `O(N)` with kernel-safe
lambda abstraction, transparency-guarded matching, optional explicit unfolding, optional unique
frame-metavariable (`?F`) solving, and structured mismatch diagnostics on failure. -/
def SepCtx.provePermEqWithDiag? (sc : SepCtx) (lhs rhs : Expr)
    (allowReducible : Bool := true)
    (unfoldConsts : Array Name := #[])
    (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := false)
    (computeDiag : Bool := true)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) :
    MetaM (Except PermDiag Pf) := do
  let lhs0 ← instantiateMVars lhs
  let rhs0 ← instantiateMVars rhs
  if lhs0 == rhs0 then return .ok none
  let lhsU ← unfoldExplicitTargets lhs0 unfoldConsts unfoldLets
  let rhsU ← unfoldExplicitTargets rhs0 unfoldConsts unfoldLets
  let hasExplicitUnfold := lhsU != lhs0 || rhsU != rhs0
  if lhsU == rhsU then
    return .ok (some (← mkExpectedTypeHint (← mkEqRefl rhs0) (← mkEq lhs0 rhs0)))
  -- Fast single-term kernel-safe reflective path when ≥ 4 atoms match syntactically
  if !rhsU.hasExprMVar then
    let (atomsL, rtL, _) ← reflectSepTree sc lhsU #[]
    if atomsL.size ≥ 4 then
      if let some (rtR, _, cntR) ←
          reflectRhsAgainst sc atomsL rhsU (Array.replicate atomsL.size false) then
        if cntR == atomsL.size then
          let pf0 := mkReflExprPermPf (← getLCtx) sc atomsL rtL rtR
          let pf ← if !hasExplicitUnfold && rtL.toPredExpr sc atomsL == lhs0 &&
              rtR.toPredExpr sc atomsL == rhs0 then
            pure pf0
          else
            mkExpectedTypeHint pf0 (← mkEq lhs0 rhs0)
          return .ok (some pf)
  let tryPass (reducibleMode : Bool) : MetaM (Except PermDiag Pf) := do
    let saved ← saveState
    let (L, rtL, _) ← if reducibleMode then reflectSepTreeReducible sc lhsU #[]
      else reflectSepTree sc lhsU #[]
    let (R, rtR, _) ← if reducibleMode then reflectSepTreeReducible sc rhsU #[]
      else reflectSepTree sc rhsU #[]
    let frameIdx? ← if allowFrameMVar then
        match ← findUniqueFrameMVar? L R with
        | some fi? => pure fi?
        | none => pure none
      else pure none
    if frameIdx?.isNone && L.size != R.size then
      if !computeDiag then
        restoreState saved
        return .error {}
      -- Compute partial match only to produce helpful diagnostics if this is the final pass
      let res ← matchAtomsCore L R none false extraAtomMatch?
      let mut unL := #[]
      for i in [:L.size] do if !res.usedL[i]! then unL := unL.push L[i]!
      let mut unR := #[]
      for j in [:R.size] do if res.matched[j]!.isNone then unR := unR.push R[j]!
      let heads ← collectOpaqueHeads (unL ++ unR)
      restoreState saved
      return .error { unmatchedL := unL, unmatchedR := unR, opaqueHeads := heads }
    let res ← matchAtomsCore L R frameIdx? (allowTargetMVars := allowFrameMVar) extraAtomMatch?
    -- Check if every non-frame target atom matched
    let mut unR := #[]
    for j in [:R.size] do
      if frameIdx? == some j then continue
      if res.matched[j]!.isNone then
        unR := unR.push (← instantiateMVars R[j]!)
    let mut unL := #[]
    for i in [:L.size] do
      if !res.usedL[i]! then
        unL := unL.push L[i]!
    if !unR.isEmpty || (frameIdx?.isNone && !unL.isEmpty) then
      let heads ← if computeDiag then collectOpaqueHeads (unL ++ unR) else pure #[]
      restoreState saved
      return .error { unmatchedL := unL, unmatchedR := unR, opaqueHeads := heads }
    if let some fIdx := frameIdx? then
      -- Assign unique frame metavariable `?F := sc.canon unL`, then close exact permutation
      let fVal := sc.canon unL
      let fMVar ← instantiateMVars R[fIdx]!
      unless ← isDefEq fMVar fVal do
        let heads ← collectOpaqueHeads (unL ++ unR)
        restoreState saved
        return .error { unmatchedL := unL, unmatchedR := #[fMVar], opaqueHeads := heads }
      let rhsInst ← instantiateMVars rhs0
      let rhsUInst ← instantiateMVars rhsU
      let (R2, rtR2, _) ← if reducibleMode then reflectSepTreeReducible sc rhsUInst #[]
        else reflectSepTree sc rhsUInst #[]
      let res2 ← matchAtomsCore L R2 none false extraAtomMatch?
      if L.size != R2.size || res2.matched.any Option.isNone then
        restoreState saved
        return .error { unmatchedL := unL, unmatchedR := #[fMVar] }
      let order := res2.matched.map (·.get!.1)
      let atomEqs := res2.matched.map (·.get!.2)
      let pf ← buildPermProofFromMatch sc lhs0 rhsInst lhsU rhsUInst L R2 rtL rtR2 order atomEqs
        reducibleMode
      return .ok pf
    let RInst ← R.mapM instantiateMVars
    let rhsInst ← instantiateMVars rhs0
    let rhsUInst ← instantiateMVars rhsU
    let order := res.matched.map (·.get!.1)
    let atomEqs := res.matched.map (·.get!.2)
    let pf ← buildPermProofFromMatch sc lhs0 rhsInst lhsU rhsUInst L RInst rtL rtR order atomEqs
      reducibleMode
    return .ok pf
  match ← tryPass false with
  | .ok pf => return .ok pf
  | .error diag0 =>
    if allowReducible then
      match ← tryPass true with
      | .ok pf => return .ok pf
      | .error diag1 => return .error diag1
    return .error diag0

/-- Prove `lhs = rhs` as an AC permutation over `⋆` and `emp` in `O(N)`. -/
def SepCtx.provePermEq? (sc : SepCtx) (lhs rhs : Expr) (allowReducible : Bool := true)
    (unfoldConsts : Array Name := #[]) (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := false)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) : MetaM (Option Pf) := do
  match ← sc.provePermEqWithDiag? lhs rhs allowReducible unfoldConsts unfoldLets allowFrameMVar
      (computeDiag := false) extraAtomMatch? with
  | .ok pf => return some pf
  | .error _ => return none

/-- Transport a heap fact `P m` along `P = Q` via `LeanQbe.T.FC.pred_cast`. -/
def castHeap (h : Expr) (eq : Pf) (mem : Expr) : MetaM Expr := do
  match eq with
  | none => return h
  | some eq =>
    let eqTy ← inferType eq
    if let some (predTy, lhs, rhs) := eqTy.eq? then
      if let .forallE _ memTy body _ := predTy then
        if !body.hasLooseBVars && body.isProp then
          if (← getLevel memTy) == Level.one then
            return mkApp6 (mkConst ``LeanQbe.T.FC.pred_cast) memTy lhs rhs mem eq h
    mkEqMP (← mkCongrFun eq mem) h


end FC
