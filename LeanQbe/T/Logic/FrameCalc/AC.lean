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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

open Lean Meta

meta section

@[inline] private def instPure (mctx : MetavarContext) (e : Expr) : Expr :=
  if !e.hasMVar then e else (instantiateMVarsCore mctx e).1

@[noinline] private def instExpr (e : Expr) : MetaM Expr :=
  instantiateMVars e

@[noinline] private def instExprsPure (mctx : MetavarContext) (xs : Array Expr) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push (instPure mctx xs[i]!)) rem
  go 0 (Array.mkEmpty xs.size) xs.size

@[noinline] private def containsName (xs : Array Name) (x : Name) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def containsFVarId (xs : Array FVarId) (x : FVarId) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def containsMVarId (xs : Array MVarId) (x : MVarId) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def stripAppM (n : Name) (args : Array Expr) (k : Nat) : MetaM Expr := do
  let e ← mkAppM n args
  let a := e.getAppArgs
  return mkAppN e.getAppFn (a.extract 0 (a.size - k))

@[noinline] private def mkHintEq (pf lhs rhs : Expr) : MetaM Expr := do
  mkExpectedTypeHint pf (← mkEq lhs rhs)

@[noinline] private def mkReflHint (lhs rhs : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)

@[noinline] private def withTranspZeta {α : Type} (t : TransparencyMode) (x : MetaM α) :
    MetaM α :=
  withConfig (fun c => { c with transparency := t, zeta := true, zetaDelta := true }) x

@[noinline] private def isDefEqTranspZeta (t : TransparencyMode) (newDepth : Bool) (a b : Expr) :
    MetaM Bool :=
  if newDepth then withNewMCtxDepth (withTranspZeta t (isDefEq a b))
  else withTranspZeta t (isDefEq a b)

@[noinline] private def isDefEqDefaultDepth (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth (withDefault (isDefEq a b))

@[noinline] private def withSaveRestoreBool (x : MetaM Bool) : MetaM Bool := do
  let s ← Meta.saveState
  let ok ← x
  s.restore
  return ok

private def stripArgs (e : Expr) (k : Nat) : Expr :=
  let args := e.getAppArgs
  mkAppN e.getAppFn (args.extract 0 (args.size - k))

private def stripAppMList (specs : List (Name × Array Expr × Nat)) : MetaM (Array Expr) :=
  let rec go (acc : Array Expr) : List (Name × Array Expr × Nat) → MetaM (Array Expr)
    | [] => return acc
    | (n, args, k) :: rest => do
      go (acc.push (← stripAppM n args k)) rest
  go (Array.mkEmpty 8) specs

end

public meta section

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

instance instInhabitedSepCtx : Inhabited SepCtx :=
  ⟨{ memTy := default, predTy := default, sepFn := default, sepArity := 0, empE := default,
     assocPre := default, commPre := default, commLPre := default, empSepPre := default,
     sepEmpPre := default, treePermPre := default, treeFlatPre := default,
     exprPermPre := default }⟩

def mkSepCtx (memTy : Expr) : MetaM SepCtx := do
  let predTy := Expr.forallE `m memTy (mkSort .zero) .default
  let p0 := Expr.lam `m memTy (mkConst ``True) .default
  let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
  let some (_, lhs, _) := (← inferType se).eq?
    | throw (.error (← getRef) (MessageData.ofFormat "framecalc: unexpected `sep_emp`"))
  let emptyTree := mkApp (mkConst ``LeanQbe.T.FC.SepTree.empty) predTy
  let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let empExpr := mkConst ``LeanQbe.T.FC.SepExpr.emp
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pres ← stripAppMList [
    (``Std.ExtHashMap.sep, #[p0, p0], 2),
    (``Std.ExtHashMap.sep_assoc, #[p0, p0, p0], 3),
    (``Std.ExtHashMap.sep_comm, #[p0, p0], 2),
    (``Std.ExtHashMap.sep_comm_l, #[p0, p0, p0], 3),
    (``Std.ExtHashMap.emp_sep, #[p0], 1),
    (``LeanQbe.T.FC.sepTreePick_eq_of_perm, #[emptyTree, nilNat, nilNat, hTrue], 4),
    (``LeanQbe.T.FC.sepExpr_to_treePick, #[emptyTree, empExpr], 2),
    (``LeanQbe.T.FC.sepExpr_eq_of_perm, #[emptyTree, empExpr, empExpr, hTrue], 4)
  ]
  let sepFn := pres[0]!
  return {
    memTy, predTy, sepFn, sepArity := sepFn.getAppNumArgs
    empE := lhs.appArg!
    assocPre := pres[1]!, commPre := pres[2]!, commLPre := pres[3]!
    empSepPre := pres[4]!, sepEmpPre := stripArgs se 1
    treePermPre := pres[5]!, treeFlatPre := pres[6]!, exprPermPre := pres[7]! }

def SepCtx.isSep? (sc : SepCtx) (e : Expr) : Option (Expr × Expr) :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs == sc.sepArity + 2 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

def SepCtx.isEmp (sc : SepCtx) (e : Expr) : Bool :=
  e.getAppFn.isConstOf ``Std.ExtHashMap.emp && e.getAppNumArgs == sc.empE.getAppNumArgs

def SepCtx.mkSep (sc : SepCtx) (p q : Expr) : Expr := mkApp2 sc.sepFn p q

/-- `a₁ ⋆ (a₂ ⋆ (… ⋆ aₙ))`; `emp` for no atoms. -/
def SepCtx.canon (sc : SepCtx) (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then sc.empE
  else
    let rec go (acc : Expr) : Nat → Expr
      | 0 => acc
      | i + 1 => go (sc.mkSep atoms[i]! acc) i
    go atoms[atoms.size - 1]! (atoms.size - 1)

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

private def SepCtx.canonFrom (sc : SepCtx) (atoms : Array Expr) (lo : Nat) : Expr :=
  if lo ≥ atoms.size then sc.empE
  else
    let rec go (acc : Expr) (i : Nat) : Nat → Expr
      | 0 => acc
      | rem + 1 => go (sc.mkSep atoms[i - 1]! acc) (i - 1) rem
    go atoms[atoms.size - 1]! (atoms.size - 1) (atoms.size - 1 - lo)

/-- `canon L ⋆ canon R = canon (L ++ R)`. -/
def SepCtx.appendCanon (sc : SepCtx) (L R : Array Expr) : MetaM Pf := do
  if L.isEmpty then return some (mkApp sc.empSepPre (sc.canon R))
  if R.isEmpty then return some (mkApp sc.sepEmpPre (sc.canon L))
  if L.size == 1 then return none
  let rCanon := sc.canon R
  let rec go (idx : Nat) : Nat → MetaM Pf
    | 0 => return none
    | rem + 1 => do
      let a := L[idx]!
      let h1 := mkApp3 sc.assocPre a (sc.canonFrom L (idx + 1)) rCanon
      match ← go (idx + 1) rem with
      | none => return some h1
      | some h2 => return some (← mkEqTrans h1 (← mkCongrArg (mkApp sc.sepFn a) h2))
  go 0 (L.size - 1)

/-! ## Bounded transparency helpers & explicit opt-in unfolding -/

/-- Run `x` at `.reducible` transparency with local `let`-binding (`zetaDelta`) enabled.
Unfolds `abbrev`s (`mapHdr`, `mapTail`, `Ws.At`, `PairWrap`) and local `let`s (`idx`, `R_tail`),
while keeping all semireducible `def`s (`bytes`, `region`, `AllocHeapInv`, `mapSlotArray`, ...)
strictly opaque. -/
def withReducibleZeta {α : Type} (x : MetaM α) : MetaM α :=
  withTranspZeta .reducible x

/-- Run `x` at `.instances` transparency with local `let`-binding (`zetaDelta`) enabled.
Additionally reduces numeral/typeclass instances (e.g. `0#64` vs `BitVec.ofNat 64 0`), while
keeping user spatial `def`s strictly opaque. -/
def withReducibleInstancesZeta {α : Type} (x : MetaM α) : MetaM α :=
  withTranspZeta .instances x

/-- Weak-head normal form at `.reducible` transparency with `zetaDelta := true`. -/
def whnfRZeta (e : Expr) : MetaM Expr :=
  withTranspZeta .reducible (whnf e)

private def expandLetFVarsPass (lctx : LocalContext) (letFVars : Array FVarId) (e : Expr) :
    Expr :=
  let rec go : Nat → Expr → Expr
    | 0, cur => cur
    | fuel + 1, cur =>
      let next := cur.replace fun
        | .fvar id =>
          if containsFVarId letFVars id then
            match lctx.find? id with
            | some d => d.value?.map Expr.headBeta
            | none => none
          else none
        | _ => none
      if next == cur then cur else go fuel next
  go (letFVars.size + 1) e

/-- Bounded targeted unfolding of explicitly requested constant names and/or local `let` fvars.
Never unfolds any definition outside `(constNames, letFVars)` and checks heartbeats each pass. -/
def unfoldExplicitTargets (e : Expr) (constNames : Array Name) (letFVars : Array FVarId)
    (maxPasses : Nat := 32) : MetaM Expr := do
  if constNames.isEmpty && letFVars.isEmpty then return e
  let cur0 ← instExpr e
  let lctx ← getLCtx
  let rec go (cur : Expr) : Nat → MetaM Expr
    | 0 => return cur
    | rem + 1 => do
      Core.checkSystem "framecalc.fperm.unfold"
      let next0 := if letFVars.isEmpty then cur else expandLetFVarsPass lctx letFVars cur
      let next1 ← if constNames.isEmpty then pure next0
        else Meta.deltaExpand next0 (containsName constNames)
      let next := next1.headBeta
      if next == cur then return cur
      go next rem
  go cur0 maxPasses

end

meta section

/-! ## Meta-level reflected `⋆`-trees and kernel-safe lambda abstraction -/

/-- Meta-level syntax tree of a `⋆`/`emp` expression over atom indices. -/
private inductive RTree where
  | emp
  | atom (idx : Nat)
  | sep (l r : RTree)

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

private def mkNatIdxList (idxs : Array Nat) : Expr :=
  let natE := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natE
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) natE
  let rec go (acc : Expr) : Nat → Expr
    | 0 => acc
    | i + 1 => go (mkApp2 consFn (mkRawNatLit idxs[i]!) acc) i
  go nilE idxs.size

private def mkNatRangeList (n : Nat) : Expr :=
  let natE := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natE
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) natE
  let rec go (acc : Expr) : Nat → Expr
    | 0 => acc
    | i + 1 => go (mkApp2 consFn (mkRawNatLit i) acc) i
  go nilE n

/-- Build a balanced `SepTree predTy` expression over `atoms[lo..hi)`. -/
private def mkSepTreeExpr (predTy : Expr) (atoms : Array Expr) (lo hi : Nat) : Expr :=
  let rec go (lo hi : Nat) : Nat → Expr
    | 0 => mkApp (mkConst ``LeanQbe.T.FC.SepTree.empty) predTy
    | fuel + 1 =>
      let len := hi - lo
      if len == 0 then
        mkApp (mkConst ``LeanQbe.T.FC.SepTree.empty) predTy
      else if len == 1 then
        mkApp2 (mkConst ``LeanQbe.T.FC.SepTree.leaf) predTy atoms[lo]!
      else
        let half := len / 2
        let mid := lo + half
        let lE := go lo mid fuel
        let rE := go mid hi fuel
        mkApp4 (mkConst ``LeanQbe.T.FC.SepTree.node) predTy (mkRawNatLit half) lE rE
  go lo hi (hi - lo)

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

private def findExprIdx? (xs : Array Expr) (target : Expr) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 => if xs[i]! == target then some i else go (i + 1) rem
  go 0 xs.size

/-- Abstract compound and `let`-bound `atoms` (deduplicating identical expressions) into De Bruijn
`.bvar`s inside a closed lambda `fun a … a => mkBody bvars`, then apply to the unique concrete
atoms once. Bare non-`let` `.fvar`s are left unabstracted (zero `.lam`/`.app` overhead).

Inside `mkBody bvars`, every atom is either an opaque `.bvar` or an opaque non-`let` `.fvar`, so
Lean's kernel NEVER unfolds user spatial definitions (which have higher definition height than
`SepTree.get` / `SepExpr.eval`) during `lazy_delta_reduction_step`, and each distinct compound atom
appears only once in the proof term. -/
@[noinline] private def mkAbstractedAtomsApp (lctx : LocalContext) (predTy : Expr)
    (atoms : Array Expr) (mkBody : Array Expr → Expr) : Expr :=
  let rec collect (i : Nat) (uniq : Array Expr) (slotMap : Array (Option Nat)) :
      Nat → Array Expr × Array (Option Nat)
    | 0 => (uniq, slotMap)
    | rem + 1 =>
      let a := atoms[i]!
      if !needsKernelAbstraction lctx a then
        collect (i + 1) uniq (slotMap.push none) rem
      else
        match findExprIdx? uniq a with
        | some u => collect (i + 1) uniq (slotMap.push (some u)) rem
        | none => collect (i + 1) (uniq.push a) (slotMap.push (some uniq.size)) rem
  let (uniq, slotMap) := collect 0 #[] (Array.mkEmpty atoms.size) atoms.size
  let k := uniq.size
  if k == 0 then mkBody atoms
  else
    let rec buildBody (i : Nat) (acc : Array Expr) : Nat → Array Expr
      | 0 => acc
      | rem + 1 =>
        let e := match slotMap[i]! with
          | some u => Expr.bvar (k - 1 - u)
          | none => atoms[i]!
        buildBody (i + 1) (acc.push e) rem
    let bodyAtoms := buildBody 0 (Array.mkEmpty atoms.size) atoms.size
    let rec wrapLam (lam : Expr) : Nat → Expr
      | 0 => lam
      | rem + 1 => wrapLam (Expr.lam `a predTy lam .default) rem
    mkAppN (wrapLam (mkBody bodyAtoms) k) uniq

private def mkPredEqExpr (sc : SepCtx) (lhs rhs : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) sc.predTy lhs rhs

private def permuteAtoms (xs : Array Expr) (order : Array Nat) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push xs[order[i]!]!) rem
  go 0 (Array.mkEmpty order.size) order.size

/-- Build a kernel-safe lambda-abstracted proof of `rt.toPredExpr sc atoms = sc.canon atoms`. -/
@[noinline] private def mkReflToCanonPf (lctx : LocalContext) (sc : SepCtx) (atoms : Array Expr)
    (rt : RTree) : Expr :=
  let reflE := rt.toSepExpr
  mkAbstractedAtomsApp lctx sc.predTy atoms fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp2 sc.treeFlatPre treeAbs reflE
    let eqTyAbs := mkPredEqExpr sc (rt.toPredExpr sc bvars) (sc.canon bvars)
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

/-- Build a kernel-safe lambda-abstracted proof of `sc.canon L = sc.canon (order.map (L[·]))`. -/
@[noinline] private def mkReflPermutePf (lctx : LocalContext) (sc : SepCtx) (L : Array Expr)
    (order : Array Nat) : Expr :=
  let lE := mkNatRangeList L.size
  let rE := mkNatIdxList order
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkAbstractedAtomsApp lctx sc.predTy L fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp4 sc.treePermPre treeAbs lE rE hTrue
    let eqTyAbs := mkPredEqExpr sc (sc.canon bvars) (sc.canon (permuteAtoms bvars order))
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

/-- Build a kernel-safe lambda-abstracted single-term proof of
`rtL.toPredExpr sc atomsL = rtR.toPredExpr sc atomsL`. -/
@[noinline] private def mkReflExprPermPf (lctx : LocalContext) (sc : SepCtx) (atomsL : Array Expr)
    (rtL rtR : RTree) : Expr :=
  let lhsRefl := rtL.toSepExpr
  let rhsRefl := rtR.toSepExpr
  let hTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkAbstractedAtomsApp lctx sc.predTy atomsL fun bvars =>
    let treeAbs := mkSepTreeExpr sc.predTy bvars 0 bvars.size
    let rawPf := mkApp4 sc.exprPermPre treeAbs lhsRefl rhsRefl hTrue
    let eqTyAbs := mkPredEqExpr sc (rtL.toPredExpr sc bvars) (rtR.toPredExpr sc bvars)
    mkApp2 (mkConst ``id [Level.zero]) eqTyAbs rawPf

@[noinline] private def isSepHead (sc : SepCtx) (f : Expr) : Bool :=
  f.getAppFn.isConstOf ``Std.ExtHashMap.sep && f.getAppNumArgs == sc.sepArity

/-- Flatten already-instantiated `e` syntactically into `(atoms, rt, isAlreadyCanon)`. -/
private def reflectSepTreePure (sc : SepCtx) (e : Expr) (atoms0 : Array Expr := #[]) :
    Array Expr × RTree × Bool :=
  if sc.isEmp e then
    (atoms0, .emp, atoms0.isEmpty)
  else match e with
  | .app (.app f p) q =>
    if isSepHead sc f then
      let startSz := atoms0.size
      let (atoms1, lRt, _) := reflectSepTreePure sc p atoms0
      let singleLeft := atoms1.size == startSz + 1 && !sc.isEmp p && (sc.isSep? p).isNone
      let (atoms2, rRt, rCanon) := reflectSepTreePure sc q atoms1
      let nonEmptyRight := atoms2.size > atoms1.size
      (atoms2, .sep lRt rRt, singleLeft && nonEmptyRight && rCanon)
    else
      (atoms0.push e, .atom atoms0.size, true)
  | _ => (atoms0.push e, .atom atoms0.size, true)

/-- Zero-allocation atom counter capped at `cap` so small trees avoid allocating `RTree`. -/
private def countSepAtomsCap (sc : SepCtx) (cap : Nat) (e : Expr) : Nat :=
  if cap == 0 || sc.isEmp e then 0
  else match e with
  | .app (.app f p) q =>
    if isSepHead sc f then
      let cL := countSepAtomsCap sc cap p
      if cL ≥ cap then cap else min cap (cL + countSepAtomsCap sc (cap - cL) q)
    else 1
  | _ => 1

@[noinline] private def combineSepSmall (sc : SepCtx) (p q : Expr) (L R : Array Expr)
    (hp hq : Pf) : MetaM (Array Expr × Pf) := do
  let h1 ← sc.congrSep p q hp hq
  let h2 ← sc.appendCanon L R
  return (L ++ R, ← pTrans h1 h2)

/-- Small-tree `toCanon` fast path using `sep_assoc` / `emp_sep` / `sep_emp`. -/
private def SepCtx.toCanonSmall (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  if sc.isEmp e then return (#[], none)
  match e with
  | .app (.app f p) q =>
    if isSepHead sc f then
      let (L, hp) ← sc.toCanonSmall p
      let (R, hq) ← sc.toCanonSmall q
      combineSepSmall sc p q L R hp hq
    else return (#[e], none)
  | _ => return (#[e], none)

/-- Count inversions of `order` up to `cap` in `O(N^2)` for small `order.size`. -/
private def countInversionsCap (order : Array Nat) (cap : Nat) : Nat :=
  let n := order.size
  let rec inner (oi j inv : Nat) : Nat → Nat
    | 0 => inv
    | rem + 1 =>
      let inv' := if oi > order[j]! then inv + 1 else inv
      if inv' ≥ cap then inv' else inner oi (j + 1) inv' rem
  let rec outer (i inv : Nat) : Nat → Nat
    | 0 => inv
    | rem + 1 =>
      let inv' := inner order[i]! (i + 1) inv (n - (i + 1))
      if inv' ≥ cap then inv' else outer (i + 1) inv' rem
  outer 0 0 n

private def isIdentityOrder (order : Array Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 => order[i]! == i && go i
  go order.size

private def dropFirstAndShiftOrder (order : Array Nat) (j : Nat) : Array Nat :=
  let rec go (i : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 =>
      let k := order[i]!
      go (i + 1) (acc.push (if k > j then k - 1 else k)) rem
  if order.size ≤ 1 then #[] else go 1 (Array.mkEmpty (order.size - 1)) (order.size - 1)

@[noinline] private def peelSepReducible? (sc : SepCtx) (e : Expr) :
    MetaM (Option (Bool × Expr × Option (Expr × Expr))) := do
  let eClean := e.cleanupAnnotations.headBeta
  if sc.isEmp eClean then return some (eClean != e, eClean, none)
  if let some pq := sc.isSep? eClean then return some (eClean != e, eClean, some pq)
  let eW := (← whnfRZeta eClean).cleanupAnnotations.headBeta
  if eW != eClean then
    if sc.isEmp eW then return some (true, eW, none)
    if let some pq := sc.isSep? eW then return some (true, eW, some pq)
  return none

/-- Flatten `e` into `(atoms, rt, isAlreadyCanon)`, additionally peeling `@[reducible]` wrappers
and local `let` definitions whose `whnfRZeta` exposes `⋆` or `emp` at the head (while keeping
atomic predicates intact). -/
private partial def reflectSepTreeReducible (sc : SepCtx) (e0 : Expr) (atoms0 : Array Expr := #[]) :
    MetaM (Array Expr × RTree × Bool) := do
  let e ← instExpr e0
  match ← peelSepReducible? sc e with
  | some (peeled, _, none) => return (atoms0, .emp, atoms0.isEmpty && !peeled)
  | some (peeled, _, some (p, q)) =>
    let startSz := atoms0.size
    let (atoms1, lRt, lCan) ← reflectSepTreeReducible sc p atoms0
    let singleLeft := atoms1.size == startSz + 1 && lCan
    let (atoms2, rRt, rCan) ← reflectSepTreeReducible sc q atoms1
    let nonEmptyRight := atoms2.size > atoms1.size
    return (atoms2, .sep lRt rRt, !peeled && singleLeft && nonEmptyRight && rCan)
  | none => return (atoms0.push e, .atom atoms0.size, true)

private partial def toCanonReducibleSmall (sc : SepCtx) (e0 : Expr) :
    MetaM (Array Expr × Pf) := do
  let e ← instExpr e0
  match ← peelSepReducible? sc e with
  | none => return (#[e], none)
  | some (_, cur, inner?) =>
    let (atoms, h) ← match inner? with
      | none => pure (#[], none)
      | some (p, q) => do
        let (L, hp) ← toCanonReducibleSmall sc p
        let (R, hq) ← toCanonReducibleSmall sc q
        combineSepSmall sc p q L R hp hq
    if cur == e then return (atoms, h)
    return (atoms, ← pTrans (some (← mkReflHint e cur)) h)

private def allNonePf (hs : Array Pf) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 => hs[i]!.isNone && go i
  go hs.size

/-- Tree-shaped congruence `rt.toPredExpr sc L' = rt.toPredExpr sc R` from pointwise equalities
`hs[j] : L'[j] = R[j]`, emitting zero proof nodes for branches with all-`none` equalities. -/
private def SepCtx.treeCongr (sc : SepCtx) (L' R : Array Expr) (hs : Array Pf) :
    RTree → MetaM Pf
  | .emp => return none
  | .atom j => return hs[j]!
  | .sep l r => do
    let hl ← sc.treeCongr L' R hs l
    let hr ← sc.treeCongr L' R hs r
    sc.congrSep (l.toPredExpr sc L') (r.toPredExpr sc L') hl hr

end

public meta section

/-- Flatten a `⋆`-tree: atoms and a proof `e = canon atoms` (zero-allocation small-tree path below
`8` atoms; `O(N)` kernel-safe lambda-abstracted reflective proof for `≥ 8` non-canonical). -/
def SepCtx.toCanon (sc : SepCtx) (e : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instExpr e
  if countSepAtomsCap sc 8 e < 8 then
    return ← sc.toCanonSmall e
  let (atoms, rt, isCanon) := reflectSepTreePure sc e #[]
  if isCanon then
    return (atoms, none)
  if atoms.size < 8 then
    return ← sc.toCanonSmall e
  let pf0 := mkReflToCanonPf (← getLCtx) sc atoms rt
  let lhsTree := rt.toPredExpr sc atoms
  let pf ← if lhsTree == e then pure pf0 else mkHintEq pf0 e (sc.canon atoms)
  return (atoms, some pf)

/-- `canon L = canon (L[i] :: L.eraseIdx i)`. -/
def SepCtx.bringFront (sc : SepCtx) (L : Array Expr) (i : Nat) : MetaM Pf := do
  let rec go (cur : Array Expr) : Nat → MetaM Pf
    | 0 => return none
    | k + 1 => do
      let a := cur[0]!
      let cur1 := cur.extract 1 cur.size
      let h1 ← go cur1 k
      let x := cur1[k]!
      let rest1 := cur1.eraseIdx! k
      let h1' ← match h1 with
        | none => pure none
        | some h => pure (some (← mkCongrArg (mkApp sc.sepFn a) h))
      let h2 := if rest1.isEmpty then mkApp2 sc.commPre a x
        else mkApp3 sc.commLPre a x (sc.canon rest1)
      pTrans h1' (some h2)
  go L i

/-- `canon L = canon (order.map (L[·]))` for a permutation `order`. Uses `comm`/`commL` for
few-inversion small permutations and kernel-safe lambda-abstracted reflective `O(N)`
`sepTreePick_eq_of_perm` once `L.size ≥ 12` or `L.size ≥ 5` with `≥ 5` inversions. -/
def SepCtx.permute (sc : SepCtx) (L : Array Expr) (order : Array Nat) : MetaM Pf := do
  let rec go (cur : Array Expr) (ord : Array Nat) : Nat → MetaM Pf
    | 0 => return none
    | rem + 1 => do
      if cur.size ≤ 1 then return none
      if ord.size == cur.size && isIdentityOrder ord then return none
      let useReflective := cur.size ≥ 12 || (cur.size ≥ 5 && countInversionsCap ord 5 ≥ 5)
      if !useReflective then
        let j := ord[0]!
        let h1 ← sc.bringFront cur j
        let x := cur[j]!
        let rest := cur.eraseIdx! j
        let ord' := dropFirstAndShiftOrder ord j
        let h2 ← go rest ord' rem
        let h2' ← match h2 with
          | none => pure none
          | some h => pure (some (← mkCongrArg (mkApp sc.sepFn x) h))
        return ← pTrans h1 h2'
      return some (mkReflPermutePf (← getLCtx) sc cur ord)
  go L order L.size

/-- Flatten a `⋆`-tree, additionally unfolding `@[reducible]` wrappers and local `let` definitions
whose `whnfRZeta` exposes `⋆` or `emp` at the head (while keeping atomic predicates intact). -/
def SepCtx.toCanonReducible (sc : SepCtx) (e0 : Expr) : MetaM (Array Expr × Pf) := do
  let e ← instExpr e0
  let (atoms, rt, isCanon) ← reflectSepTreeReducible sc e #[]
  if isCanon then return (atoms, none)
  if atoms.size ≥ 22 then
    let pf0 := mkReflToCanonPf (← getLCtx) sc atoms rt
    let lhsTree := rt.toPredExpr sc atoms
    let pf ← if lhsTree == e then pure pf0 else mkHintEq pf0 e (sc.canon atoms)
    return (atoms, some pf)
  toCanonReducibleSmall sc e

/-- `canon L = canon L'` from pointwise atom equalities. -/
def SepCtx.atomsCongr (sc : SepCtx) (L _L' : Array Expr) (hs : Array Pf) : MetaM Pf := do
  if L.isEmpty || allNonePf hs then return none
  let rec go (idx : Nat) : Nat → MetaM Pf
    | 0 => return hs[idx]!
    | rem + 1 => do
      let hTail ← go (idx + 1) rem
      sc.congrSep L[idx]! (sc.canonFrom L (idx + 1)) hs[idx]! hTail
  go 0 (L.size - 1)

/-- Flatten `e` into its `⋆`-atoms, peeling `@[reducible]` wrappers and local `let` definitions
whose `whnfRZeta` exposes `⋆` or `emp` at the head. -/
def SepCtx.flattenAtomsReducible (sc : SepCtx) (e : Expr) : MetaM (Array Expr) :=
  return (← reflectSepTreeReducible sc e #[]).1

end

meta section

/-! ## Two-phase transparency-guarded atom matching -/

/-- Cheap reducible-head discriminator to reject incompatible atoms in `O(1)` before `isDefEq`. -/
private inductive AtomHeadKey where
  | const (name : Name) (arity : Nat)
  | fvar (id : FVarId) (arity : Nat)
  | other

private def AtomHeadKey.beq : AtomHeadKey → AtomHeadKey → Bool
  | .const n1 a1, .const n2 a2 => n1 == n2 && a1 == a2
  | .fvar i1 a1, .fvar i2 a2 => i1 == i2 && a1 == a2
  | .other, .other => true
  | _, _ => false

private def AtomHeadKey.isOther : AtomHeadKey → Bool
  | .other => true
  | _ => false

private def AtomHeadKey.compatible : AtomHeadKey → AtomHeadKey → Bool
  | .other, _ | _, .other => true
  | a, b => a.beq b

@[noinline] private def atomHeadKey (e0 : Expr) : MetaM AtomHeadKey := do
  let e := (← whnfRZeta e0).cleanupAnnotations.headBeta
  match e.getAppFn with
  | .const n _ => return .const n e.getAppNumArgs
  | .fvar id => return .fvar id e.getAppNumArgs
  | _ => return .other

/-- Check whether `e` is an assignable bare metavariable (a frame hole `?F`). -/
@[noinline] private def isBareFrameMVar (e : Expr) : MetaM Bool := do
  let e ← instExpr e
  match e.cleanupAnnotations with
  | .mvar id => id.isAssignable
  | _ => return false

private def exprsMentionMVar (mctx : MetavarContext) (xs : Array Expr) (fId : MVarId)
    (skipIdx? : Option Nat) : MetaM Bool :=
  let rec go (i : Nat) : Nat → MetaM Bool
    | 0 => return false
    | rem + 1 => do
      if skipIdx? == some i then return ← go (i + 1) rem
      let x := instPure mctx xs[i]!
      if x.hasMVar then
        if containsMVarId (← getMVarsNoDelayed x) fId then return true
      go (i + 1) rem
  go 0 xs.size

private def isHeapPredTyQuick (ty : Expr) : MetaM Bool := do
  if let .forallE _ d b _ := (← whnfR ty) then
    return !b.hasLooseBVars && b.isProp && (← whnfR d).isAppOf ``Std.ExtHashMap
  return false

/-- Run a boolean `MetaM` check under a tight local heartbeat budget so a failing `.default`
argument comparison can never spin or spike memory. -/
@[noinline] private def withBoundedHeartbeatsBool (budget : Nat) (x : MetaM Bool) : MetaM Bool := do
  let saved ← Meta.saveState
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
      saved.restore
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
@[noinline] private def checkSameHeadArgs (argBudget : Nat)
    (recHeap? : Option (Expr → Expr → MetaM Bool)) (argsL argsR : Array Expr) : MetaM Bool :=
  let rec go (k : Nat) : Nat → MetaM Bool
    | 0 => return true
    | rem + 1 => do
      let a := argsL[k]!
      let b := argsR[k]!
      if a == b then return ← go (k + 1) rem
      if ← isDefEqTranspZeta .reducible true a b then return ← go (k + 1) rem
      if ← isDefEqTranspZeta .instances true a b then return ← go (k + 1) rem
      if ← isHeapPredTyQuick (← inferType a) then
        match recHeap? with
        | none => return false
        | some recFn =>
          unless ← recFn a b do return false
          return ← go (k + 1) rem
      let ok ← withBoundedHeartbeatsBool argBudget (isDefEqDefaultDepth a b)
      unless ok do return false
      go (k + 1) rem
  go 0 argsL.size

@[noinline] private def sameHeadArgsDefEqGo (argBudget : Nat) : Nat → Expr → Expr → MetaM Bool
  | depth, li, rj => do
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
    unless ← isDefEqTranspZeta .reducible true fnL fnR do return false
    let recHeap? := match depth with
      | 0 => none
      | d + 1 => some (sameHeadArgsDefEqGo argBudget d)
    checkSameHeadArgs argBudget recHeap? argsL argsR

private def sameHeadArgsDefEqBounded? (li rj : Expr) (argBudget : Nat := 25000)
    (depth : Nat := 4) : MetaM Bool :=
  sameHeadArgsDefEqGo argBudget depth li rj

private abbrev MatchAcc := Array Bool × Array (Option (Nat × Pf)) × Nat

@[noinline] private def findUnusedExact (L : Array Expr) (usedL : Array Bool) (rj : Expr) :
    Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 => if !usedL[i]! && L[i]! == rj then some i else go (i + 1) rem
  go 0 L.size

@[noinline] private def boolCmpToPf (cmp : Expr → Expr → MetaM Bool) (li rj : Expr) :
    MetaM (Option Pf) := do
  if ← cmp li rj then
    if li == rj then return some none
    return some (some (← mkReflHint li rj))
  return none

@[noinline] private def extraCmpRollback (extraMatch : Expr → Expr → MetaM (Option Pf))
    (li rj : Expr) : MetaM (Option Pf) := do
  let saved ← Meta.saveState
  match ← extraMatch li rj with
  | some pf => return some pf
  | none => saved.restore; return none

/-- `headMode`: `0 = compatible`, `1 = exact (non-other)`, `2 = any`. -/
@[noinline] private def runGroundTier (mctx : MetavarContext) (L R : Array Expr)
    (hkL hkR : Array (Option AtomHeadKey)) (skipRIdx? : Option Nat) (headMode : UInt8)
    (cmp : Expr → Expr → MetaM (Option Pf)) (st : MatchAcc) : MetaM MatchAcc := do
  let (usedL0, matched0, rem0) := st
  if rem0 == 0 then return st
  let rec scanL (j : Nat) (rj : Expr) (keyR : AtomHeadKey) (usedL : Array Bool)
      (matched : Array (Option (Nat × Pf))) (remC : Nat) (i : Nat) : Nat → MetaM MatchAcc
    | 0 => return (usedL, matched, remC)
    | remL + 1 => do
      if usedL[i]! then return ← scanL j rj keyR usedL matched remC (i + 1) remL
      if headMode < 2 then
        let keyL := hkL[i]!.getD .other
        let ok := if headMode == 1 then keyL.beq keyR else keyL.compatible keyR
        unless ok do return ← scanL j rj keyR usedL matched remC (i + 1) remL
      if let some eqPf ← cmp L[i]! rj then
        return (usedL.set! i true, matched.set! j (some (i, eqPf)), remC - 1)
      scanL j rj keyR usedL matched remC (i + 1) remL
  let rec scanR (j : Nat) (usedL : Array Bool) (matched : Array (Option (Nat × Pf)))
      (remC : Nat) : Nat → MetaM MatchAcc
    | 0 => return (usedL, matched, remC)
    | remR + 1 => do
      if skipRIdx? == some j || matched[j]!.isSome then
        return ← scanR (j + 1) usedL matched remC remR
      let rj := instPure mctx R[j]!
      if rj.hasExprMVar then return ← scanR (j + 1) usedL matched remC remR
      let keyR := hkR[j]!.getD .other
      if headMode == 1 && keyR.isOther then return ← scanR (j + 1) usedL matched remC remR
      let (usedL', matched', remC') ← scanL j rj keyR usedL matched remC 0 L.size
      scanR (j + 1) usedL' matched' remC' remR
  scanR 0 usedL0 matched0 rem0 R.size

@[noinline] private def applyMVarCand? (mode : UInt8) (li rj : Expr)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf))) : MetaM (Option Pf) := do
  if mode == 2 then
    match extraAtomMatch? with
    | some extraMatch => return ← extraMatch li rj
    | none => return none
  let transp := if mode == 0 then TransparencyMode.reducible else TransparencyMode.instances
  if ← isDefEqTranspZeta transp false li rj then
    let rj' ← instExpr rj
    if li == rj' then return some none
    return some (some (← mkReflHint li rj'))
  return none

@[noinline] private def probeUniqueMVarCand (L : Array Expr) (hkL : Array (Option AtomHeadKey))
    (usedL : Array Bool) (rj : Expr) (keyR : AtomHeadKey)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf))) :
    MetaM (Option (Nat × UInt8)) :=
  let rec scanL (i : Nat) (cand? : Option (Nat × UInt8)) : Nat → MetaM (Option (Nat × UInt8))
    | 0 => return cand?
    | remL + 1 => do
      if usedL[i]! then return ← scanL (i + 1) cand? remL
      let li := L[i]!
      let mut mode? : Option UInt8 := none
      if (hkL[i]!.getD .other).compatible keyR then
        if ← withSaveRestoreBool (isDefEqTranspZeta .reducible false li rj) then
          mode? := some 0
        else if ← withSaveRestoreBool (isDefEqTranspZeta .instances false li rj) then
          mode? := some 1
      if mode?.isNone then
        if let some extraMatch := extraAtomMatch? then
          if ← withSaveRestoreBool (do return (← extraMatch li rj).isSome) then
            mode? := some 2
      match mode? with
      | some m =>
        if cand?.isSome then return none
        scanL (i + 1) (some (i, m)) remL
      | none => scanL (i + 1) cand? remL
  scanL 0 none L.size

@[noinline] private def runPhase2MVarPass (L R : Array Expr) (hkL : Array (Option AtomHeadKey))
    (skipRIdx? : Option Nat) (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)))
    (usedL0 : Array Bool) (matched0 : Array (Option (Nat × Pf))) (rem0 : Nat) :
    MetaM (Bool × MatchAcc) :=
  let rec scanR (j : Nat) (prog : Bool) (usedL : Array Bool)
      (matched : Array (Option (Nat × Pf))) (remC : Nat) : Nat → MetaM (Bool × MatchAcc)
    | 0 => return (prog, (usedL, matched, remC))
    | remR + 1 => do
      if skipRIdx? == some j || matched[j]!.isSome then
        return ← scanR (j + 1) prog usedL matched remC remR
      let rj ← instExpr R[j]!
      if ← isBareFrameMVar rj then return ← scanR (j + 1) prog usedL matched remC remR
      let keyR ← atomHeadKey rj
      match ← probeUniqueMVarCand L hkL usedL rj keyR extraAtomMatch? with
      | none => scanR (j + 1) prog usedL matched remC remR
      | some (i, mode) =>
        match ← applyMVarCand? mode L[i]! rj extraAtomMatch? with
        | some eqPf =>
          scanR (j + 1) true (usedL.set! i true) (matched.set! j (some (i, eqPf))) (remC - 1) remR
        | none => scanR (j + 1) prog usedL matched remC remR
  scanR 0 false usedL0 matched0 rem0 R.size

private def isPrimitiveSpatialHead (n : Name) : Bool :=
  n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp || n == ``Eq ||
  n == ``ite || n == ``dite ||
  n == `LeanQbe.T.bytes || n == `LeanQbe.T.region || n == `LeanQbe.T.cell ||
  n == `LeanQbe.T.cell64 || n == `LeanQbe.T.array || n == `LeanQbe.T.array64

/-- Collect semireducible non-primitive constant heads from unmatched atoms (for unfold hints). -/
@[noinline] private def collectOpaqueHeads (atoms : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec go (i : Nat) (heads : Array Name) : Nat → MetaM (Array Name)
    | 0 => return heads
    | rem + 1 => do
      let aw := (← whnfRZeta atoms[i]!).cleanupAnnotations.headBeta
      let heads' := match aw.getAppFn.constName? with
        | some n =>
          if !isPrimitiveSpatialHead n && !containsName heads n then
            match env.find? n with
            | some (.defnInfo _) => heads.push n
            | _ => heads
          else heads
        | none => heads
      go (i + 1) heads' rem
  go 0 #[] atoms.size

/-- Reflect already-instantiated `e` against a pre-indexed `L` array if every atom of `e` is
syntactically equal to an unused atom of `L`. -/
private def reflectRhsAgainstPure (sc : SepCtx) (L : Array Expr) (e : Expr)
    (used0 : Array Bool) : Option (RTree × Array Bool × Nat) :=
  if sc.isEmp e then
    some (.emp, used0, 0)
  else match e with
  | .app (.app f p) q =>
    if isSepHead sc f then
      match reflectRhsAgainstPure sc L p used0 with
      | none => none
      | some (lRt, used1, c1) =>
        match reflectRhsAgainstPure sc L q used1 with
        | none => none
        | some (rRt, used2, c2) => some (.sep lRt rRt, used2, c1 + c2)
    else
      match findUnusedExact L used0 e with
      | some i => some (.atom i, used0.set! i true, 1)
      | none => none
  | _ =>
    match findUnusedExact L used0 e with
    | some i => some (.atom i, used0.set! i true, 1)
    | none => none

private def collectUnmatchedL (L : Array Expr) (usedL : Array Bool) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (if !usedL[i]! then acc.push L[i]! else acc) rem
  go 0 #[] L.size

private def collectUnmatchedR (mctx : MetavarContext) (R : Array Expr)
    (matched : Array (Option (Nat × Pf))) (skipIdx? : Option Nat) (doInst : Bool) : Array Expr :=
  let rec go (j : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      if skipIdx? == some j || matched[j]!.isSome then go (j + 1) acc rem
      else
        let rj := if doInst then instPure mctx R[j]! else R[j]!
        go (j + 1) (acc.push rj) rem
  go 0 #[] R.size

private def extractMatchOrder (matched : Array (Option (Nat × Pf))) : Array Nat × Array Pf :=
  let rec go (j : Nat) (ord : Array Nat) (eqs : Array Pf) : Nat → Array Nat × Array Pf
    | 0 => (ord, eqs)
    | rem + 1 =>
      let (idx, pf) := matched[j]!.get!
      go (j + 1) (ord.push idx) (eqs.push pf) rem
  go 0 (Array.mkEmpty matched.size) (Array.mkEmpty matched.size) matched.size

private def anyNoneMatched (matched : Array (Option (Nat × Pf))) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | j + 1 => matched[j]!.isNone || go j
  go matched.size

private def phase0ExactMatch (mctx : MetavarContext) (L R : Array Expr) (skipRIdx? : Option Nat) :
    MatchAcc :=
  let rec go (j : Nat) (usedL : Array Bool) (matched : Array (Option (Nat × Pf)))
      (unm : Nat) : Nat → MatchAcc
    | 0 => (usedL, matched, unm)
    | rem + 1 =>
      if skipRIdx? == some j then go (j + 1) usedL matched unm rem
      else
        let rj := instPure mctx R[j]!
        if rj.hasExprMVar then go (j + 1) usedL matched (unm + 1) rem
        else match findUnusedExact L usedL rj with
          | some i =>
            go (j + 1) (usedL.set! i true) (matched.set! j (some (i, none))) unm rem
          | none => go (j + 1) usedL matched (unm + 1) rem
  go 0 (Array.replicate L.size false) (Array.replicate R.size none) 0 R.size

/-- Prove `lhsUnf = rhsUnf` given already-reflected trees `(L, rtL)` and `(R, rtR)` and a full
bijection `order`/`atomEqs` (`R[j]` matches `L[order[j]]` via `atomEqs[j]`).
Uses a single kernel-safe lambda-abstracted `sepExpr_eq_of_perm` + sparse `treeCongr` for `≥ 4`
atoms, and small `toCanonSmall` + `permute` + `atomsCongr` below `4` atoms. -/
@[noinline] private def buildPermProofFromMatch (sc : SepCtx)
    (lhsOrig rhsOrig lhsUnf rhsUnf : Expr) (L R : Array Expr) (rtL rtR : RTree)
    (order : Array Nat) (atomEqs : Array Pf) (reducibleMode : Bool) : MetaM Pf := do
  let pfCore? ←
    if L.size ≥ 4 then do
      let rtRInL := rtR.mapIdx fun j => order[j]!
      let pfPerm := mkReflExprPermPf (← getLCtx) sc L rtL rtRInL
      let L' := permuteAtoms L order
      let pfCongr? ← if allNonePf atomEqs then pure none
        else sc.treeCongr L' R atomEqs rtR
      let pfMain ← match pfCongr? with
        | none => pure pfPerm
        | some hc => mkEqTrans pfPerm hc
      pure (some pfMain)
    else do
      let (_, hL) ← if reducibleMode then sc.toCanonReducible lhsUnf else sc.toCanon lhsUnf
      let (_, hR) ← if reducibleMode then sc.toCanonReducible rhsUnf else sc.toCanon rhsUnf
      let hPerm ← sc.permute L order
      let L' := permuteAtoms L order
      let hCongr ← sc.atomsCongr L' R atomEqs
      pTrans hL (← pTrans hPerm (← pTrans hCongr (← pSymm hR)))
  match pfCore? with
  | some pf =>
    let lhsTree := rtL.toPredExpr sc L
    let rhsTree := rtR.toPredExpr sc R
    if lhsOrig == lhsTree && rhsOrig == rhsTree && L.size ≥ 4 then
      return some pf
    return some (← mkHintEq pf lhsOrig rhsOrig)
  | none =>
    if lhsOrig == rhsOrig then return none
    return some (← mkReflHint lhsOrig rhsOrig)

end

public meta section

/-- Result of matching target atoms `R` against source atoms `L`. -/
structure AtomMatchResult where
  /-- For `j < R.size`, `some (i, eqPf?)` when `R[j]` matches `L[i]` (`eqPf? : L[i] = R[j]`). -/
  matched : Array (Option (Nat × Pf))
  /-- Marks which indices of `L` were consumed. -/
  usedL   : Array Bool

/-- Find the unique bare assignable frame metavariable index in `R`, if any.
Returns `some none` if no bare frame mvar is present, `some (some j)` if a unique one is at `j`
(and does not occur elsewhere in `L` or `R`), or `none` if multiple/aliased frame mvars occur. -/
def findUniqueFrameMVar? (L R : Array Expr) : MetaM (Option (Option Nat)) := do
  let mctx ← getMCtx
  let rec findFrame (j : Nat) (frame? : Option (Nat × MVarId)) :
      Nat → MetaM (Option (Option (Nat × MVarId)))
    | 0 => return some frame?
    | rem + 1 => do
      match (instPure mctx R[j]!).cleanupAnnotations with
      | .mvar id =>
        if ← id.isAssignable then
          if frame?.isSome then return none
          return ← findFrame (j + 1) (some (j, id)) rem
        findFrame (j + 1) frame? rem
      | _ => findFrame (j + 1) frame? rem
  let some found? ← findFrame 0 none R.size | return none
  let some (fIdx, fId) := found? | return some none
  if ← exprsMentionMVar mctx L fId none then return none
  if ← exprsMentionMVar mctx R fId (some fIdx) then return none
  return some (some fIdx)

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
  let mctx ← getMCtx
  let st0 := phase0ExactMatch mctx L R skipRIdx?
  let (usedL0, matched0, unm0) := st0
  if unm0 == 0 then return { matched := matched0, usedL := usedL0 }
  -- Lazy head keys only for atoms still unmatched after Phase 0
  let rec buildHkL (i : Nat) (acc : Array (Option AtomHeadKey)) :
      Nat → MetaM (Array (Option AtomHeadKey))
    | 0 => return acc
    | rem + 1 => do
      let v ← if !usedL0[i]! then pure (some (← atomHeadKey L[i]!)) else pure none
      buildHkL (i + 1) (acc.push v) rem
  let hkL ← buildHkL 0 (Array.mkEmpty nL) nL
  let rec buildHkR (j : Nat) (acc : Array (Option AtomHeadKey)) :
      Nat → MetaM (Array (Option AtomHeadKey))
    | 0 => return acc
    | rem + 1 => do
      let v ← if skipRIdx? == some j || matched0[j]!.isSome then pure none
        else pure (some (← atomHeadKey (instPure mctx R[j]!)))
      buildHkR (j + 1) (acc.push v) rem
  let hkR ← buildHkR 0 (Array.mkEmpty nR) nR
  let st1 ← runGroundTier mctx L R hkL hkR skipRIdx? 0
    (boolCmpToPf (isDefEqTranspZeta .reducible true)) st0
  let st2 ← runGroundTier mctx L R hkL hkR skipRIdx? 0
    (boolCmpToPf (isDefEqTranspZeta .instances true)) st1
  let st2b ← match extraAtomMatch? with
    | some extraMatch =>
      runGroundTier mctx L R hkL hkR skipRIdx? 2 (extraCmpRollback extraMatch) st2
    | none => pure st2
  let st3 ← runGroundTier mctx L R hkL hkR skipRIdx? 1 (boolCmpToPf sameHeadArgsDefEqBounded?) st2b
  let (usedL, matched, unmatchedCount) := st3
  if unmatchedCount == 0 || !allowTargetMVars then
    return { matched, usedL }
  -- Phase 2: unambiguous head-filtered `reducible + zetaDelta` unification for mvar targets
  let rec phase2 (usedL : Array Bool) (matched : Array (Option (Nat × Pf))) (remC : Nat) :
      Nat → MetaM AtomMatchResult
    | 0 => return { matched, usedL }
    | fuel + 1 => do
      if remC == 0 then return { matched, usedL }
      let (prog, (usedL', matched', remC')) ←
        runPhase2MVarPass L R hkL skipRIdx? extraAtomMatch? usedL matched remC
      if prog then phase2 usedL' matched' remC' fuel
      else return { matched := matched', usedL := usedL' }
  phase2 usedL matched unmatchedCount nR

/-! ## Structured permutation mismatch diagnostics -/

/-- Diagnostic payload explaining why two `⋆`-predicates failed permutation matching. -/
structure PermDiag where
  unmatchedL  : Array Expr := #[]
  unmatchedR  : Array Expr := #[]
  opaqueHeads : Array Name := #[]

instance instInhabitedPermDiag : Inhabited PermDiag := ⟨{}⟩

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

end

meta section

@[noinline] private def reflectBoth (sc : SepCtx) (reducibleMode : Bool) (e : Expr) :
    MetaM (Array Expr × RTree × Bool) :=
  if reducibleMode then reflectSepTreeReducible sc e #[]
  else pure (reflectSepTreePure sc e #[])

@[noinline] private def failPermPass (saved : Meta.SavedState) (collectHeads : Bool)
    (unL unR : Array Expr) : MetaM (Except PermDiag Pf) := do
  let heads ← if collectHeads then collectOpaqueHeads (unL ++ unR) else pure #[]
  saved.restore
  return .error { unmatchedL := unL, unmatchedR := unR, opaqueHeads := heads }

@[noinline] private def finishPermPass (sc : SepCtx) (lhs0 rhs0 lhsU rhsU : Expr)
    (L R : Array Expr) (rtL rtR : RTree) (matched : Array (Option (Nat × Pf)))
    (reducibleMode : Bool) : MetaM (Except PermDiag Pf) := do
  let mctx ← getMCtx
  let (order, atomEqs) := extractMatchOrder matched
  let pf ← buildPermProofFromMatch sc lhs0 (instPure mctx rhs0) lhsU (instPure mctx rhsU) L R
    rtL rtR order atomEqs reducibleMode
  return .ok pf

@[noinline] private def tryProvePermPass (sc : SepCtx) (lhs0 rhs0 lhsU rhsU : Expr)
    (allowFrameMVar computeDiag reducibleMode : Bool)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf))) :
    MetaM (Except PermDiag Pf) := do
  let saved ← Meta.saveState
  let (L, rtL, _) ← reflectBoth sc reducibleMode lhsU
  let (R, rtR, _) ← reflectBoth sc reducibleMode rhsU
  let frameIdx? ← if allowFrameMVar then
      pure (← findUniqueFrameMVar? L R).join
    else pure none
  if frameIdx?.isNone && L.size != R.size then
    if !computeDiag then
      saved.restore
      return .error {}
    let res ← matchAtomsCore L R none false extraAtomMatch?
    let mctx ← getMCtx
    return ← failPermPass saved true (collectUnmatchedL L res.usedL)
      (collectUnmatchedR mctx R res.matched none false)
  let res ← matchAtomsCore L R frameIdx? (allowTargetMVars := allowFrameMVar) extraAtomMatch?
  let mctx ← getMCtx
  let unR := collectUnmatchedR mctx R res.matched frameIdx? true
  let unL := collectUnmatchedL L res.usedL
  if !unR.isEmpty || (frameIdx?.isNone && !unL.isEmpty) then
    return ← failPermPass saved computeDiag unL unR
  if let some fIdx := frameIdx? then
    let fMVar := instPure mctx R[fIdx]!
    unless ← isDefEq fMVar (sc.canon unL) do
      return ← failPermPass saved true unL #[fMVar]
    let mctx2 ← getMCtx
    let (R2, rtR2, _) ← reflectBoth sc reducibleMode (instPure mctx2 rhsU)
    let res2 ← matchAtomsCore L R2 none false extraAtomMatch?
    if L.size != R2.size || anyNoneMatched res2.matched then
      return ← failPermPass saved false unL #[fMVar]
    return ← finishPermPass sc lhs0 rhs0 lhsU rhsU L R2 rtL rtR2 res2.matched reducibleMode
  finishPermPass sc lhs0 rhs0 lhsU rhsU L (instExprsPure mctx R) rtL rtR res.matched reducibleMode

end

public meta section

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
  let lhs0 ← instExpr lhs
  let rhs0 ← instExpr rhs
  if lhs0 == rhs0 then return .ok none
  let lhsU ← unfoldExplicitTargets lhs0 unfoldConsts unfoldLets
  let rhsU ← unfoldExplicitTargets rhs0 unfoldConsts unfoldLets
  let hasExplicitUnfold := lhsU != lhs0 || rhsU != rhs0
  if lhsU == rhsU then
    return .ok (some (← mkReflHint lhs0 rhs0))
  -- Fast single-term kernel-safe reflective path when ≥ 4 atoms match syntactically
  if !rhsU.hasExprMVar then
    let (atomsL, rtL, _) := reflectSepTreePure sc lhsU #[]
    if atomsL.size ≥ 4 then
      if let some (rtR, _, cntR) :=
          reflectRhsAgainstPure sc atomsL rhsU (Array.replicate atomsL.size false) then
        if cntR == atomsL.size then
          let pf0 := mkReflExprPermPf (← getLCtx) sc atomsL rtL rtR
          let pf ← if !hasExplicitUnfold && rtL.toPredExpr sc atomsL == lhs0 &&
              rtR.toPredExpr sc atomsL == rhs0 then
            pure pf0
          else
            mkHintEq pf0 lhs0 rhs0
          return .ok (some pf)
  match ← tryProvePermPass sc lhs0 rhs0 lhsU rhsU allowFrameMVar computeDiag false
      extraAtomMatch? with
  | .ok pf => return .ok pf
  | .error diag0 =>
    if allowReducible then
      return ← tryProvePermPass sc lhs0 rhs0 lhsU rhsU allowFrameMVar computeDiag true
        extraAtomMatch?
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

end

end FC
