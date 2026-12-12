module

public import LeanQbe.T.Logic.FrameCalc.Session
public meta import LeanQbe.T.Logic.FrameCalc.Session
public meta import Lean.Meta.Sym.DSimp

/-!
# `framecalc` heap terms, hypotheses and heap procedures

Recognises spatial hypotheses, normalises and compares heap terms, and invokes
`@[framecalc_heap]` procedures. Provides `spatialView?`, `normMemSym`, `normMemInCtx`,
`heapSpine`, `heapEq?`, `spatialHyps`, `HeapProc`, `heapProcAttr`, and `ensureHeapFacts`
(`isMemTy`, `isHeapPredTy`, `isHeapFact`, `isSpatialHyp` sit in `Registry`/`Session`).
Builds on `Session`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-- `P m` with `m` a heap: returns `(P, m)`. -/
def spatialView? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ty.isApp do return none
  if ty.isAppOfArity ``Eq 3 then return none
  let m := ty.appArg!
  if ← isMemTy (← inferType m) then return some (ty.appFn!, m) else return none

/-- Look through local definitions bound to fvars or constructor apps before projecting a field,
avoiding traversal of dead sibling fields in large machine-state structs. -/
private def normMemProj : Sym.DSimp.DSimproc := fun e => do
  let .const declName _ := e.getAppFn | return .rfl
  let some info ← getProjectionFnInfo? declName | return .rfl
  if info.fromClass then return .rfl
  let args := e.getAppArgs
  unless args.size ≥ info.numParams + 1 do return .rfl
  let mut st := args[info.numParams]!
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    let .fvar id := st | break
    let some v ← id.getValue? | break
    if v.isFVar || (← isConstructorApp v) then
      st ← instantiateMVars v
    else break
  if let some f ← projectCore? st info.i then
    let res := if args.size == info.numParams + 1 then f
      else mkAppN f args[info.numParams + 1:]
    let res ← Sym.shareCommonWithoutChecks (← Sym.foldProjs res)
    return .step res
  return .rfl

/-- Only local definitions bound to structure literals (or renamings) are looked through: other
definitions are shared subterms (a stepper's loaded values, named buffers, heaps), and unfolding
them turns the context's DAG into an exponentially growing tree. -/
private def normMemFVar : Sym.DSimp.DSimproc := fun e => do
  let .fvar id := e | return .rfl
  let some v ← id.getValue? | return .rfl
  if v.isFVar || (← isConstructorApp v) then
    let v ← Sym.shareCommonWithoutChecks (← Sym.foldProjs (← instantiateMVars v))
    return .step v
  return .rfl

/-- Normalize numerals:
1. `@OfNat.ofNat (BitVec n) k _` (for concrete `n`, `k`) becomes `BitVec.ofNat n (k % 2^n)`
   (matching `Meta.dsimp`'s `BitVec.reduceOfNat` so `k#n` spellings agree across steps).
2. A numeral whose literal is itself a numeral (`@OfNat.ofNat ℕ (OfNat.ofNat 8) _`, as C0's
   evaluator leaves after `sext` of an immediate) becomes the plain numeral so solvers and
   `FC.natLit?` read it as a literal. -/
private def normOfNat : Sym.DSimp.DSimproc := fun e => do
  unless e.isAppOfArity ``OfNat.ofNat 3 do return .rfl
  let ty := e.getArg! 0
  let x := e.getArg! 1
  if ty.isAppOfArity ``BitVec 1 then
    if let some n := ty.appArg!.nat? <|> ty.appArg!.rawNatLit? then
      if let some k := x.nat? <|> x.rawNatLit? then
        let bv ← Sym.shareCommonWithoutChecks (toExpr (BitVec.ofNat n k))
        return .step bv (done := true)
  unless x.rawNatLit?.isNone do return .rfl
  let some k := x.nat? | return .rfl
  let lit := mkRawNatLit k
  let inst := e.appArg!.replace fun s => if s == x then some lit else none
  let e' ← Sym.shareCommonWithoutChecks (mkApp2 e.appFn!.appFn! lit inst)
  return .step e' (done := true)

/-- Heap terms are compared after looking through local definitions and projections of structure
literals (`ss.dmem` with `ss := { …, dmem := mem }` is `mem`), plus the definitional reductions
a stepper performs between steps (`let`/`have`, beta, `match` on constructors, ground literal
arithmetic), sharing subterms in `SymM`. -/
def normMemSym (e : Expr) : Sym.SymM Expr := do
  let e ← instantiateMVars e
  let e ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.dsimp e (methods := {
    pre := normMemProj >> Sym.DSimp.zeta >> Sym.DSimp.beta
    post := normMemFVar >> Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >>
      Sym.DSimp.evalGround >> normOfNat
  })

/-- Run `normMemSym` in the session's local context, reusing the ambient `Sym.State`. -/
def normMemInCtx (e : Expr) : GrindContextM Expr :=
  withCtx <| Lean.Elab.Tactic.Grind.liftGrindM (normMemSym e)

/-- The heads along the heap argument chain (`Mem.storeInt (Mem.storeInt m …) …` ↦ `[storeInt,
storeInt, m]`), a cheap filter before a definitional comparison. -/
partial def heapSpine (e : Expr) : List Name :=
  match e.getAppFn with
  | .const n _ =>
    let args := e.getAppArgs
    -- the first argument whose head is itself a heap operation or a local is the inner heap
    match args.find? (fun a => a.isFVar || (a.getAppFn.isConst && a.getAppNumArgs > 0)) with
    | some inner => if inner.isFVar then [n] else n :: heapSpine inner
    | none => [n]
  | .fvar id => [id.name]
  | _ => []

/-- Equality of two heap terms with the same spine: congruence, recursing into inner heaps,
other arguments through `proveArgEq?` (E-graph, then solvers). -/
partial def heapEq? (a b : Expr) : GrindContextM (Option Pf) := withCtx do
  Core.checkSystem "framecalc.heap"
  if a == b then return some none
  let fa := a.getAppFn
  unless fa.isConst && fa == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return none
  let sa := a.getAppArgs
  let sb := b.getAppArgs
  let info ← getFunInfoNArgs fa sa.size
  let mut pf : Pf := none
  let mut lhs := fa
  for i in [0:sa.size] do
    let x := sa[i]!
    let y := sb[i]!
    let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
    if x == y then
      if let some h := pf then pf := some (← mkCongrFun h x)
    else if dep || (← isProof x) || (← isType x) then
      unless ← isDefEq x y do return none
      if let some h := pf then pf := some (← mkCongrFun h x)
    else
      let h? ← if ← isMemTy (← inferType x) then heapEq? x y else proveArgEq? x y
      match h? with
      | none => return none
      | some none => if let some h := pf then pf := some (← mkCongrFun h x)
      | some (some h) => pf := some (← mkCongr (← pGet pf lhs) h)
    lhs := mkApp lhs x
  return some pf

/-- A spatial hypothesis about a heap term, recording its proof (possibly transported via
`heapEq?`), its type, whether it is a containment (`m =*> P`), and its originating `FVarId`. -/
structure SpatialHyp where
  pf         : Expr
  ty         : Expr
  isContains : Bool
  fvarId     : FVarId

/-- Spatial hypotheses about `mem` in the current context. -/
def spatialHyps (mem : Expr) : GrindContextM (Array SpatialHyp) :=
  withTraceNode `framecalc.search (fun
    | .ok hyps => return m!"hypotheses about the heap: {hyps.size}"
    | .error _ => return m!"hypotheses about the heap: failed") do
    withCtx do
      -- cheap pass: hypotheses about the very same heap term
      let mem ← instantiateMVars mem
      let mut raw : Array SpatialHyp := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOf ``LeanQbe.T.FC.contains && ty.getAppNumArgs ≥ 2 then
          if ty.getAppArgs[ty.getAppNumArgs - 2]! == mem then
            raw := raw.push { pf := d.toExpr, ty, isContains := true, fvarId := d.fvarId }
          continue
        if ty.isApp && ty.appArg! == mem then
          if (← spatialView? ty).isSome then
            raw := raw.push { pf := d.toExpr, ty, isContains := false, fvarId := d.fvarId }
      unless raw.isEmpty do return raw
      -- otherwise compare normalised heap terms
      let mem ← Lean.Elab.Tactic.Grind.liftGrindM (normMemSym mem)
      let mut out : Array SpatialHyp := #[]
      for d in (← getLCtx) do
        Core.checkSystem "framecalc.heap"
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOf ``LeanQbe.T.FC.contains && ty.getAppNumArgs ≥ 2 then
          let m := ty.getAppArgs[ty.getAppNumArgs - 2]!
          if (← Lean.Elab.Tactic.Grind.liftGrindM (normMemSym m)) == mem then
            out := out.push { pf := d.toExpr, ty, isContains := true, fvarId := d.fvarId }
          continue
        if let some (_, m) ← spatialView? ty then
          let m ← Lean.Elab.Tactic.Grind.liftGrindM (normMemSym m)
          if m == mem then
            out := out.push { pf := d.toExpr, ty, isContains := false, fvarId := d.fvarId }
          -- same spine of heap operations: equal up to the reductions a stepper performs between
          -- steps (`have`/`match` inside addresses and values)
          else if heapSpine m == heapSpine mem && m.getAppNumArgs == mem.getAppNumArgs then
            -- same spine of heap operations: equal arguments through the E-graph and solvers (the
            -- spellings drift as a stepper simplifies its state between steps)
            if let some pf ← heapEq? m mem then
              let pf' ← match pf with
                | none => pure d.toExpr
                | some p => do mkEqMP (← mkCongrArg ty.appFn! p) d.toExpr
              out := out.push {
                pf := pf', ty := mkApp ty.appFn! mem, isContains := false, fvarId := d.fvarId }
          else if m.isFVar && mem.isFVar then
            let mRaw ← instantiateMVars ty.appArg!
            if let some pf ← proveArgEq? mRaw mem (useSolver := false) then
              let pf' ← match pf with
                | none => pure d.toExpr
                | some p => do mkEqMP (← mkCongrArg ty.appFn! p) d.toExpr
              out := out.push {
                pf := pf', ty := mkApp ty.appFn! mem, isContains := false, fvarId := d.fvarId }
      return out

/-- A heap procedure (`@[framecalc_heap head]`): given a heap term, add facts about it to the
shared context (as local hypotheses); returns whether it added any. -/
abbrev HeapProc := Expr → GrindContextM Bool

instance : Inhabited HeapProc := ⟨fun _ => pure false⟩

syntax (name := framecalcHeapAttr) "framecalc_heap " ident : attr

unsafe initialize heapProcAttr : KeyedDeclsAttribute HeapProc ←
  KeyedDeclsAttribute.init {
    name := `framecalcHeapAttr
    descr := "register a `FC.HeapProc` for heap terms with the given head"
    valueTypeName := ``HeapProc
    evalKey := fun _ stx => evalHeadKey stx
  }

/-- No hypothesis mentions `mem`: let the heap procedures registered for its head derive some
(e.g. through a store, from facts about the pre-store heap). -/
def ensureHeapFacts (mem : Expr) : GrindContextM Unit :=
  withTraceNode `framecalc.search (fun
    | .ok _ => return m!"ensureHeapFacts"
    | .error _ => return m!"ensureHeapFacts: failed") do
    unless (← spatialHyps mem).isEmpty do return
    let mem ← normMemInCtx mem
    let some h := mem.getAppFn.constName? | return
    let cfg := (← get).cfg
    for e in (heapProcAttr.getEntries (← getEnv) h).reverse do
      if cfg.disabled.contains e.declName then continue
      if ← e.value mem then return

end FC
