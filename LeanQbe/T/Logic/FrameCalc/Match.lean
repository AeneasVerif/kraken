module

public import LeanQbe.T.Logic.FrameCalc.Session
public meta import LeanQbe.T.Logic.FrameCalc.Session

/-!
# `framecalc` atom matching, coupling and cancellation

Matches source and target atoms via syntactic filters and the E-graph, checks coupled pure
goals, cancels matched pairs, and closes a spatial goal. Provides `AtomMatch`, `MatchFailure`,
`distinctLits`, `distinctAffine`, `matchAtom`, `coupling`, `matchCoupled`, `affinity`,
`byAffinityScored`, `byAffinityScoredM`, `byAffinityM`, `pass1`, and `finishSearch`.
Builds on `LeanQbe.T.Logic.FrameCalc.Session`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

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

@[noinline] private def assignMVar (g : MVarId) (val : Expr) : MetaM Unit :=
  modifyMCtx fun m => Lean.assignExp m g val

@[noinline] private def isDefEqRed (a b : Expr) : MetaM Bool :=
  withReducible (isDefEq a b)

@[noinline] private def isDefEqDef (a b : Expr) : MetaM Bool :=
  withDefault (isDefEq a b)

@[noinline] private def throwFcStr {α : Type} (s : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat s))

@[noinline] private def throwFcMsg {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def isSearchTracing : CoreM Bool :=
  Lean.isTracingEnabledFor `framecalc.search

@[noinline] private def isMatchTracing : CoreM Bool :=
  Lean.isTracingEnabledFor `framecalc.match

@[noinline] private def traceMatchMsg (mk : Unit → MessageData) : MetaM Unit := do
  if ← isMatchTracing then
    let msg ← addMessageContext (mk ())
    let node : TraceElem := {
      ref := ← getRef
      msg := .trace { cls := `framecalc.match, collapsed := true } msg #[]
    }
    modifyThe Core.State fun s =>
      { s with traceState := { s.traceState with traces := s.traceState.traces.push node } }

@[noinline] private def finishSearchTrace (oldTraces : PersistentArray TraceElem)
    (msg : MessageData) : MetaM Unit := do
  let newTraces := (← getThe Core.State).traceState.traces
  let rec collect (i : Nat) (acc : Array MessageData) : Nat → Array MessageData
    | 0 => acc
    | rem + 1 => collect (i + 1) (acc.push newTraces[i]!.msg) rem
  let children := collect 0 (Array.mkEmpty newTraces.size) newTraces.size
  let msg ← addMessageContext msg
  let node : TraceElem := {
    ref := ← getRef
    msg := .trace { cls := `framecalc.search, collapsed := true } msg children
  }
  modifyThe Core.State fun s =>
    { s with traceState := { s.traceState with traces := oldTraces.push node } }

@[noinline] private def traceSearchNode {α : Type}
    (header : Except Exception α → GrindContextM MessageData)
    (k : GrindContextM α) : GrindContextM α := do
  if !(← isSearchTracing) then return ← k
  let oldTraces := (← getThe Core.State).traceState.traces
  modifyThe Core.State fun s => { s with traceState := { s.traceState with traces := {} } }
  let res ← try pure (.ok (← k)) catch e => pure (.error e)
  let msg ← header res
  finishSearchTrace oldTraces msg
  match res with
  | .ok a => return a
  | .error e => throw e

@[noinline] private def containsExpr (xs : Array Expr) (x : Expr) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def containsNat (xs : Array Nat) (x : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def containsMVar (xs : Array MVarId) (x : MVarId) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def containsKey (xs : Array (Expr × Nat)) (k : Expr × Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == k || go i
  go xs.size

private def eqConclusionHeads? (ty : Expr) : Option (Expr × Expr) :=
  let rec strip : Expr → Expr
    | .forallE _ _ b _ => strip b
    | .mdata _ b => strip b
    | e => e
  let body := strip ty
  if body.isAppOfArity ``Eq 3 then
    some ((body.getArg! 1).getAppFn, (body.getArg! 2).getAppFn)
  else none

private def headMatchesFn (fs fn : Expr) : Bool :=
  if fs.isFVar then fn == fs
  else match fs.constName? with
    | some cn => fn.isConstOf cn
    | none => false

@[noinline] private def collectExtraFrameCands (lctx : LocalContext) (fs : Expr) : Array Expr :=
  let decls := lctx.decls
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let acc' := match decls[i]! with
        | some d =>
          if d.isImplementationDetail then acc
          else match eqConclusionHeads? d.type with
            | some (lFn, rFn) =>
              if headMatchesFn fs lFn && headMatchesFn fs rFn then acc.push d.toExpr else acc
            | none => acc
        | none => acc
      go (i + 1) acc' rem
  go 0 #[] decls.size

@[noinline] private def isMVarAssignedPure (mctx : MetavarContext) (id : MVarId) : Bool :=
  (mctx.getExprAssignmentCore? id).isSome || (mctx.getDelayedMVarAssignmentCore? id).isSome

@[noinline] private def dischargeExtraHyps (xs : Array Expr) : GrindContextM Bool :=
  let rec go (i : Nat) : Nat → GrindContextM Bool
    | 0 => return true
    | rem + 1 => do
      let id := xs[i]!.mvarId!
      let mctx ← getMCtx
      if isMVarAssignedPure mctx id then return ← go (i + 1) rem
      let xTy := instPure mctx (mctx.getDecl id).type
      unless ← isProp xTy do return false
      if xTy.hasExprMVar then return false
      let some xPf ← discharge? xTy | return false
      assignMVar id xPf
      go (i + 1) rem
  go 0 xs.size

@[noinline] private def tryExtraOrient (dExpr sSide tSide : Expr) (sym : Bool) :
    GrindContextM (Option Expr) :=
  commitWhenSomeF? do
    let (pf0, xs, body) ← instRuleExprMeta dExpr
    let some (_, lhs, rhs) := body.eq? | return none
    let (patL, patR) := if sym then (rhs, lhs) else (lhs, rhs)
    unless ← isDefEqRed patL sSide do return none
    unless ← isDefEqRed patR tSide do return none
    unless ← dischargeExtraHyps xs do return none
    let pf ← instExpr pf0
    if sym then mkEqSymm pf else pure pf

private def natLitGo : Expr → Option Nat
  | .lit (.natVal n) => some n
  | e@(.app (.app (.const (.str (.str .anonymous "BitVec") "ofNat") _) _) n) =>
    e.nat? <|> natLitGo n
  | e@(.app (.app (.app (.const (.str (.str .anonymous "OfNat") "ofNat") _) _) n) _) =>
    e.nat? <|> natLitGo n
  | e@(.app (.app (.app (.const (.str (.str .anonymous "Nat") "cast") _) _) _) n) =>
    e.nat? <|> natLitGo n
  | e@(.app (.app (.app (.const (.str (.str .anonymous "NatCast") "natCast") _) _) _) n) =>
    e.nat? <|> natLitGo n
  | e => e.nat? <|> e.rawNatLit?

private def affineLitGo : Expr → Option (Expr × Nat × Nat)
  | .app (.app (.app (.app (.app (.app (.const (.str (.str .anonymous s1) s2) _) ty) ty1) ty2) _)
      lhs) rhs =>
    let isAdd := s1 == "HAdd" && s2 == "hAdd"
    let isSub := s1 == "HSub" && s2 == "hSub"
    if (isAdd || isSub) && ty.isAppOfArity ``BitVec 1 && ty1 == ty && ty2 == ty then
      match natLitGo ty.appArg!, natLitGo rhs with
      | some w, some c =>
        let mod := 2 ^ w
        let step := if isAdd then c % mod else (mod - c % mod) % mod
        match affineLitGo lhs with
        | some (x, wx, d) => if wx == w then some (x, w, (d + step) % mod) else none
        | none => some (lhs, w, step)
      | _, _ => none
    else none
  | _ => none

private def addrBaseAux (inOfInt : Bool) (fallback : Expr) : Expr → Expr
  | .app (.app (.const (.str (.str .anonymous "BitVec") "toInt") _) _) x =>
    if inOfInt then addrBaseAux false x x else fallback
  | .app (.app (.app (.app (.app (.app (.const (.str (.str .anonymous s1) s2) _) _) _) _) _)
      lhs) _ =>
    if (s1 == "HAdd" && s2 == "hAdd") || (s1 == "HSub" && s2 == "hSub") then
      addrBaseAux inOfInt (if inOfInt then fallback else lhs) lhs
    else fallback
  | .app (.app (.app (.const (.str (.str .anonymous "BitVec") "setWidth") _) _) _) x =>
    if inOfInt then fallback else addrBaseAux false x x
  | e@(.app (.app (.const (.str (.str .anonymous "BitVec") "ofNat") _) _) t) =>
    if inOfInt then fallback
    else match t with
      | .app (.app (.app (.app (.app (.app (.const (.str (.str .anonymous "HShiftRight")
            "hShiftRight") _) _) _) _) _)
          (.app (.app (.const (.str (.str .anonymous "BitVec") "toNat") _) _) x)) z =>
        if natLitGo z == some 0 then addrBaseAux false x x else e
      | .app (.app (.const (.str (.str .anonymous "BitVec") "toNat") _) _) x =>
        addrBaseAux false x x
      | _ => e
  | e@(.app (.app (.const (.str (.str .anonymous "BitVec") "ofInt") _) _) t) =>
    if inOfInt then fallback else addrBaseAux true e t
  | _ => fallback

end

public meta section

/-! ## Matching atoms through the E-graph -/

structure AtomMatch where
  pf      : Pf
  bridges : Array ArgBridge := #[]

instance instInhabitedAtomMatch : Inhabited AtomMatch := ⟨{ pf := none }⟩

/-- Why an atom pair failed (for diagnostics). -/
structure MatchFailure where
  src    : Expr
  tgt    : Expr
  reason : MessageData

/-- A natural-number literal behind `OfNat.ofNat` (also nested, `OfNat.ofNat (OfNat.ofNat 8)`),
`BitVec.ofNat w n`, `Nat.cast` (`((n : Nat) : BitVec w)`), or a raw literal. -/
def natLit? (e : Expr) : Option Nat :=
  natLitGo e

/-- The type a literal recognised by `natLit?` is written at, when the syntax shows it. -/
def litType? (e : Expr) : Option Expr :=
  if e.rawNatLit?.isSome then some (mkConst ``Nat)
  else if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``Nat.cast 3
      || e.isAppOfArity ``NatCast.natCast 3 then some (e.getArg! 0)
  else if e.isAppOfArity ``BitVec.ofNat 2 then some (mkApp (mkConst ``BitVec) (e.getArg! 0))
  else none

/-- Distinct numeric literals: a disequality decided without the E-graph or the solver. Exact:
`Nat` and `Int` literals are compared as they are; `BitVec w` literals only when both are in
range (an out-of-range literal wraps, and is left to the solver); other types are not decided. -/
def distinctLits (a b : Expr) : Bool :=
  match natLit? a, natLit? b, litType? a, litType? b with
  | some x, some y, some α, some β =>
    x != y && α == β &&
      (α.isConstOf ``Nat || α.isConstOf ``Int ||
        (α.isAppOfArity ``BitVec 1 &&
          match natLit? α.appArg! with
          | some w => x.log2 < w && y.log2 < w
          | none => false))
  | _, _, _, _ => false

/-- Exact affine view `x + c` over `BitVec w` (`x + c₁ + … - cₖ` with literal `w`, `cᵢ`):
`(x, w, offset mod 2 ^ w)`.
Contract: **exact** — returns `some (x, w, c)` only when `e = x + BitVec.ofNat w c` holds for all
values of the variables. -/
def affineLit (e : Expr) : Option (Expr × Nat × Nat) :=
  affineLitGo e

/-- Distinct offsets from the same base (`eth + 22` vs `eth + 14 + 7`, `hdr - 2304` vs `hdr - 2296`,
or vs `eth`): a disequality decided by construction, not by a solver query that fails slowly.
Contract: **exact filter only** — returns `true` only when `a ≠ b` holds for all values (rejecting
a candidate match loses a proof; never use heuristic `FC.Addr.decomp` here), and is never used as a
proof. -/
def distinctAffine (a b : Expr) : Bool :=
  let view (e : Expr) : Expr × Option Nat × Nat :=
    match affineLit e with
    | some (x, w, c) => (x, some w, c)
    | none => (e, none, 0)
  let (x, wa, ca) := view a
  let (y, wb, cb) := view b
  x == y && (wa.isSome || wb.isSome) &&
    (let w := (wa <|> wb).getD 0; ca % 2 ^ w != cb % 2 ^ w)

/-- Try proving `s = t` from a local congruence hypothesis `hF : ∀ …, F args' = F args`,
discharging its `Prop` premises via `FC.discharge?`. Zero cost when no local `F … = F …`
hypothesis shares the head of `s` and `t`. -/
def matchExtraFrame? (s t : Expr) : GrindContextM (Option AtomMatch) := withCtx do
  let fs := s.getAppFn
  unless headMatchesFn fs t.getAppFn do return none
  let cands := collectExtraFrameCands (← getLCtx) fs
  let rec go (i : Nat) : Nat → GrindContextM (Option AtomMatch)
    | 0 => return none
    | rem + 1 => do
      let dExpr := cands[i]!
      let pf? ← match ← tryExtraOrient dExpr s t false with
        | some pf => pure (some pf)
        | none => tryExtraOrient dExpr s t true
      if let some pf := pf? then
        checkEq "extraFrame" (some pf) s (← instExpr t)
        return some { pf := some pf, bridges := #[] }
      go (i + 1) rem
  go 0 cands.size

end

meta section

@[noinline] private def precheckAtomArgs (s t : Expr) (sa ta : Array Expr) (useSolver : Bool) :
    GrindContextM (Option MatchFailure) := do
  let opts ← getOptions
  let doPrune := framecalc.addr.prune.get opts
  let doPruneCheck := framecalc.addr.pruneCheck.get opts
  let mctx ← getMCtx
  let rec go (i : Nat) : Nat → GrindContextM (Option MatchFailure)
    | 0 => return none
    | rem + 1 => do
      let a := sa[i]!
      let b := instPure mctx ta[i]!
      if distinctLits a b then
        return some ⟨s, t, m!"argument {i}: distinct literals"⟩
      if distinctAffine a b then
        return some ⟨s, t, m!"argument {i}: distinct offsets from the same base"⟩
      if doPrune then
        if ← (← addrDistinctHookRef.get) a b then
          if doPruneCheck then
            if (← withSolverCaller .match (proveArgEq? a b useSolver)).isSome then
              recordFalsePrune m!"distinct? rejected {a} = {b} but proveArgEq? succeeded"
          return some ⟨s, t, m!"argument {i}: distinct polynomial offsets"⟩
      go (i + 1) rem
  go 0 sa.size

@[noinline] private def unifyAtomArg (a b : Expr) : MetaM Bool := do
  if ← isDefEqRed a b then return true
  if b.hasExprMVar && a.isApp && b.isApp && a.appFn! == b.appFn! && a.appFn!.isConst then
    if let .const sName _ := (← whnfR (← inferType a.appArg!)).getAppFn then
      if isRecordStruct (← getEnv) sName then
        return ← isDefEqDef a.appArg! b.appArg!
  return false

@[noinline] private def stepCongrFun (pf : Pf) (a : Expr) : MetaM Pf :=
  match pf with
  | some h => some <$> mkCongrFun h a
  | none => pure none

@[noinline] private def stepCongrArg (pf : Pf) (lhs h : Expr) : MetaM Pf := do
  some <$> mkCongr (← pGet pf lhs) h

@[noinline] private def matchAtomArgsLoop (fs : Expr) (sa ta : Array Expr) (info : FunInfo)
    (useSolver : Bool) : GrindContextM (Option AtomMatch) :=
  let rec go (i : Nat) (lhs : Expr) (pf : Pf) (bridges : Array ArgBridge) :
      Nat → GrindContextM (Option AtomMatch)
    | 0 => return some { pf, bridges }
    | rem + 1 => do
      let a := sa[i]!
      let b ← instExpr ta[i]!
      let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
      if a == b then
        go (i + 1) (mkApp lhs a) (← stepCongrFun pf a) bridges rem
      else if b.hasExprMVar || dep || (← isProof a) || (← isType a) then
        unless ← unifyAtomArg a b do
          traceMatchMsg fun _ => m!"arg {i}: {a} vs {b} not unifiable"
          return none
        go (i + 1) (mkApp lhs a) (← stepCongrFun pf a) bridges rem
      else
        match ← withSolverCaller .match (proveArgEq? a b useSolver) with
        | some none =>
          go (i + 1) (mkApp lhs a) (← stepCongrFun pf a) bridges rem
        | some (some h) =>
          let bridges' := bridges.push { idx := i, srcArg := a, tgtArg := b, eq := h }
          go (i + 1) (mkApp lhs a) (← stepCongrArg pf lhs h) bridges' rem
        | none =>
          traceMatchMsg fun _ => m!"arg {i}: {a} = {b} undecided"
          return none
  go 0 fs none #[] sa.size

end

public meta section

/-- Match source atom `s` against target atom `t` (same head; arguments equal in the E-graph,
unknown positions by unification). Never `rfl` across non-identical atoms (atom opacity). -/
def matchAtom (s t : Expr) (useSolver := true) :
    GrindContextM (Except MatchFailure AtomMatch) := withCtx do
  let s ← instExpr s
  let t ← instExpr t
  if s == t then return .ok { pf := none }
  let fs := s.getAppFn
  let ft := t.getAppFn
  unless (fs.isConst && ft.isConst && fs.constName! == ft.constName!) ||
      (fs.isFVar && fs == ft) do
    return .error ⟨s, t, m!"different heads"⟩
  let sa := s.getAppArgs
  let ta := t.getAppArgs
  unless sa.size == ta.size do return .error ⟨s, t, m!"different arity"⟩
  unless ← isDefEq fs ft do return .error ⟨s, t, m!"universe mismatch"⟩
  if let some fail ← precheckAtomArgs s t sa ta useSolver then
    return .error fail
  let info ← getFunInfoNArgs fs sa.size
  match ← commitWhenSomeF? (matchAtomArgsLoop fs sa ta info useSolver) with
  | some m =>
    checkEq "matchAtom" m.pf s (← instExpr t)
    return .ok m
  | none =>
    if useSolver then
      if let some m ← matchExtraFrame? s t then
        return .ok m
    return .error ⟨s, t, m!"arguments not provably equal"⟩

/-! ## Pass 1 -/

inductive Coupling where
  | proved | undecided | refuted

instance instInhabitedCoupling : Inhabited Coupling := ⟨.proved⟩

instance instBEqCoupling : BEq Coupling where
  beq
    | .proved, .proved => true
    | .undecided, .undecided => true
    | .refuted, .refuted => true
    | _, _ => false

/-- Coupled pending goals after a unification (§3.4: a pure goal mentioning an unknown is an input,
not an afterthought). Each must be proved by assumption or the solvers (`discharge?`). A refuted
one rejects the unification (`?bs := bs` against `?bs.length = 4` when `bs.length = 16`); an
undecided one defers it to the candidate policy. -/
def coupling (mvs : Array MVarId) : GrindContextM Coupling := do
  let pures := (← get).pures
  let rec go (i : Nat) (res : Coupling) : Nat → GrindContextM Coupling
    | 0 => return res
    | rem + 1 => do
      let p := pures[i]!
      let mctx ← getMCtx
      if isMVarAssignedPure mctx p then return ← go (i + 1) res rem
      let ty0 := (mctx.getDecl p).type
      unless ty0.hasAnyMVar (containsMVar mvs) do return ← go (i + 1) res rem
      let ty := instPure mctx ty0
      if ty.hasExprMVar then return ← go (i + 1) res rem
      let ok ← withSolverCaller .match (return (← discharge? ty).isSome)
      traceMatchMsg fun _ => m!"coupled side goal {ty}: {ok}"
      if ok then return ← go (i + 1) res rem
      if (← withSolverCaller .match (solverProve? (mkNot ty))).isSome then return .refuted
      go (i + 1) .undecided rem
  go 0 .proved pures.size

/-- `matchAtom` plus the coupling check. Restores the state unless the match is accepted. -/
def matchCoupled (s t : Expr) (allowUndecided : Bool) (useSolver := true) :
    GrindContextM (Except MatchFailure AtomMatch) := do
  let st ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  let allMvs ← getMVarsNoDelayed t
  let rec filterUnk (i : Nat) (acc : Array MVarId) : Nat → Array MVarId
    | 0 => acc
    | rem + 1 =>
      let mv := allMvs[i]!
      filterUnk (i + 1) (if containsMVar st.unknowns mv then acc.push mv else acc) rem
  let mvs := filterUnk 0 #[] allMvs.size
  match ← matchAtom s t useSolver with
  | .ok m =>
    if !mvs.isEmpty then
      let c ← coupling mvs
      if c == .refuted || (c == .undecided && !allowUndecided) then
        rollbackTo st b
        let msg :=
          if c == .refuted then m!"a coupled side goal is refuted after unification"
          else m!"a coupled side goal is undecided after unification"
        return .error ⟨s, t, msg⟩
    return .ok m
  | .error f => return .error f

/-- Heuristic address base for `affinity`: peels `BitVec.setWidth`, `BitVec.ofNat _ _.toNat`,
`BitVec.ofInt _ (x.toInt + ...)`, and left-associated `+`/`-` offsets. Purely for candidate
ordering; never used to reject matches. -/
def addrBase (e : Expr) : Expr :=
  addrBaseAux false e e

end

meta section

/-- Normalised exact key for an FVar-bearing argument: `(base, constOffset)` via `affineLit`
(so `ps + BitVec.ofNat 64 8` matches `ps + 8#64`, and `ps + 0#64` matches `ps`). -/
private def exactAddrKey? (e : Expr) : Option (Expr × Nat) :=
  if !e.hasFVar || e.isMVar || e.isSort then none
  else match affineLit e with
    | some (x, _, c) => if x.hasFVar then some (x, c) else none
    | none => some (e, 0)

private def isAddrBaseCand (b : Expr) : Bool :=
  b.hasFVar && !b.isMVar && !b.isSort && (natLit? b).isNone

private def affinityWith (ta : Array Expr) (tKeys : Array (Expr × Nat)) (tBases : Array Expr)
    (s : Expr) : Nat :=
  let args := s.getAppArgs
  let rec go (i acc : Nat) : Nat → Nat
    | 0 => acc
    | rem + 1 =>
      let a := args[i]!
      let acc' :=
        if a.isMVar || a.isSort then acc
        else if containsExpr ta a then acc + (if a.hasFVar then 64 else 1)
        else match exactAddrKey? a with
          | some k =>
            if containsKey tKeys k then acc + 64
            else
              let b := addrBase a
              if isAddrBaseCand b && containsExpr tBases b then acc + 8 else acc
          | none =>
            let b := addrBase a
            if isAddrBaseCand b && containsExpr tBases b then acc + 8 else acc
      go (i + 1) acc' rem
  go 0 0 args.size

private def targetAffinityData (t : Expr) : Array Expr × Array (Expr × Nat) × Array Expr :=
  let ta := t.getAppArgs
  let rec go (i : Nat) (keys : Array (Expr × Nat)) (bases : Array Expr) :
      Nat → Array (Expr × Nat) × Array Expr
    | 0 => (keys, bases)
    | rem + 1 =>
      let a := ta[i]!
      let keys' := match exactAddrKey? a with | some k => keys.push k | none => keys
      let bases' :=
        if a.isMVar || a.isSort then bases
        else
          let b := addrBase a
          if isAddrBaseCand b then bases.push b else bases
      go (i + 1) keys' bases' rem
  let (tKeys, tBases) := go 0 #[] #[] ta.size
  (ta, tKeys, tBases)

end

public meta section

/-- Candidate similarity between source atom `s` and target atom `t`:
* `+64` per exact non-type argument shared with `t` that mentions a local variable (including
  equivalent `affineLit` spellings like `ps + BitVec.ofNat 64 8` vs `ps + 8#64`);
* `+8` per non-type argument whose `addrBase` mentions a local variable and matches an argument
  base in `t` (e.g. `buf` vs `buf + 4*i`, or X64 SIB `ofInt (rdi.toInt + ...)` vs `rdi`);
* `+1` per exact closed non-type argument shared with `t` (e.g. type tag `i32` or constant
  address).
Candidates are tried in decreasing affinity, so exact and same-base matches come before carving
attempts on unrelated atoms. Purely for candidate ordering; never used to reject matches. -/
def affinity (s t : Expr) : Nat :=
  let (ta, tKeys, tBases) := targetAffinityData t
  affinityWith ta tKeys tBases s

end

meta section

private def mergePairs (desc : Bool) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    let xFirst := if desc then
        x.2 > y.2 || (x.2 == y.2 && x.1 < y.1)
      else
        x.2 < y.2 || (x.2 == y.2 && x.1 < y.1)
    if xFirst then x :: mergePairs desc xs (y :: ys)
    else y :: mergePairs desc (x :: xs) ys

private def mergePass (desc : Bool) : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | a :: b :: rest => mergePairs desc a b :: mergePass desc rest
  | xs => xs

@[noinline] private def sortPairs (desc : Bool) (xs : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let rec toRuns (acc : List (List (Nat × Nat))) : Nat → List (List (Nat × Nat))
    | 0 => acc
    | i + 1 => toRuns ([xs[i]!] :: acc) i
  let rec reduce : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
    | 0, r :: _ => r
    | _, [] => []
    | _, [r] => r
    | fuel + 1, rs => reduce fuel (mergePass desc rs)
  let rec toArr (acc : Array (Nat × Nat)) : List (Nat × Nat) → Array (Nat × Nat)
    | [] => acc
    | p :: ps => toArr (acc.push p) ps
  if xs.size ≤ 1 then xs
  else toArr (Array.mkEmpty xs.size) (reduce xs.size (toRuns [] xs.size))

private def collectSibBases (infos : Array (Option (Expr × Array Expr))) (startSz : Nat) :
    Array Expr × Array Expr :=
  let rec scanSibs (sibs : Array Expr) (k : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let sb := addrBase sibs[k]!
      let acc' := if isAddrBaseCand sb && !containsExpr acc sb then acc.push sb else acc
      scanSibs sibs (k + 1) acc' rem
  let rec go (i : Nat) (roots sibBases : Array Expr) : Nat → Array Expr × Array Expr
    | 0 => (roots, sibBases)
    | rem + 1 =>
      match infos[i]! with
      | some (r, sibs) =>
        let roots' := if !containsExpr roots r then roots.push r else roots
        let sibBases' := scanSibs sibs 0 sibBases sibs.size
        go (i + 1) roots' sibBases' rem
      | none => go (i + 1) roots sibBases rem
  go 0 #[] #[] startSz

private def findExprRoot? (keys : Array Expr) (vals : Array (Option Expr)) (k : Expr) :
    Option Expr :=
  let rec go (i : Nat) : Nat → Option Expr
    | 0 => none
    | rem + 1 => if keys[i]! == k then vals[i]! else go (i + 1) rem
  go 0 keys.size

private def findBaseEntry? (entries : Array (Expr × Expr × Bool)) (k : Expr) :
    Option (Expr × Bool) :=
  let rec go (i : Nat) : Nat → Option (Expr × Bool)
    | 0 => none
    | rem + 1 =>
      let (bk, r, hit) := entries[i]!
      if bk == k then some (r, hit) else go (i + 1) rem
  go 0 entries.size

private def collectSrcBases (src : Array Expr) : Array Expr :=
  let rec scanArgs (args : Array Expr) (k : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let a := args[k]!
      if a.isMVar || a.isSort then scanArgs args (k + 1) acc rem
      else
        let acc1 := match exactAddrKey? a with
          | some (kb, _) => if !containsExpr acc kb then acc.push kb else acc
          | none => acc
        let b := addrBase a
        let acc2 := if isAddrBaseCand b && !containsExpr acc1 b then acc1.push b else acc1
        scanArgs args (k + 1) acc2 rem
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (scanArgs src[i]!.getAppArgs 0 acc src[i]!.getAppArgs.size) rem
  go 0 #[] src.size

private def buildSrcRootEntries (sBases : Array Expr) (sInfos : Array (Option (Expr × Array Expr)))
    (sSibBases : Array Expr) (sSibRoots : Array (Option Expr)) (tBaseRoots : Array Expr) :
    Array (Expr × Expr × Bool) :=
  let rec anySibHit (sibs : Array Expr) (k : Nat) : Nat → Bool
    | 0 => false
    | rem + 1 =>
      let hit := match findExprRoot? sSibBases sSibRoots (addrBase sibs[k]!) with
        | some sr => containsExpr tBaseRoots sr
        | none => false
      hit || anySibHit sibs (k + 1) rem
  let rec go (i : Nat) (acc : Array (Expr × Expr × Bool)) :
      Nat → Array (Expr × Expr × Bool)
    | 0 => acc
    | rem + 1 =>
      let acc' := match sInfos[i]! with
        | some (r, sibs) =>
          let hitBase := containsExpr tBaseRoots r || anySibHit sibs 0 sibs.size
          acc.push (sBases[i]!, r, hitBase)
        | none => acc
      go (i + 1) acc' rem
  go 0 #[] sBases.size

private def boostScoresByEGraph (src : Array Expr) (scored : Array (Nat × Nat))
    (tKeyRoots : Array (Expr × Nat)) (sEntries : Array (Expr × Expr × Bool)) :
    Bool × Array (Nat × Nat) :=
  let rec extraForArgs (args : Array Expr) (k acc : Nat) : Nat → Nat
    | 0 => acc
    | rem + 1 =>
      let a := args[k]!
      let acc' :=
        if a.isMVar || a.isSort then acc
        else
          let exactHit := match exactAddrKey? a with
            | some (kb, c) =>
              match findBaseEntry? sEntries kb with
              | some (r, _) => containsKey tKeyRoots (r, c)
              | none => false
            | none => false
          if exactHit then acc + 64
          else match findBaseEntry? sEntries (addrBase a) with
            | some (_, true) => acc + 8
            | _ => acc
      extraForArgs args (k + 1) acc' rem
  let rec go (i : Nat) (changed : Bool) (acc : Array (Nat × Nat)) :
      Nat → Bool × Array (Nat × Nat)
    | 0 => (changed, acc)
    | rem + 1 =>
      let (idx, baseScore) := scored[i]!
      let args := src[idx]!.getAppArgs
      let extra := extraForArgs args 0 0 args.size
      go (i + 1) (changed || extra > 0) (acc.push (idx, baseScore + extra)) rem
  go 0 false (Array.mkEmpty scored.size) scored.size

end

public meta section

/-- `(index, affinity)` pairs of `src` in decreasing affinity to `t` (stable), computing
target keys/bases once and each atom's score once. -/
def byAffinityScored (src : Array Expr) (t : Expr) : Array (Nat × Nat) :=
  let (ta, tKeys, tBases) := targetAffinityData t
  let rec scoreAll (i : Nat) (acc : Array (Nat × Nat)) : Nat → Array (Nat × Nat)
    | 0 => acc
    | rem + 1 => scoreAll (i + 1) (acc.push (i, affinityWith ta tKeys tBases src[i]!)) rem
  sortPairs true (scoreAll 0 (Array.mkEmpty src.size) src.size)

/-- E-graph-aware `byAffinityScored`: keeps the zero-cost syntactic fast path whenever any
candidate already achieves base/exact affinity (`≥ 8`). Only on a syntactic miss does it query
the E-graph (read-only) to recognise aliased bases (`p = q` or `p = q + c`). -/
def byAffinityScoredM (src : Array Expr) (t : Expr) : GrindContextM (Array (Nat × Nat)) := do
  let scored := byAffinityScored src t
  if scored.isEmpty || scored[0]!.2 ≥ 8 then return scored
  let (_, tKeys, tBases) := targetAffinityData t
  if tKeys.isEmpty && tBases.isEmpty then return scored
  if (← get).pendingDecls?.isSome then
    ensureInternalised
  let egoal := (← get).egoal
  let rec collectKeyBases (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => collectKeyBases (i + 1) (acc.push tKeys[i]!.1) rem
  let tInfos ← FastProp.egraphAddrClasses egoal (collectKeyBases 0 tBases tKeys.size)
  let (tBaseRoots0, tSibBases) := collectSibBases tInfos tBases.size
  let tBaseRoots ← if tSibBases.isEmpty then pure tBaseRoots0 else do
    let rs ← FastProp.egraphRoots egoal tSibBases
    let rec addRoots (i : Nat) (acc : Array Expr) : Nat → Array Expr
      | 0 => acc
      | rem + 1 =>
        let acc' := match rs[i]! with
          | some r => if !containsExpr acc r then acc.push r else acc
          | none => acc
        addRoots (i + 1) acc' rem
    pure (addRoots 0 tBaseRoots0 rs.size)
  let rec collectKeyRoots (i : Nat) (acc : Array (Expr × Nat)) : Nat → Array (Expr × Nat)
    | 0 => acc
    | rem + 1 =>
      let acc' := match tInfos[tBases.size + i]! with
        | some (r, _) => acc.push (r, tKeys[i]!.2)
        | none => acc
      collectKeyRoots (i + 1) acc' rem
  let tKeyRoots := collectKeyRoots 0 #[] tKeys.size
  if tBaseRoots.isEmpty && tKeyRoots.isEmpty then return scored
  let sBases := collectSrcBases src
  if sBases.isEmpty then return scored
  let sInfos ← FastProp.egraphAddrClasses egoal sBases
  let (_, sSibBases) := collectSibBases sInfos sInfos.size
  let sSibRoots ← FastProp.egraphRoots egoal sSibBases
  let sEntries := buildSrcRootEntries sBases sInfos sSibBases sSibRoots tBaseRoots
  let (changed, boosted) := boostScoresByEGraph src scored tKeyRoots sEntries
  if !changed then return scored
  return sortPairs true boosted

/-- E-graph-aware `byAffinity`. -/
def byAffinityM (src : Array Expr) (t : Expr) : GrindContextM (Array Nat) := do
  let scored ← byAffinityScoredM src t
  let rec mapFst (i : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 => mapFst (i + 1) (acc.push scored[i]!.1) rem
  return mapFst 0 (Array.mkEmpty scored.size) scored.size

/-- Number of top-level arguments of `t` that still contain an unknown metavariable. -/
def unknownArgCount (t : Expr) : Nat :=
  let args := t.getAppArgs
  let rec go (i n : Nat) : Nat → Nat
    | 0 => n
    | rem + 1 => go (i + 1) (if args[i]!.hasExprMVar then n + 1 else n) rem
  go 0 0 args.size

/-- A target atom is anchored if it is ground or has at least one non-type argument free of
metavariables (so matching it is pinned by a known argument rather than a blind guess). -/
def isAnchored (t : Expr) : MetaM Bool := do
  if !t.hasExprMVar then return true
  let args := t.getAppArgs
  let rec go (i : Nat) : Nat → MetaM Bool
    | 0 => return false
    | rem + 1 => do
      let a := args[i]!
      if !a.hasExprMVar && !(← isType a) then return true
      go (i + 1) rem
  go 0 args.size

end

meta section

private def headKindPriority (e : Expr) : Nat :=
  let fn := e.getAppFn
  if fn.isConstOf ``Eq then 0
  else if fn.isConstOf `LeanQbe.T.bytes || fn.isConstOf `LeanQbe.T.region ||
      fn.isConstOf `LeanQbe.T.cell || fn.isConstOf `LeanQbe.T.cell64 ||
      fn.isConstOf `LeanQbe.T.array || fn.isConstOf `LeanQbe.T.array64 then 1
  else if fn.isFVar then 3
  else 2

/-- Order target indices `js` by increasing `unknownArgCount`, breaking ties toward concrete
spatial atoms over `FVar`-headed extra-frame predicates (stable). -/
@[noinline] private def orderByUnknowns (tgt : Array Expr) (js : Array Nat) :
    MetaM (Array Nat) := do
  let mctx ← getMCtx
  let rec build (i : Nat) (acc : Array (Nat × Nat)) : Nat → Array (Nat × Nat)
    | 0 => acc
    | rem + 1 =>
      let j := js[i]!
      let t := instPure mctx tgt[j]!
      let key := unknownArgCount t * 4 + headKindPriority t
      build (i + 1) (acc.push (j, key)) rem
  let sorted := sortPairs false (build 0 (Array.mkEmpty js.size) js.size)
  let rec extract (i : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 => extract (i + 1) (acc.push sorted[i]!.1) rem
  return extract 0 (Array.mkEmpty sorted.size) sorted.size

private def findIdenticalSrc (srcI : Array Expr) (used : Array Bool) (t : Expr) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 => if !used[i]! && srcI[i]! == t then some i else go (i + 1) rem
  go 0 srcI.size

/-- Try identical atom matches on `order` (no E-graph or solver queries). -/
@[noinline] private def matchIdentical (c : Search) (srcI : Array Expr) (order : Array Nat)
    (used : Array Bool) (res : Array (Option (Nat × AtomMatch))) :
    MetaM (Bool × Array Bool × Array (Option (Nat × AtomMatch))) := do
  let mctx ← getMCtx
  let rec go (idx : Nat) (any : Bool) (used : Array Bool)
      (res : Array (Option (Nat × AtomMatch))) :
      Nat → MetaM (Bool × Array Bool × Array (Option (Nat × AtomMatch)))
    | 0 => return (any, used, res)
    | rem + 1 => do
      Core.checkSystem "framecalc.match"
      let j := order[idx]!
      if res[j]!.isSome then return ← go (idx + 1) any used res rem
      let t := instPure mctx c.tgt[j]!
      match findIdenticalSrc srcI used t with
      | some i =>
        go (idx + 1) true (used.set! i true) (res.set! j (some (i, { pf := none }))) rem
      | none => go (idx + 1) any used res rem
  go 0 false used res order.size

private def hasMatchFailure (fails : Array MatchFailure) (f : MatchFailure) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 =>
      if h : i < fails.size then
        (fails[i].src == f.src && fails[i].tgt == f.tgt) || go i
      else false
  go fails.size

private abbrev MatchPassSt :=
  Bool × Bool × Array Bool × Array (Option (Nat × AtomMatch)) × Array MatchFailure

/-- Try `matchCoupled` on unmatched targets in `order` using `useSolver`.
Returns `(anyMatched, matchedWithMVar, used, res, fails)`. -/
@[noinline] private def matchPass (c : Search) (srcI : Array Expr) (allowUndecided useSolver : Bool)
    (order : Array Nat) (used0 : Array Bool) (res0 : Array (Option (Nat × AtomMatch)))
    (fails0 : Array MatchFailure) : GrindContextM MatchPassSt :=
  let rec scanSrc (j : Nat) (t : Expr) (tHead : Option Name) (hadMVar : Bool) (cands : Array Nat)
      (k : Nat) (used : Array Bool) (res : Array (Option (Nat × AtomMatch)))
      (fails : Array MatchFailure) :
      Nat → GrindContextM (Bool × Bool × Array Bool × Array (Option (Nat × AtomMatch)) ×
        Array MatchFailure)
    | 0 => return (false, false, used, res, fails)
    | rem + 1 => do
      let i := cands[k]!
      if used[i]! || headName? c.src[i]! != tHead then
        return ← scanSrc j t tHead hadMVar cands (k + 1) used res fails rem
      match ← matchCoupled c.src[i]! t allowUndecided useSolver with
      | .ok m =>
        return (true, hadMVar, used.set! i true, res.set! j (some (i, m)), fails)
      | .error f =>
        let fails' := if useSolver && !hasMatchFailure fails f then fails.push f else fails
        scanSrc j t tHead hadMVar cands (k + 1) used res fails' rem
  let rec go (idx : Nat) (any anyMVar : Bool) (used : Array Bool)
      (res : Array (Option (Nat × AtomMatch))) (fails : Array MatchFailure) :
      Nat → GrindContextM MatchPassSt
    | 0 => return (any, anyMVar, used, res, fails)
    | rem + 1 => do
      Core.checkSystem "framecalc.match"
      let j := order[idx]!
      if res[j]!.isSome then return ← go (idx + 1) any anyMVar used res fails rem
      let t ← instExpr c.tgt[j]!
      let hadMVar := t.hasExprMVar
      let cands ← byAffinityM srcI t
      let (matched, mv, used', res', fails') ←
        scanSrc j t (headName? t) hadMVar cands 0 used res fails cands.size
      go (idx + 1) (any || matched) (anyMVar || mv) used' res' fails' rem
  go 0 false false used0 res0 fails0 order.size

private def collectTargetSubset (c : Search) (nT : Nat) (res : Array (Option (Nat × AtomMatch)))
    (wantAnchored : Bool) : GrindContextM (Array Nat) :=
  let rec go (j : Nat) (acc : Array Nat) : Nat → GrindContextM (Array Nat)
    | 0 => return acc
    | rem + 1 => do
      if res[j]!.isSome then return ← go (j + 1) acc rem
      let anc ← withCtx (isAnchored (← instExpr c.tgt[j]!))
      let acc' := if anc == wantAnchored then acc.push j else acc
      go (j + 1) acc' rem
  go 0 #[] nT

private def collectUnmatchedIdxs (nT : Nat) (res : Array (Option (Nat × AtomMatch))) : Array Nat :=
  let rec go (j : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 => go (j + 1) (if res[j]!.isNone then acc.push j else acc) rem
  go 0 #[] nT

private def allTargetsMatched (res : Array (Option (Nat × AtomMatch))) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 => res[i]!.isSome && go i
  go res.size

private def countMatched (ms : Array (Option (Nat × AtomMatch))) : Nat :=
  let rec go (n : Nat) : Nat → Nat
    | 0 => n
    | i + 1 => go (if ms[i]!.isSome then n + 1 else n) i
  go 0 ms.size

private def applyTgtImpsRev (imps : Array Expr) (pf0 : Expr) : Expr :=
  let rec go (pf : Expr) : Nat → Expr
    | 0 => pf
    | i + 1 => go (mkApp imps[i]! pf) i
  go pf0 imps.size

private def buildFinalIndices (nSrc : Nat) (ms : Array (Option (Nat × AtomMatch))) :
    Array Nat × Array Nat × Array Pf × Array (Nat × Array ArgBridge) :=
  let rec collectMs (j : Nat) (σ : Array Nat) (hs : Array Pf)
      (bridges : Array (Nat × Array ArgBridge)) :
      Nat → Array Nat × Array Pf × Array (Nat × Array ArgBridge)
    | 0 => (σ, hs, bridges)
    | rem + 1 =>
      let (idx, m) := ms[j]!.get!
      let bridges' := if m.bridges.isEmpty then bridges else bridges.push (j, m.bridges)
      collectMs (j + 1) (σ.push idx) (hs.push m.pf) bridges' rem
  let (σ, hs, bridges) := collectMs 0 (Array.mkEmpty ms.size) (Array.mkEmpty ms.size) #[] ms.size
  let rec collectRest (i : Nat) (rest : Array Nat) : Nat → Array Nat
    | 0 => rest
    | rem + 1 => collectRest (i + 1) (if !containsNat σ i then rest.push i else rest) rem
  let rest := collectRest 0 #[] nSrc
  (σ, rest, hs, bridges)

private def gatherAtoms (xs : Array Expr) (idxs : Array Nat) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push xs[idxs[i]!]!) rem
  go 0 (Array.mkEmpty idxs.size) idxs.size

private def exprListMsgs (xs : Array Expr) : List MessageData :=
  let rec go (acc : List MessageData) : Nat → List MessageData
    | 0 => acc
    | i + 1 => go (toMessageData xs[i]! :: acc) i
  go [] xs.size

@[noinline] private def runMatchPair (c : Search) (srcI : Array Expr) (allowUndecided : Bool)
    (order : Array Nat) (used : Array Bool) (res : Array (Option (Nat × AtomMatch)))
    (fails : Array MatchFailure) :
    GrindContextM (Bool × Array Bool × Array (Option (Nat × AtomMatch)) × Array MatchFailure) := do
  let (_, anyM1, used1, res1, fails1) ← matchPass c srcI allowUndecided false order used res fails
  let (_, anyM2, used2, res2, fails2) ← matchPass c srcI allowUndecided true order used1 res1 fails1
  return (anyM1 || anyM2, used2, res2, fails2)

@[noinline] private def buildFinishProofMeta (sc : SepCtx) (c : Search) (unknowns : Array MVarId)
    (order σ rest : Array Nat) (hs : Array Pf) :
    MetaM (Pf × Array Expr × Array Expr × Expr × Expr) := do
  let hperm ← sc.permute c.src order
  let matchedSrc := gatherAtoms c.src σ
  let mctx0 ← getMCtx
  let restAtoms := instExprsPure mctx0 (gatherAtoms c.src rest)
  let tgt0 := instExprsPure mctx0 c.tgt
  let (eqMid, hatoms) ← if c.hasFrame then do
      let F := tgt0.back!
      let Fval := sc.canon restAtoms
      let isUnk := match F with
        | .mvar id => containsMVar unknowns id && !isMVarAssignedPure mctx0 id
        | _ => false
      unless isUnk do throwFcStr "framecalc: frame slot is not an unknown"
      unless ← isDefEq F Fval do throwFcStr "framecalc: cannot assign the frame"
      let srcL := matchedSrc.push Fval
      let hEmp ← if restAtoms.isEmpty && !matchedSrc.isEmpty then do
          let (_, h) ← sc.toCanon (sc.canon srcL)
          pSymm h
        else pure none
      let tgtL := instExprsPure (← getMCtx) c.tgt
      let ha ← sc.atomsCongr srcL tgtL (hs.push none)
      pure (hEmp, ha)
    else do
      unless restAtoms.isEmpty do
        let restMsg := MessageData.joinSep (exprListMsgs restAtoms) "\n"
        throwFcMsg m!"framecalc: the goal has no frame, \
          but these source atoms are left over:{indentD restMsg}"
      let ha ← sc.atomsCongr matchedSrc tgt0 hs
      pure (none, ha)
  let eq ← pTrans hperm (← pTrans eqMid hatoms)
  let tgt := instExprsPure (← getMCtx) c.tgt
  let pf0 ← castHeap c.srcPf eq c.mem
  let pf1 := applyTgtImpsRev c.tgtImps pf0
  let pf ← castHeap pf1 (← pSymm c.tgtTreeEq) c.mem
  let goalTy ← instExpr (← c.goal.getType)
  return (eq, tgt, restAtoms, pf, goalTy)

end

public meta section

/-- Cancel target atoms against source atoms. Anchored targets run first (ordered by increasing
unknown count, repeating while matches anchor further targets); unanchored targets run only
speculatively and roll back unless every target matches. -/
def pass1 (allowUndecided := false) :
    GrindContextM (Array (Option (Nat × AtomMatch)) × Array MatchFailure) :=
  traceSearchNode (fun
    | .ok (ms, _) =>
      return m!"pass 1{if allowUndecided then " (undecided)" else ""}: \
        {countMatched ms}/{ms.size} matched"
    | .error _ => return m!"pass 1: failed") do
    let c ← curSearch
    let nT := if c.hasFrame then c.tgt.size - 1 else c.tgt.size
    let srcI := instExprsPure (← getMCtx) c.src
    let used0 := Array.replicate c.src.size false
    let res0 : Array (Option (Nat × AtomMatch)) := Array.replicate nT none
    let rec phaseA (used : Array Bool) (res : Array (Option (Nat × AtomMatch)))
        (fails : Array MatchFailure) :
        Nat → GrindContextM (Array Bool × Array (Option (Nat × AtomMatch)) × Array MatchFailure)
      | 0 => return (used, res, fails)
      | fuel + 1 => do
        Core.checkSystem "framecalc.match"
        let anchored ← collectTargetSubset c nT res true
        if anchored.isEmpty then return (used, res, fails)
        let order ← orderByUnknowns c.tgt anchored
        let (_, used1, res1) ← matchIdentical c srcI order used res
        let (_, anyMVarE, used2, res2, fails2) ←
          matchPass c srcI allowUndecided false order used1 res1 fails
        if anyMVarE then return ← phaseA used2 res2 fails2 fuel
        let (_, anyMVarS, used3, res3, fails3) ←
          matchPass c srcI allowUndecided true order used2 res2 fails2
        if anyMVarS then phaseA used3 res3 fails3 fuel
        else return (used3, res3, fails3)
    let (usedA, resA, failsA) ← phaseA used0 res0 #[] (max 64 (nT + 1))
    let unanchored ← collectTargetSubset c nT resA false
    if unanchored.isEmpty then return (resA, failsA)
    let sA ← get
    let bA : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
    let orderB ← orderByUnknowns c.tgt unanchored
    let (_, used1, res1) ← matchIdentical c srcI orderB usedA resA
    let (anyMVarB, used2, res2, fails2) ←
      runMatchPair c srcI allowUndecided orderB used1 res1 failsA
    let (resFinal, failsFinal) ←
      if !allTargetsMatched res2 && anyMVarB then
        let orderR ← orderByUnknowns c.tgt (collectUnmatchedIdxs nT res2)
        let (_, _, res3, fails3) ← runMatchPair c srcI allowUndecided orderR used2 res2 fails2
        pure (res3, fails3)
      else pure (res2, fails2)
    if allTargetsMatched resFinal then return (resFinal, failsFinal)
    rollbackTo sA bA
    return (resA, failsFinal)

/-! ## Finishing one spatial goal -/

def finishSearchWithInfo (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Array Step × Array Expr × Nat) :=
  traceSearchNode (fun
    | .ok (steps, _, _) => return m!"finishSearch: {steps.size} step(s)"
    | .error _ => return m!"finishSearch: failed") do
    let sc ← getSC
    let c ← curSearch
    let unknowns := (← get).unknowns
    withCtx do
      let (σ, rest, hs, bridges) := buildFinalIndices c.src.size ms
      let order := σ ++ rest
      let (eq, tgt, restAtoms, pf, goalTy) ← buildFinishProofMeta sc c unknowns order σ rest hs
      checkEq "finishSearch" eq (sc.canon c.src) (sc.canon tgt)
      checkPf "spatial goal" pf goalTy
      assignMVar c.goal pf
      let fin : Step := { describe := m!"match (order {order})",
                          replay := some (finalReplay sc order bridges) }
      let steps := c.steps.push fin
      let tgtImpsCount := c.tgtImps.size
      modify fun s => { s with cur? := none }
      checkStandIns (assign := false)
      return (steps, if c.hasFrame then restAtoms else #[], tgtImpsCount)

def finishSearch (ms : Array (Option (Nat × AtomMatch))) : GrindContextM (Array Step) :=
  return (← finishSearchWithInfo ms).1

end

end FC
