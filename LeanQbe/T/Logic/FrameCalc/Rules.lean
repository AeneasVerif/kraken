module

public import LeanQbe.T.Logic.FrameCalc.Match
public meta import LeanQbe.T.Logic.FrameCalc.Match

/-!
# `framecalc` rule and procedure application and search loop

Applies `norm`, equation, forward, and backward rules and source/target procedures, and drives
the search loop. Provides `ProcInput`, `ProcResult`, `FrameProc`, `TProcInput`, `TProcResult`,
`TargetProc`, `frameProcExt`, `targetProcExt`, `allRules`, `normOneAtom`, `runSearchWithInfo`,
and `runSearch`. Builds on `LeanQbe.T.Logic.FrameCalc.Match`.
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

private structure CEnv where
  fRef   : IO.Ref FrameState
  gtCtx  : Lean.Elab.Tactic.Grind.Context
  gtSt   : IO.Ref Lean.Elab.Tactic.Grind.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev RulesM := ReaderT CEnv BaseIO

@[noinline] private def withCEnv {α : Type} (k : RulesM α) : GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def catchGC {α : Type} (d : α) (k : GrindContextM α) : RulesM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def withCtxMetaD {α : Type} (d : α) (k : MetaM α) : RulesM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    let s ← e.fRef.get
    match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def withCtxMeta {α : Type} [Inhabited α] (k : MetaM α) : RulesM α :=
  withCtxMetaD default k

@[noinline] private def liftGC {α : Type} [Inhabited α] (k : GrindContextM α) : RulesM α :=
  catchGC default k

@[noinline] private def withCtxMetaGC {α : Type} (k : MetaM α) : GrindContextM α := do
  let s ← get
  withLCtx s.lctx s.insts k

@[inline] private def getFState : RulesM FrameState :=
  fun e => e.fRef.get

@[inline] private def modifyFState (f : FrameState → FrameState) : RulesM Unit :=
  fun e => do if (← e.errRef.get).isNone then e.fRef.modify f

@[inline] private def getEnvR : RulesM Environment :=
  fun e => return (← e.cSt.get).env

@[inline] private def getOptsR : RulesM Options :=
  fun e => return e.cCtx.options

@[inline] private def getMCtxR : RulesM MetavarContext :=
  fun e => return (← e.mSt.get).mctx

@[inline] private def hasErrR : RulesM Bool :=
  fun e => return (← e.errRef.get).isSome

@[inline] private def instPure (mctx : MetavarContext) (e : Expr) : Expr :=
  if !e.hasMVar then e else (instantiateMVarsCore mctx e).1

@[noinline] private def instExpr (e : Expr) : MetaM Expr :=
  instantiateMVars e

@[noinline] private def instExprR (e : Expr) : RulesM Expr :=
  fun eEnv => do
    if (← eEnv.errRef.get).isSome then return e
    match ← (instExpr e eEnv.mCtx eEnv.mSt eEnv.cCtx eEnv.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => eEnv.errRef.set (some ex); return e

@[noinline] private def instExprsPure (mctx : MetavarContext) (xs : Array Expr) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push (instPure mctx xs[i]!)) rem
  go 0 (Array.mkEmpty xs.size) xs.size

@[noinline] private def natContains (xs : Array Nat) (x : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def nameContains (xs : Array Name) (x : Name) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == x || go i
  go xs.size

@[noinline] private def allMatched (ms : Array (Option (Nat × AtomMatch))) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 => ms[i]!.isSome && go i
  go ms.size

@[noinline] private def exprMsgs (xs : Array Expr) : List MessageData :=
  let rec go (acc : List MessageData) : Nat → List MessageData
    | 0 => acc
    | i + 1 => go (toMessageData xs[i]! :: acc) i
  go [] xs.size

@[noinline] private def usedSrcIndices (ms : Array (Option (Nat × AtomMatch))) : Array Nat :=
  let rec go (i : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 =>
      let acc' := match ms[i]! with | some (idx, _) => acc.push idx | none => acc
      go (i + 1) acc' rem
  go 0 #[] ms.size

@[noinline] private def frontOrder (n idx : Nat) : Array Nat :=
  let rec go (p : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 =>
      let v := if p == 0 then idx else if p ≤ idx then p - 1 else p
      go (p + 1) (acc.push v) rem
  go 0 (Array.mkEmpty n) n

@[noinline] private def spliceOrder (i k restSize : Nat) : Array Nat :=
  let n := i + k + (restSize - i)
  let rec go (p : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 =>
      let v := if p < i then p + k else if p < i + k then p - i else p
      go (p + 1) (acc.push v) rem
  go 0 (Array.mkEmpty n) n

@[noinline] private def permuteExprs (xs : Array Expr) (order : Array Nat) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push xs[order[i]!]!) rem
  go 0 (Array.mkEmpty order.size) order.size

@[noinline] private def fmtBlocked (d : MessageData) (cs : Array MessageData) : MessageData :=
  m!"{d}: blocked by {MessageData.joinSep cs.toList ", "}"

@[noinline] private def throwFc {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def throwFcR {α : Type} [Inhabited α] (msg : MessageData) : RulesM α :=
  fun e => do
    if (← e.errRef.get).isNone then
      match ← (throwFc (α := Unit) msg e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
      | .ok () => pure ()
      | .error ex => e.errRef.set (some ex)
    return default

@[noinline] private def isSearchTracingMeta : CoreM Bool :=
  Lean.isTracingEnabledFor `framecalc.search

@[noinline] private def finishSearchTraceMeta (oldTraces : PersistentArray TraceElem)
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

@[noinline] private def traceSearch {α : Type}
    (header : Except Exception α → RulesM MessageData)
    (k : RulesM α) : RulesM α := fun e => do
  if (← e.errRef.get).isSome then return ← k e
  let enabled ← match ← (isSearchTracingMeta e.cCtx e.cSt).toBaseIO with
    | .ok b => pure b
    | .error ex => e.errRef.set (some ex); pure false
  if !enabled then return ← k e
  let oldTraces := (← e.cSt.get).traceState.traces
  e.cSt.modify fun s => { s with traceState := { s.traceState with traces := {} } }
  let val ← k e
  let errSaved ← e.errRef.get
  let res : Except Exception α := match errSaved with
    | some ex => .error ex
    | none => .ok val
  e.errRef.set none
  let msg ← header res e
  let _ ← (finishSearchTraceMeta oldTraces msg e.mCtx e.mSt e.cCtx e.cSt).toBaseIO
  if errSaved.isSome then e.errRef.set errSaved
  return val

@[noinline] private def tracePass2MatchMeta (t : Expr) (src : Array Expr) : MetaM Unit := do
  if ← Lean.isTracingEnabledFor `framecalc.match then
    let rec mapHeads (i : Nat) (acc : Array (Option Name)) : Nat → Array (Option Name)
      | 0 => acc
      | rem + 1 => mapHeads (i + 1) (acc.push (headName? src[i]!)) rem
    let hs := mapHeads 0 (Array.mkEmpty src.size) src.size
    let msg ← addMessageContext m!"pass 2 for {t}: source heads {hs}"
    let node : TraceElem := {
      ref := ← getRef
      msg := .trace { cls := `framecalc.match, collapsed := true } msg #[]
    }
    modifyThe Core.State fun s =>
      { s with traceState := { s.traceState with traces := s.traceState.traces.push node } }

@[noinline] private def tracePass2Match (t : Expr) (src : Array Expr) : RulesM Unit :=
  fun e => do
    if (← e.errRef.get).isSome then return
    let _ ← (tracePass2MatchMeta t src e.mCtx e.mSt e.cCtx e.cSt).toBaseIO

@[noinline] private def mkHeapImp (memTy dom : Expr)
    (body : Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `m memTy fun m =>
    withLocalDeclD `h (mkApp dom m) fun hh => do
      mkLambdaFVars #[m, hh] (← body m hh)

@[noinline] private def setCurSearch (c : Search) : RulesM Unit :=
  modifyFState fun s => { s with cur? := some c }

@[noinline] private def setSolverCallerR (c : SolverCaller) : RulesM Unit :=
  fun e => e.fRef.modify fun s => { s with solverCaller := c }

@[noinline] private def bumpAddrStat (kind : UInt8) (n : Nat) : RulesM Unit := do
  if n > 0 then
    liftGC (recordAddrStat fun st =>
      if kind == 0 then { st with candidates := st.candidates + n }
      else if kind == 1 then { st with procs := st.procs + n }
      else { st with candidatesPruned := st.candidatesPruned + n })

@[noinline] private def addCandStats (n : Nat) : RulesM Unit :=
  bumpAddrStat 0 n

@[noinline] private def saveGrindStateR : RulesM (Option Lean.Elab.Tactic.Grind.SavedState) :=
  catchGC none (some <$> (saveState : GrindTacticM _))

@[noinline] private def allRulesPure (cfg : Config) (env : Environment) : Array RuleEntry :=
  let base := (registryExt.getState env).rules
  let all := base ++ cfg.extra
  let rec go (i : Nat) (acc : Array RuleEntry) : Nat → Array RuleEntry
    | 0 => acc
    | rem + 1 =>
      let r := all[i]!
      let acc' :=
        if r.expr?.isSome || !nameContains cfg.disabled r.declName then acc.push r else acc
      go (i + 1) acc' rem
  go 0 (Array.mkEmpty all.size) all.size

public def allRules : GrindContextM (Array RuleEntry) := do
  return allRulesPure (← get).cfg (← getEnv)

private def allRulesR : RulesM (Array RuleEntry) := do
  return allRulesPure (← getFState).cfg (← getEnvR)

private def curSearchR : RulesM Search :=
  liftGC curSearch

private def getSCR : RulesM SepCtx :=
  liftGC getSC

/-- Outcome of running a rule or proc on one candidate. -/
private inductive Attempt where
  | none
  | blocked (conds : Array MessageData)
  | applied

private instance : Inhabited Attempt := ⟨.none⟩

@[noinline] private def withRuleCaller (k : RulesM Attempt) : RulesM Attempt := do
  let prev := (← getFState).solverCaller
  setSolverCallerR .rule
  let r ← k
  setSolverCallerR prev
  return r

/-- Instantiate a rule entry (local expression or global constant) in the session's local
context. -/
@[noinline] private def instRuleEntry (r : RuleEntry) (drop : Nat := 0) :
    RulesM (Expr × Array Expr × Expr) :=
  match r.expr? with
  | some e => withCtxMeta (instRuleExprMeta e drop)
  | none => withCtxMeta (instRuleMeta r.declName drop)

@[noinline] private def precheckMatchRuleMeta (atom pat : Expr) :
    MetaM (Option (Expr × Array Expr × Array Expr × FunInfo)) := do
  let fa := atom.getAppFn
  let fp := pat.getAppFn
  unless fa.isConst && fp.isConst && fa.constName! == fp.constName! do return none
  let aa := atom.getAppArgs
  let pa := pat.getAppArgs
  unless aa.size == pa.size do return none
  unless ← isDefEq fa fp do return none
  let mctx ← getMCtx
  let rec preCheck (i : Nat) : Nat → Bool
    | 0 => true
    | rem + 1 =>
      let a := instPure mctx aa[i]!
      let b := instPure mctx pa[i]!
      if !a.hasExprMVar && !b.hasExprMVar && (distinctLits a b || distinctAffine a b) then false
      else preCheck (i + 1) rem
  unless preCheck 0 aa.size do return none
  return some (fa, aa, pa, ← getFunInfoNArgs fa aa.size)

@[noinline] private def stepCongrFun (pf : Pf) (a : Expr) : MetaM Pf :=
  match pf with
  | some h => some <$> mkCongrFun h a
  | none => pure none

@[noinline] private def stepRuleArgMeta (a0 b0 : Expr) (dep : Bool) (pf : Pf) :
    MetaM (Option (Expr × Pf) ⊕ (Expr × Expr)) := do
  let a ← instExpr a0
  let b ← instExpr b0
  if a == b then
    return .inl (some (a, ← stepCongrFun pf a))
  if a.hasExprMVar || b.hasExprMVar || dep || (← isProof a) || (← isType a) then
    unless ← withReducible (isDefEq b a) do return .inl none
    let a' ← instExpr a
    return .inl (some (a', ← stepCongrFun pf a'))
  return .inr (a, b)

/-- Match rule pattern `pat` against `atom` at reducible transparency; for local rules (`isLocal`),
fall back to E-graph matching when concrete arguments differ only up to equalities in context.
Returns `some pf` where `pf : Pf` proves `atom = pat` (or `none` if no match). -/
@[noinline] private def matchRuleAtom (atom pat : Expr) (isLocal : Bool) : RulesM (Option Pf) := do
  if ← withCtxMeta (withReducible (isDefEq pat atom)) then
    return some none
  unless isLocal do return none
  let atom ← instExprR atom
  let pat ← instExprR pat
  if !atom.hasExprMVar then
    match ← catchGC (.error ⟨atom, pat, m!""⟩) (matchAtom atom pat) with
    | .ok am => return some am.pf
    | .error _ => return none
  else if !pat.hasExprMVar then
    match ← catchGC (.error ⟨pat, atom, m!""⟩) (matchAtom pat atom) with
    | .ok am => return some (← withCtxMeta (pSymm am.pf))
    | .error _ => return none
  else
    let some (fa, aa, pa, info) ← withCtxMeta (precheckMatchRuleMeta atom pat) | return none
    let rec matchArgs (i : Nat) (lhs : Expr) (pf : Pf) : Nat → RulesM (Option Pf)
      | 0 => return some pf
      | rem + 1 => do
        let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
        match ← withCtxMetaD (.inl none) (stepRuleArgMeta aa[i]! pa[i]! dep pf) with
        | .inl none => return none
        | .inl (some (a', pf')) => matchArgs (i + 1) (mkApp lhs a') pf' rem
        | .inr (a, b) =>
          let pf'? ← match ← catchGC none (proveArgEq? a b true) with
            | some none => withCtxMeta (some <$> stepCongrFun pf a)
            | some (some h) => withCtxMeta do
              return some (some (← mkCongr (← pGet pf lhs) h))
            | none => pure none
          let some pf' := pf'? | return none
          matchArgs (i + 1) (mkApp lhs (← instExprR a)) pf' rem
    let r ← catchGC none (commitWhenSomeF? (withCEnv (matchArgs 0 fa none aa.size)))
    if let some pf := r then
      let mctx ← getMCtxR
      liftGC (withCtx (checkEq "matchRuleAtom" pf (instPure mctx atom) (instPure mctx pat)))
    return r

/-- Instantiate equation rule entry `r`, unify its LHS with `atom` at reducible transparency
(falling back to E-graph matching for local rules), and discharge its hypotheses. Returns `none`
if it does not match, or `.error` if blocked. -/
@[noinline] private def matchEqnRuleEntry (r : RuleEntry) (atom : Expr) (unknowns := false) :
    RulesM (Except (Array MessageData) (Option (Expr × Expr))) := do
  let (pf, xs, body) ← instRuleEntry r
  let some (_, lhs, rhs) := body.eq? | return .ok none
  let some atomEqLhs ← matchRuleAtom atom lhs r.expr?.isSome | return .ok none
  let blocked ← liftGC (dischargeRuleHyps xs (unknowns := unknowns))
  unless blocked.isEmpty do return .error blocked
  let (rhs', pf') ← withCtxMeta do
    let pf ← instExpr pf
    let pf' ← match atomEqLhs with
      | some h => mkEqTrans (← instExpr h) pf
      | none => pure pf
    return (← instExpr rhs, pf')
  return .ok (some (rhs', pf'))

end

/-! ## `frameproc` API -/

public meta section

/-- What the kernel gives a proc (§3.8). -/
structure ProcInput where
  src : Expr
  tgt : Expr
  mem : Expr

inductive ProcResult where
  | noProgress
  | blocked (conds : Array MessageData)
  /-- `eq : src = rhs` with `rhs` a `⋆`-tree; `fold` undoes the step for repack -/
  | rewrite (rhs eq : Expr) (describe : MessageData) (fold : Fold)

instance instInhabitedProcResult : Inhabited ProcResult := ⟨.noProgress⟩

abbrev FrameProc := ProcInput → GrindContextM ProcResult

/-- What a target procedure sees: an unmatched target atom and the current source atoms. -/
structure TProcInput where
  tgt  : Expr
  srcs : Array Expr
  mem  : Expr

inductive TProcResult where
  | noProgress
  /-- replace the target atom by the `⋆`-tree `P`, with `imp : ∀ m, P m → tgt m` -/
  | split (P imp : Expr) (describe : MessageData)

instance instInhabitedTProcResult : Inhabited TProcResult := ⟨.noProgress⟩

/-- A target procedure (`@[frametproc head]`): expands an unmatched target atom with the given
head, e.g. merging adjacent source pieces into one target buffer. -/
abbrev TargetProc := TProcInput → GrindContextM TProcResult

instance : Inhabited TargetProc := ⟨fun _ => pure .noProgress⟩

instance : Inhabited FrameProc := ⟨fun _ => pure .noProgress⟩

syntax (name := frameprocAttr) "frameproc " ident : attr

unsafe initialize frameProcExt : KeyedDeclsAttribute FrameProc ←
  KeyedDeclsAttribute.init {
    name := `frameprocAttr
    descr := "register a `FC.FrameProc` triggered by source atoms with the given head"
    valueTypeName := ``FrameProc
    evalKey := fun _ stx => evalHeadKey stx
  }

syntax (name := frametprocAttr) "frametproc " ident : attr

unsafe initialize targetProcExt : KeyedDeclsAttribute TargetProc ←
  KeyedDeclsAttribute.init {
    name := `frametprocAttr
    descr := "register a `FC.TargetProc` for unmatched target atoms with the given head"
    valueTypeName := ``TargetProc
    evalKey := fun _ stx => evalHeadKey stx
  }

end

meta section

/-! ## Source and target transformations -/

@[noinline] private def rewriteSrcMeta (sc : SepCtx) (L : Array Expr) (i : Nat) (eq rhs : Expr) :
    MetaM (Array Expr × Pf) := do
  let L1 := L.set! i rhs
  let hs := (Array.replicate L.size (none : Pf)).set! i (some eq)
  let h1 ← sc.atomsCongr L L1 hs
  let (L2, h2) ← sc.toCanon (sc.canon L1)
  return (L2, ← pTrans h1 h2)

/-- Replace source atom `i` by the atoms of `rhs`, given `eq : src[i] = rhs`. -/
@[noinline] private def rewriteSrcAt (i : Nat) (eq : Expr) (rhs : Expr) : RulesM (Nat × Nat) := do
  let sc ← getSCR
  let rhs ← instExprR rhs
  let c ← curSearchR
  let L := c.src
  let (L2, h) ← withCtxMeta (rewriteSrcMeta sc L i eq rhs)
  liftGC (withCtx (checkEq "rewriteSrcAt" h (sc.canon L) (sc.canon L2)))
  let pf ← withCtxMeta (castHeap c.srcPf h c.mem)
  let k := L2.size - (L.size - 1)
  setCurSearch { c with src := L2, srcPf := pf }
  return (i, k)

@[noinline] private def forwardSrcHeadMeta (sc : SepCtx) (c : Search) (i : Nat) (hf : Expr) :
    MetaM (Expr × Expr × Array Expr) := do
  let L := c.src
  let hperm ← sc.permute L (frontOrder L.size i)
  let pf0 ← castHeap c.srcPf hperm c.mem
  let rest := L.eraseIdx! i
  let hfTy ← whnfR (← inferType (mkApp hf c.mem))
  let .forallE _ _ concl _ := hfTy | throwFc m!"framecalc: bad forward proof"
  if rest.isEmpty then
    return (mkApp2 hf c.mem pf0, concl, rest)
  let pf ← if concl.isAppOfArity ``Exists 2 then
      let withPure := match concl.appArg! with
        | .lam _ _ b _ => b.isAppOfArity ``And 2
        | _ => false
      mkAppM (if withPure then ``LeanQbe.T.FC.sep_ex_l else ``LeanQbe.T.FC.sep_ex_l') #[hf, pf0]
    else mkAppM ``LeanQbe.T.FC.sep_imp_l #[hf, pf0]
  return (pf, concl, rest)

@[noinline] private def forwardSrcTailMeta (sc : SepCtx) (mem pf : Expr) (i restSize : Nat) :
    MetaM (Array Expr × Expr × Nat) := do
  let pfTy ← instExpr (← inferType pf)
  unless pfTy.isApp && (pfTy.appArg! == mem || (← isDefEq pfTy.appArg! mem)) do
    throwFc m!"framecalc: forward rule conclusion{indentExpr pfTy}\n\
      is not a heap predicate on{indentExpr mem}"
  let (L2, h2) ← sc.toCanon pfTy.appFn!
  let pf' ← castHeap pf h2 mem
  let k := L2.size - restSize
  let order := spliceOrder i k restSize
  let h3 ← sc.permute L2 order
  return (permuteExprs L2 order, ← castHeap pf' h3 mem, k)

/-- Apply `hf : ∀ m, src[i] m → …` to source atom `i`, frame-preserving. -/
@[noinline] private def forwardSrcAt (i : Nat) (hf : Expr) (origin : MessageData) :
    RulesM (Nat × Nat) := do
  let sc ← getSCR
  let c ← curSearchR
  let (pf0, newHead, rest) ← withCtxMeta (forwardSrcHeadMeta sc c i hf)
  let pf ← if newHead.isAppOfArity ``Exists 2 then do
      let name? := match newHead.appArg! with
        | .lam n .. => some n
        | _ => none
      let (_, hx) ← liftGC (openExists pf0 origin name?)
      let hxTy ← withCtxMeta do instExpr (← inferType hx)
      if hxTy.isAppOfArity ``And 2 then
        let pureP := hxTy.appFn!.appArg!
        let (pl, pr) ← withCtxMeta do pure (← mkAppM ``And.left #[hx], ← mkAppM ``And.right #[hx])
        liftGC (addFact pureP pl)
        pure pr
      else pure hx
    else pure pf0
  let c ← curSearchR
  let (L3, pf'', k) ← withCtxMeta (forwardSrcTailMeta sc c.mem pf i rest.size)
  setCurSearch { c with src := L3, srcPf := pf'' }
  return (i, k)

@[noinline] private def rewriteTgtMeta (sc : SepCtx) (c : Search) (j : Nat) (P imp : Expr) :
    MetaM (Array Expr × Expr) := do
  let T := instExprsPure (← getMCtx) c.tgt
  let hperm ← sc.permute T (frontOrder T.size j)
  let others := T.eraseIdx! j
  let (Pf, hp) ← sc.toCanon P
  let T' := Pf ++ others
  let newImp ← withLocalDeclD `h (mkApp (sc.canon T') c.mem) fun hh => do
    let pfFront ← if others.isEmpty then do
        let hP ← castHeap hh (← pSymm hp) c.mem
        pure (mkApp2 imp c.mem hP)
      else do
        let hsplit ← pSymm (← sc.appendCanon Pf others)
        let h1 ← castHeap hh hsplit c.mem
        let hcong ← sc.congrSep (sc.canon Pf) (sc.canon others) (← pSymm hp) none
        let h2 ← castHeap h1 hcong c.mem
        mkAppM ``LeanQbe.T.FC.sep_imp_l #[imp, h2]
    let pfT ← castHeap pfFront (← pSymm hperm) c.mem
    mkLambdaFVars #[hh] pfT
  return (T', newImp)

/-- Replace target atom `j` by the tree `P`, given `imp : ∀ m, P m → tgt[j] m`. -/
@[noinline] private def rewriteTgtAt (j : Nat) (P imp : Expr) : RulesM Unit := do
  let sc ← getSCR
  let c ← curSearchR
  let (T', newImp) ← withCtxMeta (rewriteTgtMeta sc c j P imp)
  setCurSearch { c with tgt := T', tgtImps := c.tgtImps.push newImp }

/-- Replace target atom `j` by `rhs` using `eq : tgt[j] = rhs`. -/
@[noinline] private def rewriteTgtEqn (j : Nat) (rhs eq : Expr) : RulesM Unit := do
  let sc ← getSCR
  let imp ← withCtxMeta <| mkHeapImp sc.memTy rhs fun m hh => do
    castHeap hh (some (← mkEqSymm eq)) m
  rewriteTgtAt j rhs imp

/-! ## Step recording -/

@[noinline] private def pushStep (st : Step) : RulesM Unit := do
  if let some c := (← getFState).cur? then
    setCurSearch { c with steps := c.steps.push st }

/-- Replace source atom `i` by `rhs` using `eq : src[i] = rhs`, recording a repack step
via `positionalEqReplay` (in-place `atomsCongr` when `k == 1`, `positionalReplay` otherwise). -/
@[noinline] private def rewriteSrcEqn (declName : Name) (i : Nat) (rhs eq : Expr)
    (describe : MessageData) (expr? : Option Expr := none) : RulesM Nat := do
  let sc ← getSCR
  let (p, k) ← rewriteSrcAt i eq rhs
  pushStep { describe, replay := some (positionalEqReplay sc p k declName expr?) }
  return k

/-! ## Pass 0: `norm` rewrites on atoms -/

private def allMVarsAssignedPure (mctx : MetavarContext) (xs : Array Expr) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 =>
      let id := xs[i]!.mvarId!
      ((mctx.getExprAssignmentCore? id).isSome || (mctx.getDelayedMVarAssignmentCore? id).isSome) &&
        go i
  go xs.size

@[noinline] private def tryNormRuleMeta (r : RuleEntry) (e : Expr) :
    MetaM (Option (RuleEntry × Expr × Expr)) :=
  withNewMCtxDepth do
    let (pf, xs, body) ← match r.expr? with
      | some ex => instRuleExprMeta ex
      | none => instRuleMeta r.declName
    let some (_, lhs, rhs) := body.eq? | return none
    unless ← withReducible (isDefEq lhs e) do return none
    let mctx ← getMCtx
    unless allMVarsAssignedPure mctx xs do return none
    return some (r, instPure mctx rhs, instPure mctx pf)

@[noinline] private def normOneAtomMeta (rules : Array RuleEntry) (e0 : Expr) :
    MetaM (Option (RuleEntry × Expr × Expr)) := do
  let e ← instExpr e0
  let some eh := headName? e | return none
  let rec loop (idx : Nat) : Nat → MetaM (Option (RuleEntry × Expr × Expr))
    | 0 => return none
    | rem + 1 => do
      let r := rules[idx]!
      if r.lhsHead != eh then return ← loop (idx + 1) rem
      match ← tryNormRuleMeta r e with
      | some res => return some res
      | none => loop (idx + 1) rem
  loop 0 rules.size

/-- Normalise one atom `e` by the first matching `@[framecalc norm]` rule (`withReducible`
unification on the LHS). Norm rules do not chain: at most one rule is applied per atom. -/
public def normOneAtom (rules : Array RuleEntry) (e : Expr) :
    GrindContextM (Option (RuleEntry × Expr × Expr)) :=
  withCtxMetaGC (normOneAtomMeta rules e)

private def filterNormRules (rules : Array RuleEntry) : Array RuleEntry :=
  let rec go (i : Nat) (acc : Array RuleEntry) : Nat → Array RuleEntry
    | 0 => acc
    | rem + 1 =>
      let r := rules[i]!
      go (i + 1) (if r.kind == .norm then acc.push r else acc) rem
  go 0 #[] rules.size

/-- Normalise every source atom (recording repack steps) and every target atom. -/
@[noinline] private def pass0 : RulesM Unit :=
  traceSearch
    (fun _ => do
      let n := ((← getFState).cur?.map (·.steps.size)).getD 0
      return m!"pass 0: {n} step(s)")
    do
      let normRules := filterNormRules (← allRulesR)
      if normRules.isEmpty then return
      let c0 ← curSearchR
      let rec normSrc (i : Nat) : Nat → RulesM Unit
        | 0 => return
        | rem + 1 => do
          let src := (← curSearchR).src
          if i ≥ src.size then return
          let a := src[i]!
          if let some (r, rhs, eq) ← withCtxMeta (normOneAtomMeta normRules a) then
            let k ← rewriteSrcEqn r.declName i rhs eq m!"norm {a} ↦ {rhs}" r.expr?
            normSrc (i + k) rem
          else
            normSrc (i + 1) rem
      let rec normTgt (j : Nat) : Nat → RulesM Unit
        | 0 => return
        | rem + 1 => do
          let c ← curSearchR
          let nT := if c.hasFrame then c.tgt.size - 1 else c.tgt.size
          if j ≥ nT then return
          let t ← instExprR c.tgt[j]!
          if let some (_, rhs, eq) ← withCtxMeta (normOneAtomMeta normRules t) then
            let oldSize := c.tgt.size
            rewriteTgtEqn j rhs eq
            let k := (← curSearchR).tgt.size - (oldSize - 1)
            normTgt (j + k) rem
          else
            normTgt (j + 1) rem
      normSrc 0 c0.src.size
      let nT0 := if c0.hasFrame then c0.tgt.size - 1 else c0.tgt.size
      normTgt 0 nT0

/-! ## Pass 2: forward rules and procs on source atoms -/

/-- Run `k`; keep its effects only when it applied. -/
@[noinline] private def attempt (k : RulesM Attempt) : RulesM Attempt := fun e => do
  if (← e.errRef.get).isSome then return .none
  let s ← e.fRef.get
  let some b ← saveGrindStateR e | return .none
  let r0 ← k e
  let r ← match ← e.errRef.get with
    | some ex =>
      e.errRef.set none
      pure (.blocked #[ex.toMessageData])
    | none => pure r0
  match r with
  | .applied =>
    let some c := (← e.fRef.get).cur? | return r
    let mctx := (← e.mSt.get).mctx
    let fp := hash (instExprsPure mctx c.src, instExprsPure mctx c.tgt)
    if c.seen.contains fp then
      liftGC (rollbackTo s b) e
      return .none
    setCurSearch { c with seen := c.seen.push fp } e
    return r
  | _ =>
    liftGC (rollbackTo s b) e
    return r

/-- `@[framecalc]` equation on source atom `i`. -/
@[noinline] private def applySrcEqn (r : RuleEntry) (i : Nat) : RulesM Attempt :=
  withRuleCaller do
    let c ← curSearchR
    let s := c.src[i]!
    match ← matchEqnRuleEntry r s with
    | .error blocked => return .blocked blocked
    | .ok none => return .none
    | .ok (some (rhs, eq)) =>
      if rhs.hasExprMVar then
        return .blocked #[m!"{r.declName}: right-hand side not determined{indentExpr rhs}"]
      discard <| rewriteSrcEqn r.declName i rhs eq m!"unfold {s} by {r.declName}" r.expr?
      return .applied

@[noinline] private def buildFwdProofMeta (sc : SepCtx) (pf s : Expr) (sEqH : Pf) :
    MetaM Expr := do
  let hf ← instExpr pf
  match sEqH with
  | none => pure hf
  | some eq =>
    let eq ← instExpr eq
    let s ← instExpr s
    mkHeapImp sc.memTy s fun m hh => do
      return mkApp2 hf m (← castHeap hh (some eq) m)

/-- `@[framecalc →]` rule on source atom `i`. -/
@[noinline] private def applySrcFwd (r : RuleEntry) (i : Nat) : RulesM Attempt :=
  withRuleCaller do
    let sc ← getSCR
    let c ← curSearchR
    let s := c.src[i]!
    let (pf, xs, body) ← instRuleEntry r 2
    let .forallE _ _ (.forallE _ prem _ _) _ := body | return .none
    let H := prem.appFn!
    if H.hasLooseBVars then return .none
    let some sEqH ← matchRuleAtom s H r.expr?.isSome | return .none
    let blocked ← liftGC (dischargeRuleHyps xs)
    unless blocked.isEmpty do return .blocked blocked
    let hf ← withCtxMeta (buildFwdProofMeta sc pf s sEqH)
    let (p, k) ← forwardSrcAt i hf m!"{r.declName}"
    let replay := r.repack?.map fun thm => positionalReplay sc p k (ruleFold sc thm false)
    pushStep { describe := m!"forward {s} by {r.declName}", replay }
    return .applied

/-- A registered proc on source atom `i`. -/
@[noinline] private def applyProc (f : FrameProc) (i : Nat) (t : Expr) : RulesM Attempt := do
  bumpAddrStat 1 1
  let sc ← getSCR
  let c ← curSearchR
  let s := c.src[i]!
  match ← liftGC (withCtx (f { src := s, tgt := t, mem := c.mem })) with
  | .noProgress => return .none
  | .blocked cs => return .blocked cs
  | .rewrite rhs eq d fold =>
    let (p, k) ← rewriteSrcAt i eq rhs
    pushStep { describe := d, replay := some (positionalReplay sc p k fold) }
    return .applied

private inductive Pass2Cand where
  | proc (f : FrameProc) (i : Nat) (t : Expr) (d : MessageData)
  | eqn (r : RuleEntry) (i : Nat) (d : MessageData)
  | fwd (r : RuleEntry) (i : Nat) (d : MessageData)

private def Pass2Cand.describe : Pass2Cand → MessageData
  | .proc _ _ _ d | .eqn _ _ d | .fwd _ _ d => d

@[noinline] private def Pass2Cand.run : Pass2Cand → RulesM Attempt
  | .proc f i t _ => applyProc f i t
  | .eqn r i _ => applySrcEqn r i
  | .fwd r i _ => applySrcFwd r i

@[noinline] private def pruneCheckCand (c : Pass2Cand) (t : Expr) : RulesM Unit := do
  let st0 ← getFState
  let some b0 ← saveGrindStateR | return
  let r ← attempt c.run
  liftGC (rollbackTo st0 b0)
  if let .applied := r then
    liftGC (recordFalsePrune m!"pass2 pruned {c.describe} for {t} but it applied")

private def passTraceHeader (label : String) :
    Except Exception (Bool × Array MessageData) → RulesM MessageData
  | .ok (true, _) => return m!"{label}: applied"
  | .ok (false, _) => return m!"{label}: no progress"
  | .error _ => return m!"{label}: failed"

private structure Pass2Buckets where
  exactProcs       : Array Pass2Cand := #[]
  exactRules       : Array Pass2Cand := #[]
  baseProcs        : Array Pass2Cand := #[]
  baseRules        : Array Pass2Cand := #[]
  otherStructRules : Array Pass2Cand := #[]
  otherProcs       : Array (Expr × Pass2Cand) := #[]
  otherLeafRules   : Array Pass2Cand := #[]
  prunedAny        : Bool := false

@[noinline] private def runCands (cands : Array Pass2Cand) :
    RulesM (Bool × Bool × Array MessageData) :=
  let rec go (idx : Nat) (blockedAny : Bool) (notes : Array MessageData) :
      Nat → RulesM (Bool × Bool × Array MessageData)
    | 0 => return (false, blockedAny, notes)
    | rem + 1 => do
      if h : idx < cands.size then
        let c := cands[idx]
        match ← attempt c.run with
        | .applied => return (true, blockedAny, notes)
        | .blocked cs => go (idx + 1) true (notes.push (fmtBlocked c.describe cs)) rem
        | .none => go (idx + 1) blockedAny (notes.push m!"{c.describe}: not applicable") rem
      else return (false, blockedAny, notes)
  go 0 false #[] cands.size

@[noinline] private def filterOtherProcs (mayAlign : Expr → Expr → GrindContextM Bool) (t : Expr)
    (procs : Array (Expr × Pass2Cand)) : RulesM (Array Pass2Cand) :=
  let rec go (idx : Nat) (acc : Array Pass2Cand) : Nat → RulesM (Array Pass2Cand)
    | 0 => return acc
    | rem + 1 => do
      if h : idx < procs.size then
        let (s, c) := procs[idx]
        let acc' ← if ← liftGC (mayAlign s t) then pure (acc.push c) else pure acc
        go (idx + 1) acc' rem
      else return acc
  go 0 #[] procs.size

private def mapOtherProcs (procs : Array (Expr × Pass2Cand)) : Array Pass2Cand :=
  let rec go (idx : Nat) (acc : Array Pass2Cand) : Nat → Array Pass2Cand
    | 0 => acc
    | rem + 1 =>
      if h : idx < procs.size then go (idx + 1) (acc.push procs[idx].2) rem else acc
  go 0 (Array.mkEmpty procs.size) procs.size

private def anyRhsReaches (rules : Array RuleEntry) (rhsHeads : Array Name) (th : Name) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => nameContains (reachableHeads rules rhsHeads[i]!) th || go i
  go rhsHeads.size

private def allNamesIn (xs pool : Array Name) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | i + 1 => nameContains pool xs[i]! && go i
  go xs.size

private def anyNameIn (xs pool : Array Name) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => nameContains pool xs[i]! || go i
  go xs.size

@[noinline] private def pushBucketCand (bkts : Pass2Buckets) (aff : Nat)
    (isProc isStruct : Bool) (c : Pass2Cand) : Pass2Buckets :=
  if aff ≥ 64 then
    if isProc then { bkts with exactProcs := bkts.exactProcs.push c }
    else { bkts with exactRules := bkts.exactRules.push c }
  else if aff ≥ 8 then
    if isProc then { bkts with baseProcs := bkts.baseProcs.push c }
    else { bkts with baseRules := bkts.baseRules.push c }
  else if isStruct then
    { bkts with otherStructRules := bkts.otherStructRules.push c }
  else
    { bkts with otherLeafRules := bkts.otherLeafRules.push c }

private def collectRulesForSrc (rules : Array RuleEntry) (i aff : Nat) (s : Expr) (sh th : Name)
    (bkts0 : Pass2Buckets) : Pass2Buckets × Nat :=
  let rec go (rIdx added : Nat) (bkts : Pass2Buckets) : Nat → Pass2Buckets × Nat
    | 0 => (bkts, added)
    | rem + 1 =>
      let r := rules[rIdx]!
      if r.lhsHead != sh || !anyRhsReaches rules r.rhsHeads th then
        go (rIdx + 1) added bkts rem
      else
        let d := m!"{r.declName} on {s}"
        let c? : Option Pass2Cand :=
          if r.kind == .eqn then some (.eqn r i d)
          else if r.kind == .fwd then some (.fwd r i d)
          else none
        match c? with
        | none => go (rIdx + 1) added bkts rem
        | some c =>
          let bkts' := pushBucketCand bkts aff false (r.rhsHeads.size > 1) c
          go (rIdx + 1) (added + 1) bkts' rem
  go 0 0 bkts0 rules.size

@[noinline] private def lookupProcsWithWhnf {α : Type} (ext : KeyedDeclsAttribute α)
    (env : Environment) (e : Expr) (h : Name) :
    RulesM (List (KeyedDeclsAttribute.AttributeEntry α)) := do
  let es0 := (ext.getEntries env h).reverse
  if !es0.isEmpty then return es0
  withCtxMeta do
    match headName? (← whnfR e) with
    | some h' => return if h' == h then [] else (ext.getEntries env h').reverse
    | none => return []

@[noinline] private def collectProcsForSrc (disabled : Array Name) (doPrune doPruneCheck : Bool)
    (i aff : Nat) (s t : Expr) (pes : List (KeyedDeclsAttribute.AttributeEntry FrameProc))
    (bkts0 : Pass2Buckets) (notes0 : Array MessageData) :
    RulesM (Pass2Buckets × Array MessageData) := do
  let mayOwnRef ← IO.mkRef (none : Option Bool)
  let rec go (bkts : Pass2Buckets) (notes : Array MessageData) :
      List (KeyedDeclsAttribute.AttributeEntry FrameProc) →
      RulesM (Pass2Buckets × Array MessageData)
    | [] => return (bkts, notes)
    | pe :: rest => do
      if nameContains disabled pe.declName then return ← go bkts notes rest
      let d := m!"proc {pe.declName} on {s}"
      let c := Pass2Cand.proc pe.value i t d
      addCandStats 1
      if aff ≥ 8 then
        go (pushBucketCand bkts aff true false c) notes rest
      else
        let mayOwn ← match ← mayOwnRef.get with
          | some b => pure b
          | none =>
            if !doPrune then pure true
            else
              let b ← liftGC do (← addrMayOwnHookRef.get) s t
              mayOwnRef.set (some b)
              pure b
        if mayOwn then
          go { bkts with otherProcs := bkts.otherProcs.push (s, c) } notes rest
        else
          bumpAddrStat 2 1
          if doPruneCheck then pruneCheckCand c t
          go { bkts with prunedAny := true } (notes.push m!"{d}: not applicable") rest
  go bkts0 notes0 pes

/-- Candidate policy: commit to the first applied candidate; blocked candidates are recorded with
their blocking conditions for the failure report. -/
@[noinline] private def pass2 (ms : Array (Option (Nat × AtomMatch))) :
    RulesM (Bool × Array MessageData) :=
  traceSearch (passTraceHeader "pass 2") do
    let c ← curSearchR
    let rules ← allRulesR
    let env ← getEnvR
    let disabled := (← getFState).cfg.disabled
    let opts ← getOptsR
    let doPrune := framecalc.addr.prune.get opts
    let doPruneCheck := framecalc.addr.pruneCheck.get opts
    let doCanon := framecalc.canonAddr.get opts
    let usedSrc := usedSrcIndices ms
    let rec collectSrcs (scored : Array (Nat × Nat)) (sIdx : Nat) (t : Expr) (th : Name)
        (bkts : Pass2Buckets) (notes : Array MessageData) :
        Nat → RulesM (Pass2Buckets × Array MessageData)
      | 0 => return (bkts, notes)
      | rem + 1 => do
        let (i, aff) := scored[sIdx]!
        if natContains usedSrc i then return ← collectSrcs scored (sIdx + 1) t th bkts notes rem
        let s := c.src[i]!
        let some sh := headName? s | return ← collectSrcs scored (sIdx + 1) t th bkts notes rem
        let pes ← lookupProcsWithWhnf frameProcExt env s sh
        let (bkts1, notes1) ←
          collectProcsForSrc disabled doPrune doPruneCheck i aff s t pes bkts notes
        let (bkts2, added) := collectRulesForSrc rules i aff s sh th bkts1
        addCandStats added
        collectSrcs scored (sIdx + 1) t th bkts2 notes1 rem
    let rec loopTargets (j : Nat) (notes : Array MessageData) :
        Nat → RulesM (Bool × Array MessageData)
      | 0 => return (false, notes)
      | rem + 1 => do
        if ms[j]!.isSome then return ← loopTargets (j + 1) notes rem
        let t ← instExprR c.tgt[j]!
        let some th := headName? t | return ← loopTargets (j + 1) notes rem
        tracePass2Match t c.src
        let srcI := instExprsPure (← getMCtxR) c.src
        let scored ← liftGC (byAffinityScoredM srcI t)
        let (bkts, notes1) ← collectSrcs scored 0 t th {} notes scored.size
        let sameBucketCands :=
          bkts.exactProcs ++ bkts.exactRules ++ bkts.baseProcs ++ bkts.baseRules
        let (ok, baseBlocked, notes2) ← runCands sameBucketCands
        let notes := notes1 ++ notes2
        if ok then return (true, notes)
        let filteredOtherProcs ←
          if doCanon && baseBlocked then
            filterOtherProcs (← addrMayAlignEGraphHookRef.get) t bkts.otherProcs
          else
            pure (mapOtherProcs bkts.otherProcs)
        let otherCands := bkts.otherStructRules ++ filteredOtherProcs ++ bkts.otherLeafRules
        let (ok2, _, notes3) ← runCands otherCands
        let notes := notes ++ notes3
        if ok2 then return (true, notes)
        let notes :=
          if sameBucketCands.isEmpty && otherCands.isEmpty && !bkts.prunedAny then
            notes.push m!"no rule or proc applies to a source atom for {t}"
          else notes
        loopTargets (j + 1) notes rem
    loopTargets 0 #[] ms.size

/-! ## Pass 3: backward expansion of target atoms -/

@[noinline] private def buildBwdImpMeta (sc : SepCtx) (P pf : Expr) (tEqH : Pf) :
    MetaM (Expr × Expr) := do
  let P ← instExpr P
  let pf ← instExpr pf
  let imp ← match tEqH with
    | none => pure pf
    | some eq =>
      let eq ← instExpr eq
      mkHeapImp sc.memTy P fun m hh => do
        castHeap (mkApp2 pf m hh) (some (← mkEqSymm eq)) m
  return (P, imp)

@[noinline] private def tryOneBwdRule (r : RuleEntry) (j : Nat) (t : Expr) : RulesM Attempt := do
  let (pf, xs, body) ← instRuleEntry r 2
  let .forallE _ _ (.forallE _ prem concl _) _ := body | return .none
  let P := prem.appFn!
  let H := concl.appFn!
  if P.hasLooseBVars || H.hasLooseBVars then return .none
  let some tEqH ← matchRuleAtom t H r.expr?.isSome | return .none
  let blocked ← liftGC (dischargeRuleHyps xs (unknowns := true))
  unless blocked.isEmpty do return .blocked blocked
  let sc ← getSCR
  let (P', imp) ← withCtxMeta (buildBwdImpMeta sc P pf tEqH)
  rewriteTgtAt j P' imp
  return .applied

@[noinline] private def tryOneEqnRuleTgt (r : RuleEntry) (j : Nat) (t : Expr) : RulesM Attempt := do
  match ← matchEqnRuleEntry r t (unknowns := true) with
  | .error blocked => return .blocked blocked
  | .ok none => return .none
  | .ok (some (rhs, eq)) =>
    rewriteTgtEqn j rhs eq
    return .applied

private def collectUnusedSrcsPure (mctx : MetavarContext) (src : Array Expr)
    (usedSrc : Array Nat) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let acc' := if natContains usedSrc i then acc else acc.push (instPure mctx src[i]!)
      go (i + 1) acc' rem
  go 0 #[] src.size

private def collectUnusedSrcHeads (src : Array Expr) (usedSrc : Array Nat) : Array Name :=
  let rec go (i : Nat) (acc : Array Name) : Nat → Array Name
    | 0 => acc
    | rem + 1 =>
      let acc' :=
        if natContains usedSrc i then acc
        else match headName? src[i]! with | some h => acc.push h | none => acc
      go (i + 1) acc' rem
  go 0 #[] src.size

@[noinline] private def tryOneTProc (c : Search) (usedSrc : Array Nat) (j : Nat) (t : Expr)
    (tp : TargetProc) : RulesM Attempt := do
  let srcs := collectUnusedSrcsPure (← getMCtxR) c.src usedSrc
  match ← liftGC (withCtx (tp { tgt := t, srcs, mem := c.mem })) with
  | .noProgress => return .none
  | .split P imp _ =>
    rewriteTgtAt j (← instExprR P) (← instExprR imp)
    return .applied

@[noinline] private def pass3 (ms : Array (Option (Nat × AtomMatch))) :
    RulesM (Bool × Array MessageData) :=
  traceSearch (passTraceHeader "pass 3") do
    let c ← curSearchR
    let rules ← allRulesR
    let env ← getEnvR
    let disabled := (← getFState).cfg.disabled
    let usedSrc := usedSrcIndices ms
    let prodSrc := producibleHeads rules (collectUnusedSrcHeads c.src usedSrc)
    let rec tryTProcs (j : Nat) (t : Expr) :
        List (KeyedDeclsAttribute.AttributeEntry TargetProc) → RulesM Bool
      | [] => return false
      | tp :: rest => do
        if nameContains disabled tp.declName then return ← tryTProcs j t rest
        if let .applied ← attempt (tryOneTProc c usedSrc j t tp.value) then return true
        tryTProcs j t rest
    let rec tryRules (isBwd : Bool) (j : Nat) (t : Expr) (th : Name) (rIdx : Nat)
        (notes : Array MessageData) : Nat → RulesM (Bool × Array MessageData)
      | 0 => return (false, notes)
      | rem + 1 => do
        let r := rules[rIdx]!
        let eligible :=
          if isBwd then
            r.lhsHead == th && r.kind == .bwd && allNamesIn r.rhsHeads prodSrc
          else
            r.lhsHead == th && r.kind == .eqn &&
              (r.rhsHeads.isEmpty || anyNameIn r.rhsHeads prodSrc)
        unless eligible do return ← tryRules isBwd j t th (rIdx + 1) notes rem
        let res ← attempt (if isBwd then tryOneBwdRule r j t else tryOneEqnRuleTgt r j t)
        match res with
        | .applied => return (true, notes)
        | .blocked cs =>
          tryRules isBwd j t th (rIdx + 1) (notes.push (fmtBlocked m!"{r.declName} on {t}" cs)) rem
        | .none => tryRules isBwd j t th (rIdx + 1) notes rem
    let rec loopTargets (j : Nat) (notes : Array MessageData) :
        Nat → RulesM (Bool × Array MessageData)
      | 0 => return (false, notes)
      | rem + 1 => do
        if ms[j]!.isSome then return ← loopTargets (j + 1) notes rem
        let t ← instExprR c.tgt[j]!
        let some th := headName? t | return ← loopTargets (j + 1) notes rem
        let tps ← lookupProcsWithWhnf targetProcExt env t th
        if ← tryTProcs j t tps then return (true, notes)
        let (ok, notes1) ← tryRules true j t th 0 notes rules.size
        if ok then return (true, notes1)
        let (ok2, notes2) ← tryRules false j t th 0 notes1 rules.size
        if ok2 then return (true, notes2)
        loopTargets (j + 1) notes2 rem
    loopTargets 0 #[] ms.size

/-! ## Search loop -/

@[noinline] private def diagnoseMeta (c : Search) (ms : Array (Option (Nat × AtomMatch)))
    (fails : Array MatchFailure) (notes : Array MessageData) : MetaM MessageData := do
  let mctx ← getMCtx
  let rec collectUnmatched (j : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let acc' := if ms[j]!.isNone then acc.push (instPure mctx c.tgt[j]!) else acc
      collectUnmatched (j + 1) acc' rem
  let unmatched := collectUnmatched 0 #[] ms.size
  let rec filterSameHead (th : Option Name) (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 =>
      let s := c.src[i]!
      filterSameHead th (i + 1) (if headName? s == th then acc.push s else acc) rem
  let rec collectFailMsgs (t : Expr) (acc : List MessageData) : Nat → List MessageData
    | 0 => acc
    | i + 1 =>
      let acc' :=
        if h : i < fails.size then
          let f := fails[i]
          if f.tgt == t then m!"{f.src}: {f.reason}" :: acc else acc
        else acc
      collectFailMsgs t acc' i
  let rec buildLines (acc : List MessageData) : Nat → List MessageData
    | 0 => acc
    | i + 1 =>
      let t := unmatched[i]!
      let same := filterSameHead (headName? t) 0 #[] c.src.size
      let rs := collectFailMsgs t [] fails.size
      let sameMsg := if same.isEmpty then m!"(no source atom with this head)"
        else MessageData.joinSep (exprMsgs same) ", "
      let rsMsg := if rs.isEmpty then m!"" else indentD (MessageData.joinSep rs "\n")
      buildLines (m!"{t}\n  same-head source atoms: {sameMsg}{rsMsg}" :: acc) i
  let lines := buildLines [] unmatched.size
  let candMsg : MessageData := if notes.isEmpty then m!"" else
    m!"\ncandidates considered:{indentD (MessageData.joinSep notes.toList "\n")}"
  let env ← getEnv
  let hintMsg : MessageData :=
    if env.contains `LeanQbe.T.FC.length_take_ite &&
        !((Meta.simpExtension.ext.getState env).stateStack.head?.any
          (·.activeScopes.contains `LeanQbe.T.FC)) then
      let msg :=
        "\nhint: `open scoped LeanQbe.T.FC` is not active; " ++
        "add `open scoped LeanQbe.T.FC` to enable framecalc's `[grind hom]` rules"
      m!"{msg}"
    else m!""
  let srcList := MessageData.joinSep (exprMsgs c.src) "\n"
  let unmatchedMsg := MessageData.joinSep lines "\n"
  addMessageContext <|
    m!"unmatched target atoms:{indentD unmatchedMsg}" ++
    m!"\nsource atoms ({c.hypName}):{indentD srcList}{candMsg}{hintMsg}"

@[noinline] private def diagnose (ms : Array (Option (Nat × AtomMatch)))
    (fails : Array MatchFailure) (notes : Array MessageData := #[]) : RulesM MessageData := do
  let c ← curSearchR
  withCtxMeta (diagnoseMeta c ms fails notes)

/-- Leftover source atoms that an `emp`-valued equation removes (`a = 0 → Tr a = emp`), when the
goal has no frame to absorb them. -/
@[noinline] private def dropEmpSources (ms : Array (Option (Nat × AtomMatch))) : RulesM Bool :=
  traceSearch
    (fun
      | .ok true => return m!"dropEmpSources: dropped"
      | .ok false => return m!"dropEmpSources: none"
      | .error _ => return m!"dropEmpSources: failed")
    do
      let c ← curSearchR
      if c.hasFrame then return false
      let used := usedSrcIndices ms
      let rules ← allRulesR
      let rec tryRules (i : Nat) (sh : Name) (rIdx : Nat) : Nat → RulesM Bool
        | 0 => return false
        | rem + 1 => do
          let r := rules[rIdx]!
          unless (r.kind == .eqn || r.kind == .fwd) && r.lhsHead == sh && r.rhsHeads.isEmpty do
            return ← tryRules i sh (rIdx + 1) rem
          let k := if r.kind == .eqn then applySrcEqn r i else applySrcFwd r i
          if let .applied ← attempt k then return true
          tryRules i sh (rIdx + 1) rem
      let rec trySrcs (i : Nat) : Nat → RulesM Bool
        | 0 => return false
        | rem + 1 => do
          if natContains used i then return ← trySrcs (i + 1) rem
          let some sh := headName? (← instExprR c.src[i]!) | return ← trySrcs (i + 1) rem
          if ← tryRules i sh 0 rules.size then return true
          trySrcs (i + 1) rem
      trySrcs 0 c.src.size

@[noinline] private def runSearchCore : RulesM (Array Step × Array Expr × Nat) := do
  pass0
  if ← hasErrR then return (#[], #[], 0)
  let maxSteps := (← getFState).cfg.maxSteps
  let rec loop : Nat → RulesM (Array Step × Array Expr × Nat)
    | 0 => throwFcR m!"framecalc: step budget ({maxSteps}) exhausted"
    | rem + 1 => do
      if ← hasErrR then return (#[], #[], 0)
      let (ms, fails) ← liftGC pass1
      if ← hasErrR then return (#[], #[], 0)
      if allMatched ms then
        if ← dropEmpSources ms then return ← loop rem
        return ← liftGC (finishSearchWithInfo ms)
      let (p2, notes2) ← pass2 ms
      if p2 then pass0; return ← loop rem
      let (p3, notes3) ← pass3 ms
      if p3 then pass0; return ← loop rem
      let (ms', _) ← liftGC (pass1 (allowUndecided := true))
      if ← hasErrR then return (#[], #[], 0)
      if allMatched ms' then
        return ← liftGC (finishSearchWithInfo ms')
      let diag ← diagnose ms fails (notes2 ++ notes3)
      throwFcR m!"framecalc: cannot frame the goal\n{diag}"
  loop maxSteps

public def runSearchWithInfo : GrindContextM (Array Step × Array Expr × Nat) :=
  withCEnv runSearchCore

public def runSearch : GrindContextM (Array Step) :=
  return (← runSearchWithInfo).1

end

end FC
