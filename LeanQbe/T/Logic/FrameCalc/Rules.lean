module

public import LeanQbe.T.Logic.FrameCalc.Match
public meta import LeanQbe.T.Logic.FrameCalc.Match

/-!
# `framecalc` rule and procedure application and search loop

Applies `norm`, equation, forward, and backward rules and source/target procedures, and drives
the search loop. Provides `FrameProc`, `TargetProc`, `frameProcExt`, `targetProcExt`,
`rewriteSrcAt`, `forwardSrcAt`, `rewriteTgtAt`, `instRule`, `instRuleEntry`, `matchEqnRuleEntry`,
`pass0`, `pass2`, `pass3`, `dropEmpSources`, `diagnose`, and `runSearch`.
Builds on `LeanQbe.T.Logic.FrameCalc.Match`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

def allRules : GrindContextM (Array RuleEntry) := do
  let cfg := (← get).cfg
  let base := (registryExt.getState (← getEnv)).rules
  return (base ++ cfg.extra).filter fun r =>
    r.expr?.isSome || !cfg.disabled.contains r.declName

/-- Outcome of running a rule or proc on one candidate. -/
inductive Attempt where
  | none
  | blocked (conds : Array MessageData)
  | applied
  deriving Inhabited

/-- Instantiate a rule constant in the session's local context. -/
def instRule (declName : Name) (drop : Nat := 0) : GrindContextM (Expr × Array Expr × Expr) :=
  withCtx (instRuleMeta declName drop)

/-- Instantiate a rule entry (local expression or global constant) in the session's local
context. -/
def instRuleEntry (r : RuleEntry) (drop : Nat := 0) : GrindContextM (Expr × Array Expr × Expr) :=
  match r.expr? with
  | some e => withCtx (instRuleExprMeta e drop)
  | none => withCtx (instRuleMeta r.declName drop)

/-- Match rule pattern `pat` against `atom` at reducible transparency; for local rules (`isLocal`),
fall back to E-graph matching when concrete arguments differ only up to equalities in context.
Returns `some pf` where `pf : Pf` proves `atom = pat` (or `none` if no match). -/
private def matchRuleAtom (atom pat : Expr) (isLocal : Bool) : GrindContextM (Option Pf) := do
  if ← withCtx (withReducible (isDefEq pat atom)) then
    return some none
  unless isLocal do return none
  let atom ← withCtx (instantiateMVars atom)
  let pat ← withCtx (instantiateMVars pat)
  if !atom.hasExprMVar then
    match ← matchAtom atom pat with
    | .ok am => return some am.pf
    | .error _ => return none
  else if !pat.hasExprMVar then
    match ← matchAtom pat atom with
    | .ok am => return some (← withCtx (pSymm am.pf))
    | .error _ => return none
  else
    withCtx do
      let fa := atom.getAppFn
      let fp := pat.getAppFn
      unless fa.isConst && fp.isConst && fa.constName! == fp.constName! do return none
      let aa := atom.getAppArgs
      let pa := pat.getAppArgs
      unless aa.size == pa.size do return none
      unless ← isDefEq fa fp do return none
      for i in [0:aa.size] do
        let a ← instantiateMVars aa[i]!
        let b ← instantiateMVars pa[i]!
        if !a.hasExprMVar && !b.hasExprMVar then
          if distinctLits a b || distinctAffine a b then return none
      let info ← getFunInfoNArgs fa aa.size
      let r ← commitWhenSomeF? do
        let mut lhs := fa
        let mut pf : Pf := none
        for i in [0:aa.size] do
          let a ← instantiateMVars aa[i]!
          let b ← instantiateMVars pa[i]!
          let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
          if a == b then
            if let some h := pf then pf := some (← mkCongrFun h a)
          else if a.hasExprMVar || b.hasExprMVar || dep || (← isProof a) || (← isType a) then
            unless ← withReducible (isDefEq b a) do return none
            let a' ← instantiateMVars a
            if let some h := pf then pf := some (← mkCongrFun h a')
          else
            match ← proveArgEq? a b true with
            | some none =>
              if let some h := pf then pf := some (← mkCongrFun h a)
            | some (some h) =>
              let hf ← pGet pf lhs
              pf := some (← mkCongr hf h)
            | none => return none
          lhs := mkApp lhs (← instantiateMVars a)
        return some pf
      if let some pf := r then
        checkEq "matchRuleAtom" pf (← instantiateMVars atom) (← instantiateMVars pat)
      return r

/-- Instantiate equation rule entry `r`, unify its LHS with `atom` at reducible transparency
(falling back to E-graph matching for local rules), and discharge its hypotheses. Returns `none`
if it does not match, or `.error` if blocked. -/
def matchEqnRuleEntry (r : RuleEntry) (atom : Expr) (unknowns := false) :
    GrindContextM (Except (Array MessageData) (Option (Expr × Expr))) := do
  let (pf, xs, body) ← instRuleEntry r
  let some (_, lhs, rhs) := body.eq? | return .ok none
  -- rule heads match at reducible transparency: unfolding a predicate's body (`cell` into
  -- `Int.toBytes …`) to compare it is exponential and never what a rule means
  let some atomEqLhs ← matchRuleAtom atom lhs r.expr?.isSome | return .ok none
  let blocked ← dischargeRuleHyps xs (unknowns := unknowns)
  unless blocked.isEmpty do return .error blocked
  let pf ← withCtx do
    let pf ← instantiateMVars pf
    match atomEqLhs with
    | some h => mkEqTrans (← instantiateMVars h) pf
    | none => pure pf
  return .ok (some (← instantiateMVars rhs, pf))

/-- Instantiate global equation rule `declName`, unify its LHS with `atom` at reducible
transparency, and discharge its hypotheses. -/
def matchEqnRule (declName : Name) (atom : Expr) (unknowns := false) :
    GrindContextM (Except (Array MessageData) (Option (Expr × Expr))) :=
  matchEqnRuleEntry { declName, kind := .eqn, lhsHead := .anonymous, rhsHeads := #[] } atom
    (unknowns := unknowns)

/-! ## `frameproc` API -/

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
  deriving Inhabited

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
  deriving Inhabited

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

/-! ## Source and target transformations -/

/-- Replace source atom `i` by the atoms of `rhs`, given `eq : src[i] = rhs`. -/
def rewriteSrcAt (i : Nat) (eq : Expr) (rhs : Expr) : GrindContextM (Nat × Nat) := do
  let sc ← getSC
  let rhs ← instantiateMVars rhs
  let some c := (← get).cur? | throwError "framecalc: no search"
  withCtx do
    let L := c.src
    let L1 := L.set! i rhs
    let hs := (Array.replicate L.size (none : Pf)).set! i (some eq)
    let h1 ← sc.atomsCongr L L1 hs
    let (L2, h2) ← sc.toCanon (sc.canon L1)
    let h ← pTrans h1 h2
    checkEq "rewriteSrcAt" h (sc.canon L) (sc.canon L2)
    let pf ← castHeap c.srcPf h c.mem
    let k := L2.size - (L.size - 1)
    modify fun s => { s with cur? := some { c with src := L2, srcPf := pf } }
    return (i, k)

/-- Apply `hf : ∀ m, src[i] m → …` to source atom `i`, frame-preserving. -/
def forwardSrcAt (i : Nat) (hf : Expr) (origin : MessageData) : GrindContextM (Nat × Nat) := do
  let sc ← getSC
  let some c := (← get).cur? | throwError "framecalc: no search"
  let (pf, newHead, rest) ← withCtx do
    let L := c.src
    let order := #[i] ++ ((List.range L.size).filter (· != i)).toArray
    let hperm ← sc.permute L order
    let pf0 ← castHeap c.srcPf hperm c.mem
    let rest := L.eraseIdx! i
    let hfTy ← whnfR (← inferType (mkApp hf c.mem))
    let .forallE _ _ concl _ := hfTy | throwError "framecalc: bad forward proof"
    if rest.isEmpty then
      return (mkApp2 hf c.mem pf0, concl, rest)
    else
      let pf ← if concl.isAppOfArity ``Exists 2 then
          let withPure := match concl.appArg! with
            | .lam _ _ b _ => b.isAppOfArity ``And 2
            | _ => false
          mkAppM (if withPure then ``LeanQbe.T.FC.sep_ex_l else ``LeanQbe.T.FC.sep_ex_l') #[hf, pf0]
        else mkAppM ``LeanQbe.T.FC.sep_imp_l #[hf, pf0]
      return (pf, concl, rest)
  -- open an existential if the conclusion has one
  let mut pf := pf
  if newHead.isAppOfArity ``Exists 2 then
    let name? := match newHead.appArg! with
      | .lam n .. => some n
      | _ => none
    let (_, hx) ← openExists pf origin name?
    let hxTy ← withCtx do instantiateMVars (← inferType hx)
    if hxTy.isAppOfArity ``And 2 then
      let pureP := hxTy.appFn!.appArg!
      let pl ← withCtx do mkAppM ``And.left #[hx]
      addFact pureP pl
      pf ← withCtx do mkAppM ``And.right #[hx]
    else
      pf := hx
  let some c := (← get).cur? | throwError "framecalc: no search"
  withCtx do
    let pfTy ← instantiateMVars (← inferType pf)
    unless pfTy.isApp && (pfTy.appArg! == c.mem || (← isDefEq pfTy.appArg! c.mem)) do
      throwError "framecalc: forward rule conclusion{indentExpr pfTy}\n\
        is not a heap predicate on{indentExpr c.mem}"
    let pred := pfTy.appFn!
    let (L2, h2) ← sc.toCanon pred
    let pf' ← castHeap pf h2 c.mem
    -- move the new atoms back to position `i`
    let k := L2.size - rest.size
    let order := (List.range i).toArray.map (· + k) ++ (List.range k).toArray ++
      (List.range (rest.size - i)).toArray.map (· + k + i)
    let h3 ← sc.permute L2 order
    let L3 := order.map (L2[·]!)
    let pf'' ← castHeap pf' h3 c.mem
    modify fun s => { s with cur? := some { c with src := L3, srcPf := pf'' } }
    return (i, k)

/-- Replace target atom `j` by the tree `P`, given `imp : ∀ m, P m → tgt[j] m`. -/
def rewriteTgtAt (j : Nat) (P imp : Expr) : GrindContextM Unit := do
  let sc ← getSC
  let some c := (← get).cur? | throwError "framecalc: no search"
  withCtx do
    let T ← c.tgt.mapM instantiateMVars
    let order := #[j] ++ ((List.range T.size).filter (· != j)).toArray
    let hperm ← sc.permute T order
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
    modify fun s => { s with cur? := some { c with tgt := T', tgtImps := c.tgtImps.push newImp } }

/-- Replace target atom `j` by `rhs` using `eq : tgt[j] = rhs`. -/
def rewriteTgtEqn (j : Nat) (rhs eq : Expr) : GrindContextM Unit := do
  let sc ← getSC
  let imp ← withCtx do
    withLocalDeclD `m sc.memTy fun m => do
      withLocalDeclD `h (mkApp rhs m) fun hh => do
        mkLambdaFVars #[m, hh] (← castHeap hh (some (← mkEqSymm eq)) m)
  rewriteTgtAt j rhs imp

/-! ## Step recording -/

def pushStep (st : Step) : GrindContextM Unit :=
  modify fun s => { s with cur? := s.cur?.map fun c => { c with steps := c.steps.push st } }

/-- Replace source atom `i` by `rhs` using `eq : src[i] = rhs`, recording a repack step
via `ruleFold`. -/
def rewriteSrcEqn (declName : Name) (i : Nat) (rhs eq : Expr) (describe : MessageData)
    (expr? : Option Expr := none) : GrindContextM Nat := do
  let sc ← getSC
  let (p, k) ← rewriteSrcAt i eq rhs
  let fold := ruleFold sc declName true expr?
  pushStep { describe, replay := some (positionalReplay sc p k fold) }
  return k

/-! ## Pass 0: `norm` rewrites on atoms -/

/-- Normalise one atom `e` by the first matching `@[framecalc norm]` rule (`withReducible`
unification on the LHS). Norm rules do not chain: at most one rule is applied per atom. -/
def normOneAtom (rules : Array RuleEntry) (e : Expr) :
    GrindContextM (Option (RuleEntry × Expr × Expr)) := withCtx do
  let e ← instantiateMVars e
  let some eh := headName? e | return none
  for r in rules do
    if r.lhsHead != eh then continue
    let res? ← withNewMCtxDepth do
      let (pf, xs, body) ← match r.expr? with
        | some ex => instRuleExprMeta ex
        | none => instRuleMeta r.declName
      let some (_, lhs, rhs) := body.eq? | return none
      unless ← withReducible (isDefEq lhs e) do return none
      unless ← xs.allM (·.mvarId!.isAssigned) do return none
      return some (r, ← instantiateMVars rhs, ← instantiateMVars pf)
    if res?.isSome then return res?
  return none

/-- Normalise every source atom (recording repack steps) and every target atom. -/
def pass0 : GrindContextM Unit :=
  withTraceNode `framecalc.search (fun _ => do
    let n := ((← get).cur?.map (·.steps.size)).getD 0
    return m!"pass 0: {n} step(s)") do
    let normRules := (← allRules).filter (·.kind == .norm)
    if normRules.isEmpty then return
    -- source
    let mut i := 0
    while i < (← curSearch).src.size do
      let a := (← curSearch).src[i]!
      if let some (r, rhs, eq) ← normOneAtom normRules a then
        let k ← rewriteSrcEqn r.declName i rhs eq m!"norm {a} ↦ {rhs}" r.expr?
        i := i + k
      else
        i := i + 1
    -- target
    let mut j := 0
    while true do
      let c ← curSearch
      let nT := if c.hasFrame then c.tgt.size - 1 else c.tgt.size
      if j ≥ nT then break
      let t ← withCtx (instantiateMVars c.tgt[j]!)
      if let some (_, rhs, eq) ← normOneAtom normRules t then
        let oldSize := c.tgt.size
        rewriteTgtEqn j rhs eq
        let k := (← curSearch).tgt.size - (oldSize - 1)
        j := j + k
      else
        j := j + 1

/-! ## Pass 2: forward rules and procs on source atoms -/

/-- Run `k`; keep its effects only when it applied. -/
def attempt (k : GrindContextM Attempt) : GrindContextM Attempt := do
  let s ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  let r ← try k catch e => pure (.blocked #[e.toMessageData])
  match r with
  | .applied =>
    -- a step back to atom lists seen before (rules undoing each other) is not progress
    let some c := (← get).cur? | return r
    let fp := hash ((← c.src.mapM instantiateMVars), (← c.tgt.mapM instantiateMVars))
    if c.seen.contains fp then
      rollbackTo s b
      return .none
    modify fun st => { st with cur? := some { c with seen := c.seen.push fp } }
    return r
  | _ =>
    rollbackTo s b
    return r

/-- `@[framecalc]` equation on source atom `i`. -/
def applySrcEqn (r : RuleEntry) (i : Nat) : GrindContextM Attempt := withSolverCaller .rule do
  let c ← curSearch
  let s := c.src[i]!
  match ← matchEqnRuleEntry r s with
  | .error blocked => return .blocked blocked
  | .ok none => return .none
  | .ok (some (rhs, eq)) =>
    if rhs.hasExprMVar then
      return .blocked #[m!"{r.declName}: right-hand side not determined{indentExpr rhs}"]
    discard <| rewriteSrcEqn r.declName i rhs eq m!"unfold {s} by {r.declName}" r.expr?
    return .applied

/-- `@[framecalc →]` rule on source atom `i`. -/
def applySrcFwd (r : RuleEntry) (i : Nat) : GrindContextM Attempt := withSolverCaller .rule do
  let sc ← getSC
  let c ← curSearch
  let s := c.src[i]!
  let (pf, xs, body) ← instRuleEntry r 2
  let .forallE _ _ (.forallE _ prem _ _) _ := body | return .none
  let H := prem.appFn!
  if H.hasLooseBVars then return .none
  let some sEqH ← matchRuleAtom s H r.expr?.isSome | return .none
  let blocked ← dischargeRuleHyps xs
  unless blocked.isEmpty do return .blocked blocked
  let hf ← withCtx do
    let hf ← instantiateMVars pf
    match sEqH with
    | none => pure hf
    | some eq =>
      let eq ← instantiateMVars eq
      let s ← instantiateMVars s
      withLocalDeclD `m sc.memTy fun m =>
        withLocalDeclD `h (mkApp s m) fun hh => do
          let hh' ← castHeap hh (some eq) m
          mkLambdaFVars #[m, hh] (mkApp2 hf m hh')
  let (p, k) ← forwardSrcAt i hf m!"{r.declName}"
  let replay := r.repack?.map fun thm => positionalReplay sc p k (ruleFold sc thm false)
  pushStep { describe := m!"forward {s} by {r.declName}", replay }
  return .applied

/-- A registered proc on source atom `i`. -/
def applyProc (f : FrameProc) (i : Nat) (t : Expr) : GrindContextM Attempt := do
  recordAddrStat fun st => { st with procs := st.procs + 1 }
  let sc ← getSC
  let c ← curSearch
  let s := c.src[i]!
  match ← withCtx (f { src := s, tgt := t, mem := c.mem }) with
  | .noProgress => return .none
  | .blocked cs => return .blocked cs
  | .rewrite rhs eq d fold =>
    let (p, k) ← rewriteSrcAt i eq rhs
    pushStep { describe := d, replay := some (positionalReplay sc p k fold) }
    return .applied

private def pruneCheckCand (d : MessageData) (t : Expr) (k : GrindContextM Attempt) :
    GrindContextM Unit := do
  let st0 ← get
  let b0 : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  let r ← attempt k
  rollbackTo st0 b0
  if let .applied := r then
    recordFalsePrune m!"pass2 pruned {d} for {t} but it applied"

/-- Candidate policy: commit to the first applied candidate; blocked candidates are recorded with
their blocking conditions for the failure report. -/
def pass2 (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Bool × Array MessageData) :=
  withTraceNode `framecalc.search (fun
    | .ok (true, _) => return m!"pass 2: applied"
    | .ok (false, _) => return m!"pass 2: no progress"
    | .error _ => return m!"pass 2: failed") do
    let c ← curSearch
    let rules ← allRules
    let env ← getEnv
    let cfg := (← get).cfg
    let opts ← getOptions
    let doPrune := framecalc.addr.prune.get opts
    let doPruneCheck := framecalc.addr.pruneCheck.get opts
    let usedSrc := ms.filterMap (·.map (·.1))
    let mut notes : Array MessageData := #[]
    for j in [0:ms.size] do
      if ms[j]!.isSome then continue
      let t ← instantiateMVars c.tgt[j]!
      let some th := headName? t | continue
      trace[framecalc.match] "pass 2 for {t}: source heads {c.src.map headName?}"
      let mut exactProcs : Array (MessageData × GrindContextM Attempt) := #[]
      let mut exactRules : Array (MessageData × GrindContextM Attempt) := #[]
      let mut baseProcs : Array (MessageData × GrindContextM Attempt) := #[]
      let mut baseRules : Array (MessageData × GrindContextM Attempt) := #[]
      let mut otherStructRules : Array (MessageData × GrindContextM Attempt) := #[]
      let mut otherProcs : Array (Expr × MessageData × GrindContextM Attempt) := #[]
      let mut otherLeafRules : Array (MessageData × GrindContextM Attempt) := #[]
      let mut prunedAny := false
      let srcI ← c.src.mapM instantiateMVars
      for (i, aff) in ← byAffinityScoredM srcI t do
        if usedSrc.contains i then continue
        let s := c.src[i]!
        let some sh := headName? s | continue
        let mayOwnRef ← IO.mkRef (none : Option Bool)
        let checkMayOwn : GrindContextM Bool := do
          if let some b ← mayOwnRef.get then return b
          if !doPrune then return true
          let b ← (← addrMayOwnHookRef.get) s t
          mayOwnRef.set (some b)
          return b
        for pe in (frameProcExt.getEntries env sh).reverse do
          unless cfg.disabled.contains pe.declName do
            let d := m!"proc {pe.declName} on {s}"
            let k := applyProc pe.value i t
            recordAddrStat fun st => { st with candidates := st.candidates + 1 }
            if aff ≥ 64 then exactProcs := exactProcs.push (d, k)
            else if aff ≥ 8 then baseProcs := baseProcs.push (d, k)
            else if ← checkMayOwn then
              otherProcs := otherProcs.push (s, d, k)
            else
              recordAddrStat fun st => { st with candidatesPruned := st.candidatesPruned + 1 }
              prunedAny := true
              notes := notes.push m!"{d}: not applicable"
              if doPruneCheck then pruneCheckCand d t k
        for r in rules do
          if r.lhsHead != sh then continue
          let reach := r.rhsHeads.any fun h => (reachableHeads rules h).contains th
          unless reach do continue
          let cand? :=
            if r.kind == .eqn then some (m!"{r.declName} on {s}", applySrcEqn r i)
            else if r.kind == .fwd then some (m!"{r.declName} on {s}", applySrcFwd r i)
            else none
          if let some (d, k) := cand? then
            recordAddrStat fun st => { st with candidates := st.candidates + 1 }
            if aff ≥ 64 then exactRules := exactRules.push (d, k)
            else if aff ≥ 8 then baseRules := baseRules.push (d, k)
            else if r.rhsHeads.size > 1 then otherStructRules := otherStructRules.push (d, k)
            else otherLeafRules := otherLeafRules.push (d, k)
      let doCanon := framecalc.canonAddr.get opts
      let sameBucketCands := exactProcs ++ exactRules ++ baseProcs ++ baseRules
      let mut baseBlocked := false
      for (d, k) in sameBucketCands do
        match ← attempt k with
        | .applied => return (true, notes)
        | .blocked cs =>
          baseBlocked := true
          notes := notes.push m!"{d}: blocked by {MessageData.joinSep cs.toList ", "}"
        | .none => notes := notes.push m!"{d}: not applicable"
      let filteredOtherProcs ←
        if doCanon && baseBlocked then
          let mayAlign ← addrMayAlignEGraphHookRef.get
          otherProcs.filterMapM fun (s, d, k) => do
            if ← mayAlign s t then return some (d, k) else return none
        else
          pure (otherProcs.map fun (_, d, k) => (d, k))
      let otherCands := otherStructRules ++ filteredOtherProcs ++ otherLeafRules
      for (d, k) in otherCands do
        match ← attempt k with
        | .applied => return (true, notes)
        | .blocked cs =>
          notes := notes.push m!"{d}: blocked by {MessageData.joinSep cs.toList ", "}"
        | .none => notes := notes.push m!"{d}: not applicable"
      if sameBucketCands.isEmpty && otherCands.isEmpty && !prunedAny then
        notes := notes.push m!"no rule or proc applies to a source atom for {t}"
    return (false, notes)

/-! ## Pass 3: backward expansion of target atoms -/

def pass3 (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Bool × Array MessageData) :=
  withTraceNode `framecalc.search (fun
    | .ok (true, _) => return m!"pass 3: applied"
    | .ok (false, _) => return m!"pass 3: no progress"
    | .error _ => return m!"pass 3: failed") do
    let c ← curSearch
    let rules ← allRules
    let env ← getEnv
    let cfg := (← get).cfg
    let usedSrc := ms.filterMap (·.map (·.1))
    let mut srcHeads : Array Name := #[]
    for i in [0:c.src.size] do
      unless usedSrc.contains i do
        if let some h := headName? c.src[i]! then
          srcHeads := srcHeads.push h
    let prodSrc := producibleHeads rules srcHeads
    let mut notes : Array MessageData := #[]
    for j in [0:ms.size] do
      if ms[j]!.isSome then continue
      let t ← instantiateMVars c.tgt[j]!
      let some th := headName? t | continue
      for tp in (targetProcExt.getEntries env th).reverse do
        if cfg.disabled.contains tp.declName then continue
        let res ← attempt do
          let mut srcs := #[]
          for i in [0:c.src.size] do
            unless usedSrc.contains i do
              srcs := srcs.push (← instantiateMVars c.src[i]!)
          match ← withCtx (tp.value { tgt := t, srcs, mem := c.mem }) with
          | .noProgress => return .none
          | .split P imp _ =>
            rewriteTgtAt j (← instantiateMVars P) (← instantiateMVars imp)
            return .applied
        if let .applied := res then return (true, notes)
      for r in rules do
        if r.lhsHead != th || r.kind != .bwd then continue
        unless r.rhsHeads.all (prodSrc.contains ·) do continue
        let res ← attempt do
          let (pf, xs, body) ← instRuleEntry r 2
          let .forallE _ _ (.forallE _ prem concl _) _ := body | return .none
          let P := prem.appFn!
          let H := concl.appFn!
          if P.hasLooseBVars || H.hasLooseBVars then return .none
          let some tEqH ← matchRuleAtom t H r.expr?.isSome | return .none
          let blocked ← dischargeRuleHyps xs (unknowns := true)
          unless blocked.isEmpty do return .blocked blocked
          let P ← withCtx (instantiateMVars P)
          let imp ← withCtx do
            let pf ← instantiateMVars pf
            match tEqH with
            | none => pure pf
            | some eq =>
              let sc ← getSC
              let eq ← instantiateMVars eq
              withLocalDeclD `m sc.memTy fun m =>
                withLocalDeclD `h (mkApp P m) fun hh => do
                  let hT ← castHeap (mkApp2 pf m hh) (some (← mkEqSymm eq)) m
                  mkLambdaFVars #[m, hh] hT
          rewriteTgtAt j P imp
          return .applied
        match res with
        | .applied => return (true, notes)
        | .blocked cs =>
          let msg := MessageData.joinSep cs.toList ", "
          notes := notes.push m!"{r.declName} on {t}: blocked by {msg}"
        | .none => pure ()
      for r in rules do
        if r.lhsHead != th || r.kind != .eqn then continue
        -- an `emp`-valued rule (`a = 0 → Tr a = emp`) needs no source atom
        unless r.rhsHeads.isEmpty || r.rhsHeads.any (prodSrc.contains ·) do continue
        let res ← attempt do
          match ← matchEqnRuleEntry r t (unknowns := true) with
          | .error blocked => return .blocked blocked
          | .ok none => return .none
          | .ok (some (rhs, eq)) =>
            rewriteTgtEqn j rhs eq
            return .applied
        match res with
        | .applied => return (true, notes)
        | .blocked cs =>
          let msg := MessageData.joinSep cs.toList ", "
          notes := notes.push m!"{r.declName} on {t}: blocked by {msg}"
        | .none => pure ()
    return (false, notes)

/-! ## Search loop -/

def diagnose (ms : Array (Option (Nat × AtomMatch))) (fails : Array MatchFailure)
    (notes : Array MessageData := #[]) : GrindContextM MessageData := withCtx do
  let c ← curSearch
  let mut unmatched := #[]
  for j in [0:ms.size] do
    if ms[j]!.isNone then unmatched := unmatched.push (← instantiateMVars c.tgt[j]!)
  let mut lines : Array MessageData := #[]
  for t in unmatched do
    let same := c.src.filter fun s => headName? s == headName? t
    let reasons := fails.filter fun f => f.tgt == t
    let rs := reasons.toList.map fun f => m!"{f.src}: {f.reason}"
    let sameMsg := if same.isEmpty then m!"(no source atom with this head)"
      else MessageData.joinSep (same.toList.map toMessageData) ", "
    let rsMsg := if rs.isEmpty then m!"" else indentD (MessageData.joinSep rs "\n")
    lines := lines.push m!"{t}\n  same-head source atoms: {sameMsg}{rsMsg}"
  let candMsg : MessageData := if notes.isEmpty then m!"" else
    m!"\ncandidates considered:{indentD (MessageData.joinSep notes.toList "\n")}"
  let hintMsg : MessageData ← do
    if (← getEnv).contains `LeanQbe.T.FC.length_take_ite then
      let thms ← Meta.Grind.getHomoTheorems
      let active := thms.thms.foldValues (init := false) fun acc t =>
        acc || t.expr.isConstOf `LeanQbe.T.FC.length_take_ite
      if active then pure m!"" else
        let msg :=
          "\nhint: `open scoped LeanQbe.T.FC` is not active; " ++
          "add `open scoped LeanQbe.T.FC` to enable framecalc's `[grind hom]` rules"
        pure m!"{msg}"
    else pure m!""
  let srcList := MessageData.joinSep (c.src.toList.map toMessageData) "\n"
  let unmatchedMsg := MessageData.joinSep lines.toList "\n"
  addMessageContext <|
    m!"unmatched target atoms:{indentD unmatchedMsg}" ++
    m!"\nsource atoms ({c.hypName}):{indentD srcList}{candMsg}{hintMsg}"

/-- Leftover source atoms that an `emp`-valued equation removes (`a = 0 → Tr a = emp`), when the
goal has no frame to absorb them. -/
def dropEmpSources (ms : Array (Option (Nat × AtomMatch))) : GrindContextM Bool :=
  withTraceNode `framecalc.search (fun
    | .ok true => return m!"dropEmpSources: dropped"
    | .ok false => return m!"dropEmpSources: none"
    | .error _ => return m!"dropEmpSources: failed") do
    let c ← curSearch
    if c.hasFrame then return false
    let used := ms.filterMap (·.map (·.1))
    for i in [0:c.src.size] do
      if used.contains i then continue
      let some sh := headName? (← instantiateMVars c.src[i]!) | continue
      for r in ← allRules do
        unless (r.kind == .eqn || r.kind == .fwd) && r.lhsHead == sh && r.rhsHeads.isEmpty do
          continue
        let k := if r.kind == .eqn then applySrcEqn r i else applySrcFwd r i
        if let .applied ← attempt k then return true
    return false

def runSearchWithInfo : GrindContextM (Array Step × Array Expr × Nat) := do
  pass0
  let maxSteps := (← get).cfg.maxSteps
  for _ in [0:maxSteps] do
    let (ms, fails) ← pass1
    if ms.all Option.isSome then
      if ← dropEmpSources ms then continue
      return ← finishSearchWithInfo ms
    let (p2, notes2) ← pass2 ms
    if p2 then pass0; continue
    let (p3, notes3) ← pass3 ms
    if p3 then pass0; continue
    -- candidate policy: a sole unification with an undecided coupled goal commits, and the goal
    -- becomes residual
    let (ms', _) ← pass1 (allowUndecided := true)
    if ms'.all Option.isSome then
      return ← finishSearchWithInfo ms'
    throwError "framecalc: cannot frame the goal\n{← diagnose ms fails (notes2 ++ notes3)}"
  throwError "framecalc: step budget ({maxSteps}) exhausted"

def runSearch : GrindContextM (Array Step) :=
  return (← runSearchWithInfo).1

end FC
