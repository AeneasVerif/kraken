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

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

meta section

@[noinline] private def withCtxMeta {α : Type} (k : MetaM α) : GrindContextM α := do
  let s ← get
  withLCtx s.lctx s.insts k

@[noinline] private def traceSearch {α : Type}
    (header : Except Exception α → GrindContextM MessageData)
    (k : GrindContextM α) : GrindContextM α :=
  withTraceNode `framecalc.search header k

@[noinline] private def throwFc {α : Type} (msg : MessageData) : MetaM α :=
  throwError msg

@[noinline] private def instExpr (e : Expr) : MetaM Expr :=
  instantiateMVars e

@[noinline] private def instExprs (xs : Array Expr) : MetaM (Array Expr) :=
  xs.mapM instantiateMVars

@[noinline] private def natContains (xs : Array Nat) (x : Nat) : Bool :=
  xs.contains x

@[noinline] private def nameContains (xs : Array Name) (x : Name) : Bool :=
  xs.contains x

@[noinline] private def allMatched (ms : Array (Option (Nat × AtomMatch))) : Bool :=
  ms.all Option.isSome

@[noinline] private def exprMsgs (xs : Array Expr) : List MessageData :=
  xs.toList.map toMessageData

@[noinline] private def usedSrcIndices (ms : Array (Option (Nat × AtomMatch))) : Array Nat :=
  ms.filterMap (·.map (·.1))

@[noinline] private def frontOrder (n idx : Nat) : Array Nat :=
  Array.ofFn fun (p : Fin n) =>
    if p.1 == 0 then idx else if p.1 ≤ idx then p.1 - 1 else p.1

@[noinline] private def spliceOrder (i k restSize : Nat) : Array Nat :=
  Array.ofFn fun (p : Fin (i + k + (restSize - i))) =>
    if p.1 < i then p.1 + k else if p.1 < i + k then p.1 - i else p.1

@[noinline] private def fmtBlocked (d : MessageData) (cs : Array MessageData) : MessageData :=
  m!"{d}: blocked by {MessageData.joinSep cs.toList ", "}"

@[noinline] private def mkHeapImp (memTy dom : Expr)
    (body : Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `m memTy fun m =>
    withLocalDeclD `h (mkApp dom m) fun hh => do
      mkLambdaFVars #[m, hh] (← body m hh)

@[noinline] private def addCandStats (n : Nat) : GrindContextM Unit := do
  if n > 0 then
    recordAddrStat fun st => { st with candidates := st.candidates + n }

public def allRules : GrindContextM (Array RuleEntry) := do
  let cfg := (← get).cfg
  let base := (registryExt.getState (← getEnv)).rules
  return (base ++ cfg.extra).filter fun r =>
    r.expr?.isSome || !nameContains cfg.disabled r.declName

/-- Outcome of running a rule or proc on one candidate. -/
inductive Attempt where
  | none
  | blocked (conds : Array MessageData)
  | applied

/-- Instantiate a rule entry (local expression or global constant) in the session's local
context. -/
def instRuleEntry (r : RuleEntry) (drop : Nat := 0) : GrindContextM (Expr × Array Expr × Expr) :=
  match r.expr? with
  | some e => withCtxMeta (instRuleExprMeta e drop)
  | none => withCtxMeta (instRuleMeta r.declName drop)

/-- Match rule pattern `pat` against `atom` at reducible transparency; for local rules (`isLocal`),
fall back to E-graph matching when concrete arguments differ only up to equalities in context.
Returns `some pf` where `pf : Pf` proves `atom = pat` (or `none` if no match). -/
partial def matchRuleAtom (atom pat : Expr) (isLocal : Bool) : GrindContextM (Option Pf) := do
  if ← withCtxMeta (withReducible (isDefEq pat atom)) then
    return some none
  unless isLocal do return none
  let atom ← instExpr atom
  let pat ← instExpr pat
  if !atom.hasExprMVar then
    match ← matchAtom atom pat with
    | .ok am => return some am.pf
    | .error _ => return none
  else if !pat.hasExprMVar then
    match ← matchAtom pat atom with
    | .ok am => return some (← withCtxMeta (pSymm am.pf))
    | .error _ => return none
  else
    let pre? ← withCtxMeta do
      let fa := atom.getAppFn
      let fp := pat.getAppFn
      unless fa.isConst && fp.isConst && fa.constName! == fp.constName! do return none
      let aa := atom.getAppArgs
      let pa := pat.getAppArgs
      unless aa.size == pa.size do return none
      unless ← isDefEq fa fp do return none
      let rec preCheck (i : Nat) : MetaM Bool := do
        if i ≥ aa.size then return true
        let a ← instantiateMVars aa[i]!
        let b ← instantiateMVars pa[i]!
        if !a.hasExprMVar && !b.hasExprMVar && (distinctLits a b || distinctAffine a b) then
          return false
        preCheck (i + 1)
      unless ← preCheck 0 do return none
      return some (fa, aa, pa, ← getFunInfoNArgs fa aa.size)
    let some (fa, aa, pa, info) := pre? | return none
    let rec matchArgs (i : Nat) (lhs : Expr) (pf : Pf) : GrindContextM (Option Pf) := do
      if i ≥ aa.size then return some pf
      let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
      let step ← withCtxMeta do
        let a ← instantiateMVars aa[i]!
        let b ← instantiateMVars pa[i]!
        if a == b then
          return Sum.inl (some (a, ← pf.mapM (mkCongrFun · a)))
        if a.hasExprMVar || b.hasExprMVar || dep || (← isProof a) || (← isType a) then
          unless ← withReducible (isDefEq b a) do return Sum.inl none
          let a' ← instantiateMVars a
          return Sum.inl (some (a', ← pf.mapM (mkCongrFun · a')))
        return Sum.inr (a, b)
      match step with
      | .inl none => return none
      | .inl (some (a', pf')) => matchArgs (i + 1) (mkApp lhs a') pf'
      | .inr (a, b) =>
        let pf'? ← match ← proveArgEq? a b true with
          | some none => withCtxMeta do pure (some (← pf.mapM (mkCongrFun · a)))
          | some (some h) => withCtxMeta do
            return some (some (← mkCongr (← pGet pf lhs) h))
          | none => pure none
        let some pf' := pf'? | return none
        matchArgs (i + 1) (mkApp lhs (← instExpr a)) pf'
    let r ← commitWhenSomeF? (matchArgs 0 fa none)
    if let some pf := r then
      withCtx (checkEq "matchRuleAtom" pf (← instExpr atom) (← instExpr pat))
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
  let (rhs', pf') ← withCtxMeta do
    let pf ← instantiateMVars pf
    let pf' ← match atomEqLhs with
      | some h => mkEqTrans (← instantiateMVars h) pf
      | none => pure pf
    return (← instantiateMVars rhs, pf')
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

end

meta section

/-! ## Source and target transformations -/

/-- Replace source atom `i` by the atoms of `rhs`, given `eq : src[i] = rhs`. -/
def rewriteSrcAt (i : Nat) (eq : Expr) (rhs : Expr) : GrindContextM (Nat × Nat) := do
  let sc ← getSC
  let rhs ← instExpr rhs
  let c ← curSearch
  let L := c.src
  let (L2, h) ← withCtxMeta do
    let L1 := L.set! i rhs
    let hs := (Array.replicate L.size (none : Pf)).set! i (some eq)
    let h1 ← sc.atomsCongr L L1 hs
    let (L2, h2) ← sc.toCanon (sc.canon L1)
    return (L2, ← pTrans h1 h2)
  withCtx (checkEq "rewriteSrcAt" h (sc.canon L) (sc.canon L2))
  let pf ← withCtxMeta (castHeap c.srcPf h c.mem)
  let k := L2.size - (L.size - 1)
  modify fun s => { s with cur? := some { c with src := L2, srcPf := pf } }
  return (i, k)

/-- Apply `hf : ∀ m, src[i] m → …` to source atom `i`, frame-preserving. -/
def forwardSrcAt (i : Nat) (hf : Expr) (origin : MessageData) : GrindContextM (Nat × Nat) := do
  let sc ← getSC
  let c ← curSearch
  let (pf, newHead, rest) ← withCtxMeta do
    let L := c.src
    let hperm ← sc.permute L (frontOrder L.size i)
    let pf0 ← castHeap c.srcPf hperm c.mem
    let rest := L.eraseIdx! i
    let hfTy ← whnfR (← inferType (mkApp hf c.mem))
    let .forallE _ _ concl _ := hfTy | throwFc m!"framecalc: bad forward proof"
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
    let hxTy ← withCtxMeta do instantiateMVars (← inferType hx)
    if hxTy.isAppOfArity ``And 2 then
      let pureP := hxTy.appFn!.appArg!
      let (pl, pr) ← withCtxMeta do pure (← mkAppM ``And.left #[hx], ← mkAppM ``And.right #[hx])
      addFact pureP pl
      pf := pr
    else
      pf := hx
  let c ← curSearch
  let (L3, pf'', k) ← withCtxMeta do
    let pfTy ← instantiateMVars (← inferType pf)
    unless pfTy.isApp && (pfTy.appArg! == c.mem || (← isDefEq pfTy.appArg! c.mem)) do
      throwFc m!"framecalc: forward rule conclusion{indentExpr pfTy}\n\
        is not a heap predicate on{indentExpr c.mem}"
    let pred := pfTy.appFn!
    let (L2, h2) ← sc.toCanon pred
    let pf' ← castHeap pf h2 c.mem
    -- move the new atoms back to position `i`
    let k := L2.size - rest.size
    let order := spliceOrder i k rest.size
    let h3 ← sc.permute L2 order
    let L3 := order.map (L2[·]!)
    return (L3, ← castHeap pf' h3 c.mem, k)
  modify fun s => { s with cur? := some { c with src := L3, srcPf := pf'' } }
  return (i, k)

/-- Replace target atom `j` by the tree `P`, given `imp : ∀ m, P m → tgt[j] m`. -/
def rewriteTgtAt (j : Nat) (P imp : Expr) : GrindContextM Unit := do
  let sc ← getSC
  let c ← curSearch
  let (T', newImp) ← withCtxMeta do
    let T ← instExprs c.tgt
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
  modify fun s => { s with cur? := some { c with tgt := T', tgtImps := c.tgtImps.push newImp } }

/-- Replace target atom `j` by `rhs` using `eq : tgt[j] = rhs`. -/
def rewriteTgtEqn (j : Nat) (rhs eq : Expr) : GrindContextM Unit := do
  let sc ← getSC
  let imp ← withCtxMeta <| mkHeapImp sc.memTy rhs fun m hh => do
    castHeap hh (some (← mkEqSymm eq)) m
  rewriteTgtAt j rhs imp

/-! ## Step recording -/

def pushStep (st : Step) : GrindContextM Unit :=
  modify fun s => { s with cur? := s.cur?.map fun c => { c with steps := c.steps.push st } }

/-- Replace source atom `i` by `rhs` using `eq : src[i] = rhs`, recording a repack step
via `positionalEqReplay` (in-place `atomsCongr` when `k == 1`, `positionalReplay` otherwise). -/
def rewriteSrcEqn (declName : Name) (i : Nat) (rhs eq : Expr) (describe : MessageData)
    (expr? : Option Expr := none) : GrindContextM Nat := do
  let sc ← getSC
  let (p, k) ← rewriteSrcAt i eq rhs
  pushStep { describe, replay := some (positionalEqReplay sc p k declName expr?) }
  return k

/-! ## Pass 0: `norm` rewrites on atoms -/

/-- Normalise one atom `e` by the first matching `@[framecalc norm]` rule (`withReducible`
unification on the LHS). Norm rules do not chain: at most one rule is applied per atom. -/
public def normOneAtom (rules : Array RuleEntry) (e : Expr) :
    GrindContextM (Option (RuleEntry × Expr × Expr)) := withCtxMeta do
  let e ← instantiateMVars e
  let some eh := headName? e | return none
  let rec loop (idx : Nat) : MetaM (Option (RuleEntry × Expr × Expr)) := do
    if idx ≥ rules.size then return none
    let r := rules[idx]!
    if r.lhsHead != eh then return ← loop (idx + 1)
    let res? ← withNewMCtxDepth do
      let (pf, xs, body) ← match r.expr? with
        | some ex => instRuleExprMeta ex
        | none => instRuleMeta r.declName
      let some (_, lhs, rhs) := body.eq? | return none
      unless ← withReducible (isDefEq lhs e) do return none
      unless ← xs.allM (·.mvarId!.isAssigned) do return none
      return some (r, ← instantiateMVars rhs, ← instantiateMVars pf)
    if res?.isSome then return res?
    loop (idx + 1)
  loop 0

/-- Normalise every source atom (recording repack steps) and every target atom. -/
partial def pass0 : GrindContextM Unit :=
  traceSearch
    (fun _ => do
      let n := ((← get).cur?.map (·.steps.size)).getD 0
      return m!"pass 0: {n} step(s)")
    do
      let normRules := (← allRules).filter (·.kind == .norm)
      if normRules.isEmpty then return
      let rec normSrc (i : Nat) : GrindContextM Unit := do
        let src := (← curSearch).src
        if i ≥ src.size then return
        let a := src[i]!
        if let some (r, rhs, eq) ← normOneAtom normRules a then
          let k ← rewriteSrcEqn r.declName i rhs eq m!"norm {a} ↦ {rhs}" r.expr?
          normSrc (i + k)
        else
          normSrc (i + 1)
      let rec normTgt (j : Nat) : GrindContextM Unit := do
        let c ← curSearch
        let nT := if c.hasFrame then c.tgt.size - 1 else c.tgt.size
        if j ≥ nT then return
        let t ← instExpr c.tgt[j]!
        if let some (_, rhs, eq) ← normOneAtom normRules t then
          let oldSize := c.tgt.size
          rewriteTgtEqn j rhs eq
          let k := (← curSearch).tgt.size - (oldSize - 1)
          normTgt (j + k)
        else
          normTgt (j + 1)
      normSrc 0
      normTgt 0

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
    let fp := hash (← instExprs c.src, ← instExprs c.tgt)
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
  let hf ← withCtxMeta do
    let hf ← instantiateMVars pf
    match sEqH with
    | none => pure hf
    | some eq =>
      let eq ← instantiateMVars eq
      let s ← instantiateMVars s
      mkHeapImp sc.memTy s fun m hh => do
        return mkApp2 hf m (← castHeap hh (some eq) m)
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

def pruneCheckCand (d : MessageData) (t : Expr) (k : GrindContextM Attempt) :
    GrindContextM Unit := do
  let st0 ← get
  let b0 : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  let r ← attempt k
  rollbackTo st0 b0
  if let .applied := r then
    recordFalsePrune m!"pass2 pruned {d} for {t} but it applied"

def passTraceHeader (label : String) :
    Except Exception (Bool × Array MessageData) → GrindContextM MessageData
  | .ok (true, _) => return m!"{label}: applied"
  | .ok (false, _) => return m!"{label}: no progress"
  | .error _ => return m!"{label}: failed"

@[noinline] private def tracePass2Match (t : Expr) (src : Array Expr) : MetaM Unit := do
  trace[framecalc.match] "pass 2 for {t}: source heads {src.map headName?}"

structure Pass2Buckets where
  exactProcs       : Array (MessageData × GrindContextM Attempt) := #[]
  exactRules       : Array (MessageData × GrindContextM Attempt) := #[]
  baseProcs        : Array (MessageData × GrindContextM Attempt) := #[]
  baseRules        : Array (MessageData × GrindContextM Attempt) := #[]
  otherStructRules : Array (MessageData × GrindContextM Attempt) := #[]
  otherProcs       : Array (Expr × MessageData × GrindContextM Attempt) := #[]
  otherLeafRules   : Array (MessageData × GrindContextM Attempt) := #[]
  prunedAny        : Bool := false

partial def runCands (cands : Array (MessageData × GrindContextM Attempt)) (idx : Nat)
    (blockedAny : Bool) (notes : Array MessageData) :
    GrindContextM (Bool × Bool × Array MessageData) := do
  if h : idx < cands.size then
    let (d, k) := cands[idx]
    match ← attempt k with
    | .applied => return (true, blockedAny, notes)
    | .blocked cs =>
      runCands cands (idx + 1) true (notes.push (fmtBlocked d cs))
    | .none =>
      runCands cands (idx + 1) blockedAny (notes.push m!"{d}: not applicable")
  else
    return (false, blockedAny, notes)

partial def filterOtherProcs (mayAlign : Expr → Expr → GrindContextM Bool) (t : Expr)
    (procs : Array (Expr × MessageData × GrindContextM Attempt)) (idx : Nat)
    (acc : Array (MessageData × GrindContextM Attempt)) :
    GrindContextM (Array (MessageData × GrindContextM Attempt)) := do
  if h : idx < procs.size then
    let (s, d, k) := procs[idx]
    let acc ← if ← mayAlign s t then pure (acc.push (d, k)) else pure acc
    filterOtherProcs mayAlign t procs (idx + 1) acc
  else
    return acc

/-- Candidate policy: commit to the first applied candidate; blocked candidates are recorded with
their blocking conditions for the failure report. -/
partial def pass2 (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Bool × Array MessageData) :=
  traceSearch (passTraceHeader "pass 2") do
    let c ← curSearch
    let rules ← allRules
    let env ← getEnv
    let disabled := (← get).cfg.disabled
    let opts ← getOptions
    let doPrune := framecalc.addr.prune.get opts
    let doPruneCheck := framecalc.addr.pruneCheck.get opts
    let doCanon := framecalc.canonAddr.get opts
    let usedSrc := usedSrcIndices ms
    let rec collectProcs (i aff : Nat) (s t : Expr)
        (mayOwnRef : IO.Ref (Option Bool))
        (pes : List (KeyedDeclsAttribute.AttributeEntry FrameProc))
        (bkts : Pass2Buckets) (notes : Array MessageData) :
        GrindContextM (Pass2Buckets × Array MessageData) := do
      match pes with
      | [] => return (bkts, notes)
      | pe :: rest =>
        if nameContains disabled pe.declName then
          return ← collectProcs i aff s t mayOwnRef rest bkts notes
        let d := m!"proc {pe.declName} on {s}"
        let k := applyProc pe.value i t
        addCandStats 1
        if aff ≥ 64 then
          collectProcs i aff s t mayOwnRef rest
            { bkts with exactProcs := bkts.exactProcs.push (d, k) } notes
        else if aff ≥ 8 then
          collectProcs i aff s t mayOwnRef rest
            { bkts with baseProcs := bkts.baseProcs.push (d, k) } notes
        else
          let mayOwn ← match ← mayOwnRef.get with
            | some b => pure b
            | none =>
              if !doPrune then pure true
              else
                let b ← (← addrMayOwnHookRef.get) s t
                mayOwnRef.set (some b)
                pure b
          if mayOwn then
            collectProcs i aff s t mayOwnRef rest
              { bkts with otherProcs := bkts.otherProcs.push (s, d, k) } notes
          else
            recordAddrStat fun st => { st with candidatesPruned := st.candidatesPruned + 1 }
            if doPruneCheck then pruneCheckCand d t k
            collectProcs i aff s t mayOwnRef rest
              { bkts with prunedAny := true } (notes.push m!"{d}: not applicable")
    let rec collectRules (i aff : Nat) (s : Expr) (sh th : Name) (rIdx added : Nat)
        (bkts : Pass2Buckets) : Pass2Buckets × Nat :=
      if rIdx ≥ rules.size then (bkts, added)
      else
        let r := rules[rIdx]!
        if r.lhsHead != sh ||
            !(r.rhsHeads.any fun h => nameContains (reachableHeads rules h) th) then
          collectRules i aff s sh th (rIdx + 1) added bkts
        else
          let k? :=
            if r.kind == .eqn then some (applySrcEqn r i)
            else if r.kind == .fwd then some (applySrcFwd r i)
            else none
          match k? with
          | none => collectRules i aff s sh th (rIdx + 1) added bkts
          | some k =>
            let d := m!"{r.declName} on {s}"
            let bkts :=
              if aff ≥ 64 then { bkts with exactRules := bkts.exactRules.push (d, k) }
              else if aff ≥ 8 then { bkts with baseRules := bkts.baseRules.push (d, k) }
              else if r.rhsHeads.size > 1 then
                { bkts with otherStructRules := bkts.otherStructRules.push (d, k) }
              else { bkts with otherLeafRules := bkts.otherLeafRules.push (d, k) }
            collectRules i aff s sh th (rIdx + 1) (added + 1) bkts
    let rec collectSrcs (scored : Array (Nat × Nat)) (sIdx : Nat) (t : Expr) (th : Name)
        (bkts : Pass2Buckets) (notes : Array MessageData) :
        GrindContextM (Pass2Buckets × Array MessageData) := do
      if sIdx ≥ scored.size then return (bkts, notes)
      let (i, aff) := scored[sIdx]!
      if natContains usedSrc i then
        return ← collectSrcs scored (sIdx + 1) t th bkts notes
      let s := c.src[i]!
      let some sh := headName? s | return ← collectSrcs scored (sIdx + 1) t th bkts notes
      let mayOwnRef ← IO.mkRef (none : Option Bool)
      let pes0 := (frameProcExt.getEntries env sh).reverse
      let pes ← if !pes0.isEmpty then pure pes0 else
        withCtxMeta do
          let sW ← whnfR s
          match headName? sW with
          | some sh' =>
            pure (if sh' == sh then [] else (frameProcExt.getEntries env sh').reverse)
          | none => pure []
      let (bkts, notes) ← collectProcs i aff s t mayOwnRef pes bkts notes
      let (bkts, added) := collectRules i aff s sh th 0 0 bkts
      addCandStats added
      collectSrcs scored (sIdx + 1) t th bkts notes
    let rec loopTargets (j : Nat) (notes : Array MessageData) :
        GrindContextM (Bool × Array MessageData) := do
      if j ≥ ms.size then return (false, notes)
      if ms[j]!.isSome then return ← loopTargets (j + 1) notes
      let t ← instExpr c.tgt[j]!
      let some th := headName? t | return ← loopTargets (j + 1) notes
      tracePass2Match t c.src
      let srcI ← instExprs c.src
      let scored ← byAffinityScoredM srcI t
      let (bkts, notes) ← collectSrcs scored 0 t th {} notes
      let sameBucketCands := bkts.exactProcs ++ bkts.exactRules ++ bkts.baseProcs ++ bkts.baseRules
      let (ok, baseBlocked, notes) ← runCands sameBucketCands 0 false notes
      if ok then return (true, notes)
      let filteredOtherProcs ←
        if doCanon && baseBlocked then
          filterOtherProcs (← addrMayAlignEGraphHookRef.get) t bkts.otherProcs 0 #[]
        else
          pure (bkts.otherProcs.map fun (_, d, k) => (d, k))
      let otherCands := bkts.otherStructRules ++ filteredOtherProcs ++ bkts.otherLeafRules
      let (ok, _, notes) ← runCands otherCands 0 false notes
      if ok then return (true, notes)
      let notes :=
        if sameBucketCands.isEmpty && otherCands.isEmpty && !bkts.prunedAny then
          notes.push m!"no rule or proc applies to a source atom for {t}"
        else notes
      loopTargets (j + 1) notes
    loopTargets 0 #[]

/-! ## Pass 3: backward expansion of target atoms -/

partial def pass3 (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Bool × Array MessageData) :=
  traceSearch (passTraceHeader "pass 3") do
    let c ← curSearch
    let rules ← allRules
    let env ← getEnv
    let disabled := (← get).cfg.disabled
    let usedSrc := usedSrcIndices ms
    let rec collectSrcHeads (i : Nat) (acc : Array Name) : Array Name :=
      if i ≥ c.src.size then acc
      else
        let acc := match if natContains usedSrc i then none else headName? c.src[i]! with
          | some h => acc.push h
          | none => acc
        collectSrcHeads (i + 1) acc
    let prodSrc := producibleHeads rules (collectSrcHeads 0 #[])
    let rec collectUnusedSrcs (i : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
      if i ≥ c.src.size then return acc
      if natContains usedSrc i then return ← collectUnusedSrcs (i + 1) acc
      collectUnusedSrcs (i + 1) (acc.push (← instExpr c.src[i]!))
    let rec tryTProcs (j : Nat) (t : Expr)
        (tps : List (KeyedDeclsAttribute.AttributeEntry TargetProc)) :
        GrindContextM Bool := do
      match tps with
      | [] => return false
      | tp :: rest =>
        if nameContains disabled tp.declName then
          return ← tryTProcs j t rest
        let res ← attempt do
          let srcs ← collectUnusedSrcs 0 #[]
          match ← withCtx (tp.value { tgt := t, srcs, mem := c.mem }) with
          | .noProgress => return .none
          | .split P imp _ =>
            rewriteTgtAt j (← instExpr P) (← instExpr imp)
            return .applied
        if let .applied := res then return true
        tryTProcs j t rest
    let rec tryBwdRules (j : Nat) (t : Expr) (th : Name) (rIdx : Nat)
        (notes : Array MessageData) : GrindContextM (Bool × Array MessageData) := do
      if rIdx ≥ rules.size then return (false, notes)
      let r := rules[rIdx]!
      if r.lhsHead != th || r.kind != .bwd || !(r.rhsHeads.all (nameContains prodSrc ·)) then
        return ← tryBwdRules j t th (rIdx + 1) notes
      let res ← attempt do
        let (pf, xs, body) ← instRuleEntry r 2
        let .forallE _ _ (.forallE _ prem concl _) _ := body | return .none
        let P := prem.appFn!
        let H := concl.appFn!
        if P.hasLooseBVars || H.hasLooseBVars then return .none
        let some tEqH ← matchRuleAtom t H r.expr?.isSome | return .none
        let blocked ← dischargeRuleHyps xs (unknowns := true)
        unless blocked.isEmpty do return .blocked blocked
        let sc ← getSC
        let (P, imp) ← withCtxMeta do
          let P ← instantiateMVars P
          let pf ← instantiateMVars pf
          let imp ← match tEqH with
            | none => pure pf
            | some eq =>
              let eq ← instantiateMVars eq
              mkHeapImp sc.memTy P fun m hh => do
                castHeap (mkApp2 pf m hh) (some (← mkEqSymm eq)) m
          return (P, imp)
        rewriteTgtAt j P imp
        return .applied
      match res with
      | .applied => return (true, notes)
      | .blocked cs =>
        tryBwdRules j t th (rIdx + 1) (notes.push (fmtBlocked m!"{r.declName} on {t}" cs))
      | .none => tryBwdRules j t th (rIdx + 1) notes
    let rec tryEqnRules (j : Nat) (t : Expr) (th : Name) (rIdx : Nat)
        (notes : Array MessageData) : GrindContextM (Bool × Array MessageData) := do
      if rIdx ≥ rules.size then return (false, notes)
      let r := rules[rIdx]!
      -- an `emp`-valued rule (`a = 0 → Tr a = emp`) needs no source atom
      if r.lhsHead != th || r.kind != .eqn ||
          !(r.rhsHeads.isEmpty || r.rhsHeads.any (nameContains prodSrc ·)) then
        return ← tryEqnRules j t th (rIdx + 1) notes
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
        tryEqnRules j t th (rIdx + 1) (notes.push (fmtBlocked m!"{r.declName} on {t}" cs))
      | .none => tryEqnRules j t th (rIdx + 1) notes
    let rec loopTargets (j : Nat) (notes : Array MessageData) :
        GrindContextM (Bool × Array MessageData) := do
      if j ≥ ms.size then return (false, notes)
      if ms[j]!.isSome then return ← loopTargets (j + 1) notes
      let t ← instExpr c.tgt[j]!
      let some th := headName? t | return ← loopTargets (j + 1) notes
      let tps0 := (targetProcExt.getEntries env th).reverse
      let tps ← if !tps0.isEmpty then pure tps0 else
        withCtxMeta do
          let tW ← whnfR t
          match headName? tW with
          | some th' =>
            pure (if th' == th then [] else (targetProcExt.getEntries env th').reverse)
          | none => pure []
      if ← tryTProcs j t tps then
        return (true, notes)
      let (ok, notes) ← tryBwdRules j t th 0 notes
      if ok then return (true, notes)
      let (ok, notes) ← tryEqnRules j t th 0 notes
      if ok then return (true, notes)
      loopTargets (j + 1) notes
    loopTargets 0 #[]

/-! ## Search loop -/

partial def diagnose (ms : Array (Option (Nat × AtomMatch))) (fails : Array MatchFailure)
    (notes : Array MessageData := #[]) : GrindContextM MessageData := do
  let c ← curSearch
  withCtxMeta do
    let rec collectUnmatched (j : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
      if j ≥ ms.size then return acc
      if ms[j]!.isNone then
        return ← collectUnmatched (j + 1) (acc.push (← instExpr c.tgt[j]!))
      collectUnmatched (j + 1) acc
    let unmatched ← collectUnmatched 0 #[]
    let lines := unmatched.map fun t =>
      let same := c.src.filter fun s => headName? s == headName? t
      let reasons := fails.filter fun f => f.tgt == t
      let rs := reasons.toList.map fun f => m!"{f.src}: {f.reason}"
      let sameMsg := if same.isEmpty then m!"(no source atom with this head)"
        else MessageData.joinSep (exprMsgs same) ", "
      let rsMsg := if rs.isEmpty then m!"" else indentD (MessageData.joinSep rs "\n")
      m!"{t}\n  same-head source atoms: {sameMsg}{rsMsg}"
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
    let unmatchedMsg := MessageData.joinSep lines.toList "\n"
    addMessageContext <|
      m!"unmatched target atoms:{indentD unmatchedMsg}" ++
      m!"\nsource atoms ({c.hypName}):{indentD srcList}{candMsg}{hintMsg}"

/-- Leftover source atoms that an `emp`-valued equation removes (`a = 0 → Tr a = emp`), when the
goal has no frame to absorb them. -/
partial def dropEmpSources (ms : Array (Option (Nat × AtomMatch))) : GrindContextM Bool :=
  traceSearch
    (fun
      | .ok true => return m!"dropEmpSources: dropped"
      | .ok false => return m!"dropEmpSources: none"
      | .error _ => return m!"dropEmpSources: failed")
    do
      let c ← curSearch
      if c.hasFrame then return false
      let used := usedSrcIndices ms
      let rules ← allRules
      let rec tryRules (i : Nat) (sh : Name) (rIdx : Nat) : GrindContextM Bool := do
        if rIdx ≥ rules.size then return false
        let r := rules[rIdx]!
        unless (r.kind == .eqn || r.kind == .fwd) && r.lhsHead == sh && r.rhsHeads.isEmpty do
          return ← tryRules i sh (rIdx + 1)
        let k := if r.kind == .eqn then applySrcEqn r i else applySrcFwd r i
        if let .applied ← attempt k then return true
        tryRules i sh (rIdx + 1)
      let rec trySrcs (i : Nat) : GrindContextM Bool := do
        if i ≥ c.src.size then return false
        if natContains used i then return ← trySrcs (i + 1)
        let some sh := headName? (← instExpr c.src[i]!)
          | return ← trySrcs (i + 1)
        if ← tryRules i sh 0 then return true
        trySrcs (i + 1)
      trySrcs 0

public partial def runSearchWithInfo : GrindContextM (Array Step × Array Expr × Nat) := do
  pass0
  let maxSteps := (← get).cfg.maxSteps
  let rec loop (rem : Nat) : GrindContextM (Array Step × Array Expr × Nat) := do
    if rem == 0 then
      return ← throwFc m!"framecalc: step budget ({maxSteps}) exhausted"
    let (ms, fails) ← pass1
    if allMatched ms then
      if ← dropEmpSources ms then return ← loop (rem - 1)
      return ← finishSearchWithInfo ms
    let (p2, notes2) ← pass2 ms
    if p2 then pass0; return ← loop (rem - 1)
    let (p3, notes3) ← pass3 ms
    if p3 then pass0; return ← loop (rem - 1)
    -- candidate policy: a sole unification with an undecided coupled goal commits, and the goal
    -- becomes residual
    let (ms', _) ← pass1 (allowUndecided := true)
    if allMatched ms' then
      return ← finishSearchWithInfo ms'
    let diag ← diagnose ms fails (notes2 ++ notes3)
    throwFc m!"framecalc: cannot frame the goal\n{diag}"
  loop maxSteps

public def runSearch : GrindContextM (Array Step) :=
  return (← runSearchWithInfo).1

end

end FC
