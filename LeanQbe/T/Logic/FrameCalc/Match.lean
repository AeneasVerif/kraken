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

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Matching atoms through the E-graph -/

structure AtomMatch where
  pf      : Pf
  bridges : Array ArgBridge := #[]
  deriving Inhabited

/-- Why an atom pair failed (for diagnostics). -/
structure MatchFailure where
  src    : Expr
  tgt    : Expr
  reason : MessageData

/-- A natural-number literal behind `OfNat.ofNat` (also nested, `OfNat.ofNat (OfNat.ofNat 8)`),
`BitVec.ofNat w n`, `Nat.cast` (`((n : Nat) : BitVec w)`), or a raw literal. -/
partial def natLit? (e : Expr) : Option Nat :=
  match e.nat? <|> e.rawNatLit? with
  | some n => some n
  | none =>
    if e.isAppOfArity ``BitVec.ofNat 2 then natLit? e.appArg!
    else if e.isAppOfArity ``OfNat.ofNat 3 then natLit? e.appFn!.appArg!
    else if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
      natLit? e.appArg!
    else none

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
partial def affineLit (e : Expr) : Option (Expr × Nat × Nat) :=
  let isAdd := e.isAppOfArity ``HAdd.hAdd 6
  let isSub := e.isAppOfArity ``HSub.hSub 6
  if isAdd || isSub then
    let ty := e.getArg! 0
    if ty.isAppOfArity ``BitVec 1 && e.getArg! 1 == ty && e.getArg! 2 == ty then
      match natLit? ty.appArg!, natLit? e.appArg! with
      | some w, some c =>
        let mod := 2 ^ w
        let step := if isAdd then c % mod else (mod - c % mod) % mod
        let lhs := e.appFn!.appArg!
        match affineLit lhs with
        | some (x, wx, d) => if wx == w then some (x, w, (d + step) % mod) else none
        | none => some (lhs, w, step)
      | _, _ => none
    else none
  else none

/-- Distinct offsets from the same base (`eth + 22` vs `eth + 14 + 7`, `hdr - 2304` vs `hdr - 2296`,
or vs `eth`): a disequality decided by construction, not by a solver query that fails slowly.
Contract: **exact filter only** — returns `true` only when `a ≠ b` holds for all values (rejecting
a candidate match loses a proof; never use heuristic `FC.Addr.decomp` here), and is never used as a
proof. -/
def distinctAffine (a b : Expr) : Bool :=
  let view (e : Expr) : Option (Expr × Option Nat × Nat) :=
    match affineLit e with
    | some (x, w, c) => some (x, some w, c)
    | none => some (e, none, 0)
  match view a, view b with
  | some (x, wa, ca), some (y, wb, cb) =>
    x == y && (wa.isSome || wb.isSome) &&
      (let w := (wa <|> wb).getD 0; ca % 2 ^ w != cb % 2 ^ w)
  | _, _ => false

private def eqConclusionHeads? (ty : Expr) : Option (Expr × Expr) :=
  let rec strip : Expr → Expr
    | .forallE _ _ b _ => strip b
    | .mdata _ b => strip b
    | e => e
  let body := strip ty
  if body.isAppOfArity ``Eq 3 then
    some ((body.getArg! 1).getAppFn, (body.getArg! 2).getAppFn)
  else none

/-- Try proving `s = t` from a local congruence hypothesis `hF : ∀ …, F args' = F args`,
discharging its `Prop` premises via `FC.discharge?`. Zero cost when no local `F … = F …`
hypothesis shares the head of `s` and `t`. -/
def matchExtraFrame? (s t : Expr) : GrindContextM (Option AtomMatch) := withCtx do
  let fs := s.getAppFn
  let ft := t.getAppFn
  let headMatch (fn : Expr) : Bool :=
    if fs.isFVar then fn == fs
    else if let some cn := fs.constName? then fn.isConstOf cn
    else false
  unless headMatch ft do return none
  let tryOrient (dExpr sSide tSide : Expr) (sym : Bool) : GrindContextM (Option Expr) :=
    commitWhenSomeF? do
      let (pf0, xs, body) ← instRuleExprMeta dExpr
      let some (_, lhs, rhs) := body.eq? | return none
      let (patL, patR) := if sym then (rhs, lhs) else (lhs, rhs)
      unless ← withReducible (isDefEq patL sSide) do return none
      unless ← withReducible (isDefEq patR tSide) do return none
      for x in xs do
        let id := x.mvarId!
        if ← id.isAssigned then continue
        let xTy ← instantiateMVars (← id.getType)
        unless ← isProp xTy do return none
        if xTy.hasExprMVar then return none
        let some xPf ← discharge? xTy | return none
        id.assign xPf
      let pf ← instantiateMVars pf0
      if sym then mkEqSymm pf else pure pf
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (lFn, rFn) := eqConclusionHeads? d.type | continue
    unless headMatch lFn && headMatch rFn do continue
    let pf? ← match ← tryOrient d.toExpr s t false with
      | some pf => pure (some pf)
      | none => tryOrient d.toExpr s t true
    if let some pf := pf? then
      checkEq "extraFrame" (some pf) s (← instantiateMVars t)
      return some { pf := some pf, bridges := #[] }
  return none

/-- Match source atom `s` against target atom `t` (same head; arguments equal in the E-graph,
unknown positions by unification). Never `rfl` across non-identical atoms (atom opacity). -/
def matchAtom (s t : Expr) (useSolver := true) :
    GrindContextM (Except MatchFailure AtomMatch) := withCtx do
  let s ← instantiateMVars s
  let t ← instantiateMVars t
  if s == t then return .ok {pf := none}
  let fs := s.getAppFn
  let ft := t.getAppFn
  unless (fs.isConst && ft.isConst && fs.constName! == ft.constName!) ||
      (fs.isFVar && fs == ft) do
    return .error ⟨s, t, m!"different heads"⟩
  let sa := s.getAppArgs
  let ta := t.getAppArgs
  unless sa.size == ta.size do return .error ⟨s, t, m!"different arity"⟩
  unless ← isDefEq fs ft do return .error ⟨s, t, m!"universe mismatch"⟩
  for i in [0:sa.size] do
    let b ← instantiateMVars ta[i]!
    if distinctLits sa[i]! b then
      return .error ⟨s, t, m!"argument {i}: distinct literals"⟩
    if distinctAffine sa[i]! b then
      return .error ⟨s, t, m!"argument {i}: distinct offsets from the same base"⟩
    if framecalc.addr.prune.get (← getOptions) then
      if ← (← addrDistinctHookRef.get) sa[i]! b then
        if framecalc.addr.pruneCheck.get (← getOptions) then
          if (← withSolverCaller .match (proveArgEq? sa[i]! b useSolver)).isSome then
            recordFalsePrune m!"distinct? rejected {sa[i]!} = {b} but proveArgEq? succeeded"
        return .error ⟨s, t, m!"argument {i}: distinct polynomial offsets"⟩
  let info ← getFunInfoNArgs fs sa.size
  let r ← commitWhenSomeF? do
    let mut lhs := fs
    let mut rhs := fs
    let mut pf : Pf := none
    let mut bridges : Array ArgBridge := #[]
    for i in [0:sa.size] do
      let a := sa[i]!
      let b ← instantiateMVars ta[i]!
      let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
      if a == b then
        if let some h := pf then pf := some (← mkCongrFun h a)
      else if b.hasExprMVar || dep || (← isProof a) || (← isType a) then
        let mut ok ← withReducible (isDefEq a b)
        if !ok && b.hasExprMVar && a.isApp && b.isApp &&
            a.appFn! == b.appFn! && a.appFn!.isConst then
          if let .const sName _ := (← whnfR (← inferType a.appArg!)).getAppFn then
            if isRecordStruct (← getEnv) sName then
              ok ← withDefault (isDefEq a.appArg! b.appArg!)
        unless ok do
          trace[framecalc.match] "arg {i}: {a} vs {b} not unifiable"
          return none
        if let some h := pf then pf := some (← mkCongrFun h a)
      else
        match ← withSolverCaller .match (proveArgEq? a b useSolver) with
        | some none => if let some h := pf then pf := some (← mkCongrFun h a)
        | some (some h) =>
          bridges := bridges.push { idx := i, srcArg := a, tgtArg := b, eq := h }
          let hf ← pGet pf lhs
          pf := some (← mkCongr hf h)
        | none =>
          trace[framecalc.match] "arg {i}: {a} = {b} undecided"
          return none
      lhs := mkApp lhs a
      rhs := mkApp rhs b
    return some { pf, bridges : AtomMatch }
  match r with
  | some m =>
    checkEq "matchAtom" m.pf s (← instantiateMVars t)
    return .ok m
  | none =>
    if useSolver then
      if let some m ← matchExtraFrame? s t then
        return .ok m
    return .error ⟨s, t, m!"arguments not provably equal"⟩

/-! ## Pass 1 -/

inductive Coupling where
  | proved | undecided | refuted
  deriving BEq, Inhabited

/-- Coupled pending goals after a unification (§3.4: a pure goal mentioning an unknown is an input,
not an afterthought). Each must be proved by assumption or the solvers (`discharge?`). A refuted
one rejects the unification (`?bs := bs` against `?bs.length = 4` when `bs.length = 16`); an
undecided one defers it to the candidate policy. -/
def coupling (mvs : Array MVarId) : GrindContextM Coupling := do
  let s ← get
  let mut res := Coupling.proved
  for p in s.pures do
    if ← p.isAssigned then continue
    let ty0 := (← p.getDecl).type
    -- check the *uninstantiated* statement: the unification just assigned these unknowns
    unless ty0.hasAnyMVar (mvs.contains ·) do continue
    let ty ← instantiateMVars ty0
    if ty.hasExprMVar then continue
    let ok ← withSolverCaller .match (return (← discharge? ty).isSome)
    trace[framecalc.match] "coupled side goal {ty}: {ok}"
    if ok then continue
    if (← withSolverCaller .match (solverProve? (mkNot ty))).isSome then return .refuted
    res := .undecided
  return res

/-- `matchAtom` plus the coupling check. Restores the state unless the match is accepted. -/
def matchCoupled (s t : Expr) (allowUndecided : Bool) (useSolver := true) :
    GrindContextM (Except MatchFailure AtomMatch) := do
  let st ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  let mvs := (← getMVarsNoDelayed t).filter st.unknowns.contains
  let r ← matchAtom s t useSolver
  match r with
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
partial def addrBase (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.setWidth 3 then
    addrBase e.appArg!
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    let t := e.appArg!
    let t := if t.isAppOfArity ``HShiftRight.hShiftRight 6 && natLit? t.appArg! == some 0 then
      t.appFn!.appArg! else t
    if t.isAppOfArity ``BitVec.toNat 2 then addrBase t.appArg! else e
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    match intBase? e.appArg! with
    | some x => addrBase x
    | none => e
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    addrBase e.appFn!.appArg!
  else e
where
  intBase? (t : Expr) : Option Expr :=
    if t.isAppOfArity ``BitVec.toInt 2 then some t.appArg!
    else if t.isAppOfArity ``HAdd.hAdd 6 || t.isAppOfArity ``HSub.hSub 6 then
      intBase? t.appFn!.appArg!
    else none

/-- Normalised exact key for an FVar-bearing argument: `(base, constOffset)` via `affineLit`
(so `ps + BitVec.ofNat 64 8` matches `ps + 8#64`, and `ps + 0#64` matches `ps`). -/
private def exactAddrKey? (e : Expr) : Option (Expr × Nat) :=
  if !e.hasFVar || e.isMVar || e.isSort then none
  else match affineLit e with
    | some (x, _, c) => if x.hasFVar then some (x, c) else none
    | none => some (e, 0)

private def affinityWith (ta : Array Expr) (tKeys : Array (Expr × Nat)) (tBases : Array Expr)
    (s : Expr) : Nat :=
  s.getAppArgs.foldl (init := 0) fun acc a =>
    if a.isMVar || a.isSort then acc
    else if ta.contains a then acc + (if a.hasFVar then 64 else 1)
    else if (exactAddrKey? a).any (tKeys.contains ·) then acc + 64
    else
      let b := addrBase a
      if b.hasFVar && !b.isMVar && !b.isSort && (natLit? b).isNone && tBases.contains b then
        acc + 8
      else acc

private def targetAffinityData (t : Expr) : Array Expr × Array (Expr × Nat) × Array Expr :=
  let ta := t.getAppArgs
  let tKeys := ta.filterMap exactAddrKey?
  let tBases := ta.filterMap fun a =>
    if a.isMVar || a.isSort then none
    else
      let b := addrBase a
      if !b.hasFVar || b.isMVar || b.isSort || (natLit? b).isSome then none else some b
  (ta, tKeys, tBases)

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

/-- `(index, affinity)` pairs of `src` in decreasing affinity to `t` (stable), computing
target keys/bases once and each atom's score once. -/
def byAffinityScored (src : Array Expr) (t : Expr) : Array (Nat × Nat) :=
  let (ta, tKeys, tBases) := targetAffinityData t
  let scored := src.mapIdx fun i s => (i, affinityWith ta tKeys tBases s)
  scored.qsort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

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
  let tKeyBases := tKeys.map (·.1)
  let tInfos ← FastProp.egraphAddrClasses egoal (tBases ++ tKeyBases)
  let mut tBaseRoots : Array Expr := #[]
  let mut tSibBases : Array Expr := #[]
  for i in [0:tBases.size] do
    if let some (r, sibs) := tInfos[i]! then
      if !tBaseRoots.contains r then tBaseRoots := tBaseRoots.push r
      for sib in sibs do
        let sb := addrBase sib
        if sb.hasFVar && !sb.isMVar && !sb.isSort && (natLit? sb).isNone &&
            !tSibBases.contains sb then
          tSibBases := tSibBases.push sb
  if !tSibBases.isEmpty then
    for r? in ← FastProp.egraphRoots egoal tSibBases do
      if let some r := r? then
        if !tBaseRoots.contains r then tBaseRoots := tBaseRoots.push r
  let mut tKeyRoots : Array (Expr × Nat) := #[]
  for i in [0:tKeys.size] do
    if let some (r, _) := tInfos[tBases.size + i]! then
      tKeyRoots := tKeyRoots.push (r, tKeys[i]!.2)
  if tBaseRoots.isEmpty && tKeyRoots.isEmpty then return scored
  let mut sBases : Array Expr := #[]
  for s in src do
    for a in s.getAppArgs do
      if a.isMVar || a.isSort then continue
      if let some (kb, _) := exactAddrKey? a then
        if !sBases.contains kb then sBases := sBases.push kb
      let b := addrBase a
      if b.hasFVar && !b.isMVar && !b.isSort && (natLit? b).isNone && !sBases.contains b then
        sBases := sBases.push b
  if sBases.isEmpty then return scored
  let sInfos ← FastProp.egraphAddrClasses egoal sBases
  let mut sSibBases : Array Expr := #[]
  for info? in sInfos do
    if let some (_, sibs) := info? then
      for sib in sibs do
        let sb := addrBase sib
        if sb.hasFVar && !sb.isMVar && !sb.isSort && (natLit? sb).isNone &&
            !sSibBases.contains sb then
          sSibBases := sSibBases.push sb
  let sSibRoots ← FastProp.egraphRoots egoal sSibBases
  let mut sibRootMap : Std.HashMap Expr Expr := {}
  for i in [0:sSibBases.size] do
    if let some r := sSibRoots[i]! then
      sibRootMap := sibRootMap.insert sSibBases[i]! r
  let mut sRootMap : Std.HashMap Expr (Expr × Bool) := {}
  for i in [0:sBases.size] do
    if let some (r, sibs) := sInfos[i]! then
      let hitBase := tBaseRoots.contains r || sibs.any fun sib =>
        match sibRootMap[addrBase sib]? with
        | some sr => tBaseRoots.contains sr
        | none => false
      sRootMap := sRootMap.insert sBases[i]! (r, hitBase)
  let mut changed := false
  let mut boosted : Array (Nat × Nat) := #[]
  for (idx, baseScore) in scored do
    let s := src[idx]!
    let extra : Nat := s.getAppArgs.foldl (init := 0) fun acc a =>
      if a.isMVar || a.isSort then acc
      else
        let exactHit := match exactAddrKey? a with
          | some (kb, c) =>
            match sRootMap[kb]? with
            | some (r, _) => tKeyRoots.contains (r, c)
            | none => false
          | none => false
        if exactHit then acc + 64
        else
          let b := addrBase a
          match sRootMap[b]? with
          | some (_, true) => acc + 8
          | _ => acc
    if extra > 0 then changed := true
    boosted := boosted.push (idx, baseScore + extra)
  if !changed then return scored
  return boosted.qsort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

/-- E-graph-aware `byAffinity`. -/
def byAffinityM (src : Array Expr) (t : Expr) : GrindContextM (Array Nat) :=
  return (← byAffinityScoredM src t).map (·.1)

/-- Number of top-level arguments of `t` that still contain an unknown metavariable. -/
def unknownArgCount (t : Expr) : Nat :=
  (t.getAppArgs.filter (·.hasExprMVar)).size

/-- A target atom is anchored if it is ground or has at least one non-type argument free of
metavariables (so matching it is pinned by a known argument rather than a blind guess). -/
def isAnchored (t : Expr) : MetaM Bool := do
  if !t.hasExprMVar then return true
  t.getAppArgs.anyM fun a => return !a.hasExprMVar && !(← isType a)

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
private def orderByUnknowns (tgt : Array Expr) (js : Array Nat) : MetaM (Array Nat) := do
  let mut counts : Array (Nat × Nat × Nat) := #[]
  for j in js do
    let t ← instantiateMVars tgt[j]!
    counts := counts.push (j, unknownArgCount t, headKindPriority t)
  return (counts.qsort fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
      (a.2.2 < b.2.2 || (a.2.2 == b.2.2 && a.1 < b.1)))).map (·.1)

/-- Try identical atom matches on `order` (no E-graph or solver queries). -/
private def matchIdentical (c : Search) (srcI : Array Expr) (order : Array Nat) (used : Array Bool)
    (res : Array (Option (Nat × AtomMatch))) :
    MetaM (Bool × Array Bool × Array (Option (Nat × AtomMatch))) := do
  let mut any := false
  let mut used := used
  let mut res := res
  for j in order do
    Core.checkSystem "framecalc.match"
    if res[j]!.isSome then continue
    let t ← instantiateMVars c.tgt[j]!
    for i in [0:srcI.size] do
      if !used[i]! && srcI[i]! == t then
        res := res.set! j (some (i, {pf := none}))
        used := used.set! i true
        any := true
        break
  return (any, used, res)

/-- Try `matchCoupled` on unmatched targets in `order` using `useSolver`.
Returns `(anyMatched, matchedWithMVar, used, res, fails)`. -/
private def matchPass (c : Search) (srcI : Array Expr) (allowUndecided useSolver : Bool)
    (order : Array Nat) (used : Array Bool) (res : Array (Option (Nat × AtomMatch)))
    (fails : Array MatchFailure) :
    GrindContextM
      (Bool × Bool × Array Bool × Array (Option (Nat × AtomMatch)) × Array MatchFailure) := do
  let mut any := false
  let mut anyMVar := false
  let mut used := used
  let mut res := res
  let mut fails := fails
  for j in order do
    Core.checkSystem "framecalc.match"
    if res[j]!.isSome then continue
    let t ← instantiateMVars c.tgt[j]!
    let hadMVar := t.hasExprMVar
    for i in ← byAffinityM srcI t do
      if used[i]! then continue
      if headName? c.src[i]! != headName? t then continue
      match ← matchCoupled c.src[i]! t allowUndecided useSolver with
      | .ok m =>
        res := res.set! j (some (i, m))
        used := used.set! i true
        any := true
        if hadMVar then anyMVar := true
        break
      | .error f =>
        if useSolver && !(fails.any fun f' => f'.src == f.src && f'.tgt == f.tgt) then
          fails := fails.push f
  return (any, anyMVar, used, res, fails)

/-- Cancel target atoms against source atoms. Anchored targets run first (ordered by increasing
unknown count, repeating while matches anchor further targets); unanchored targets run only
speculatively and roll back unless every target matches. -/
def pass1 (allowUndecided := false) :
    GrindContextM (Array (Option (Nat × AtomMatch)) × Array MatchFailure) :=
  withTraceNode `framecalc.search (fun
    | .ok (ms, _) => do
      let matched := ms.foldl (fun (n : Nat) m => if m.isSome then n + 1 else n) 0
      return m!"pass 1{if allowUndecided then " (undecided)" else ""}: {matched}/{ms.size} matched"
    | .error _ => return m!"pass 1: failed") do
    let c ← curSearch
    let nT := if c.hasFrame then c.tgt.size - 1 else c.tgt.size
    let srcI ← c.src.mapM instantiateMVars
    let mut used := Array.replicate c.src.size false
    let mut res : Array (Option (Nat × AtomMatch)) := Array.replicate nT none
    let mut fails := #[]
    -- Phase A: anchored targets (repeating while mvar-bearing matches may anchor further targets)
    let mut phaseAIter := 0
    let maxPhaseAIter := max 64 (nT + 1)
    while phaseAIter < maxPhaseAIter do
      phaseAIter := phaseAIter + 1
      Core.checkSystem "framecalc.match"
      let mut anchored := #[]
      for j in [0:nT] do
        if res[j]!.isSome then continue
        if ← withCtx (isAnchored (← instantiateMVars c.tgt[j]!)) then
          anchored := anchored.push j
      if anchored.isEmpty then break
      let order ← orderByUnknowns c.tgt anchored
      let (_, used1, res1) ← matchIdentical c srcI order used res
      used := used1; res := res1
      let (_, anyMVarE, used2, res2, fails2) ←
        matchPass c srcI allowUndecided false order used res fails
      used := used2; res := res2; fails := fails2
      if anyMVarE then continue
      let (_, anyMVarS, used3, res3, fails3) ←
        matchPass c srcI allowUndecided true order used res fails
      used := used3; res := res3; fails := fails3
      unless anyMVarS do break
    let mut unanchored := #[]
    for j in [0:nT] do
      if res[j]!.isNone then
        if !(← withCtx (isAnchored (← instantiateMVars c.tgt[j]!))) then
          unanchored := unanchored.push j
    if unanchored.isEmpty then return (res, fails)
    -- Phase B: unanchored targets (speculative; rolled back unless every target matches)
    let sA ← get
    let bA : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
    let resA := res
    let orderB ← orderByUnknowns c.tgt unanchored
    let (_, used1, res1) ← matchIdentical c srcI orderB used res
    used := used1; res := res1
    let mut anyMVarB := false
    for useSolver in [false, true] do
      let (_, anyM, used', res', fails') ←
        matchPass c srcI allowUndecided useSolver orderB used res fails
      used := used'; res := res'; fails := fails'
      if anyM then anyMVarB := true
    if !res.all Option.isSome && anyMVarB then
      let mut rem := #[]
      for j in [0:nT] do
        if res[j]!.isNone then rem := rem.push j
      let orderR ← orderByUnknowns c.tgt rem
      for useSolver in [false, true] do
        let (_, _, used', res', fails') ←
          matchPass c srcI allowUndecided useSolver orderR used res fails
        used := used'; res := res'; fails := fails'
    if res.all Option.isSome then return (res, fails)
    rollbackTo sA bA
    return (resA, fails)

/-! ## Finishing one spatial goal -/

def finishSearchWithInfo (ms : Array (Option (Nat × AtomMatch))) :
    GrindContextM (Array Step × Array Expr × Nat) :=
  withTraceNode `framecalc.search (fun
    | .ok (steps, _, _) => return m!"finishSearch: {steps.size} step(s)"
    | .error _ => return m!"finishSearch: failed") do
    let sc ← getSC
    let c ← curSearch
    withCtx do
      let σ := ms.map fun m => m.get!.1
      let rest := ((List.range c.src.size).filter (fun i => !σ.contains i)).toArray
      let order := σ ++ rest
      let hperm ← sc.permute c.src order
      let matchedSrc := σ.map (c.src[·]!)
      let restAtoms ← (rest.map (c.src[·]!)).mapM instantiateMVars
      let hs := ms.map fun m => m.get!.2.pf
      let tgt ← c.tgt.mapM instantiateMVars
      let (eqMid, hatoms) ← if c.hasFrame then do
          let F := tgt.back!
          let Fval := sc.canon restAtoms
          unless ← isUnknown F do throwError "framecalc: frame slot is not an unknown"
          unless ← isDefEq F Fval do throwError "framecalc: cannot assign the frame"
          let srcL := matchedSrc.push Fval
          let hEmp ← if restAtoms.isEmpty && !matchedSrc.isEmpty then do
              let (_, h) ← sc.toCanon (sc.canon srcL)
              pSymm h
            else pure none
          let tgtL ← tgt.mapM instantiateMVars
          let ha ← sc.atomsCongr srcL tgtL (hs.push none)
          pure (hEmp, ha)
        else do
          unless restAtoms.isEmpty do
            let restMsg := MessageData.joinSep (restAtoms.toList.map toMessageData) "\n"
            throwError "framecalc: the goal has no frame, \
              but these source atoms are left over:{indentD restMsg}"
          let ha ← sc.atomsCongr matchedSrc tgt hs
          pure (none, ha)
      let eq ← pTrans hperm (← pTrans eqMid hatoms)
      let tgt ← c.tgt.mapM instantiateMVars
      checkEq "finishSearch" eq (sc.canon c.src) (sc.canon tgt)
      let mut pf ← castHeap c.srcPf eq c.mem
      for imp in c.tgtImps.reverse do
        pf := mkApp imp pf
      pf ← castHeap pf (← pSymm c.tgtTreeEq) c.mem
      let goalTy ← instantiateMVars (← c.goal.getType)
      checkPf "spatial goal" pf goalTy
      c.goal.assign pf
      let bridges := (List.range ms.size).toArray.filterMap fun j =>
        let m := ms[j]!.get!.2
        if m.bridges.isEmpty then none else some (j, m.bridges)
      let fin : Step := { describe := m!"match (order {order})",
                          replay := some (finalReplay sc order bridges) }
      let steps := c.steps.push fin
      let tgtImpsCount := c.tgtImps.size
      modify fun s => { s with cur? := none }
      checkStandIns (assign := false)
      return (steps, if c.hasFrame then restAtoms else #[], tgtImpsCount)

def finishSearch (ms : Array (Option (Nat × AtomMatch))) : GrindContextM (Array Step) :=
  return (← finishSearchWithInfo ms).1

end FC
