module

public import LeanQbe.T.Logic.FrameCalc.Session
public meta import LeanQbe.T.Logic.FrameCalc.Session

/-!
# `framecalc` atom matching, coupling and cancellation

Matches source and target atoms via syntactic filters and the E-graph, checks coupled pure
goals, cancels matched pairs, and closes a spatial goal. Provides `AtomMatch`, `MatchFailure`,
`distinctLits`, `distinctAffine`, `matchAtom`, `coupling`, `matchCoupled`, `affinity`,
`byAffinity`, `pass1`, and `finishSearch`. Builds on `LeanQbe.T.Logic.FrameCalc.Session`.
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

/-- Match source atom `s` against target atom `t` (same head; arguments equal in the E-graph,
unknown positions by unification). Never `rfl` across non-identical atoms (atom opacity). -/
def matchAtom (s t : Expr) (useSolver := true) :
    GrindContextM (Except MatchFailure AtomMatch) := withCtx do
  let s ← instantiateMVars s
  let t ← instantiateMVars t
  if s == t then return .ok {pf := none}
  let fs := s.getAppFn
  let ft := t.getAppFn
  unless fs.isConst && ft.isConst && fs.constName! == ft.constName! do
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
        unless ← withReducible (isDefEq a b) do
          trace[framecalc.match] "arg {i}: {a} vs {b} not unifiable"
          return none
        if let some h := pf then pf := some (← mkCongrFun h a)
      else
        match ← proveArgEq? a b useSolver with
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
  | none => return .error ⟨s, t, m!"arguments not provably equal"⟩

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
    let ok := (← discharge? ty).isSome
    trace[framecalc.match] "coupled side goal {ty}: {ok}"
    if ok then continue
    if (← solverProve? (mkNot ty)).isSome then return .refuted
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

/-- How many non-type arguments a source atom shares syntactically with a target atom (the
address, typically). Candidates are tried in decreasing affinity, so an exact match (`cell pb` for
an access at `pb`) comes before carving attempts on unrelated atoms (`cell pa`, which can only
fail, slowly, in the solvers). -/
def affinity (s t : Expr) : Nat :=
  let ta := t.getAppArgs
  (s.getAppArgs.filter fun a => !a.isMVar && !a.isSort && ta.contains a).size

/-- Indices of `src` in decreasing affinity to `t` (stable). -/
def byAffinity (src : Array Expr) (t : Expr) : Array Nat :=
  let idx := (List.range src.size).toArray
  idx.qsort fun i j =>
    let ai := affinity src[i]! t
    let aj := affinity src[j]! t
    ai > aj || (ai == aj && i < j)

/-- Number of top-level arguments of `t` that still contain an unknown metavariable. -/
def unknownArgCount (t : Expr) : Nat :=
  (t.getAppArgs.filter (·.hasExprMVar)).size

/-- A target atom is anchored if it is ground or has at least one non-type argument free of
metavariables (so matching it is pinned by a known argument rather than a blind guess). -/
def isAnchored (t : Expr) : MetaM Bool := do
  if !t.hasExprMVar then return true
  t.getAppArgs.anyM fun a => return !a.hasExprMVar && !(← isType a)

/-- Order target indices `js` by increasing `unknownArgCount` (stable). -/
private def orderByUnknowns (tgt : Array Expr) (js : Array Nat) : MetaM (Array Nat) := do
  let mut counts : Array (Nat × Nat) := #[]
  for j in js do
    counts := counts.push (j, unknownArgCount (← instantiateMVars tgt[j]!))
  return (counts.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 < b.1)).map (·.1)

/-- Try identical atom matches on `order` (no E-graph or solver queries). -/
private def matchIdentical (c : Search) (srcI : Array Expr) (order : Array Nat) (used : Array Bool)
    (res : Array (Option (Nat × AtomMatch))) :
    MetaM (Bool × Array Bool × Array (Option (Nat × AtomMatch))) := do
  let mut any := false
  let mut used := used
  let mut res := res
  for j in order do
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
    if res[j]!.isSome then continue
    let t ← instantiateMVars c.tgt[j]!
    let hadMVar := t.hasExprMVar
    for i in byAffinity srcI t do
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
    while true do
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

def finishSearch (ms : Array (Option (Nat × AtomMatch))) : GrindContextM (Array Step) :=
  withTraceNode `framecalc.search (fun
    | .ok steps => return m!"finishSearch: {steps.size} step(s)"
    | .error _ => return m!"finishSearch: failed") do
    let sc ← getSC
    let c ← curSearch
    withCtx do
      let σ := ms.map fun m => m.get!.1
      let rest := ((List.range c.src.size).filter (fun i => !σ.contains i)).toArray
      let order := σ ++ rest
      let hperm ← sc.permute c.src order
      let matchedSrc := σ.map (c.src[·]!)
      let restAtoms := rest.map (c.src[·]!)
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
      modify fun s => { s with cur? := none }
      checkStandIns (assign := false)
      return steps

end FC
