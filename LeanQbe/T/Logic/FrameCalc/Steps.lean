module

public import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.AC
public meta import Lean.Meta.Sym.SymM

/-!
# `framecalc` step records and pure replay

Defines step traces and the `Sym.SymM` replay combinators used for repack.
Provides `RState`, `Replay`, `Step`, `ArgBridge`, `instRuleMeta`, `instRuleExprMeta`, `Fold`,
`positionalReplay`, `ruleFold`, and `finalReplay`.
Builds on `LeanQbe.T.Logic.FrameCalc.AC`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

open Lean Meta

public meta section

/-! ## Steps, trace and replay -/

/-- A heap proof during replay: `canon atoms mem`. -/
structure RState where
  atoms : Array Expr
  pf    : Expr
  mem   : Expr

abbrev Replay := RState → Sym.SymM (Option (RState × Array Expr))

/-- One step record (§3.9). Replaying the trace in reverse is the repack closure;
`replay := none` marks an irreversible step (e.g. an existential opening), where replay stops. -/
structure Step where
  describe : MessageData
  replay   : Option Replay := none

instance : Inhabited Step := ⟨{ describe := MessageData.ofFormat "" }⟩

structure ArgBridge where
  idx    : Nat
  srcArg : Expr
  tgtArg : Expr
  eq     : Expr
  deriving Inhabited

/-- A refold for repack: given the current atoms produced by the step, the source atom they fold
back into, a proof `∀ m, canon atoms m → atom m`, and the hypotheses the proof still needs, as
metavariables. The session discharges them (`dischargeRuleHyps`); if one cannot be proved, the
step cannot replay. -/
abbrev Fold := Array Expr → Sym.SymM (Option (Expr × Expr × Array Expr))

end

meta section

private structure SEnv where
  sCtx   : Meta.Sym.Context
  sSt    : IO.Ref Meta.Sym.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev StepS := ReaderT SEnv BaseIO

@[noinline] private def withSEnv {α : Type} (k : StepS α) : Sym.SymM α :=
  fun sCtx sSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { sCtx, sSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def catchSym {α : Type} (d : α) (k : Sym.SymM α) :
    StepS α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.sCtx e.sSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchMeta {α : Type} (d : α) (k : MetaM α) :
    StepS α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline] private def failMeta {α : Type} (msg : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def instS (e : Expr) : StepS Expr := fun ev => do
  if (← ev.errRef.get).isSome || !e.hasMVar then return e
  let s ← ev.mSt.get
  let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
  ev.mSt.set { s with mctx := mctx' }
  return e'

@[noinline] private def isAssignedS (id : MVarId) : StepS Bool := fun ev =>
  return ((← ev.mSt.get).mctx.getExprAssignmentCore? id).isSome

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

@[noinline] private def addTraceCore (cls : Name) (msg : String) : CoreM Unit :=
  addTrace cls (MessageData.ofFormat msg)

@[noinline] private def traceRepackS (msg : String) : StepS Unit := fun ev => do
  if (← ev.errRef.get).isSome then return ()
  let enabled ← match ← (isTracingCore `framecalc.repack ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  if enabled then
    let _ ← (addTraceCore `framecalc.repack msg ev.cCtx ev.cSt).toBaseIO

private def pushRange (off : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => pushRange off rem (i + 1) (acc.push (i + off))

private def permuteExprArr (arr : Array Expr) (perm : Array Nat) :
    Nat → Nat → Array Expr → Array Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => permuteExprArr arr perm rem (i + 1) (acc.push arr[perm[i]!]!)

private def invertPermLoop (order : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, inv => inv
  | rem + 1, j, inv => invertPermLoop order rem (j + 1) (inv.set! order[j]! j)

private def hasLeadingForalls : Nat → Expr → Bool
  | 0, _ => true
  | k + 1, .forallE _ _ b _ => hasLeadingForalls k b
  | _ + 1, _ => false

/-- Expose `k` leading `∀` binders of `e` using reducible reduction (`whnfR`) so nested `abbrev`
aliases like `∀ m, FwdImp a x m` expose every retained binder. -/
private def exposeForallsR : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | k + 1, e => do
    if hasLeadingForalls (k + 1) e then return e
    let e ← if e.isForall then pure e else whnfR e
    let .forallE n d b bi := e | return e
    withLocalDecl n bi d fun x => do
      let b' ← exposeForallsR k (b.instantiate1 x)
      mkForallFVars #[x] b'

private def instRuleTelescope (fn ty : Expr) (drop : Nat) :
    MetaM (Expr × Array Expr × Expr) := do
  let ty ← instMeta ty
  let (xs, _, body) ←
    if drop == 0 then forallMetaTelescopeReducing ty
    else
      let n ← forallTelescopeReducing ty fun xs _ => pure xs.size
      if n ≤ drop then
        let body ← exposeForallsR drop ty
        pure (#[], #[], body)
      else
        let (xs, bis, b) ← forallMetaTelescopeReducing ty (some (n - drop))
        let body ← exposeForallsR drop b
        pure (xs, bis, body)
  return (mkAppN fn xs, xs, body)

private def instRuleMetaGo (declName : Name) (drop : Nat) : MetaM (Expr × Array Expr × Expr) := do
  let some info := (← getEnv).find? declName
    | failMeta ("FC.instRuleMeta: unknown constant " ++ toString declName)
  let us ← mkFreshLevelMVarsFor info
  instRuleTelescope (mkConst declName us) (info.type.instantiateLevelParams info.levelParams us)
    drop

private def instRuleExprMetaGo (e : Expr) (drop : Nat) : MetaM (Expr × Array Expr × Expr) := do
  instRuleTelescope e (← inferType e) drop

private def unifyAtomsLoop (pat outs : Array Expr) : Nat → Nat → StepS Bool
  | 0, _ => pure true
  | rem + 1, i => do
    if ← catchMeta false (withReducible (isDefEq pat[i]! outs[i]!)) then
      unifyAtomsLoop pat outs rem (i + 1)
    else pure false

private def collectOpenPropHypsLoop (xs : Array Expr) :
    Nat → Nat → Array Expr → StepS (Option (Array Expr))
  | 0, _, hyps => pure (some hyps)
  | rem + 1, i, hyps => do
    let x := xs[i]!
    let id := x.mvarId!
    if ← isAssignedS id then
      collectOpenPropHypsLoop xs rem (i + 1) hyps
    else
      let ok ← catchMeta false do
        let xty ← instMeta (← id.getType)
        -- keep type annotations (`autoParam`, `FC.Later`) so `dischargeRuleHyps` handles them
        isProp xty.consumeTypeAnnotations
      if !ok then return none
      collectOpenPropHypsLoop xs rem (i + 1) (hyps.push x)

private def ensureCanonTypeS (pf : Expr) (sc : SepCtx) (atoms : Array Expr) (mem : Expr) :
    StepS Expr := do
  let expTy := mkApp (sc.canon atoms) mem
  catchMeta pf do
    if (← inferType pf) == expTy then pure pf else mkExpectedTypeHint pf expTy

private def positionalReplayS (sc : SepCtx) (p k : Nat) (fold : Fold) (rs : RState) :
    StepS (Option (RState × Array Expr)) := do
  let L := rs.atoms
  if p + k > L.size then return none
  let outs := L.extract p (p + k)
  let some (atom, imp, hyps) ← catchSym none (fold outs) | return none
  let others := L.extract 0 p ++ L.extract (p + k) L.size
  let order := pushRange (p + k) (L.size - p - k) 0
    (pushRange 0 p 0 (pushRange p k 0 (Array.mkEmpty L.size)))
  let hperm ← catchSym none (sc.permute L order)
  let pf0 ← catchMeta rs.pf (castHeap rs.pf hperm rs.mem)
  let (pf1, L1) ←
    if others.isEmpty then
      pure (mkApp2 imp rs.mem pf0, #[atom])
    else do
      let hsplit ← catchSym none (do pSymm (← sc.appendCanon outs others))
      let pfa ← catchMeta pf0 (castHeap pf0 hsplit rs.mem)
      let pf ← catchMeta pfa (mkAppM ``LeanQbe.T.FC.sep_imp_l #[imp, pfa])
      let (L1, h) ← catchSym (#[], none) (sc.toCanon (sc.mkSep atom (sc.canon others)))
      let pf' ← catchMeta pf (castHeap pf h rs.mem)
      pure (pf', L1)
  let back := pushRange (p + 1) (L1.size - p - 1) 0
    ((pushRange 1 p 0 (Array.mkEmpty L1.size)).push 0)
  let hback ← catchSym none (sc.permute L1 back)
  let L2 := permuteExprArr L1 back back.size 0 (Array.mkEmpty back.size)
  let pf ← catchMeta pf1 (castHeap pf1 hback rs.mem)
  let pf ← ensureCanonTypeS pf sc L2 rs.mem
  return some ({ rs with atoms := L2, pf }, hyps)

private def ruleFoldS (sc : SepCtx) (declName : Name) (isEqn : Bool) (expr? : Option Expr)
    (outs : Array Expr) : StepS (Option (Expr × Expr × Array Expr)) := do
  let drop := if isEqn then 0 else 2
  let (pf0, xs, body) ← catchMeta (default, #[], default) <|
    match expr? with
    | some e => instRuleExprMetaGo e drop
    | none => instRuleMetaGo declName drop
  let some (patExpr, resExpr) :=
    if isEqn then
      match body.eq? with
      | some (_, lhs, rhs) => some (rhs, lhs)
      | none => none
    else
      match body with
      | .forallE _ _ (.forallE _ prem concl _) _ =>
        let Q := prem.appFn!
        let H := concl.appFn!
        if Q.hasLooseBVars || H.hasLooseBVars then none else some (Q, H)
      | _ => none
    | return none
  let (pat, hPat) ← catchSym (#[], none) (sc.toCanon patExpr)
  unless pat.size == outs.size do return none
  unless ← unifyAtomsLoop pat outs pat.size 0 do return none
  let some hyps ← collectOpenPropHypsLoop xs xs.size 0 #[] | return none
  let pf ← instS pf0
  let atom ← instS resExpr
  let imp ← catchMeta default do
    withLocalDeclD `m sc.memTy fun m =>
      withLocalDeclD `h (mkApp (sc.canon outs) m) fun hh => do
        if isEqn then
          let h ← pTrans (← pSymm hPat) (some (← mkEqSymm pf))
          mkLambdaFVars #[m, hh] (← castHeap hh h m)
        else
          let hQ ← castHeap hh (← pSymm hPat) m
          mkLambdaFVars #[m, hh] (mkApp2 pf m hQ)
  return some (atom, imp, hyps)

private def positionalEqReplay1S (sc : SepCtx) (p : Nat) (declName : Name)
    (expr? : Option Expr) (rs : RState) : StepS (Option (RState × Array Expr)) := do
  let L := rs.atoms
  if p + 1 > L.size then return none
  let out := L[p]!
  let (pf0, xs, body) ← catchMeta (default, #[], default) <|
    match expr? with
    | some e => instRuleExprMetaGo e 0
    | none => instRuleMetaGo declName 0
  let some (_, lhs, rhs) := body.eq? | return none
  let (pat, hPat) ← catchSym (#[], none) (sc.toCanon rhs)
  unless pat.size == 1 do return none
  unless ← catchMeta false (withReducible (isDefEq pat[0]! out)) do return none
  let some hyps ← collectOpenPropHypsLoop xs xs.size 0 #[] | return none
  let pf ← instS pf0
  let atom ← instS lhs
  let hEq ← catchMeta none do pTrans (← pSymm hPat) (some (← mkEqSymm pf))
  let L2 := L.set! p atom
  let hs := (Array.replicate L.size (none : Pf)).set! p hEq
  let hCongr ← catchSym none (sc.atomsCongr L L2 hs)
  let pf' ← catchMeta rs.pf (castHeap rs.pf hCongr rs.mem)
  return some ({ rs with atoms := L2, pf := pf' }, hyps)

private def undoOneAtomBridges (bs : Array ArgBridge) :
    Nat → Nat → Expr → Pf → StepS (Expr × Pf)
  | 0, _, a, h => pure (a, h)
  | rem + 1, i, a, h => do
    let b := bs[i]!
    let args := a.getAppArgs
    if hlt : b.idx < args.size then
      if args[b.idx] == b.tgtArg then
        let fn := a.getAppFn
        let h' ← catchMeta h do
          let ty ← inferType b.tgtArg
          let motive := Expr.lam `x ty (mkAppN fn (args.set b.idx (.bvar 0))) .default
          let step ← mkCongrArg motive (← mkEqSymm b.eq)
          pTrans h (some step)
        undoOneAtomBridges bs rem (i + 1) (mkAppN fn (args.set b.idx b.srcArg)) h'
      else
        undoOneAtomBridges bs rem (i + 1) a h
    else
      undoOneAtomBridges bs rem (i + 1) a h

private def undoBridgesLoop (bridges : Array (Nat × Array ArgBridge)) :
    Nat → Nat → Array Expr → Array Pf → StepS (Array Expr × Array Pf)
  | 0, _, L, hs => pure (L, hs)
  | rem + 1, i, L, hs => do
    let (j, bs) := bridges[i]!
    let (a, h) ← undoOneAtomBridges bs bs.size 0 L[j]! none
    undoBridgesLoop bridges rem (i + 1) (L.set! j a) (hs.set! j h)

private def finalReplayS (sc : SepCtx) (order : Array Nat)
    (bridges : Array (Nat × Array ArgBridge)) (rs : RState) :
    StepS (Option (RState × Array Expr)) := do
  if rs.atoms.size != order.size then
    traceRepackS ("atom count changed (" ++ toString rs.atoms.size ++
      " vs " ++ toString order.size ++ "); stop")
    return none
  let (L, hs) ← undoBridgesLoop bridges bridges.size 0 rs.atoms (Array.replicate rs.atoms.size none)
  let hcong ← catchSym none (sc.atomsCongr rs.atoms L hs)
  let pf ← catchMeta rs.pf (castHeap rs.pf hcong rs.mem)
  let n := order.size
  let inv := invertPermLoop order n 0 (Array.replicate n 0)
  let h ← catchSym none (sc.permute L inv)
  let L' := permuteExprArr L inv inv.size 0 (Array.mkEmpty inv.size)
  let pf ← catchMeta pf (castHeap pf h rs.mem)
  let pf ← ensureCanonTypeS pf sc L' rs.mem
  return some ({ rs with atoms := L', pf }, #[])

end

public meta section

/-- Instantiate a rule constant with fresh metavariables up to (excluding) the last `drop`
binders. -/
def instRuleMeta (declName : Name) (drop : Nat := 0) : MetaM (Expr × Array Expr × Expr) :=
  instRuleMetaGo declName drop

/-- Instantiate a local rule expression `e` with fresh metavariables up to (excluding) the last
`drop` binders. -/
def instRuleExprMeta (e : Expr) (drop : Nat := 0) : MetaM (Expr × Array Expr × Expr) :=
  instRuleExprMetaGo e drop

/-- Replay of a step that replaced the atom at `p` by `k` atoms. -/
def positionalReplay (sc : SepCtx) (p k : Nat) (fold : Fold) : Replay := fun rs =>
  withSEnv (positionalReplayS sc p k fold rs)

/-- Fold for a rule used in reverse: an equation `lhs = rhs` (`isEqn := true`) or a `repack := thm`
theorem `∀ …, Q m → H m` (`isEqn := false`). Unifies the `⋆`-pattern (`rhs` or `Q`) with `outs`
up to reducible unfolding; unassigned proposition arguments become open hypotheses for the
session to discharge, and any other unassigned argument causes the fold to fail. -/
def ruleFold (sc : SepCtx) (declName : Name) (isEqn : Bool) (expr? : Option Expr := none) :
    Fold := fun outs =>
  withSEnv (ruleFoldS sc declName isEqn expr? outs)

/-- In-place replay for a 1-atom equation rule (`k == 1`, e.g. `cell64_eq_bytes`,
`cell_i32_eq_bytes`, `eq_At_eq_bytes`): folds `rs.atoms[p]` directly via `atomsCongr` +
`castHeap` with zero permutations and zero `sep_imp_l`. Falls back to `positionalReplay` for
multi-atom RHS (`k ≠ 1`). -/
def positionalEqReplay (sc : SepCtx) (p k : Nat) (declName : Name)
    (expr? : Option Expr := none) : Replay :=
  if k != 1 then
    positionalReplay sc p k (ruleFold sc declName true expr?)
  else fun rs => withSEnv (positionalEqReplay1S sc p declName expr? rs)

/-- Replay of the final match: post-heap atoms in target order back to source order, undoing the
address bridges of atoms whose bridged arguments are unchanged. -/
def finalReplay (sc : SepCtx) (order : Array Nat) (bridges : Array (Nat × Array ArgBridge)) :
    Replay := fun rs =>
  withSEnv (finalReplayS sc order bridges rs)

end

end FC
