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

public meta section

namespace FC

open Lean Meta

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

instance : Inhabited Step := ⟨{ describe := m!"" }⟩

structure ArgBridge where
  idx    : Nat
  srcArg : Expr
  tgtArg : Expr
  eq     : Expr
  deriving Inhabited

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
  let ty ← instantiateMVars ty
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

/-- Instantiate a rule constant with fresh metavariables up to (excluding) the last `drop`
binders. -/
def instRuleMeta (declName : Name) (drop : Nat := 0) : MetaM (Expr × Array Expr × Expr) := do
  let info ← getConstInfo declName
  let us ← mkFreshLevelMVarsFor info
  instRuleTelescope (mkConst declName us) (info.type.instantiateLevelParams info.levelParams us)
    drop

/-- Instantiate a local rule expression `e` with fresh metavariables up to (excluding) the last
`drop` binders. -/
def instRuleExprMeta (e : Expr) (drop : Nat := 0) : MetaM (Expr × Array Expr × Expr) := do
  instRuleTelescope e (← inferType e) drop

/-- A refold for repack: given the current atoms produced by the step, the source atom they fold
back into, a proof `∀ m, canon atoms m → atom m`, and the hypotheses the proof still needs, as
metavariables. The session discharges them (`dischargeRuleHyps`); if one cannot be proved, the
step cannot replay. -/
abbrev Fold := Array Expr → Sym.SymM (Option (Expr × Expr × Array Expr))

/-- Replay of a step that replaced the atom at `p` by `k` atoms. -/
def positionalReplay (sc : SepCtx) (p k : Nat) (fold : Fold) : Replay := fun rs => do
  if p + k > rs.atoms.size then return none
  let L := rs.atoms
  let outs := L.extract p (p + k)
  let some (atom, imp, hyps) ← fold outs | return none
  let others := L.extract 0 p ++ L.extract (p + k) L.size
  -- bring the k atoms to the front
  let order := (List.range k).toArray.map (· + p) ++ (List.range p).toArray ++
    ((List.range (L.size - p - k)).toArray.map (· + p + k))
  let hperm ← sc.permute L order
  let pf0 ← castHeap rs.pf hperm rs.mem
  let (pf1, L1) ← if others.isEmpty then
      pure (mkApp2 imp rs.mem pf0, #[atom])
    else do
      -- canon (outs ++ others) = canon outs ⋆ canon others
      let hsplit ← pSymm (← sc.appendCanon outs others)
      let pfa ← castHeap pf0 hsplit rs.mem
      let pf ← mkAppM ``LeanQbe.T.FC.sep_imp_l #[imp, pfa]
      let (L1, h) ← sc.toCanon (sc.mkSep atom (sc.canon others))
      pure (← castHeap pf h rs.mem, L1)
  -- move the folded atom back to position p
  let back := (List.range p).toArray.map (· + 1) ++ #[0] ++
    (List.range (L1.size - p - 1)).toArray.map (· + p + 1)
  let hback ← sc.permute L1 back
  let L2 := back.map (L1[·]!)
  let pf ← castHeap pf1 hback rs.mem
  let expTy := mkApp (sc.canon L2) rs.mem
  let pf ← if (← inferType pf) == expTy then pure pf else mkExpectedTypeHint pf expTy
  return some ({ rs with atoms := L2, pf }, hyps)

/-- Fold for a rule used in reverse: an equation `lhs = rhs` (`isEqn := true`) or a `repack := thm`
theorem `∀ …, Q m → H m` (`isEqn := false`). Unifies the `⋆`-pattern (`rhs` or `Q`) with `outs`
up to reducible unfolding; unassigned proposition arguments become open hypotheses for the
session to discharge, and any other unassigned argument causes the fold to fail. -/
def ruleFold (sc : SepCtx) (declName : Name) (isEqn : Bool) (expr? : Option Expr := none) :
    Fold := fun outs => do
  let drop := if isEqn then 0 else 2
  let (pf0, xs, body) ← match expr? with
    | some e => instRuleExprMeta e drop
    | none => instRuleMeta declName drop
  let (patExpr, resExpr) ←
    if isEqn then
      let some (_, lhs, rhs) := body.eq? | return none
      pure (rhs, lhs)
    else
      let .forallE _ _ (.forallE _ prem concl _) _ := body | return none
      let Q := prem.appFn!
      let H := concl.appFn!
      if Q.hasLooseBVars || H.hasLooseBVars then return none
      pure (Q, H)
  let (pat, hPat) ← sc.toCanon patExpr
  unless pat.size == outs.size do return none
  for (a, b) in pat.zip outs do
    unless ← withReducible (isDefEq a b) do return none
  let mut hyps := #[]
  for x in xs do
    let id := x.mvarId!
    unless ← id.isAssigned do
      let xty ← instantiateMVars (← id.getType)
      -- keep type annotations (`autoParam`, `FC.Later`) so `dischargeRuleHyps` handles them
      unless ← isProp xty.consumeTypeAnnotations do return none
      hyps := hyps.push x
  let pf ← instantiateMVars pf0
  let atom ← instantiateMVars resExpr
  let imp ← withLocalDeclD `m sc.memTy fun m => do
    withLocalDeclD `h (mkApp (sc.canon outs) m) fun hh => do
      if isEqn then
        -- canon outs = rhs = lhs
        let h ← pTrans (← pSymm hPat) (some (← mkEqSymm pf))
        mkLambdaFVars #[m, hh] (← castHeap hh h m)
      else
        let hQ ← castHeap hh (← pSymm hPat) m
        mkLambdaFVars #[m, hh] (mkApp2 pf m hQ)
  return some (atom, imp, hyps)

/-- In-place replay for a 1-atom equation rule (`k == 1`, e.g. `cell64_eq_bytes`,
`cell_i32_eq_bytes`, `eq_At_eq_bytes`): folds `rs.atoms[p]` directly via `atomsCongr` +
`castHeap` with zero permutations and zero `sep_imp_l`. Falls back to `positionalReplay` for
multi-atom RHS (`k ≠ 1`). -/
def positionalEqReplay (sc : SepCtx) (p k : Nat) (declName : Name)
    (expr? : Option Expr := none) : Replay :=
  if k != 1 then
    positionalReplay sc p k (ruleFold sc declName true expr?)
  else fun rs => do
    if p + 1 > rs.atoms.size then return none
    let out := rs.atoms[p]!
    let (pf0, xs, body) ← match expr? with
      | some e => instRuleExprMeta e 0
      | none => instRuleMeta declName 0
    let some (_, lhs, rhs) := body.eq? | return none
    let (pat, hPat) ← sc.toCanon rhs
    unless pat.size == 1 do return none
    unless ← withReducible (isDefEq pat[0]! out) do return none
    let mut hyps := #[]
    for x in xs do
      let id := x.mvarId!
      unless ← id.isAssigned do
        let xty ← instantiateMVars (← id.getType)
        unless ← isProp xty.consumeTypeAnnotations do return none
        hyps := hyps.push x
    let pf ← instantiateMVars pf0
    let atom ← instantiateMVars lhs
    let hEq ← pTrans (← pSymm hPat) (some (← mkEqSymm pf))
    let L := rs.atoms
    let L2 := L.set! p atom
    let hs := (Array.replicate L.size (none : Pf)).set! p hEq
    let hCongr ← sc.atomsCongr L L2 hs
    let pf' ← castHeap rs.pf hCongr rs.mem
    return some ({ rs with atoms := L2, pf := pf' }, hyps)

/-- Replay of the final match: post-heap atoms in target order back to source order, undoing the
address bridges of atoms whose bridged arguments are unchanged. -/
def finalReplay (sc : SepCtx) (order : Array Nat) (bridges : Array (Nat × Array ArgBridge)) :
    Replay := fun rs => do
  if rs.atoms.size != order.size then
    trace[framecalc.repack] "atom count changed ({rs.atoms.size} vs {order.size}); stop"
    return none
  -- undo bridges on the first atoms (target positions)
  let mut L := rs.atoms
  let mut hs : Array Pf := Array.replicate L.size none
  for (j, bs) in bridges do
    let mut a := L[j]!
    let mut h : Pf := none
    for b in bs do
      let args := a.getAppArgs
      if hlt : b.idx < args.size then
        if args[b.idx] == b.tgtArg then
          let fn := a.getAppFn
          let ty ← inferType b.tgtArg
          let motive := Expr.lam `x ty (mkAppN fn (args.set b.idx (.bvar 0))) .default
          let step ← mkCongrArg motive (← mkEqSymm b.eq)
          h ← pTrans h (some step)
          a := mkAppN fn (args.set b.idx b.srcArg)
    L := L.set! j a
    hs := hs.set! j h
  let hcong ← sc.atomsCongr rs.atoms L hs
  let pf ← castHeap rs.pf hcong rs.mem
  -- inverse permutation: position j holds source atom order[j]
  let n := order.size
  let mut inv := Array.replicate n 0
  for j in [0:n] do inv := inv.set! order[j]! j
  let h ← sc.permute L inv
  let L' := inv.map (L[·]!)
  let pf ← castHeap pf h rs.mem
  let expTy := mkApp (sc.canon L') rs.mem
  let pf ← if (← inferType pf) == expTy then pure pf else mkExpectedTypeHint pf expTy
  return some ({ rs with atoms := L', pf }, #[])

end FC
