module

public import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.AC
public meta import Lean.Meta.Sym.SymM

/-!
# `framecalc` step records and pure replay

Defines step traces and the `Sym.SymM` replay combinators used for repack.
Provides `RState`, `Replay`, `Step`, `ArgBridge`, `instRuleMeta`, `Fold`,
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

/-- Instantiate a rule constant with fresh metavariables up to (excluding) the last `drop`
binders. -/
def instRuleMeta (declName : Name) (drop : Nat := 0) : MetaM (Expr × Array Expr × Expr) := do
  let info ← getConstInfo declName
  let us ← mkFreshLevelMVarsFor info
  let ty := info.type.instantiateLevelParams info.levelParams us
  let (xs, _, body) ←
    if drop == 0 then forallMetaTelescopeReducing ty
    else
      let n ← forallTelescopeReducing ty fun xs _ => pure xs.size
      forallMetaTelescopeReducing ty (some (n - drop))
  return (mkAppN (mkConst declName us) xs, xs, body)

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
  let pf ← mkExpectedTypeHint pf (mkApp (sc.canon L2) rs.mem)
  return some ({ rs with atoms := L2, pf }, hyps)

/-- Fold for a rule used in reverse: an equation `lhs = rhs` (`isEqn := true`) or a `repack := thm`
theorem `∀ …, Q m → H m` (`isEqn := false`). Unifies the `⋆`-pattern (`rhs` or `Q`) with `outs`
up to reducible unfolding; unassigned proposition arguments become open hypotheses for the
session to discharge, and any other unassigned argument causes the fold to fail. -/
def ruleFold (sc : SepCtx) (declName : Name) (isEqn : Bool) : Fold := fun outs => do
  let (pf0, xs, body) ← instRuleMeta declName (if isEqn then 0 else 2)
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
  let pf ← mkExpectedTypeHint pf (mkApp (sc.canon L') rs.mem)
  return some ({ rs with atoms := L', pf }, #[])

end FC
