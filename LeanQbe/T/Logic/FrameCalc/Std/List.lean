module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `framecalc` standard module: `List`

Generic list support shared by `Bytes` and `Array`:

* `[scoped grind hom]` list length rules (in `LeanQbe.T.FC`), including `length_take_ite`
  (stated with `if` because Grind's arithmetic splits `if` rather than `min`).
* `FC.atomizeHyp`: names every updated list (`xs.set k v`,
  `xs.take off ++ ys ++ xs.drop (off + len)`, or `ys ++ xs.drop len`, regardless of element type)
  in a heap fact as an opaque variable `pk` with `hpk : pk.length = xs.length`, preventing term
  blowup across stores.
* `FC.eqImp`: builds `∀ m, rhsAtomsCanon m → lhs m` from `lhs = rhsAtomsCanon`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

theorem length_take_ite {α : Type _} (n : Nat) (l : List α) :
    (l.take n).length = if n ≤ l.length then n else l.length := by
  rw [List.length_take]; split <;> omega

attribute [scoped grind hom] List.length_append List.length_drop List.length_cons List.length_nil
  List.length_replicate List.length_map List.length_set length_take_ite

/-! An updated list keeps its length (`FC.atomizeHyp` names it with this fact). -/

theorem length_slice_replace {α : Type _} (xs ys : List α) (off len : Nat)
    (hlen : off + len ≤ xs.length) (hy : ys.length = len) :
    (xs.take off ++ ys ++ xs.drop (off + len)).length = xs.length := by
  simp only [List.length_append, List.length_take, List.length_drop, hy]; omega

theorem length_prefix_replace {α : Type _} (xs ys : List α) (len : Nat)
    (hlen : len ≤ xs.length) (hy : ys.length = len) :
    (ys ++ xs.drop len).length = xs.length := by
  simp only [List.length_append, List.length_drop, hy]; omega

end LeanQbe.T.FC

end

public meta section

namespace FC

open Lean Meta

/-- Turn `eq : lhs = rhsAtomsCanon` into `∀ m, rhsAtomsCanon m → lhs m`. -/
def eqImp (memTy : Expr) (rhsAtomsCanon : Expr) (eq : Expr) : MetaM Expr := do
  withLocalDeclD `m memTy fun m => do
    withLocalDeclD `h (mkApp rhsAtomsCanon m) fun hh => do
      mkLambdaFVars #[m, hh] (← mkEqMPR (← mkCongrFun eq m) hh)

/-- A list as repack leaves it after an update (`xs.set k v`,
`xs.take off ++ ys ++ xs.drop (off + len)`, or `ys ++ xs.drop len`): `xs` and a proof that the
updated list has length `xs.length`. -/
def replacedLen? (L : Expr) : FC.GrindContextM (Option (Expr × Expr)) := do
  if L.isAppOfArity ``List.set 4 then
    let α := L.getArg! 0
    let xs := L.getArg! 1
    let i := L.getArg! 2
    let v := L.getArg! 3
    let pf ← FC.withCtx (mkAppOptM ``List.length_set #[α, xs, i, v])
    return some (xs, pf)
  unless L.isAppOfArity ``HAppend.hAppend 6 do return none
  let lhs := L.appFn!.appArg!
  let rhs := L.appArg!
  unless rhs.isAppOfArity ``List.drop 3 do return none
  let k := rhs.appFn!.appArg!
  let xs := rhs.appArg!
  let xsLen ← FC.withCtx (mkAppM ``List.length #[xs])
  if lhs.isAppOfArity ``HAppend.hAppend 6 then
    let pre := lhs.appFn!.appArg!
    let ys := lhs.appArg!
    if pre.isAppOfArity ``List.take 3 && pre.appArg! == xs && k.isAppOfArity ``HAdd.hAdd 6 &&
        k.appFn!.appArg! == pre.appFn!.appArg! then
      let off := pre.appFn!.appArg!
      let len := k.appArg!
      let some p1 ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[k, xsLen])) | return none
      let some p2 ← FC.discharge? (← FC.withCtx do mkEq (← mkAppM ``List.length #[ys]) len)
        | return none
      let pf ← FC.withCtx (mkAppM ``LeanQbe.T.FC.length_slice_replace #[xs, ys, off, len, p1, p2])
      return some (xs, pf)
  let some p1 ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[k, xsLen])) | return none
  let some p2 ← FC.discharge? (← FC.withCtx do mkEq (← mkAppM ``List.length #[lhs]) k) | return none
  return some (xs, ← FC.withCtx (mkAppM ``LeanQbe.T.FC.length_prefix_replace #[xs, lhs, k, p1, p2]))

private def isReplacedShape (e : Expr) : Bool :=
  !e.hasLooseBVars &&
    (e.isAppOfArity ``List.set 4 ||
      (e.isAppOfArity ``HAppend.hAppend 6 && e.appArg!.isAppOfArity ``List.drop 3))

private def hasReplacedShape (e : Expr) : Bool :=
  (e.find? isReplacedShape).isSome

private structure AtomizeCache where
  replaced : Std.HashMap Expr (Expr × Expr) := {}
  failed   : Std.HashSet Expr := {}

private def atomizeOne (L : Expr) :
    StateT AtomizeCache FC.GrindContextM (Option (Expr × Expr)) := do
  let st ← get
  if let some res := st.replaced[L]? then
    return some res
  if st.failed.contains L then
    return none
  let some (xs, hl) ← liftM (replacedLen? L) | do
    modify fun s => { s with failed := s.failed.insert L }
    return none
  let listTy ← liftM <| FC.withCtx (whnfR (← inferType L))
  unless listTy.isAppOfArity ``List 1 do
    modify fun s => { s with failed := s.failed.insert L }
    return none
  let res ← liftM do
    let exPf ← FC.withCtx do
      let p ← withLocalDeclD `pk listTy fun x => do mkLambdaFVars #[x] (← mkEq x L)
      mkAppOptM ``Exists.intro #[listTy, p, L, ← mkEqRefl L]
    let (pk, hx) ← FC.openExists exPf m!"updated list" `pk
    FC.addFact (← FC.withCtx (inferType hx)) hx
    let hpkTy ← FC.withCtx do
      mkEq (← mkAppM ``List.length #[pk]) (← mkAppM ``List.length #[xs])
    let hpkPf ← FC.withCtx do
      mkEqTrans (← mkCongrArg (← mkAppOptM ``List.length #[listTy.appArg!]) hx) hl
    FC.checkPf "atomizeHyp.len" hpkPf hpkTy
    discard <| FC.addHave `hpk hpkTy hpkPf
    return (pk, hx)
  modify fun s => { s with replaced := s.replaced.insert L res }
  return some res

/-- Rewrite every replaceable list expression (`isReplacedShape` with `replacedLen?`) in
non-dependent, non-proof, non-type argument positions of `e`, returning `(e', eq?)` where
`eq? = some (pf : e' = e)` (or `none` when `e' == e`). Skips proofs, types, binders,
projections, and dependent arguments (e.g. `GetElem.getElem`'s list/index/proof args) so the
built congruence proof is always kernel-valid even when proofs contain `let`-unfolded list
updates or structural length lemmas (`List.length_set`). -/
private partial def atomizeExpr (sc? : Option SepCtx) (e : Expr) :
    StateT AtomizeCache FC.GrindContextM (Expr × Pf) := do
  if let .mdata _ inner := e then
    let (r, hr) ← atomizeExpr sc? inner
    return if hr.isSome then (r, hr) else (e, none)
  if let some sc := sc? then
    if let some (p, q) := sc.isSep? e then
      let (p', hp) ← atomizeExpr sc? p
      let (q', hq) ← atomizeExpr sc? q
      if hp.isNone && hq.isNone then
        return (e, none)
      let sepFn := e.appFn!.appFn!
      let pf ← liftM <| FC.withCtx do
        match hp, hq with
        | some hp, none => return some (← mkCongrFun (← mkCongrArg sepFn hp) q)
        | none, some hq => return some (← mkCongrArg (mkApp sepFn p) hq)
        | some hp, some hq => return some (← mkCongr (← mkCongrArg sepFn hp) hq)
        | none, none => return none
      return (mkApp2 sepFn p' q', pf)
  if !e.isApp then
    return (e, none)
  if isReplacedShape e then
    if let some (pk, hx) ← atomizeOne e then
      return (pk, some hx)
  else if !hasReplacedShape e then
    return (e, none)
  let fn := e.getAppFn
  let args := e.getAppArgs
  let info ← liftM <| FC.withCtx (getFunInfoNArgs fn args.size)
  let mut lhs := fn
  let mut pf : Pf := none
  for i in [0:args.size] do
    let a := args[i]!
    let pInfo? := info.paramInfo[i]?
    let dep := (pInfo?.map (fun p => p.hasFwdDeps || p.isProp || p.isInstance)).getD true ||
      info.resultDeps.contains i
    let mut a' := a
    let mut ha? : Pf := none
    if !dep && hasReplacedShape a then
      let skip ← liftM <| FC.withCtx do
        return (← isProof a) || (← isType a)
      unless skip do
        let (r, hr) ← atomizeExpr sc? a
        a' := r
        ha? := hr
    match pf, ha? with
    | none, none => pure ()
    | some hf, none =>
      pf := some (← liftM <| FC.withCtx (mkCongrFun hf a))
    | none, some ha =>
      pf := some (← liftM <| FC.withCtx (mkCongrArg lhs ha))
    | some hf, some ha =>
      pf := some (← liftM <| FC.withCtx (mkCongr hf ha))
    lhs := mkApp lhs a'
  if pf.isNone then
    return (e, none)
  return (lhs, pf)

/-- Client API (§13): name every updated list in a heap fact `h`. Each updated list `L` in a
non-dependent data position becomes an opaque variable `pk` (opened from `∃ pk, pk = L`, so the
equation stays available as `pk_h : pk = L`) with `hpk : pk.length = xs.length`; returns `h`
transported to the `pk` spelling by structural congruence (never abstracting into proofs or
dependent arguments). Heap terms and length goals then stay over atoms however many stores
follow. `pk` must not be a `let`: Grind's preprocessor unfolds local definitions, and every
certificate would spell out the list's whole update history, doubling with each store. -/
def atomizeHyp (h : Expr) : FC.GrindContextM Expr := do
  let ty ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
  let (pred, mem?) ← FC.withCtx do
    if let some (p, m) ← FC.spatialView? ty then
      return (p, some m)
    return (ty, none)
  unless hasReplacedShape pred do return h
  let sc? := (← get).sc?
  let ((pred', eq?), _) ← (atomizeExpr sc? pred).run {}
  let some eq := eq? | return h
  match mem? with
  | some m =>
    let eqTy ← FC.withCtx (mkCongrFun eq m)
    let ty' := mkApp pred' m
    FC.checkEq "atomizeHyp" (some eqTy) ty' ty
    FC.withCtx (mkEqMPR eqTy h)
  | none =>
    FC.checkEq "atomizeHyp" (some eq) pred' pred
    FC.withCtx (mkEqMPR eq h)

end FC

end
