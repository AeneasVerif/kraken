module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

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

/-! Scoped `List.getD` & `List.getElem?` E-matching pack for `open scoped LeanQbe.T.FC`. -/

namespace StdList

theorem list_getD_eq_getElem {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_getD_of_length_le {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem list_getD_set_self {α : Type _} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem list_getD_take_eq {α : Type _} (xs : List α) {n i : Nat} (d : α)
    (hi : i < n) : (xs.take n).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_getD_drop_eq {α : Type _} (xs : List α) (k i : Nat) (d : α) :
    (xs.drop k).getD i d = xs.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem list_getD_append_left {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem list_getD_append_right {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

end StdList

attribute [scoped grind =]
  StdList.list_getD_eq_getElem StdList.list_getD_of_length_le
  StdList.list_getD_set_self StdList.list_getD_set_ne
  StdList.list_getD_take_eq StdList.list_getD_drop_eq
  StdList.list_getD_append_left StdList.list_getD_append_right
  List.getElem?_set_self List.getElem?_set_ne
  Option.getD_some Option.getD_none List.getElem?_eq_getElem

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

private def hasReplacedShape (e : Expr) : Bool :=
  (e.find? FC.isReplacedShape).isSome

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
  if FC.isReplacedShape e then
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

/-! ## Multi-hop `List.set` DAG resolution (`proveListSetChainEq?`) -/

private def isListChainNode (e : Expr) : Bool :=
  let e0 := e.consumeMData
  let fn := e0.getAppFn
  fn.isConstOf ``List.set || fn.isConstOf ``List.replicate ||
    fn.isConstOf ``List.cons || fn.isConstOf ``List.nil ||
    FC.isDataUpdateExpr e0

private def isStructuralListHead (e : Expr) : Bool :=
  let e0 := e.consumeMData
  e0.isAppOfArity ``List.set 4 || e0.isAppOfArity ``List.replicate 3 ||
    e0.isAppOfArity ``List.take 3 || e0.isAppOfArity ``List.drop 3 ||
    e0.isAppOfArity ``List.cons 3 || (FC.listAppendView? e0).isSome

private def sameListTy (aTy α : Expr) : MetaM Bool := do
  if α == aTy then return true
  if α.isConstOf ``Nat || α.isAppOf ``BitVec then return false
  return (← whnfR α) == aTy

private def pushListEq (m : Std.HashMap FVarId (Array (Expr × Expr))) (fv : FVarId)
    (rhs pf : Expr) : Std.HashMap FVarId (Array (Expr × Expr)) :=
  let prev := m[fv]?.getD #[]
  m.insert fv (prev.push (rhs, pf))

private def collectListChainMap (aTy : Expr) :
    MetaM (Std.HashMap FVarId (Array (Expr × Expr)) × Std.HashMap FVarId Nat) := do
  let lctx ← getLCtx
  let mut eqMap : Std.HashMap FVarId (Array (Expr × Expr)) := {}
  let mut orderMap : Std.HashMap FVarId Nat := {}
  let mut pos : Nat := 0
  for d in lctx do
    orderMap := orderMap.insert d.fvarId pos
    pos := pos + 1
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if d.isLet then
      let some val := d.value? | continue
      unless ← sameListTy aTy ty do continue
      let val ← instantiateMVars val
      if !val.hasExprMVar && isListChainNode val then
        let pf ← mkExpectedTypeHint (← mkEqRefl d.toExpr) (← mkEq d.toExpr val)
        eqMap := pushListEq eqMap d.fvarId val pf
    else if let some (α, l, r) := ty.eq? then
      unless ← sameListTy aTy α do continue
      let l0 := l.consumeMData
      let r0 := r.consumeMData
      if l0.isFVar && isListChainNode r then
        let pf ← if l0 == l then pure d.toExpr else mkExpectedTypeHint d.toExpr (← mkEq l0 r)
        eqMap := pushListEq eqMap l0.fvarId! r pf
      else if r0.isFVar && isListChainNode l then
        let sym ← mkEqSymm d.toExpr
        let pf ← if r0 == r then pure sym else mkExpectedTypeHint sym (← mkEq r0 l)
        eqMap := pushListEq eqMap r0.fvarId! l pf
  return (eqMap, orderMap)

private def mkAppCongrArgs (fn : Expr) (argsA argsB : Array Expr)
    (pfs : Array FC.Pf) : MetaM FC.Pf := do
  let mut lhs := fn
  let mut pf : FC.Pf := none
  for i in [:argsA.size] do
    let a := argsA[i]!
    let b := argsB[i]!
    let ha? := pfs[i]!
    match pf, ha? with
    | none, none => pure ()
    | some hf, none => pf := some (← mkCongrFun hf a)
    | none, some ha => pf := some (← mkCongrArg lhs ha)
    | some hf, some ha => pf := some (← mkCongr hf ha)
    lhs := mkApp lhs b
  return pf

private structure ListChainState where
  active : Std.HashSet (Expr × Expr) := {}
  memo   : Std.HashMap (Expr × Expr) (Option FC.Pf) := {}

private abbrev ListChainM := StateT ListChainState FC.GrindContextM

private def sameElemTy (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (withReducible (isDefEq a b))

private def finishCongr (a0 b0 fn : Expr) (argsA argsB : Array Expr) (pfs : Array FC.Pf) :
    FC.GrindContextM FC.Pf := FC.withCtx do
  let pf? ← mkAppCongrArgs fn argsA argsB pfs
  if a0 == b0 && pf?.isNone then
    return none
  let allSame := (Array.range argsA.size).all fun i => argsA[i]! == argsB[i]!
  match pf? with
  | none =>
    if allSame && fn.appArg! == b0.getAppArgs[0]! then return none
    return some (← mkExpectedTypeHint (← mkEqRefl a0) (← mkEq a0 b0))
  | some pf =>
    if fn == a0.getAppFn && allSame then return some pf
    return some (← mkExpectedTypeHint pf (← mkEq a0 b0))

private structure ListChainCtx where
  eqMap          : Std.HashMap FVarId (Array (Expr × Expr))
  orderMap       : Std.HashMap FVarId Nat
  proveTakeDrop? : Expr → Expr → FC.GrindContextM (Option Expr)

private def wrapListChainRes (x y x0 y0 : Expr) (res? : Option FC.Pf) :
    FC.GrindContextM (Option FC.Pf) := do
  match res? with
  | none => return none
  | some none =>
    if x == y then return some none
    return some (some (← FC.withCtx (mkExpectedTypeHint (← mkEqRefl x0) (← mkEq x y))))
  | some (some pf) =>
    if x0 == x && y0 == y then return some (some pf)
    return some (some (← FC.withCtx (mkExpectedTypeHint pf (← mkEq x y))))

mutual

private partial def matchListStruct? (ctx : ListChainCtx) (fuel : Nat) (a0 b0 : Expr) :
    ListChainM (Option FC.Pf) := do
  if a0.isAppOfArity ``List.set 4 && b0.isAppOfArity ``List.set 4 then
    let fnA := a0.getAppFn
    let fnB := b0.getAppFn
    unless fnA.constLevels! == fnB.constLevels! do return none
    let α := a0.getArg! 0
    unless ← liftM (FC.withCtx (sameElemTy α (b0.getArg! 0))) do return none
    let (xs, i, v) := (a0.getArg! 1, a0.getArg! 2, a0.getArg! 3)
    let (xs', i', v') := (b0.getArg! 1, b0.getArg! 2, b0.getArg! 3)
    let some hi? ← liftM (FC.proveArgEq? i i' true false) | return none
    let some hxs? ← proveListChainGo ctx fuel xs xs' | return none
    let some hv? ← liftM (FC.proveArgEq? v v' true false) | return none
    let fn := mkApp fnA α
    return some (← liftM (finishCongr a0 b0 fn #[xs, i, v] #[xs', i', v'] #[hxs?, hi?, hv?]))
  if a0.isAppOfArity ``List.replicate 3 && b0.isAppOfArity ``List.replicate 3 then
    let fnA := a0.getAppFn
    let fnB := b0.getAppFn
    unless fnA.constLevels! == fnB.constLevels! do return none
    let α := a0.getArg! 0
    unless ← liftM (FC.withCtx (sameElemTy α (b0.getArg! 0))) do return none
    let (n, v) := (a0.getArg! 1, a0.getArg! 2)
    let (n', v') := (b0.getArg! 1, b0.getArg! 2)
    let some hn? ← liftM (FC.proveArgEq? n n' true false) | return none
    let some hv? ← liftM (FC.proveArgEq? v v' true false) | return none
    let fn := mkApp fnA α
    return some (← liftM (finishCongr a0 b0 fn #[n, v] #[n', v'] #[hn?, hv?]))
  if (a0.isAppOfArity ``List.take 3 && b0.isAppOfArity ``List.take 3) ||
      (a0.isAppOfArity ``List.drop 3 && b0.isAppOfArity ``List.drop 3) then
    let fnA := a0.getAppFn
    let fnB := b0.getAppFn
    unless fnA.constLevels! == fnB.constLevels! do return none
    let α := a0.getArg! 0
    unless ← liftM (FC.withCtx (sameElemTy α (b0.getArg! 0))) do return none
    let (n, xs) := (a0.getArg! 1, a0.getArg! 2)
    let (n', xs') := (b0.getArg! 1, b0.getArg! 2)
    let some hn? ← liftM (FC.proveArgEq? n n' true false) | return none
    let some hxs? ← proveListChainGo ctx fuel xs xs' | return none
    let fn := mkApp fnA α
    return some (← liftM (finishCongr a0 b0 fn #[n, xs] #[n', xs'] #[hn?, hxs?]))
  if a0.isAppOfArity ``List.cons 3 && b0.isAppOfArity ``List.cons 3 then
    let fnA := a0.getAppFn
    let fnB := b0.getAppFn
    unless fnA.constLevels! == fnB.constLevels! do return none
    let α := a0.getArg! 0
    unless ← liftM (FC.withCtx (sameElemTy α (b0.getArg! 0))) do return none
    let (x, xs) := (a0.getArg! 1, a0.getArg! 2)
    let (x', xs') := (b0.getArg! 1, b0.getArg! 2)
    let some hx? ← liftM (FC.proveArgEq? x x' true false) | return none
    let some hxs? ← proveListChainGo ctx fuel xs xs' | return none
    let fn := mkApp fnA α
    return some (← liftM (finishCongr a0 b0 fn #[x, xs] #[x', xs'] #[hx?, hxs?]))
  if let (some (xs, ys), some (xs', ys')) := (FC.listAppendView? a0, FC.listAppendView? b0) then
    let some hxs? ← proveListChainGo ctx fuel xs xs' | return none
    let some hys? ← proveListChainGo ctx fuel ys ys' | return none
    let pf? ← liftM <| FC.withCtx do
      let pre := a0.appFn!.appFn!
      let pf? ← mkAppCongrArgs pre #[xs, ys] #[xs', ys'] #[hxs?, hys?]
      let tgtEq ← mkEq a0 b0
      match pf? with
      | none =>
        if a0 == b0 then pure none
        else pure (some (← mkExpectedTypeHint (← mkEqRefl a0) tgtEq))
      | some pf => pure (some (← mkExpectedTypeHint pf tgtEq))
    return some pf?
  return none

private partial def tryExpandListFVar (ctx : ListChainCtx) (fuel : Nat) (isLeft : Bool)
    (fv : FVarId) (other : Expr) : ListChainM (Option FC.Pf) := do
  let some eqs := ctx.eqMap[fv]? | return none
  for (rhs, pf) in eqs do
    let res? ←
      if isLeft then proveListChainGo ctx (fuel - 1) rhs other
      else proveListChainGo ctx (fuel - 1) other rhs
    if let some hRest? := res? then
      let h? ← liftM <| FC.withCtx do
        let p ← if isLeft then pure pf else mkEqSymm pf
        if isLeft then FC.pTrans (some p) hRest?
        else FC.pTrans hRest? (some p)
      return some h?
  return none

private partial def proveListChainGo (ctx : ListChainCtx) (fuel : Nat) (x y : Expr) :
    ListChainM (Option FC.Pf) := do
  if x == y then return some none
  let x0 := x.consumeMData
  let y0 := y.consumeMData
  if x0 == y0 then return ← liftM (wrapListChainRes x y x0 y0 (some none))
  if let some pf ← liftM (FC.egraphEq? x0 y0) then
    return ← liftM (wrapListChainRes x y x0 y0 (some (some pf)))
  if let some cached := (← get).memo[(x0, y0)]? then
    return ← liftM (wrapListChainRes x y x0 y0 cached)
  if (← get).active.contains (x0, y0) then return none
  modify fun s => { s with active := s.active.insert (x0, y0) }
  let res? ← try
    if let some pf? ← matchListStruct? ctx fuel x0 y0 then
      pure (some pf?)
    else if fuel == 0 then
      pure none
    else
      let leftFv? :=
        if x0.isFVar && ctx.eqMap.contains x0.fvarId! then some x0.fvarId! else none
      let rightFv? :=
        if y0.isFVar && ctx.eqMap.contains y0.fvarId! then some y0.fvarId! else none
      let mut ans? : Option FC.Pf := none
      match leftFv?, rightFv? with
      | some lf, some rf =>
        let ordL := ctx.orderMap[lf]?.getD 0
        let ordR := ctx.orderMap[rf]?.getD 0
        if ordL ≥ ordR then
          ans? ← tryExpandListFVar ctx fuel true lf y0
          if ans?.isNone then ans? ← tryExpandListFVar ctx fuel false rf x0
        else
          ans? ← tryExpandListFVar ctx fuel false rf x0
          if ans?.isNone then ans? ← tryExpandListFVar ctx fuel true lf y0
      | some lf, none =>
        ans? ← tryExpandListFVar ctx fuel true lf y0
      | none, some rf =>
        ans? ← tryExpandListFVar ctx fuel false rf x0
      | none, none => pure ()
      if ans?.isNone then
        if let some pf ← liftM (ctx.proveTakeDrop? x0 y0) then
          ans? := some (some pf)
        else if let some pf ← liftM (ctx.proveTakeDrop? y0 x0) then
          ans? := some (some (← FC.withCtx (mkEqSymm pf)))
      pure ans?
  finally
    modify fun s => { s with active := s.active.erase (x0, y0) }
  if res?.isSome || fuel > 0 then
    modify fun s => { s with memo := s.memo.insert (x0, y0) res? }
  liftM (wrapListChainRes x y x0 y0 res?)

end

/-- Bounded-fuel (`fuel := 32`) structural matcher for multi-hop `List.set`, `List.replicate`,
and `take`/`drop`/`++`/`cons` DAG chains in `lctx`, without unfolding terms into Grind. -/
def proveListSetChainEq? (aTy a b : Expr)
    (proveTakeDrop? : Expr → Expr → FC.GrindContextM (Option Expr)) :
    FC.GrindContextM (Option Expr) := do
  let (eqMap, orderMap) ← FC.withCtx (collectListChainMap aTy)
  if eqMap.isEmpty && !isStructuralListHead a && !isStructuralListHead b then
    return none
  let ctx : ListChainCtx := { eqMap, orderMap, proveTakeDrop? }
  let (res?, _) ← (proveListChainGo ctx 32 a b).run {}
  match res? with
  | some (some pf) => return some pf
  | some none => return some (← FC.withCtx (mkEqRefl a))
  | none => return none

end FC

meta section

open Lean Meta

private def hasMod2Pow64 (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isAppOfArity ``HMod.hMod 6 &&
    (sub.getArg! 5).isAppOfArity ``HPow.hPow 6).isSome

private def runWnfCanonIdx (mvarId : MVarId) (idx : Expr) (env : FC.Wnf.IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.SymM (Expr × Option Expr) :=
  mvarId.withContext do
    let origIdx ← instantiateMVars idx
    let mut cur := origIdx
    let mut pfAcc? : Option Expr := none
    let mut lastWraps : Array FC.Wnf.RetainedWrap := #[]
    for _ in [:2] do
      let (next, pf?, activeWraps) ← FC.Wnf.wnfExprSym cur env tier2
      let some pf := pf? | break
      if next == cur then break
      let pfTyped ← mkExpectedTypeHint pf (← mkEq cur next)
      pfAcc? ← match pfAcc? with
        | none => pure (some pfTyped)
        | some acc => pure (some (← mkEqTrans acc pfTyped))
      cur := next
      lastWraps := activeWraps
    let some pfAcc := pfAcc? | return (origIdx, none)
    if cur == origIdx then return (origIdx, none)
    if !lastWraps.isEmpty && !(cur.isRawNatLit || cur.nat?.isSome) &&
        hasMod2Pow64 cur && !hasMod2Pow64 origIdx then
      return (origIdx, none)
    let pfFinal ← mkExpectedTypeHint pfAcc (← mkEq origIdx cur)
    return (cur, some pfFinal)

private def mkCanonListSetIdxFactory (egoal? : Option Meta.Grind.Goal) :
    Meta.Grind.GrindM FC.FoldPkIdxCanon := do
  let envCacheRef ← IO.mkRef (none : Option (MVarId × FC.Wnf.IntervalEnv))
  let tier2For ← FC.Wnf.mkGrindTier2Factory egoal?
  return fun mvarId idx => do
    let idx ← instantiateMVars idx
    if idx.isRawNatLit || idx.nat?.isSome then
      return (idx, none)
    let env ← match ← envCacheRef.get with
      | some (mid, env) =>
        if mid == mvarId then pure env
        else
          let env ← mvarId.withContext FC.Wnf.buildIntervalEnv
          envCacheRef.set (some (mvarId, env))
          pure env
      | none =>
        let env ← mvarId.withContext FC.Wnf.buildIntervalEnv
        envCacheRef.set (some (mvarId, env))
        pure env
    runWnfCanonIdx mvarId idx env (tier2For mvarId)

initialize
  FC.listSetChainEqHookRef.set FC.proveListSetChainEq?
  FC.foldPkIdxCanonHookRef.set mkCanonListSetIdxFactory

end

end
