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

set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC

open Lean Meta

private structure LEnv where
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

private abbrev ListM := ReaderT LEnv BaseIO

@[noinline] private def withLEnv {α : Type} (k : ListM α) : FC.GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def catchGC {α : Type} (d : α) (k : FC.GrindContextM α) : ListM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def catchCtxMeta {α : Type} (d : α) (k : MetaM α) : ListM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    let s ← e.fRef.get
    match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def dischargeL (prop : Expr) : ListM (Option Expr) :=
  catchGC none (FC.discharge? prop)

@[noinline] private def mkListLen (xs : Expr) : MetaM Expr :=
  mkAppM ``List.length #[xs]

private def replacedLenCore (L : Expr) : ListM (Option (Expr × Expr)) := do
  if L.isAppOfArity ``List.set 4 then
    let α := L.getArg! 0
    let xs := L.getArg! 1
    let i := L.getArg! 2
    let v := L.getArg! 3
    let pf ← catchCtxMeta default (mkAppOptM ``List.length_set #[α, xs, i, v])
    return some (xs, pf)
  unless L.isAppOfArity ``HAppend.hAppend 6 do return none
  let lhs := L.appFn!.appArg!
  let rhs := L.appArg!
  unless rhs.isAppOfArity ``List.drop 3 do return none
  let k := rhs.appFn!.appArg!
  let xs := rhs.appArg!
  let xsLen ← catchCtxMeta default (mkListLen xs)
  if lhs.isAppOfArity ``HAppend.hAppend 6 then
    let pre := lhs.appFn!.appArg!
    let ys := lhs.appArg!
    if pre.isAppOfArity ``List.take 3 && pre.appArg! == xs && k.isAppOfArity ``HAdd.hAdd 6 &&
        k.appFn!.appArg! == pre.appFn!.appArg! then
      let off := pre.appFn!.appArg!
      let len := k.appArg!
      let p1Ty ← catchCtxMeta default (mkAppM ``LE.le #[k, xsLen])
      let some p1 ← dischargeL p1Ty | return none
      let p2Ty ← catchCtxMeta default (do mkEq (← mkListLen ys) len)
      let some p2 ← dischargeL p2Ty | return none
      let pf ← catchCtxMeta default
        (mkAppM ``LeanQbe.T.FC.length_slice_replace #[xs, ys, off, len, p1, p2])
      return some (xs, pf)
  let p1Ty ← catchCtxMeta default (mkAppM ``LE.le #[k, xsLen])
  let some p1 ← dischargeL p1Ty | return none
  let p2Ty ← catchCtxMeta default (do mkEq (← mkListLen lhs) k)
  let some p2 ← dischargeL p2Ty | return none
  let pf ← catchCtxMeta default
    (mkAppM ``LeanQbe.T.FC.length_prefix_replace #[xs, lhs, k, p1, p2])
  return some (xs, pf)

private def hasReplacedShape (e : Expr) : Bool :=
  (e.find? FC.isReplacedShape).isSome

private structure AtomizeCache where
  replaced : Std.HashMap Expr (Expr × Expr) := {}
  failed   : Std.HashSet Expr := {}

private def atomizeOne (cacheRef : IO.Ref AtomizeCache) (L : Expr) :
    ListM (Option (Expr × Expr)) := do
  let st ← cacheRef.get
  if let some res := st.replaced[L]? then
    return some res
  if st.failed.contains L then
    return none
  let some (xs, hl) ← replacedLenCore L | do
    cacheRef.modify fun s => { s with failed := s.failed.insert L }
    return none
  let listTy ← catchCtxMeta default (do whnfR (← inferType L))
  unless listTy.isAppOfArity ``List 1 do
    cacheRef.modify fun s => { s with failed := s.failed.insert L }
    return none
  let exPf ← catchCtxMeta default do
    let p ← withLocalDeclD `pk listTy fun x => do mkLambdaFVars #[x] (← mkEq x L)
    mkAppOptM ``Exists.intro #[listTy, p, L, ← mkEqRefl L]
  let (pk, hx) ← catchGC (default, default)
    (FC.openExists exPf (MessageData.ofFormat "updated list") `pk)
  let hxTy ← catchCtxMeta default (inferType hx)
  catchGC () (FC.addFact hxTy hx)
  let (hpkTy, hpkPf) ← catchCtxMeta (default, default) do
    let ty ← mkEq (← mkListLen pk) (← mkListLen xs)
    let lenFn ← mkAppOptM ``List.length #[listTy.appArg!]
    let pf ← mkEqTrans (← mkCongrArg lenFn hx) hl
    return (ty, pf)
  catchGC () (FC.checkPf "atomizeHyp.len" hpkPf hpkTy)
  let _ ← catchGC default (FC.addHave `hpk hpkTy hpkPf)
  let res := (pk, hx)
  cacheRef.modify fun s => { s with replaced := s.replaced.insert L res }
  return some res

private def combineCongrStep (lhs a : Expr) (pf ha? : Pf) : ListM Pf := do
  match pf, ha? with
  | none, none => return none
  | some hf, none => return some (← catchCtxMeta default (mkCongrFun hf a))
  | none, some ha => return some (← catchCtxMeta default (mkCongrArg lhs ha))
  | some hf, some ha => return some (← catchCtxMeta default (mkCongr hf ha))

private def atomizeArgsLoop (stepRec : Expr → ListM (Expr × Pf))
    (args : Array Expr) (info : FunInfo) :
    Nat → Nat → Expr → Pf → ListM (Expr × Pf)
  | 0, _, lhs, pf => pure (lhs, pf)
  | rem + 1, i, lhs, pf => do
    let a := args[i]!
    let pInfo? := info.paramInfo[i]?
    let dep := (pInfo?.map (fun p => p.hasFwdDeps || p.isProp || p.isInstance)).getD true ||
      info.resultDeps.contains i
    let (a', ha?) ←
      if !dep && hasReplacedShape a then
        let skip ← catchCtxMeta true (do return (← isProof a) || (← isType a))
        if skip then pure (a, none) else stepRec a
      else pure (a, none)
    let pf' ← combineCongrStep lhs a pf ha?
    atomizeArgsLoop stepRec args info rem (i + 1) (mkApp lhs a') pf'

private def atomizeExprGo (cacheRef : IO.Ref AtomizeCache) (sc? : Option SepCtx) :
    Nat → Expr → ListM (Expr × Pf)
  | 0, e => pure (e, none)
  | fuel + 1, e => do
    if let .mdata _ inner := e then
      let (r, hr) ← atomizeExprGo cacheRef sc? fuel inner
      return if hr.isSome then (r, hr) else (e, none)
    if let some sc := sc? then
      if let some (p, q) := sc.isSep? e then
        let (p', hp) ← atomizeExprGo cacheRef sc? fuel p
        let (q', hq) ← atomizeExprGo cacheRef sc? fuel q
        if hp.isNone && hq.isNone then
          return (e, none)
        let sepFn := e.appFn!.appFn!
        let pf ← catchCtxMeta none do
          match hp, hq with
          | some hp, none => return some (← mkCongrFun (← mkCongrArg sepFn hp) q)
          | none, some hq => return some (← mkCongrArg (mkApp sepFn p) hq)
          | some hp, some hq => return some (← mkCongr (← mkCongrArg sepFn hp) hq)
          | none, none => return none
        return (mkApp2 sepFn p' q', pf)
    if !e.isApp then
      return (e, none)
    if FC.isReplacedShape e then
      if let some (pk, hx) ← atomizeOne cacheRef e then
        return (pk, some hx)
    else if !hasReplacedShape e then
      return (e, none)
    let fn := e.getAppFn
    let args := e.getAppArgs
    let info ← catchCtxMeta ({ paramInfo := #[], resultDeps := #[] } : FunInfo)
      (getFunInfoNArgs fn args.size)
    let (lhs, pf) ← atomizeArgsLoop (atomizeExprGo cacheRef sc? fuel) args info args.size 0 fn none
    if pf.isNone then return (e, none)
    return (lhs, pf)

private def atomizeHypCore (h : Expr) : ListM Expr := fun ev => do
  let ty ← catchCtxMeta default (do return (← instMeta (← inferType h)).headBeta) ev
  let (pred, mem?) ← catchCtxMeta (ty, none) (do
    if let some (p, m) ← FC.spatialView? ty then return (p, some m)
    return (ty, none)) ev
  unless hasReplacedShape pred do return h
  let sc? := (← ev.fRef.get).sc?
  let cacheRef ← IO.mkRef ({} : AtomizeCache)
  let (pred', eq?) ← atomizeExprGo cacheRef sc? 65536 pred ev
  let some eq := eq? | return h
  match mem? with
  | some m =>
    let eqTy ← catchCtxMeta default (mkCongrFun eq m) ev
    let ty' := mkApp pred' m
    catchGC () (FC.checkEq "atomizeHyp" (some eqTy) ty' ty) ev
    catchCtxMeta h (mkEqMPR eqTy h) ev
  | none =>
    catchGC () (FC.checkEq "atomizeHyp" (some eq) pred' pred) ev
    catchCtxMeta h (mkEqMPR eq h) ev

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

private def collectListChainLoop (aTy : Expr) (decls : Array (Option LocalDecl)) :
    Nat → Nat → Nat →
    Std.HashMap FVarId (Array (Expr × Expr)) → Std.HashMap FVarId Nat →
    MetaM (Std.HashMap FVarId (Array (Expr × Expr)) × Std.HashMap FVarId Nat)
  | 0, _, _, eqMap, orderMap => pure (eqMap, orderMap)
  | rem + 1, i, pos, eqMap, orderMap => do
    match decls[i]! with
    | none => collectListChainLoop aTy decls rem (i + 1) pos eqMap orderMap
    | some d =>
      let orderMap := orderMap.insert d.fvarId pos
      let pos' := pos + 1
      if d.isImplementationDetail then
        collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
      else
        let ty ← instMeta d.type
        if ty.hasExprMVar then
          collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
        else if d.isLet then
          match d.value? with
          | none => collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
          | some val =>
            if !(← sameListTy aTy ty) then
              collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
            else
              let val ← instMeta val
              let eqMap ←
                if !val.hasExprMVar && isListChainNode val then
                  let pf ← mkExpectedTypeHint (← mkEqRefl d.toExpr) (← mkEq d.toExpr val)
                  pure (pushListEq eqMap d.fvarId val pf)
                else pure eqMap
              collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
        else if let some (α, l, r) := ty.eq? then
          if !(← sameListTy aTy α) then
            collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
          else
            let l0 := l.consumeMData
            let r0 := r.consumeMData
            let eqMap ←
              if l0.isFVar && isListChainNode r then
                let pf ← if l0 == l then pure d.toExpr
                  else mkExpectedTypeHint d.toExpr (← mkEq l0 r)
                pure (pushListEq eqMap l0.fvarId! r pf)
              else if r0.isFVar && isListChainNode l then
                let sym ← mkEqSymm d.toExpr
                let pf ← if r0 == r then pure sym else mkExpectedTypeHint sym (← mkEq r0 l)
                pure (pushListEq eqMap r0.fvarId! l pf)
              else pure eqMap
            collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap
        else
          collectListChainLoop aTy decls rem (i + 1) pos' eqMap orderMap

private def collectListChainMap (aTy : Expr) :
    MetaM (Std.HashMap FVarId (Array (Expr × Expr)) × Std.HashMap FVarId Nat) := do
  let decls := (← getLCtx).decls.toArray
  collectListChainLoop aTy decls decls.size 0 0 {} {}

private def mkAppCongrLoop (argsA argsB : Array Expr) (pfs : Array FC.Pf) :
    Nat → Nat → Expr → FC.Pf → MetaM FC.Pf
  | 0, _, _, pf => pure pf
  | rem + 1, i, lhs, pf => do
    let a := argsA[i]!
    let b := argsB[i]!
    let ha? := pfs[i]!
    let pf' ← match pf, ha? with
      | none, none => pure none
      | some hf, none => pure (some (← mkCongrFun hf a))
      | none, some ha => pure (some (← mkCongrArg lhs ha))
      | some hf, some ha => pure (some (← mkCongr hf ha))
    mkAppCongrLoop argsA argsB pfs rem (i + 1) (mkApp lhs b) pf'

private def mkAppCongrArgs (fn : Expr) (argsA argsB : Array Expr)
    (pfs : Array FC.Pf) : MetaM FC.Pf :=
  mkAppCongrLoop argsA argsB pfs argsA.size 0 fn none

private structure ListChainState where
  active : Std.HashSet (Expr × Expr) := {}
  memo   : Std.HashMap (Expr × Expr) (Option FC.Pf) := {}

private def sameElemTy (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (withReducible (isDefEq a b))

private def allArgsSame (argsA argsB : Array Expr) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => argsA[i]! == argsB[i]! && allArgsSame argsA argsB rem (i + 1)

private def finishCongr (a0 b0 fn : Expr) (argsA argsB : Array Expr) (pfs : Array FC.Pf) :
    ListM FC.Pf := catchCtxMeta none do
  let pf? ← mkAppCongrArgs fn argsA argsB pfs
  if a0 == b0 && pf?.isNone then
    return none
  let allSame := allArgsSame argsA argsB argsA.size 0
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
  stRef          : IO.Ref ListChainState

private def wrapListChainRes (x y x0 y0 : Expr) (res? : Option FC.Pf) :
    ListM (Option FC.Pf) := do
  match res? with
  | none => return none
  | some none =>
    if x == y then return some none
    let pf ← catchCtxMeta default (do mkExpectedTypeHint (← mkEqRefl x0) (← mkEq x y))
    return some (some pf)
  | some (some pf) =>
    if x0 == x && y0 == y then return some (some pf)
    let pf' ← catchCtxMeta default (do mkExpectedTypeHint pf (← mkEq x y))
    return some (some pf')

@[noinline] private def proveArgL (a b : Expr) : ListM (Option FC.Pf) :=
  catchGC none (FC.proveArgEq? a b true false)

@[noinline] private def checkListAppHdr (a0 b0 : Expr) (nm : Name) (arity : Nat) :
    ListM (Option Expr) := do
  unless a0.isAppOfArity nm arity && b0.isAppOfArity nm arity do return none
  let fnA := a0.getAppFn
  let fnB := b0.getAppFn
  unless fnA.constLevels! == fnB.constLevels! do return none
  let α := a0.getArg! 0
  unless ← catchCtxMeta false (sameElemTy α (b0.getArg! 0)) do return none
  return some (mkApp fnA α)

private def matchListStruct (stepRec : Expr → Expr → ListM (Option FC.Pf)) (a0 b0 : Expr) :
    ListM (Option FC.Pf) := do
  if let some fn ← checkListAppHdr a0 b0 ``List.set 4 then
    let (xs, i, v) := (a0.getArg! 1, a0.getArg! 2, a0.getArg! 3)
    let (xs', i', v') := (b0.getArg! 1, b0.getArg! 2, b0.getArg! 3)
    let some hi? ← proveArgL i i' | return none
    let some hxs? ← stepRec xs xs' | return none
    let some hv? ← proveArgL v v' | return none
    return some (← finishCongr a0 b0 fn #[xs, i, v] #[xs', i', v'] #[hxs?, hi?, hv?])
  if let some fn ← checkListAppHdr a0 b0 ``List.replicate 3 then
    let (n, v) := (a0.getArg! 1, a0.getArg! 2)
    let (n', v') := (b0.getArg! 1, b0.getArg! 2)
    let some hn? ← proveArgL n n' | return none
    let some hv? ← proveArgL v v' | return none
    return some (← finishCongr a0 b0 fn #[n, v] #[n', v'] #[hn?, hv?])
  let tdFn? ← match ← checkListAppHdr a0 b0 ``List.take 3 with
    | some fn => pure (some fn)
    | none => checkListAppHdr a0 b0 ``List.drop 3
  if let some fn := tdFn? then
    let (n, xs) := (a0.getArg! 1, a0.getArg! 2)
    let (n', xs') := (b0.getArg! 1, b0.getArg! 2)
    let some hn? ← proveArgL n n' | return none
    let some hxs? ← stepRec xs xs' | return none
    return some (← finishCongr a0 b0 fn #[n, xs] #[n', xs'] #[hn?, hxs?])
  if let some fn ← checkListAppHdr a0 b0 ``List.cons 3 then
    let (x, xs) := (a0.getArg! 1, a0.getArg! 2)
    let (x', xs') := (b0.getArg! 1, b0.getArg! 2)
    let some hx? ← proveArgL x x' | return none
    let some hxs? ← stepRec xs xs' | return none
    return some (← finishCongr a0 b0 fn #[x, xs] #[x', xs'] #[hx?, hxs?])
  if let (some (xs, ys), some (xs', ys')) := (FC.listAppendView? a0, FC.listAppendView? b0) then
    let some hxs? ← stepRec xs xs' | return none
    let some hys? ← stepRec ys ys' | return none
    let pf? ← catchCtxMeta none do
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

private def tryExpandLoop (stepSub : Expr → Expr → ListM (Option FC.Pf))
    (isLeft : Bool) (other : Expr) (eqs : Array (Expr × Expr)) :
    Nat → Nat → ListM (Option FC.Pf)
  | 0, _ => pure none
  | rem + 1, i => do
    let (rhs, pf) := eqs[i]!
    let res? ← if isLeft then stepSub rhs other else stepSub other rhs
    match res? with
    | some hRest? =>
      let h? ← catchCtxMeta none do
        let p ← if isLeft then pure pf else mkEqSymm pf
        if isLeft then FC.pTrans (some p) hRest?
        else FC.pTrans hRest? (some p)
      return some h?
    | none => tryExpandLoop stepSub isLeft other eqs rem (i + 1)

private def tryExpandListFVar (ctx : ListChainCtx)
    (stepSub : Expr → Expr → ListM (Option FC.Pf))
    (isLeft : Bool) (fv : FVarId) (other : Expr) : ListM (Option FC.Pf) := do
  let some eqs := ctx.eqMap[fv]? | return none
  tryExpandLoop stepSub isLeft other eqs eqs.size 0

private def proveListChainGo (ctx : ListChainCtx) :
    Nat → Nat → Expr → Expr → ListM (Option FC.Pf)
  | 0, _, _, _ => pure none
  | totalFuel + 1, expandFuel, x, y => do
    if x == y then return some none
    let x0 := x.consumeMData
    let y0 := y.consumeMData
    if x0 == y0 then return ← wrapListChainRes x y x0 y0 (some none)
    if let some pf ← catchGC none (FC.egraphEq? x0 y0) then
      return ← wrapListChainRes x y x0 y0 (some (some pf))
    let st ← ctx.stRef.get
    if let some cached := st.memo[(x0, y0)]? then
      return ← wrapListChainRes x y x0 y0 cached
    if st.active.contains (x0, y0) then return none
    ctx.stRef.modify fun s => { s with active := s.active.insert (x0, y0) }
    let stepSame := proveListChainGo ctx totalFuel expandFuel
    let res? ←
      if let some pf? ← matchListStruct stepSame x0 y0 then
        pure (some pf?)
      else if expandFuel == 0 then
        pure none
      else
        let stepExp := proveListChainGo ctx totalFuel (expandFuel - 1)
        let leftFv? :=
          if x0.isFVar && ctx.eqMap.contains x0.fvarId! then some x0.fvarId! else none
        let rightFv? :=
          if y0.isFVar && ctx.eqMap.contains y0.fvarId! then some y0.fvarId! else none
        let ans? ← match leftFv?, rightFv? with
          | some lf, some rf =>
            let ordL := ctx.orderMap[lf]?.getD 0
            let ordR := ctx.orderMap[rf]?.getD 0
            if ordL ≥ ordR then
              match ← tryExpandListFVar ctx stepExp true lf y0 with
              | some r => pure (some r)
              | none => tryExpandListFVar ctx stepExp false rf x0
            else
              match ← tryExpandListFVar ctx stepExp false rf x0 with
              | some r => pure (some r)
              | none => tryExpandListFVar ctx stepExp true lf y0
          | some lf, none => tryExpandListFVar ctx stepExp true lf y0
          | none, some rf => tryExpandListFVar ctx stepExp false rf x0
          | none, none => pure none
        match ans? with
        | some r => pure (some r)
        | none =>
          if let some pf ← catchGC none (ctx.proveTakeDrop? x0 y0) then
            pure (some (some pf))
          else if let some pf ← catchGC none (ctx.proveTakeDrop? y0 x0) then
            pure (some (some (← catchCtxMeta default (mkEqSymm pf))))
          else pure none
    ctx.stRef.modify fun s =>
      let active' := s.active.erase (x0, y0)
      let memo' := if res?.isSome || expandFuel > 0 then s.memo.insert (x0, y0) res? else s.memo
      { active := active', memo := memo' }
    wrapListChainRes x y x0 y0 res?

private def proveListSetChainEqCore (aTy a b : Expr)
    (proveTakeDrop? : Expr → Expr → FC.GrindContextM (Option Expr)) :
    ListM (Option Expr) := do
  let (eqMap, orderMap) ← catchCtxMeta ({}, {}) (collectListChainMap aTy)
  if eqMap.isEmpty && !isStructuralListHead a && !isStructuralListHead b then
    return none
  let stRef ← IO.mkRef ({} : ListChainState)
  let ctx : ListChainCtx := { eqMap, orderMap, proveTakeDrop?, stRef }
  let res? ← proveListChainGo ctx 65536 32 a b
  match res? with
  | some (some pf) => return some pf
  | some none => return some (← catchCtxMeta default (mkEqRefl a))
  | none => return none

end FC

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
def replacedLen? (L : Expr) : FC.GrindContextM (Option (Expr × Expr)) :=
  withLEnv (replacedLenCore L)

/-- Client API (§13): name every updated list in a heap fact `h`. Each updated list `L` in a
non-dependent data position becomes an opaque variable `pk` (opened from `∃ pk, pk = L`, so the
equation stays available as `pk_h : pk = L`) with `hpk : pk.length = xs.length`; returns `h`
transported to the `pk` spelling by structural congruence (never abstracting into proofs or
dependent arguments). Heap terms and length goals then stay over atoms however many stores
follow. `pk` must not be a `let`: Grind's preprocessor unfolds local definitions, and every
certificate would spell out the list's whole update history, doubling with each store. -/
def atomizeHyp (h : Expr) : FC.GrindContextM Expr :=
  withLEnv (atomizeHypCore h)

/-- Bounded-fuel (`fuel := 32`) structural matcher for multi-hop `List.set`, `List.replicate`,
and `take`/`drop`/`++`/`cons` DAG chains in `lctx`, without unfolding terms into Grind. -/
def proveListSetChainEq? (aTy a b : Expr)
    (proveTakeDrop? : Expr → Expr → FC.GrindContextM (Option Expr)) :
    FC.GrindContextM (Option Expr) :=
  withLEnv (proveListSetChainEqCore aTy a b proveTakeDrop?)

end FC

end

meta section

open Lean Meta

private def hasMod2Pow64 (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isAppOfArity ``HMod.hMod 6 &&
    (sub.getArg! 5).isAppOfArity ``HPow.hPow 6).isSome

private def wnfCanonLoop (env : FC.Wnf.IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr)) :
    Nat → Expr → Option Expr → Array FC.Wnf.RetainedWrap →
    Sym.SymM (Expr × Option Expr × Array FC.Wnf.RetainedWrap)
  | 0, cur, pfAcc?, lastWraps => pure (cur, pfAcc?, lastWraps)
  | rem + 1, cur, pfAcc?, lastWraps => do
    let (next, pf?, activeWraps) ← FC.Wnf.wnfExprSym cur env tier2
    match pf? with
    | none => pure (cur, pfAcc?, lastWraps)
    | some pf =>
      if next == cur then pure (cur, pfAcc?, lastWraps)
      else
        let pfTyped ← mkExpectedTypeHint pf (← mkEq cur next)
        let pfAcc?' ← match pfAcc? with
          | none => pure (some pfTyped)
          | some acc => pure (some (← mkEqTrans acc pfTyped))
        wnfCanonLoop env tier2 rem next pfAcc?' activeWraps

private def runWnfCanonIdx (mvarId : MVarId) (idx : Expr) (env : FC.Wnf.IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.SymM (Expr × Option Expr) :=
  mvarId.withContext do
    let origIdx ← FC.instMeta idx
    let (cur, pfAcc?, lastWraps) ← wnfCanonLoop env tier2 2 origIdx none #[]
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
    let idx ← FC.instMeta idx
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
