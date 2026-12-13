/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.LowerBase

/-!
# Whole-TU Flow-Insensitive `.rodata` Write-Protection Check (`Frontend/C0/RoWritePass.lean`)

Runs an order-independent whole-TU AST fixpoint pass over all C0 `FnDef`s before lowering to reject
writes through read-only `.rodata` / `.data.rel.ro` pointers across:
- `if`/`else` join continuations, loops, `break`, forward `goto`, and inlined helpers;
- integer-arithmetic cast round-trips (`(uint32_t *)((uint64_t)kArr + 0ULL)`);
- stack slots (`&slot`), array slots, field-sensitive struct slots & whole-struct copies,
  nested/pointer-based union punning, and `c0_v4f64_storeu`/`c0_v8f64_storeu` stack buffers;
- forward-declared, mutually recursive, address-taken-parameter, `call_table`, `static const`
  fn-ptr, indirect, out-param, passthrough, and integer-typed pointer-to-pointer calls.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

private structure RoCheckCtx where
  layout : LayoutEnv
  roSyms : Std.HashSet String
  roSymTys : Std.HashMap String C0Type
  addrTaken : Std.HashSet String
  callTableMap : Std.HashMap String ResolvedCallTable
  fnArity : Std.HashMap String Nat
  fnSigs : Std.HashMap String (C0Type × List C0Type)
  fnParamAbi : Std.HashMap String (List Ty) := {}
  curFn : String := ""
  roParamReached : Std.HashSet (String × Nat) := {}

private structure RoParamPath where
  paramIdx : Nat
  segs : List (List String)
  pendingAddr : Bool := false
  overflow : Bool := false
  deriving BEq, Hashable, Inhabited

private structure RoCheckFnState where
  roVars : Std.HashSet String := {}
  varTys : Std.HashMap String C0Type := {}
  paramAliases : Std.HashMap String (Std.HashSet Nat) := {}
  paramFieldAliases : Std.HashMap String (Std.HashSet (Nat × List String)) := {}
  paramDerefFields : Std.HashMap String (Std.HashSet (Nat × List String)) := {}
  paramAccessPaths : Std.HashMap String (Std.HashSet RoParamPath) := {}
  addrOfLocal : Std.HashMap String (Std.HashSet String) := {}
  mutFlags : Array Bool := #[]
  mutFields : Std.HashSet (Nat × List String) := {}
  derefMutFields : Std.HashSet (Nat × List String) := {}
  derefMutSegs : Std.HashSet (Nat × List (List String)) := {}
  retRo : Bool := false
  retRoFields : Std.HashSet (List String) := {}
  retParamFields : Std.HashSet (Nat × List String) := {}
  retFieldParamFields : Std.HashSet (List String × Nat × List String) := {}
  outRoFields : Std.HashSet (Nat × List String) := {}
  outParamFields : Std.HashSet (Nat × List String × Nat × List String) := {}
  derefOutRoFields : Std.HashSet (Nat × List (List String)) := {}
  derefOutParamFields :
    Std.HashSet (Nat × List (List String) × Nat × List (List String)) := {}
  newReached : Std.HashSet (String × Nat) := {}

private def roMaxDerefDepth : Nat := 4

private def roCapFlds (fs : List String) : List String :=
  fs.take 4

private def roAppendFldsNoCycle (a b : List String) : List String :=
  (a ++ b).take 4

private def roIsUnionType (layout : LayoutEnv) (ty : C0Type) : Bool :=
  match resolveType layout ty with
  | .ok (.unionRef _) => true
  | .ok (.anonAggregate true _) => true
  | _ => false

private def roIsUnionOrArrayType (layout : LayoutEnv) (ty : C0Type) : Bool :=
  roIsUnionType layout ty ||
  match resolveType layout ty with
  | .ok (.array _ _) => true
  | _ => false

private def roDedup (xs : List String) : List String :=
  (xs.foldl (fun (acc : Std.HashSet String × List String) s =>
    if acc.1.contains s then acc else (acc.1.insert s, s :: acc.2)) ({}, [])).2.reverse

private def roResolveKeyType? (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (key : String) : Option C0Type :=
  let chars := key.toList
  let nStars := (chars.takeWhile (· == '*')).length
  let core := String.ofList (chars.drop nStars)
  match core.splitOn "." with
  | [] => none
  | root :: flds =>
    let ty0? := varTys.get? root <|> ctx.roSymTys.get? root
    match ty0? with
    | none => none
    | some ty0 =>
      let peeled? := (List.range nStars).foldlM (fun t _ =>
        match resolveType ctx.layout t with
        | .ok (.ptr elem) | .ok (.array elem _) => some elem
        | _ => none) ty0
      match peeled? with
      | none => none
      | some baseTy =>
        let fin? := flds.foldlM (fun t fld =>
          match lookupField ctx.layout t fld with
          | .ok (.regular _ fty _) => some fty
          | _ => none) baseTy
        fin?.bind fun t => (resolveType ctx.layout t).toOption

private def roAppendFieldKey (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (baseKey fld : String) (baseIsUnionOrArr : Bool := false) : String :=
  if baseIsUnionOrArr then
    baseKey
  else
    match roResolveKeyType? ctx varTys baseKey with
    | some ty => if roIsUnionOrArrayType ctx.layout ty then baseKey else s!"{baseKey}.{fld}"
    | none =>
      if (baseKey.splitOn ".").length > 8 then baseKey
      else s!"{baseKey}.{fld}"

private def roAppendFieldSuffix (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (baseKey : String) (flds : List String) : String :=
  flds.foldl (fun acc f => roAppendFieldKey ctx varTys acc f) baseKey

private def roInferExprType? (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr)
    (decayArray : Bool := true) : Option C0Type :=
  let lookupVar (nm : String) : Except String C0Type :=
    match st.varTys.get? nm with
    | some t => .ok t
    | none =>
      match ctx.roSymTys.get? nm with
      | some t => .ok t
      | none =>
        match ctx.fnSigs.get? nm with
        | some (r, ps) => .ok (.fnPtr r ps)
        | none => .error nm
  let lookupFnRet (nm : String) : Except String C0Type :=
    match ctx.fnSigs.get? nm with
    | some (r, _) => .ok r
    | none => .error nm
  (inferExprType ctx.layout lookupVar lookupFnRet e (decayArray := decayArray)
    (isFnSym := ctx.fnSigs.contains)).toOption

private def roDropDotPrefixFlds (pfx k : String) : List String :=
  (String.ofList (k.toList.drop pfx.length)).splitOn "."

private def roInferResolvedType? (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr)
    (decayArray : Bool := false) : Option C0Type :=
  (roInferExprType? ctx st e decayArray).bind fun t => (resolveType ctx.layout t).toOption

private def roBaseExprIsUnionOrArr (ctx : RoCheckCtx) (st : RoCheckFnState)
    (base : Expr) (isArrow : Bool) : Bool :=
  match roInferResolvedType? ctx st base isArrow with
  | some (.ptr agg) => isArrow && roIsUnionOrArrayType ctx.layout agg
  | some rty => !isArrow && roIsUnionOrArrayType ctx.layout rty
  | none => false

private partial def roFieldKeyOfExpr (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → Option String
  | .var nm => some nm
  | .field base fld =>
    let isUA := roBaseExprIsUnionOrArr ctx st base false
    (roFieldKeyOfExpr ctx st base).map (roAppendFieldKey ctx st.varTys · fld isUA)
  | _ => none

private partial def roLValExpr? : LVal → Option Expr
  | .var nm => some (.var nm)
  | .deref p => some (.unary .deref p)
  | .arrow p f => some (.arrow p f)
  | .index a i => some (.index a i)
  | .dot b f => (roLValExpr? b).map (.field · f)

private partial def roFieldKeyOfLVal (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → Option String
  | .var nm => some nm
  | .dot base fld =>
    let isUA := match roLValExpr? base with
      | some e => roBaseExprIsUnionOrArr ctx st e false
      | none => false
    (roFieldKeyOfLVal ctx st base).map (roAppendFieldKey ctx st.varTys · fld isUA)
  | _ => none

private partial def roExprRootVar : Expr → Option String
  | .var nm => some nm
  | .field base _ => roExprRootVar base
  | .index arr _ => roExprRootVar arr
  | _ => none

private partial def roLValRootVar : LVal → Option String
  | .var nm => some nm
  | .dot base _ => roLValRootVar base
  | .index arr _ => roExprRootVar arr
  | _ => none

private def roIsLocalArrayVar (ctx : RoCheckCtx) (st : RoCheckFnState) (nm : String) : Bool :=
  !ctx.roSyms.contains nm &&
    (((st.varTys.get? nm).bind fun t => (resolveType ctx.layout t).toOption) matches
      some (.array _ _))

private def roIsLocalArrayExpr (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  (roInferResolvedType? ctx st e false matches some (.array _ _)) &&
    !(roExprRootVar e).any ctx.roSyms.contains

private def roIsFnPtrVar (ctx : RoCheckCtx) (st : RoCheckFnState) (fn : String) : Bool :=
  st.varTys.contains fn || ctx.roSymTys.contains fn

private def roCallReturnsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String) (fn : String) : Bool :=
  let key := (parseCallTableCallee? fn).getD fn
  roRet.contains key ||
  match ctx.callTableMap.get? key with
  | some ct => ct.tbl.targets.any roRet.contains
  | none => false

private def roResolveSig (layout : LayoutEnv) (ret : C0Type) (ps : List C0Type) :
    Option (C0Type × List C0Type) :=
  match resolveType layout ret, ps.mapM (resolveType layout) with
  | .ok r, .ok rs => some (r, rs)
  | _, _ => none

private def roCalleeFnSig? (ctx : RoCheckCtx) (st : RoCheckFnState) (callee : Expr) :
    Option (C0Type × List C0Type) :=
  match roInferResolvedType? ctx st callee true with
  | some (.fnPtr r ps) | some (.ptr (.fnPtr r ps)) => some (r, ps)
  | _ => none

private def roCallIndTargetMatches (ctx : RoCheckCtx) (st : RoCheckFnState)
    (callee : Expr) (arity : Nat) (tgt : String) : Bool :=
  match roCalleeFnSig? ctx st callee with
  | some (_, ps) =>
    match ps.flatMapM (fun t => (lowerParamTys ctx.layout t).toOption),
        ctx.fnParamAbi.get? tgt with
    | some cAbi, some tAbi => cAbi == tAbi
    | _, _ => ctx.fnArity.get? tgt == some arity
  | none => ctx.fnArity.get? tgt == some arity

private def roPtrSymTarget (v : String) : String :=
  if (v.toList.takeWhile (· == '*')).length ≥ roMaxDerefDepth then v else s!"*{v}"

private def roExprIsPtrLike (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.ptr _) | .ok (.array _ _) | .ok (.int _ _) | .ok (.fnPtr _ _) => true
    | _ => false
  | none => true

private def roExprIsStructVal (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferResolvedType? ctx st e false with
  | some (.structRef _) | some (.anonAggregate false _) => true
  | _ => false

private def roDerefAddrTargets (st : RoCheckFnState)
    (tgts : List String) (isPtrLike : Bool) (allowSubfield : Bool := false) : List String :=
  let direct := roDedup <| tgts.flatMap fun v => (st.addrOfLocal.getD v {}).toList
  let found :=
    if !direct.isEmpty then direct
    else if isPtrLike || allowSubfield then
      roDedup <| tgts.flatMap fun v =>
        let pfx := v ++ "."
        st.addrOfLocal.toList.flatMap fun (k, s) =>
          if k.startsWith pfx then s.toList else []
    else []
  if found.isEmpty && isPtrLike then roDedup (tgts.map roPtrSymTarget) else found

private def roTypedKeysAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (ty? : Option C0Type) (keys lookupKeys : List String) : List String :=
  let direct := roDedup <| lookupKeys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
  match ty? with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) => roDedup keys
    | .ok (.ptr _) | .ok (.int _ _) | .ok (.fnPtr _ _) =>
      if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct
    | _ => direct
  | none =>
    if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct

private def roFieldAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (e : Expr) (keys structKeys : List String) : List String :=
  roTypedKeysAddrTargets ctx st (roInferExprType? ctx st e false) keys (keys ++ structKeys)

private def roUnionPSet {α : Type} [BEq α] [Hashable α]
    (a b : Std.HashSet α) : Std.HashSet α :=
  b.fold (fun acc x => acc.insert x) a

private def roExtendParamFields (s : Std.HashSet (Nat × List String))
    (flds : List String) (skip : Bool := false) : Std.HashSet (Nat × List String) :=
  if skip || flds.isEmpty then s
  else s.fold (fun acc (i, fs) => acc.insert (i, roAppendFldsNoCycle fs flds)) {}

private def roPathAppendField (segs : List (List String)) (fld : String) : List (List String) :=
  match segs.reverse with
  | [] => [[fld]]
  | last :: initRev => (initRev.reverse) ++ [roAppendFldsNoCycle last [fld]]

private def roPathAppendFields (p : List (List String) × Bool × Bool) (flds : List String)
    (skip : Bool := false) : List (List String) × Bool × Bool :=
  if skip || flds.isEmpty then p
  else (flds.foldl roPathAppendField p.1, p.2.1, p.2.2)

private def roPathDeref (p : List (List String) × Bool × Bool) : List (List String) × Bool × Bool :=
  if p.2.1 then (p.1, false, p.2.2)
  else if p.1.length ≥ roMaxDerefDepth then (p.1, false, true)
  else (p.1 ++ [[]], false, p.2.2)

private def roPathDerefFields (p : RoParamPath) (flds : List String := []) :
    List (List String) × Bool × Bool :=
  roPathAppendFields (roPathDeref (p.segs, p.pendingAddr, p.overflow)) (roCapFlds flds)

private def roMapFieldPaths (s : Std.HashSet RoParamPath) (fld : String)
    (skip : Bool := false) : Std.HashSet RoParamPath :=
  if skip then s
  else s.fold (fun acc p =>
    acc.insert { p with segs := roPathAppendField p.segs fld }) {}

private def roMapAppendFields (s : Std.HashSet RoParamPath)
    (flds : List String) (skip : Bool := false) : Std.HashSet RoParamPath :=
  if skip || flds.isEmpty then s
  else s.fold (fun acc p =>
    let (segs', pend', ovf') := roPathAppendFields (p.segs, p.pendingAddr, p.overflow) flds
    acc.insert { p with segs := segs', pendingAddr := pend', overflow := ovf' }) {}

private def roMapDerefPaths (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p =>
    let (segs', pend', ovf') := roPathDeref (p.segs, p.pendingAddr, p.overflow)
    acc.insert { p with segs := segs', pendingAddr := pend', overflow := ovf' }) {}

private def roMapArrowPaths (s : Std.HashSet RoParamPath) (fld : String)
    (skip : Bool := false) : Std.HashSet RoParamPath :=
  roMapFieldPaths (roMapDerefPaths s) fld skip

private def roMarkPendingAddr (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p => acc.insert { p with pendingAddr := true }) {}

private def roIsVecLoadu (fn : String) : Bool :=
  fn == "c0_v4f64_loadu" || fn == "c0_v4f64_loadu_f32" || fn == "c0_v8f64_loadu"

private def roVecLoaduArgs? (ctx : RoCheckCtx) (st : RoCheckFnState) : Expr → Option (List Expr)
  | .call fn args => if !roIsFnPtrVar ctx st fn && roIsVecLoadu fn then some args else none
  | _ => none

private def roDirectIntrinsicArgs? (ctx : RoCheckCtx) (st : RoCheckFnState)
    (allowCallTable : Bool := false) : Expr → Option (List Expr)
  | .call fn args =>
    if !roIsFnPtrVar ctx st fn && (allowCallTable || (parseCallTableCallee? fn).isNone) &&
        roPreservingIntrinsic fn then
      some args
    else none
  | _ => none

private def roLookupCallTable? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → Option (ResolvedCallTable × List Expr)
  | .call fn args =>
    (parseCallTableCallee? fn).bind fun tblNm =>
      (ctx.callTableMap.get? tblNm).map (·, args.drop 1)
  | .callInd (.index (.var tblNm) _) args =>
    if !roIsFnPtrVar ctx st tblNm then
      (ctx.callTableMap.get? tblNm).map (·, args)
    else none
  | _ => none

private def roCalleeTargetsWithDisp (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → List (String × String × List Expr)
  | e@(.call fn args) =>
    if roIsFnPtrVar ctx st fn then
      let tgts := ctx.addrTaken.toList.filter (roCallIndTargetMatches ctx st (.var fn) args.length)
      tgts.map ("<indirect>", ·, args)
    else if let some (ct, realArgs) := roLookupCallTable? ctx st e then
      let disp := (parseCallTableCallee? fn).getD fn
      ct.tbl.targets.map (disp, ·, realArgs)
    else [(fn, fn, args)]
  | e@(.callInd callee args) =>
    if let some (ct, realArgs) := roLookupCallTable? ctx st e then
      ct.tbl.targets.map (ct.tbl.name, ·, realArgs)
    else
      let tgts := ctx.addrTaken.toList.filter (roCallIndTargetMatches ctx st callee args.length)
      tgts.map ("<indirect>", ·, args)
  | _ => []

private def roCalleeTargets (ctx : RoCheckCtx) (st : RoCheckFnState) (c : Expr) :
    List (String × List Expr) :=
  (roCalleeTargetsWithDisp ctx st c).map fun (_, tgt, rArgs) => (tgt, rArgs)

private def roCalleeRetArgFields (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (c : Expr) : List (Expr × List String) :=
  (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
    (fnSums.getD tgt {}).retParamFields.filterMap fun (i, flds) =>
      rArgs[i]?.map (·, flds)

mutual
  private partial def roAddrOfBaseTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → List String
    | .var nm => [nm]
    | .field base fld =>
      match roFieldKeyOfExpr ctx st (.field base fld) with
      | some key => [key]
      | none =>
        let isUA := roBaseExprIsUnionOrArr ctx st base false
        (roAddrOfBaseTargets ctx st fnSums base).map (roAppendFieldKey ctx st.varTys · fld isUA)
    | .index arr _ =>
      match roInferResolvedType? ctx st arr false with
      | some (.ptr _) => roExprAddrTargets ctx st fnSums arr
      | some (.array _ _) => roAddrOfBaseTargets ctx st fnSums arr
      | _ => (roExprRootVar arr).toList
    | .unary .deref p => roExprAddrTargets ctx st fnSums p
    | .arrow p fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st p true
      (roExprAddrTargets ctx st fnSums p).map (roAppendFieldKey ctx st.varTys · fld isUA)
    | _ => []

  private partial def roExprStructKeys (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → List String
    | .var nm => [nm]
    | .field base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base false
      roDedup <| (roExprStructKeys ctx st fnSums base).map
        (roAppendFieldKey ctx st.varTys · fld isUA)
    | .arrow base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      roDedup <| (roExprAddrTargets ctx st fnSums base).map
        (roAppendFieldKey ctx st.varTys · fld isUA)
    | .unary .deref p => roExprAddrTargets ctx st fnSums p
    | .index arr _ =>
      if roInferResolvedType? ctx st arr false matches some (.array _ _) then
        roAddrOfBaseTargets ctx st fnSums arr
      else roExprAddrTargets ctx st fnSums arr
    | .ternary _ t f =>
      roDedup (roExprStructKeys ctx st fnSums t ++ roExprStructKeys ctx st fnSums f)
    | .cast _ e => roExprStructKeys ctx st fnSums e
    | c@(.call _ _) | c@(.callInd _ _) =>
      roDedup <| (roCalleeRetArgFields ctx st fnSums c).flatMap fun (a, flds) =>
        let ks := roExprStructKeys ctx st fnSums a
        if flds.isEmpty then ks else ks.map (roAppendFieldSuffix ctx st.varTys · flds)
    | _ => []

  private partial def roExprAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → List String
    | .var nm => roTypedKeysAddrTargets ctx st (roInferExprType? ctx st (.var nm) false) [nm] [nm]
    | e@(.field base _) =>
      roFieldAddrTargets ctx st e (roAddrOfBaseTargets ctx st fnSums e)
        (roAddrOfBaseTargets ctx st fnSums base)
    | e@(.arrow base fld) =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      let structKeys := roExprAddrTargets ctx st fnSums base
      roFieldAddrTargets ctx st e
        (structKeys.map (roAppendFieldKey ctx st.varTys · fld isUA)) structKeys
    | e@(.index base _) =>
      match roInferResolvedType? ctx st base false with
      | some (.array elemTy _) =>
        let keys := roAddrOfBaseTargets ctx st fnSums base
        roTypedKeysAddrTargets ctx st (some elemTy) keys keys
      | _ =>
        roDerefAddrTargets st (roExprAddrTargets ctx st fnSums base)
          (roExprIsPtrLike ctx st e) (!roExprIsStructVal ctx st e)
    | .unary .addrOf sub => roDedup (roAddrOfBaseTargets ctx st fnSums sub)
    | e@(.unary .deref sub) =>
      roDerefAddrTargets st (roExprAddrTargets ctx st fnSums sub)
        (roExprIsPtrLike ctx st e) (!roExprIsStructVal ctx st e)
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprAddrTargets ctx st fnSums e
    | .ternary _ t e =>
      roDedup (roExprAddrTargets ctx st fnSums t ++ roExprAddrTargets ctx st fnSums e)
    | .binary op l r =>
      if roPreservingBinOp op then
        roDedup (roExprAddrTargets ctx st fnSums l ++ roExprAddrTargets ctx st fnSums r)
      else []
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roDirectIntrinsicArgs? ctx st true c then
        roDedup (args.flatMap (roExprAddrTargets ctx st fnSums))
      else
        roDedup <| (roCalleeRetArgFields ctx st fnSums c).flatMap fun (a, flds) =>
          if flds.isEmpty then roExprAddrTargets ctx st fnSums a
          else
            let sks := roExprStructKeys ctx st fnSums a
            roFieldAddrTargets ctx st c (sks.map (roAppendFieldSuffix ctx st.varTys · flds)) sks
    | _ => []
end

private def roExprLocalArrayKey? (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) :
    Option String :=
  if !(roInferResolvedType? ctx st e false matches some (.array _ _)) then none
  else match roFieldKeyOfExpr ctx st e with
    | some key => some key
    | none =>
      (roExprRootVar e).bind fun rootNm =>
        match (st.varTys.get? rootNm).bind fun t => (resolveType ctx.layout t).toOption with
        | some (.ptr _) => none
        | some _ => some rootNm
        | none =>
          if st.varTys.contains rootNm then some rootNm else none

private def roStripPrefix? (pfx xs : List String) : Option (List String) :=
  if pfx.length ≤ xs.length && xs.take pfx.length == pfx then
    some (xs.drop pfx.length)
  else none

private def roKeySubfieldIsRo (st : RoCheckFnState) (key : String) : Bool :=
  st.roVars.contains key ||
  st.roVars.toList.any fun k => k.startsWith (key ++ ".")

private def roKeyOrPrefixIsRo (st : RoCheckFnState) (key : String) : Bool :=
  let rec go (pfx : String) : List String → Bool
    | [] => false
    | part :: rest =>
      let cur := if pfx.isEmpty then part else s!"{pfx}.{part}"
      st.roVars.contains cur || go cur rest
  go "" (key.splitOn ".")

private def roKeyDotCount (key : String) : Nat :=
  (key.splitOn ".").length - 1

private def roExprMayHoldPtr (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferResolvedType? ctx st e false with
  | some ty =>
    match ty with
    | .bool | .f32 => false
    | .int _ w => w ≥ 64
    | _ => true
  | none => true

mutual
  private partial def roAddrOfIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) : Expr → Bool
    | .var nm => ctx.roSyms.contains nm
    | .field base fld =>
      match roFieldKeyOfExpr ctx st (.field base fld) with
      | some _ => (roExprRootVar base).any ctx.roSyms.contains
      | none => roAddrOfIsRo ctx roRet fnSums st base
    | .index arr _ =>
      if (roExprLocalArrayKey? ctx st arr).isSome then
        (roExprRootVar arr).any ctx.roSyms.contains
      else
        roExprIsRo ctx roRet fnSums st arr
    | .unary .deref p | .arrow p _ => roExprIsRo ctx roRet fnSums st p
    | sub => roExprIsRo ctx roRet fnSums st sub

  private partial def roExprFieldIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
      (e : Expr) (flds : List String) (capped : Bool := false) : Bool :=
    let isCapped := capped || flds.length ≥ 4
    if flds.isEmpty && !isCapped then
      roExprIsRo ctx roRet fnSums st e
    else if roExprIsRo ctx roRet fnSums st e then true
    else
      ((roExprStructKeys ctx st fnSums e).any fun sk =>
        let k := roAppendFieldSuffix ctx st.varTys sk flds
        let kCap := roAppendFieldSuffix ctx st.varTys sk (roCapFlds flds)
        let hit (c : String) :=
          ctx.roSyms.contains c || roKeyOrPrefixIsRo st c ||
          (if isCapped || roKeyDotCount c ≥ 4 then roKeySubfieldIsRo st c else false)
        hit k || hit kCap) ||
      match e with
      | .cast _ sub => roExprFieldIsRo ctx roRet fnSums st sub flds isCapped
      | .ternary _ t el =>
        roExprFieldIsRo ctx roRet fnSums st t flds isCapped ||
        roExprFieldIsRo ctx roRet fnSums st el flds isCapped
      | .field base fld =>
        if (roFieldKeyOfExpr ctx st e).isNone then
          let (root, chain) := collectFieldChain base [fld]
          roExprFieldIsRo ctx roRet fnSums st root (chain ++ flds) isCapped
        else false
      | c@(.call _ _) | c@(.callInd _ _) =>
        (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
          let sum := fnSums.getD tgt {}
          sum.retRoFields.any (fun rf => rf.isPrefixOf flds || (isCapped && flds.isPrefixOf rf)) ||
          sum.retParamFields.any (fun (srcIdx, srcFlds) =>
            (rArgs[srcIdx]?).any fun a =>
              roExprFieldIsRo ctx roRet fnSums st a (roCapFlds (srcFlds ++ flds)) isCapped) ||
          sum.retFieldParamFields.any fun (retFlds, srcIdx, srcFlds) =>
            match roStripPrefix? retFlds flds, rArgs[srcIdx]? with
            | some rem, some a =>
              roExprFieldIsRo ctx roRet fnSums st a (roCapFlds (srcFlds ++ rem)) isCapped
            | _, _ =>
              if isCapped && flds.isPrefixOf retFlds then
                (rArgs[srcIdx]?).any fun a =>
                  roExprFieldIsRo ctx roRet fnSums st a (roCapFlds srcFlds) true
              else false
      | _ => false

  private partial def roExprContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) : Bool :=
    roExprIsRo ctx roRet fnSums st e ||
    (roExprAddrTargets ctx st fnSums e).any fun k =>
      ctx.roSyms.contains k || roKeyOrPrefixIsRo st k || roKeySubfieldIsRo st k

  private partial def roExprAddrFieldContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
      (ptrE : Expr) (flds : List String) : Bool :=
    roExprIsRo ctx roRet fnSums st ptrE ||
    (roExprAddrTargets ctx st fnSums ptrE).any fun tgt =>
      let k := roAppendFieldSuffix ctx st.varTys tgt flds
      let kCap := roAppendFieldSuffix ctx st.varTys tgt (roCapFlds flds)
      let hit (c : String) :=
        ctx.roSyms.contains c || roKeyOrPrefixIsRo st c || roKeySubfieldIsRo st c
      hit k || hit kCap

  private partial def roExprIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) : Expr → Bool
    | .var nm =>
      ctx.roSyms.contains nm || (!roIsLocalArrayVar ctx st nm && st.roVars.contains nm)
    | .cast _ e => roExprIsRo ctx roRet fnSums st e
    | .unary .addrOf sub => roAddrOfIsRo ctx roRet fnSums st sub
    | e@(.unary .deref sub) =>
      if !roExprMayHoldPtr ctx st e then false
      else
        let checkKey (v : String) : Bool :=
          ctx.roSyms.contains v || roKeyOrPrefixIsRo st v ||
          (if roExprIsStructVal ctx st e then false else roKeySubfieldIsRo st v)
        roExprIsRo ctx roRet fnSums st sub ||
        (roExprAddrTargets ctx st fnSums sub).any checkKey
    | .unary _ e => roExprIsRo ctx roRet fnSums st e
    | .binary op l r =>
      if roPreservingBinOp op then
        roExprIsRo ctx roRet fnSums st l || roExprIsRo ctx roRet fnSums st r
      else false
    | .ternary _ t e =>
      roExprIsRo ctx roRet fnSums st t || roExprIsRo ctx roRet fnSums st e
    | e@(.field base fld) =>
      if !roExprMayHoldPtr ctx st e then false
      else if roIsLocalArrayExpr ctx st e then
        roExprIsRo ctx roRet fnSums st base
      else
        match roFieldKeyOfExpr ctx st e with
        | some key =>
          roKeyOrPrefixIsRo st key || roExprIsRo ctx roRet fnSums st base
        | none =>
          let keys := roAddrOfBaseTargets ctx st fnSums e
          let baseKeys := roAddrOfBaseTargets ctx st fnSums base
          let (root, chain) := collectFieldChain base [fld]
          roExprIsRo ctx roRet fnSums st base ||
          roExprFieldIsRo ctx roRet fnSums st root chain ||
          keys.any (fun k => ctx.roSyms.contains k || roKeyOrPrefixIsRo st k) ||
          baseKeys.any (fun bk => ctx.roSyms.contains bk || roKeyOrPrefixIsRo st bk)
    | e@(.arrow base fld) =>
      if !roExprMayHoldPtr ctx st e then false
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        roExprIsRo ctx roRet fnSums st base ||
        (roExprAddrTargets ctx st fnSums base).any fun v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          ctx.roSyms.contains v || roKeyOrPrefixIsRo st v || roKeyOrPrefixIsRo st key
    | e@(.index arr _) =>
      if !roExprMayHoldPtr ctx st e then false
      else
        let checkKey (k : String) : Bool :=
          ctx.roSyms.contains k || roKeyOrPrefixIsRo st k ||
          (if roExprIsStructVal ctx st e then false else roKeySubfieldIsRo st k)
        roExprIsRo ctx roRet fnSums st arr ||
        (match roInferExprType? ctx st arr false with
         | some ty =>
           if resolveType ctx.layout ty matches .ok (.ptr _) then
             (roExprAddrTargets ctx st fnSums arr).any checkKey
           else (roAddrOfBaseTargets ctx st fnSums arr).any checkKey
         | none => (roExprAddrTargets ctx st fnSums arr).any checkKey)
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roVecLoaduArgs? ctx st c then
        args.any (roExprContentIsRo ctx roRet fnSums st)
      else if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.any (roExprIsRo ctx roRet fnSums st)
      else
        (match c with | .call fn _ => roCallReturnsRo ctx roRet fn | _ => false) ||
        (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
          let sum := fnSums.getD tgt {}
          roRet.contains tgt || sum.retRoFields.any (·.isEmpty) ||
          sum.retParamFields.any (fun (i, flds) =>
            (rArgs[i]?).any (roExprFieldIsRo ctx roRet fnSums st · flds)) ||
          sum.retFieldParamFields.any fun (retFlds, i, flds) =>
            retFlds.isEmpty && (rArgs[i]?).any (roExprFieldIsRo ctx roRet fnSums st · flds)
    | _ => false
end

private partial def roFoldExprFieldTarget {α : Type}
    (ctx : RoCheckCtx) (st : RoCheckFnState) (fnSums : Std.HashMap String RoFnSummary)
    (empty : α) (union : α → α → α)
    (fromKey : String → List String → Bool → α)
    (fromArg : Expr → List String → Bool → α)
    (e : Expr) (flds : List String) (capped : Bool := false) : α :=
  let isCapped := capped || flds.length ≥ 4
  let keysAcc :=
    if flds.isEmpty && !isCapped then empty
    else (roExprStructKeys ctx st fnSums e).foldl
      (fun acc sk => union acc (fromKey sk flds isCapped)) empty
  let stepArg (acc : α) (a : Expr) (subFlds : List String) : α :=
    let direct := fromArg a subFlds isCapped
    let nested :=
      if subFlds.isEmpty && !isCapped then empty
      else roFoldExprFieldTarget ctx st fnSums empty union fromKey fromArg a subFlds isCapped
    union acc (union direct nested)
  let exprAcc := match e with
    | .cast _ sub =>
      roFoldExprFieldTarget ctx st fnSums empty union fromKey fromArg sub flds isCapped
    | .ternary _ t el =>
      union
        (roFoldExprFieldTarget ctx st fnSums empty union fromKey fromArg t flds isCapped)
        (roFoldExprFieldTarget ctx st fnSums empty union fromKey fromArg el flds isCapped)
    | .field base fld =>
      if (roFieldKeyOfExpr ctx st e).isNone then
        let (root, chain) := collectFieldChain base [fld]
        roFoldExprFieldTarget ctx st fnSums empty union fromKey fromArg root (chain ++ flds)
          isCapped
      else empty
    | c@(.call _ _) | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
        let sum := fnSums.getD tgt {}
        let acc1 := sum.retParamFields.foldl (fun acc2 (i, pFlds) =>
          match rArgs[i]? with
          | some a => stepArg acc2 a (roCapFlds (pFlds ++ flds))
          | none => acc2) acc
        sum.retFieldParamFields.foldl (fun acc2 (retFlds, i, srcFlds) =>
          match roStripPrefix? retFlds flds, rArgs[i]? with
          | some rem, some a => stepArg acc2 a (roCapFlds (srcFlds ++ rem))
          | _, _ =>
            if isCapped && flds.isPrefixOf retFlds then
              match rArgs[i]? with
              | some a => stepArg acc2 a (roCapFlds srcFlds)
              | none => acc2
            else acc2) acc1) empty
    | _ => empty
  union keysAcc exprAcc

mutual
  private partial def roExprFieldParamFields (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String)
      (capped : Bool := false) : Std.HashSet (Nat × List String) :=
    roFoldExprFieldTarget ctx st fnSums {} roUnionPSet
      (fun sk fs isCapped =>
        let acc1 := (List.range fs.length).foldl (fun a i =>
          let pfx := fs.take (i + 1)
          let rem := fs.drop (i + 1)
          let k := roAppendFieldSuffix ctx st.varTys sk pfx
          (st.paramFieldAliases.getD k {}).fold (fun a2 (cIdx, cFlds) =>
            a2.insert (cIdx, roAppendFldsNoCycle cFlds rem)) a) {}
        let kFull := roAppendFieldSuffix ctx st.varTys sk fs
        let kCap := roAppendFieldSuffix ctx st.varTys sk (roCapFlds fs)
        if isCapped || roKeyDotCount kFull ≥ 4 || roKeyDotCount kCap ≥ 4 then
          let pfx1 := kFull ++ "."
          let pfx2 := kCap ++ "."
          st.paramFieldAliases.fold (fun a ak pfSet =>
            if ak.startsWith pfx1 || ak.startsWith pfx2 then
              pfSet.fold (fun a2 (cIdx, cFlds) => a2.insert (cIdx, cFlds)) a
            else a) acc1
        else acc1)
      (fun a subFlds isCapped =>
        let direct := roExtendParamFields (roExprParamFields ctx st fnSums a) subFlds
        if subFlds.isEmpty && isCapped then
          (roExprStructKeys ctx st fnSums a).foldl (fun s sk =>
            let pfx := sk ++ "."
            st.paramFieldAliases.fold (fun s2 ak pfSet =>
              if ak.startsWith pfx then pfSet.fold (fun s3 p => s3.insert p) s2 else s2) s)
            direct
        else direct)
      e flds capped

  private partial def roExprFieldParamDerefFields (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String)
      (capped : Bool := false) : Std.HashSet (Nat × List String) :=
    roFoldExprFieldTarget ctx st fnSums {} roUnionPSet
      (fun sk fs isCapped =>
        let acc1 := (List.range fs.length).foldl (fun a i =>
          let pfx := fs.take (i + 1)
          let k := roAppendFieldSuffix ctx st.varTys sk pfx
          roUnionPSet a (st.paramDerefFields.getD k {})) {}
        let kFull := roAppendFieldSuffix ctx st.varTys sk fs
        let kCap := roAppendFieldSuffix ctx st.varTys sk (roCapFlds fs)
        if isCapped || roKeyDotCount kFull ≥ 4 || roKeyDotCount kCap ≥ 4 then
          let pfx1 := kFull ++ "."
          let pfx2 := kCap ++ "."
          st.paramDerefFields.fold (fun a ak pdSet =>
            if ak.startsWith pfx1 || ak.startsWith pfx2 then roUnionPSet a pdSet else a) acc1
        else acc1)
      (fun a subFlds _ =>
        roExtendParamFields (roExprParamDerefFields ctx st fnSums a) subFlds)
      e flds capped

  private partial def roExprFieldParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String)
      (capped : Bool := false) : Std.HashSet RoParamPath :=
    roFoldExprFieldTarget ctx st fnSums {} roUnionPSet
      (fun sk fs isCapped =>
        let acc1 := (List.range fs.length).foldl (fun a i =>
          let pfx := fs.take (i + 1)
          let rem := fs.drop (i + 1)
          let k := roAppendFieldSuffix ctx st.varTys sk pfx
          roUnionPSet a (roMapAppendFields (st.paramAccessPaths.getD k {}) rem)) {}
        let kFull := roAppendFieldSuffix ctx st.varTys sk fs
        let kCap := roAppendFieldSuffix ctx st.varTys sk (roCapFlds fs)
        if isCapped || roKeyDotCount kFull ≥ 4 || roKeyDotCount kCap ≥ 4 then
          let pfx1 := kFull ++ "."
          let pfx2 := kCap ++ "."
          st.paramAccessPaths.fold (fun a ak paSet =>
            if ak.startsWith pfx1 || ak.startsWith pfx2 then roUnionPSet a paSet else a) acc1
        else acc1)
      (fun a subFlds _ => roMapAppendFields (roExprParamPaths ctx st fnSums a) subFlds)
      e flds capped

  private partial def roExprParamFields (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → Std.HashSet (Nat × List String)
    | .var nm => st.paramFieldAliases.getD nm {}
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprParamFields ctx st fnSums e
    | .binary op l r =>
      if roPreservingBinOp op then
        roUnionPSet (roExprParamFields ctx st fnSums l) (roExprParamFields ctx st fnSums r)
      else {}
    | .ternary _ t e =>
      roUnionPSet (roExprParamFields ctx st fnSums t) (roExprParamFields ctx st fnSums e)
    | e@(.unary .deref sub) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
          roUnionPSet acc (st.paramFieldAliases.getD v {})) {}
    | .unary .addrOf sub =>
      match sub with
      | .unary .deref p => roExprParamFields ctx st fnSums p
      | .arrow p fld =>
        roExtendParamFields (roExprParamFields ctx st fnSums p) [fld]
          (roBaseExprIsUnionOrArr ctx st p true)
      | .index arr _ =>
        if roInferResolvedType? ctx st arr false matches some (.ptr _) then
          roExprParamFields ctx st fnSums arr
        else {}
      | .field base _ => roExprParamFields ctx st fnSums (.unary .addrOf base)
      | _ => {}
    | e@(.field base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let fromBase :=
          roExtendParamFields (roExprParamFields ctx st fnSums base) [fld]
            (roBaseExprIsUnionOrArr ctx st base false)
        match roFieldKeyOfExpr ctx st e with
        | some key => roUnionPSet (st.paramFieldAliases.getD key {}) fromBase
        | none =>
          let keys := roAddrOfBaseTargets ctx st fnSums e
          let (root, chain) := collectFieldChain base [fld]
          let fromCall := roExprFieldParamFields ctx st fnSums root chain
          let acc0 := roUnionPSet (roUnionPSet fromBase fromCall)
            (roExprParamFields ctx st fnSums (.unary .addrOf base))
          keys.foldl (fun acc k => roUnionPSet acc (st.paramFieldAliases.getD k {})) acc0
    | e@(.arrow base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        let acc0 := roExtendParamFields (roExprParamFields ctx st fnSums base) [fld] isUA
        (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          roUnionPSet acc (st.paramFieldAliases.getD key {})) acc0
    | e@(.index arr _) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        match roInferExprType? ctx st arr false with
        | some ty =>
          if resolveType ctx.layout ty matches .ok (.ptr _) then
            (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramFieldAliases.getD v {}))
              (roExprParamFields ctx st fnSums arr)
          else
            let acc0 := roExprParamFields ctx st fnSums arr
            (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramFieldAliases.getD v {})) acc0
        | none => roExprParamFields ctx st fnSums arr
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamFields ctx st fnSums a)) {}
      else
        (roCalleeRetArgFields ctx st fnSums c).foldl (fun acc (a, flds) =>
          roUnionPSet acc (roExtendParamFields (roExprParamFields ctx st fnSums a) flds)) {}
    | _ => {}

  private partial def roExprParamDerefFields (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → Std.HashSet (Nat × List String)
    | .var nm => st.paramDerefFields.getD nm {}
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprParamDerefFields ctx st fnSums e
    | .binary op l r =>
      if roPreservingBinOp op then
        roUnionPSet (roExprParamDerefFields ctx st fnSums l)
          (roExprParamDerefFields ctx st fnSums r)
      else {}
    | .ternary _ t e =>
      roUnionPSet (roExprParamDerefFields ctx st fnSums t)
        (roExprParamDerefFields ctx st fnSums e)
    | e@(.unary .deref sub) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let acc0 := roUnionPSet (roExprParamDerefFields ctx st fnSums sub)
          (roExprParamFields ctx st fnSums sub)
        (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
          roUnionPSet acc (st.paramDerefFields.getD v {})) acc0
    | e@(.field base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base false
        let acc0 := roExtendParamFields (roExprParamDerefFields ctx st fnSums base) [fld] isUA
        match roFieldKeyOfExpr ctx st e with
        | some key => roUnionPSet acc0 (st.paramDerefFields.getD key {})
        | none =>
          let (root, chain) := collectFieldChain base [fld]
          let acc1 := roUnionPSet acc0 (roExprFieldParamDerefFields ctx st fnSums root chain)
          (roAddrOfBaseTargets ctx st fnSums e).foldl (fun acc k =>
            roUnionPSet acc (st.paramDerefFields.getD k {})) acc1
    | e@(.arrow base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        let fromPtr := roExtendParamFields (roExprParamFields ctx st fnSums base) [fld] isUA
        let fromDeref :=
          roExtendParamFields (roExprParamDerefFields ctx st fnSums base) [fld] isUA
        let acc0 := roUnionPSet fromDeref fromPtr
        (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          roUnionPSet acc (st.paramDerefFields.getD key {})) acc0
    | e@(.index arr _) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let acc0 := roExprParamDerefFields ctx st fnSums arr
        match roInferExprType? ctx st arr false with
        | some ty =>
          if resolveType ctx.layout ty matches .ok (.ptr _) then
            let acc1 := roUnionPSet acc0 (roExprParamFields ctx st fnSums arr)
            (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramDerefFields.getD v {})) acc1
          else
            (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramDerefFields.getD v {})) acc0
        | none => acc0
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roVecLoaduArgs? ctx st c then
        args.foldl (fun acc a =>
          roUnionPSet (roUnionPSet acc (roExprParamDerefFields ctx st fnSums a))
            (roExprParamFields ctx st fnSums a)) {}
      else if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamDerefFields ctx st fnSums a)) {}
      else
        let fromRet := (roCalleeRetArgFields ctx st fnSums c).foldl (fun acc (a, _) =>
          roUnionPSet acc (roExprParamDerefFields ctx st fnSums a)) {}
        if roExprIsStructVal ctx st c then fromRet
        else
          (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
            (fnSums.getD tgt {}).retFieldParamFields.foldl (fun acc2 (retFlds, i, _) =>
              if retFlds.isEmpty then
                match rArgs[i]? with
                | some a => roUnionPSet acc2 (roExprParamDerefFields ctx st fnSums a)
                | none => acc2
              else acc2) acc) fromRet
    | _ => {}

  private partial def roExprParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) :
      Expr → Std.HashSet RoParamPath
    | .var nm => st.paramAccessPaths.getD nm {}
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprParamPaths ctx st fnSums e
    | .binary op l r =>
      if roPreservingBinOp op then
        roUnionPSet (roExprParamPaths ctx st fnSums l) (roExprParamPaths ctx st fnSums r)
      else {}
    | .ternary _ t e =>
      roUnionPSet (roExprParamPaths ctx st fnSums t) (roExprParamPaths ctx st fnSums e)
    | e@(.unary .deref sub) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let acc0 := roMapDerefPaths (roExprParamPaths ctx st fnSums sub)
        (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
          roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
    | .unary .addrOf sub =>
      match sub with
      | .unary .deref p => roExprParamPaths ctx st fnSums p
      | .arrow p fld =>
        let isUA := roBaseExprIsUnionOrArr ctx st p true
        roMarkPendingAddr (roMapArrowPaths (roExprParamPaths ctx st fnSums p) fld isUA)
      | .index arr _ =>
        match roInferResolvedType? ctx st arr false with
        | some (.ptr _) => roExprParamPaths ctx st fnSums arr
        | some (.array _ _) => roMarkPendingAddr (roExprParamPaths ctx st fnSums arr)
        | _ => {}
      | .field base fld =>
        let isUA := roBaseExprIsUnionOrArr ctx st base false
        roMarkPendingAddr (roMapFieldPaths (roExprParamPaths ctx st fnSums base) fld isUA)
      | .var nm => roMarkPendingAddr (st.paramAccessPaths.getD nm {})
      | _ => {}
    | e@(.field base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base false
        let fromBase := roMapFieldPaths (roExprParamPaths ctx st fnSums base) fld isUA
        match roFieldKeyOfExpr ctx st e with
        | some key => roUnionPSet (st.paramAccessPaths.getD key {}) fromBase
        | none =>
          let keys := roAddrOfBaseTargets ctx st fnSums e
          let (root, chain) := collectFieldChain base [fld]
          let fromCall := roExprFieldParamPaths ctx st fnSums root chain
          let acc0 := roUnionPSet fromBase fromCall
          keys.foldl (fun acc k => roUnionPSet acc (st.paramAccessPaths.getD k {})) acc0
    | e@(.arrow base fld) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        let acc0 := roMapArrowPaths (roExprParamPaths ctx st fnSums base) fld isUA
        (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          roUnionPSet acc (st.paramAccessPaths.getD key {})) acc0
    | e@(.index arr _) =>
      if !roExprMayHoldPtr ctx st e then {}
      else
        match roInferExprType? ctx st arr false with
        | some ty =>
          if resolveType ctx.layout ty matches .ok (.ptr _) then
            let acc0 := roMapDerefPaths (roExprParamPaths ctx st fnSums arr)
            (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
          else
            let acc0 := roExprParamPaths ctx st fnSums arr
            (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
        | none => roMapDerefPaths (roExprParamPaths ctx st fnSums arr)
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roVecLoaduArgs? ctx st c then
        args.foldl (fun acc a =>
          let ps := roExprParamPaths ctx st fnSums a
          roUnionPSet (roUnionPSet acc ps) (roMapDerefPaths ps)) {}
      else if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamPaths ctx st fnSums a)) {}
      else
        let fromRet := (roCalleeRetArgFields ctx st fnSums c).foldl (fun acc (a, flds) =>
          roUnionPSet acc (roMapAppendFields (roExprParamPaths ctx st fnSums a) flds)) {}
        if roExprIsStructVal ctx st c then fromRet
        else
          (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
            (fnSums.getD tgt {}).retFieldParamFields.foldl (fun acc2 (retFlds, i, srcFlds) =>
              if retFlds.isEmpty then
                match rArgs[i]? with
                | some a =>
                  roUnionPSet acc2 (roMapAppendFields (roExprParamPaths ctx st fnSums a) srcFlds)
                | none => acc2
              else acc2) acc) fromRet
    | _ => {}
end

private partial def roLValStorePtr? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → Option Expr
  | .deref p => some p
  | .arrow p _ => some p
  | .index (.var nm) _ =>
    if (((st.varTys.get? nm).bind fun t => (resolveType ctx.layout t).toOption) matches
        some (.ptr _)) || ctx.roSyms.contains nm then
      some (.var nm)
    else none
  | .index arr _ =>
    if (roExprLocalArrayKey? ctx st arr).isSome &&
        !(roExprRootVar arr).any ctx.roSyms.contains then
      none
    else
      some arr
  | .dot base _ => roLValStorePtr? ctx st base
  | .var _ => none

private def roLValFieldSteps (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → List (String × Bool)
  | .arrow base fld => [(fld, roBaseExprIsUnionOrArr ctx st base true)]
  | .dot base fld =>
    let isUA := match roLValExpr? base with
      | some e => roBaseExprIsUnionOrArr ctx st e false
      | none => false
    roLValFieldSteps ctx st base ++ [(fld, isUA)]
  | _ => []

private def roAppendLValSuffix (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (baseKey : String) (steps : List (String × Bool)) : String :=
  steps.foldl (fun acc (f, isUA) => roAppendFieldKey ctx varTys acc f isUA) baseKey

private partial def roLValFallbackKey? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → Option String
  | .dot base _ => roLValFallbackKey? ctx st base
  | .index arr _ =>
    match roExprLocalArrayKey? ctx st arr with
    | some key => some key
    | none => roExprRootVar arr
  | lv => roLValRootVar lv

private def roUnionKeySet {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap String (Std.HashSet α)) (key : String)
    (s : Std.HashSet α) : Std.HashMap String (Std.HashSet α) :=
  if s.isEmpty then m else m.insert key (roUnionPSet (m.getD key {}) s)

private def roCopyMapPrefix {α : Type} [BEq α] [Hashable α] (mapKey : String → Option String)
    (m : Std.HashMap String (Std.HashSet α)) : Std.HashMap String (Std.HashSet α) :=
  m.toList.foldl (fun cur (k, s) =>
    match mapKey k with | some dk => roUnionKeySet cur dk s | none => cur) m

private def roRecordKeyAliases (st : RoCheckFnState) (key : String)
    (pSet : Std.HashSet Nat) (pfSet pdSet : Std.HashSet (Nat × List String))
    (addrs : List String)
    (paSet : Std.HashSet RoParamPath := {}) : RoCheckFnState :=
  let addrSet := addrs.foldl (·.insert ·) (st.addrOfLocal.getD key {})
  { st with
    paramAliases := roUnionKeySet st.paramAliases key pSet
    paramFieldAliases := roUnionKeySet st.paramFieldAliases key pfSet
    paramDerefFields := roUnionKeySet st.paramDerefFields key pdSet
    paramAccessPaths := roUnionKeySet st.paramAccessPaths key paSet
    addrOfLocal := if addrs.isEmpty then st.addrOfLocal else st.addrOfLocal.insert key addrSet }

private def roCopyStructSubfields (ctx : RoCheckCtx) (st : RoCheckFnState)
    (srcKey dstKey : String) : RoCheckFnState :=
  let pfx := srcKey ++ "."
  let mapKey (k : String) : Option String :=
    if k == srcKey then some dstKey
    else if k.startsWith pfx then
      some (roAppendFieldSuffix ctx st.varTys dstKey (roDropDotPrefixFlds pfx k))
    else none
  let ro0 := if ctx.roSyms.contains srcKey then st.roVars.insert dstKey else st.roVars
  let roVars := st.roVars.toList.foldl (fun acc k =>
    match mapKey k with | some dk => acc.insert dk | none => acc) ro0
  { st with
    roVars
    paramAliases := roCopyMapPrefix mapKey st.paramAliases
    paramFieldAliases := roCopyMapPrefix mapKey st.paramFieldAliases
    paramDerefFields := roCopyMapPrefix mapKey st.paramDerefFields
    paramAccessPaths := roCopyMapPrefix mapKey st.paramAccessPaths
    addrOfLocal := roCopyMapPrefix mapKey st.addrOfLocal }

private partial def roFieldValueExprTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String) :
    List String × List RoParamPath :=
  match e with
  | .cast _ sub => roFieldValueExprTargets ctx st fnSums sub flds
  | .ternary _ t el =>
    let (k1, p1) := roFieldValueExprTargets ctx st fnSums t flds
    let (k2, p2) := roFieldValueExprTargets ctx st fnSums el flds
    let ps := roUnionPSet (p1.foldl (·.insert ·) {}) (p2.foldl (·.insert ·) {})
    (roDedup (k1 ++ k2), ps.toList)
  | f@(.field base fld) =>
    if (roFieldKeyOfExpr ctx st f).isNone then
      let (root, chain) := collectFieldChain base [fld]
      roFieldValueExprTargets ctx st fnSums root (chain ++ flds)
    else
      let sks := roExprStructKeys ctx st fnSums e
      let fKeys := sks.map (roAppendFieldSuffix ctx st.varTys · flds)
      let direct := roDedup <| fKeys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
      let pfxKeys :=
        if !direct.isEmpty then direct
        else roDedup <| fKeys.flatMap fun v =>
          let pfx := v ++ "."
          st.addrOfLocal.toList.flatMap fun (k, s) => if k.startsWith pfx then s.toList else []
      let found :=
        if !pfxKeys.isEmpty then pfxKeys
        else
          let skDirect := roDedup <| sks.flatMap fun k => (st.addrOfLocal.getD k {}).toList
          if !skDirect.isEmpty then skDirect
          else roDedup (fKeys.map roPtrSymTarget)
      let paramPs := fKeys.foldl (fun acc fk => roUnionPSet acc (st.paramAccessPaths.getD fk {})) {}
      (found, paramPs.toList)
  | c@(.call _ _) | c@(.callInd _ _) => Id.run do
    let mut keys : List String := []
    let mut paths : Std.HashSet RoParamPath := {}
    for (tgt, rArgs) in roCalleeTargets ctx st c do
      let sum := fnSums.getD tgt {}
      for (srcIdx, pFlds) in sum.retParamFields do
        if let some srcA := rArgs[srcIdx]? then
          let fullSrcFlds := roCapFlds (pFlds ++ flds)
          if fullSrcFlds.isEmpty then
            keys := keys ++ roExprAddrTargets ctx st fnSums srcA
            for p in (roExprParamPaths ctx st fnSums srcA).toList do
              paths := paths.insert p
          else
            let (sks, sps) := roFieldValueExprTargets ctx st fnSums srcA fullSrcFlds
            keys := keys ++ sks
            for p in sps do paths := paths.insert p
      for (retFlds, srcIdx, srcFlds) in sum.retFieldParamFields do
        if let (some rem, some srcA) := (roStripPrefix? retFlds flds, rArgs[srcIdx]?) then
          let fullSrcFlds := roCapFlds (srcFlds ++ rem)
          if fullSrcFlds.isEmpty then
            keys := keys ++ roExprAddrTargets ctx st fnSums srcA
            for p in (roExprParamPaths ctx st fnSums srcA).toList do
              paths := paths.insert p
          else
            let (sks, sps) := roFieldValueExprTargets ctx st fnSums srcA fullSrcFlds
            keys := keys ++ sks
            for p in sps do paths := paths.insert p
    (roDedup keys, paths.toList)
  | _ =>
    let sks := roExprStructKeys ctx st fnSums e
    let fKeys := sks.map (roAppendFieldSuffix ctx st.varTys · flds)
    let direct := roDedup <| fKeys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
    let pfxKeys :=
      if !direct.isEmpty then direct
      else roDedup <| fKeys.flatMap fun v =>
        let pfx := v ++ "."
        st.addrOfLocal.toList.flatMap fun (k, s) => if k.startsWith pfx then s.toList else []
    let found :=
      if !pfxKeys.isEmpty then pfxKeys
      else
        let skDirect := roDedup <| sks.flatMap fun k => (st.addrOfLocal.getD k {}).toList
        if !skDirect.isEmpty then skDirect
        else roDedup (fKeys.map roPtrSymTarget)
    let paramPs := fKeys.foldl (fun acc fk => roUnionPSet acc (st.paramAccessPaths.getD fk {})) {}
    (found, paramPs.toList)

private structure RoExtractedAliases where
  srcRo : Bool
  srcPSet : Std.HashSet Nat
  srcPFs : Std.HashSet (Nat × List String)
  srcPDs : Std.HashSet (Nat × List String)
  srcPAs : Std.HashSet RoParamPath
  srcAddrs : List String

private def roExtractFieldAliases (ctx : RoCheckCtx) (fnSums : Std.HashMap String RoFnSummary)
    (roRet : Std.HashSet String) (cur : RoCheckFnState) (srcA : Expr) (srcFlds : List String) :
    RoExtractedAliases :=
  let srcRo := roExprFieldIsRo ctx roRet fnSums cur srcA srcFlds
  let (fvKeys, fvPaths) :=
    if srcFlds.isEmpty then ([], [])
    else roFieldValueExprTargets ctx cur fnSums srcA srcFlds
  let srcAddrs :=
    if srcFlds.isEmpty then roExprAddrTargets ctx cur fnSums srcA
    else
      roDedup <| fvKeys ++
        (roExprStructKeys ctx cur fnSums srcA).map (roAppendFieldSuffix ctx cur.varTys · srcFlds)
  let srcPFs0 := roExtendParamFields (roExprParamFields ctx cur fnSums srcA) srcFlds
  let srcPFs :=
    if srcFlds.isEmpty then srcPFs0
    else roUnionPSet srcPFs0 (roExprFieldParamFields ctx cur fnSums srcA srcFlds)
  let srcPAs0 := roMapAppendFields (roExprParamPaths ctx cur fnSums srcA) srcFlds
  let srcPAs := fvPaths.foldl (fun acc p => acc.insert p) srcPAs0
  let srcPSet0 := srcPFs.fold (fun m (idx, _) => m.insert idx) {}
  let srcPSet := srcPAs.fold (fun m p => m.insert p.paramIdx) srcPSet0
  let srcPDs0 := roExprParamDerefFields ctx cur fnSums srcA
  let srcPDs :=
    if srcFlds.isEmpty then srcPDs0
    else roUnionPSet srcPDs0 (roExprFieldParamDerefFields ctx cur fnSums srcA srcFlds)
  { srcRo, srcPSet, srcPFs, srcPDs, srcPAs, srcAddrs }

private def roApplyExtractedAliases (cur : RoCheckFnState) (dk : String)
    (info : RoExtractedAliases) : RoCheckFnState :=
  let cur1 := if info.srcRo then { cur with roVars := cur.roVars.insert dk } else cur
  roRecordKeyAliases cur1 dk info.srcPSet info.srcPFs info.srcPDs info.srcAddrs info.srcPAs

private partial def roCollectStructExprTaint (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) :
    List (List String) × List (List String × Nat × List String) := Id.run do
  let mut roPaths : List (List String) := []
  let mut paramPaths : List (List String × Nat × List String) := []
  for sk in roExprStructKeys ctx st fnSums e do
    if ctx.roSyms.contains sk || roKeyOrPrefixIsRo st sk then
      roPaths := [] :: roPaths
    let pfx := sk ++ "."
    for k in st.roVars.toList do
      if k.startsWith pfx then
        roPaths := roCapFlds (roDropDotPrefixFlds pfx k) :: roPaths
    for (k, pfSet) in st.paramFieldAliases.toList do
      if k.startsWith pfx then
        let rf := roCapFlds (roDropDotPrefixFlds pfx k)
        for (cIdx, cFlds) in pfSet.toList do
          paramPaths := (rf, cIdx, cFlds) :: paramPaths
  let rec collectExpr : Expr → List (List String) × List (List String × Nat × List String)
    | .cast _ sub => collectExpr sub
    | .ternary _ t el =>
      let (r1, p1) := collectExpr t
      let (r2, p2) := collectExpr el
      (r1 ++ r2, p1 ++ p2)
    | f@(.field base fld) =>
      if (roFieldKeyOfExpr ctx st f).isNone then
        let (root, chain) := collectFieldChain base [fld]
        let (subRo, subP) := roCollectStructExprTaint ctx roRet fnSums st root
        let r' := subRo.filterMap fun rf =>
          if rf.isPrefixOf chain then some []
          else (roStripPrefix? chain rf).map roCapFlds
        let p' := subP.filterMap fun (rf, cIdx, cFlds) =>
          if rf.isPrefixOf chain then
            some ([], cIdx, roCapFlds (cFlds ++ chain.drop rf.length))
          else (roStripPrefix? chain rf).map fun rest => (roCapFlds rest, cIdx, cFlds)
        (r', p')
      else ([], [])
    | c@(.call _ _) | c@(.callInd _ _) => Id.run do
      let mut rAcc : List (List String) := []
      let mut pAcc : List (List String × Nat × List String) := []
      for (tgt, rArgs) in roCalleeTargets ctx st c do
        let sum := fnSums.getD tgt {}
        if roRet.contains tgt || sum.retRo then
          rAcc := [] :: rAcc
        for rf in sum.retRoFields do
          rAcc := roCapFlds rf :: rAcc
        let allRetFlds := sum.retParamFields.map (fun (i, sf) => ([], i, sf)) ++
          sum.retFieldParamFields
        for (retFlds, srcIdx, srcFlds) in allRetFlds do
          if let some srcA := rArgs[srcIdx]? then
            if roExprFieldIsRo ctx roRet fnSums st srcA srcFlds then
              rAcc := roCapFlds retFlds :: rAcc
            for (cIdx, cFlds) in (roExprParamFields ctx st fnSums srcA).toList do
              pAcc := (roCapFlds retFlds, cIdx, roCapFlds (cFlds ++ srcFlds)) :: pAcc
            if !srcFlds.isEmpty then
              for (cIdx, cFlds) in (roExprFieldParamFields ctx st fnSums srcA srcFlds).toList do
                pAcc := (roCapFlds retFlds, cIdx, cFlds) :: pAcc
            if roExprIsStructVal ctx st srcA then
              let (subRo, subP) := roCollectStructExprTaint ctx roRet fnSums st srcA
              for rf in subRo do
                if rf.isPrefixOf srcFlds then
                  rAcc := roCapFlds retFlds :: rAcc
                else if let some rest := roStripPrefix? srcFlds rf then
                  rAcc := roCapFlds (retFlds ++ rest) :: rAcc
              for (rf, cIdx, cFlds) in subP do
                if rf.isPrefixOf srcFlds then
                  pAcc := (roCapFlds retFlds, cIdx,
                    roCapFlds (cFlds ++ srcFlds.drop rf.length)) :: pAcc
                else if let some rest := roStripPrefix? srcFlds rf then
                  pAcc := (roCapFlds (retFlds ++ rest), cIdx, cFlds) :: pAcc
      return (rAcc, pAcc)
    | _ => ([], [])
  let (eRo, eP) := collectExpr e
  (roPaths ++ eRo, paramPaths ++ eP)

private def roExprHasAnySubfieldRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) : Bool :=
  roExprIsRo ctx roRet fnSums st e ||
  (roExprIsStructVal ctx st e &&
    !(roCollectStructExprTaint ctx roRet fnSums st e).1.isEmpty)

private partial def roApplyCallStructAliases (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
    (dstKey : String) (e : Expr) (stripPfx : List String := []) : RoCheckFnState :=
  match e with
  | .cast _ sub => roApplyCallStructAliases ctx roRet fnSums st dstKey sub stripPfx
  | .ternary _ t el =>
    let st1 := roApplyCallStructAliases ctx roRet fnSums st dstKey t stripPfx
    roApplyCallStructAliases ctx roRet fnSums st1 dstKey el stripPfx
  | f@(.field base fld) =>
    if (roFieldKeyOfExpr ctx st f).isNone then
      let (root, chain) := collectFieldChain base [fld]
      roApplyCallStructAliases ctx roRet fnSums st dstKey root (chain ++ stripPfx)
    else st
  | c@(.call _ _) | c@(.callInd _ _) =>
    (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) => Id.run do
      let mut cur := acc
      let sum := fnSums.getD tgt {}
      if stripPfx.isEmpty && (roRet.contains tgt || sum.retRo) then
        cur := { cur with roVars := cur.roVars.insert dstKey }
      for rf in sum.retRoFields do
        let rel? :=
          if stripPfx.isEmpty then some rf
          else if rf.isPrefixOf stripPfx then some []
          else roStripPrefix? stripPfx rf
        if let some rel := rel? then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          cur := { cur with roVars := cur.roVars.insert dk }
      let allRetFlds := sum.retParamFields.map (fun (i, sf) => ([], i, sf)) ++
        sum.retFieldParamFields
      for (retFlds, srcIdx, srcFlds) in allRetFlds do
        let rel? :=
          if stripPfx.isEmpty then some (retFlds, srcFlds)
          else if retFlds.isPrefixOf stripPfx then
            some ([], roCapFlds (srcFlds ++ stripPfx.drop retFlds.length))
          else (roStripPrefix? stripPfx retFlds).map (·, srcFlds)
        if let (some (rel, srcFlds'), some srcA) := (rel?, rArgs[srcIdx]?) then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          cur := roApplyExtractedAliases cur dk
            (roExtractFieldAliases ctx fnSums roRet cur srcA srcFlds')
          for sk in roExprStructKeys ctx cur fnSums srcA do
            let srcSk :=
              if srcFlds'.isEmpty then sk else roAppendFieldSuffix ctx cur.varTys sk srcFlds'
            cur := roCopyStructSubfields ctx cur srcSk dk
          if roExprIsStructVal ctx cur srcA then
            cur := roApplyCallStructAliases ctx roRet fnSums cur dk srcA srcFlds'
      return cur) st
  | _ => st

private def roMarkParamMut (st : RoCheckFnState) (idx : Nat) (flds : List String) :
    RoCheckFnState :=
  let st := { st with mutFields := st.mutFields.insert (idx, flds) }
  if flds.isEmpty && idx < st.mutFlags.size then
    { st with mutFlags := st.mutFlags.set! idx true }
  else st

private def roRecordMutPath (cur : RoCheckFnState) (p : RoParamPath) : RoCheckFnState :=
  let effSegs := (if p.pendingAddr then p.segs.dropLast else p.segs).map roCapFlds
  match effSegs with
  | [flds] => roMarkParamMut cur p.paramIdx flds
  | [s0, s1] =>
    if s0.isEmpty || s1.isEmpty then
      let flds := if s0.isEmpty then s1 else s0
      { cur with derefMutFields := cur.derefMutFields.insert (p.paramIdx, flds) }
    else
      { cur with derefMutSegs := cur.derefMutSegs.insert (p.paramIdx, [s0, s1]) }
  | _ =>
    if effSegs.length ≥ 3 then
      { cur with derefMutSegs := cur.derefMutSegs.insert (p.paramIdx, effSegs) }
    else cur

private def roRecordOutRo (cur : RoCheckFnState) (idx : Nat)
    (segs : List (List String)) : RoCheckFnState :=
  match segs with
  | [[], flds] => { cur with outRoFields := cur.outRoFields.insert (idx, roCapFlds flds) }
  | _ :: _ :: _ =>
    let capped := segs.map roCapFlds
    { cur with derefOutRoFields := cur.derefOutRoFields.insert (idx, capped) }
  | _ => cur

private def roRecordOutParam (ctx : RoCheckCtx) (cur : RoCheckFnState) (dstIdx : Nat)
    (dstSegs : List (List String)) (srcIdx : Nat) (srcSegs : List (List String)) :
    RoCheckFnState :=
  if !ctx.roParamReached.contains (ctx.curFn, srcIdx) then cur
  else
    let dCapped := dstSegs.map roCapFlds
    let sCapped := srcSegs.map roCapFlds
    if dstIdx == srcIdx && dCapped == sCapped then cur
    else match dCapped, sCapped with
    | [[], dstFlds], [srcFlds] =>
      let op := cur.outParamFields.insert (dstIdx, dstFlds, srcIdx, srcFlds)
      { cur with outParamFields := op }
    | _ :: _ :: _, _ :: _ =>
      let dop := cur.derefOutParamFields.insert (dstIdx, dCapped, srcIdx, sCapped)
      { cur with derefOutParamFields := dop }
    | _, _ => cur

private def roRecordSubOutTaintSegs (ctx : RoCheckCtx) (cur : RoCheckFnState) (dstIdx : Nat)
    (dstSegs : List (List String)) (subRo : List (List String))
    (subP : List (List String × Nat × List String)) : RoCheckFnState :=
  let c1 := subRo.foldl (fun s rf =>
    let p := roPathAppendFields (dstSegs, false, false) rf
    roRecordOutRo s dstIdx p.1) cur
  subP.foldl (fun s (rf, cSrc, cSrcFlds) =>
    let p := roPathAppendFields (dstSegs, false, false) rf
    roRecordOutParam ctx s dstIdx p.1 cSrc [roCapFlds cSrcFlds]) c1

private def roIdxPathDeref (p : RoParamPath) : RoParamPath :=
  let (s, pend, ovf) := roPathDeref (p.segs, p.pendingAddr, p.overflow)
  { p with segs := s, pendingAddr := pend, overflow := ovf }

private def roIdxPathAppendFields (p : RoParamPath) (flds : List String) : RoParamPath :=
  let (s, pend, ovf) := roPathAppendFields (p.segs, p.pendingAddr, p.overflow) flds
  { p with segs := s, pendingAddr := pend, overflow := ovf }

private def roResolveSegsTargetsWithInterm (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (segs : List (List String)) :
    List String × List RoParamPath × List String := Id.run do
  match segs with
  | [] | [_] => ([], [], [])
  | seg0 :: rest =>
    let mut keys : List String := []
    let mut intermKeys : List String := []
    let mut pPaths : Std.HashSet RoParamPath := {}
    let ePaths := (roExprParamPaths ctx st fnSums e).toList
    if seg0.isEmpty then
      keys := roExprAddrTargets ctx st fnSums e
      for p in ePaths do
        pPaths := pPaths.insert (roIdxPathDeref p)
    else
      let (fKeys, fPaths) := roFieldValueExprTargets ctx st fnSums e seg0
      keys := fKeys
      for p in fPaths do
        pPaths := pPaths.insert (roIdxPathDeref p)
      for p in ePaths do
        pPaths := pPaths.insert (roIdxPathDeref (roIdxPathAppendFields p seg0))
    intermKeys := intermKeys ++ keys
    let midSegs := rest.dropLast
    let lastSeg := rest.getLast!
    for seg in midSegs do
      let nextFieldKeys :=
        if seg.isEmpty then keys
        else keys.map (roAppendFieldSuffix ctx st.varTys · seg)
      intermKeys := intermKeys ++ nextFieldKeys
      let mut nextPPaths : Std.HashSet RoParamPath := {}
      for p in pPaths.toList do
        nextPPaths := nextPPaths.insert (roIdxPathDeref (roIdxPathAppendFields p seg))
      for fk in nextFieldKeys do
        for p in (st.paramAccessPaths.getD fk {}).toList do
          nextPPaths := nextPPaths.insert (roIdxPathDeref p)
      keys := roDerefAddrTargets st nextFieldKeys true true
      intermKeys := intermKeys ++ keys
      pPaths := nextPPaths
    let finalKeys := roDedup <|
      if lastSeg.isEmpty then keys
      else keys.map (roAppendFieldSuffix ctx st.varTys · lastSeg)
    let finalPaths := pPaths.toList.map fun p => roIdxPathAppendFields p lastSeg
    (finalKeys, finalPaths, roDedup intermKeys)

private def roResolveSegsTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (segs : List (List String)) :
    List String × List RoParamPath :=
  let (ks, ps, _) := roResolveSegsTargetsWithInterm ctx st fnSums e segs
  (ks, ps)

private def roApplyStoreAliases (ctx : RoCheckCtx) (cur0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (dstKey : String) (rhs : Expr) : RoCheckFnState :=
  let cur2 := roApplyExtractedAliases cur0 dstKey
    (roExtractFieldAliases ctx fnSums roRet cur0 rhs [])
  let cur3 := (roExprStructKeys ctx cur2 fnSums rhs).foldl
    (fun acc sk => roCopyStructSubfields ctx acc sk dstKey) cur2
  if roExprIsStructVal ctx cur3 rhs then
    roApplyCallStructAliases ctx roRet fnSums cur3 dstKey rhs
  else cur3

private def roStripLeadingStars (k : String) : String :=
  String.ofList (k.toList.dropWhile (· == '*'))

private def roStarCount (k : String) : Nat :=
  (k.toList.takeWhile (· == '*')).length

private def roKeyMatchesStars (ctx : RoCheckCtx) (st : RoCheckFnState)
    (k : String) (checkSubfields : Bool) : Bool :=
  let nStars := roStarCount k
  let core := roStripLeadingStars k
  let starHit := (List.range (nStars + 1)).any fun m =>
    let km := String.ofList (List.replicate m '*') ++ core
    ctx.roSyms.contains km || roKeyOrPrefixIsRo st km
  starHit ||
  (if checkSubfields then roKeySubfieldIsRo st k || roKeySubfieldIsRo st core else false)

private def roExprSegsIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr)
    (segs : List (List String)) (checkSubfields : Bool := true) : Bool :=
  match segs with
  | [] => roExprIsRo ctx roRet fnSums st e
  | [flds] => roExprFieldIsRo ctx roRet fnSums st e flds
  | _ =>
    let lastCapped := (segs.getLastD []).length ≥ 4
    roExprIsRo ctx roRet fnSums st e ||
    let (ks, _, intermKs) := roResolveSegsTargetsWithInterm ctx st fnSums e segs
    intermKs.any (roKeyMatchesStars ctx st · false) ||
    ks.any fun k =>
      roKeyMatchesStars ctx st k (checkSubfields || lastCapped || roKeyDotCount k ≥ 4)

private def roPathsHaveReached (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
  ps.any fun p => !p.pendingAddr && ctx.roParamReached.contains (ctx.curFn, p.paramIdx)

private def roPathsHaveReachedOvf (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
  ps.any fun p => p.overflow && ctx.roParamReached.contains (ctx.curFn, p.paramIdx)

private def roPathsHaveReachedDerefOvf (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
  ps.any fun p =>
    (p.overflow || (!p.pendingAddr && p.segs.length ≥ roMaxDerefDepth)) &&
    ctx.roParamReached.contains (ctx.curFn, p.paramIdx)

private def roStructSubParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (e : Expr) : List RoParamPath :=
  if !roExprIsStructVal ctx st e then []
  else (roExprStructKeys ctx st fnSums e).flatMap fun sk =>
    let pfx := sk ++ "."
    st.paramAccessPaths.fold (fun acc ak paSet =>
      if ak.startsWith pfx then paSet.toList ++ acc else acc) []

mutual
  private partial def roExprFieldSubAllParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String) :
      List RoParamPath :=
    if flds.isEmpty then roExprAllParamPaths ctx st fnSums e
    else
      let direct :=
        (roExprParamPaths ctx st fnSums e).toList.map (roIdxPathAppendFields · flds) ++
          (roExprFieldParamPaths ctx st fnSums e flds).toList
      let structSub := (roExprStructKeys ctx st fnSums e).flatMap fun sk =>
        let k := roAppendFieldSuffix ctx st.varTys sk flds
        let pfx := k ++ "."
        st.paramAccessPaths.fold (fun acc ak paSet =>
          if ak == k || ak.startsWith pfx then paSet.toList ++ acc else acc) []
      let extra : List RoParamPath := match e with
        | .cast _ sub => roExprFieldSubAllParamPaths ctx st fnSums sub flds
        | .ternary _ t el =>
          roExprFieldSubAllParamPaths ctx st fnSums t flds ++
            roExprFieldSubAllParamPaths ctx st fnSums el flds
        | .field base fld =>
          if (roFieldKeyOfExpr ctx st e).isNone then
            let (root, chain) := collectFieldChain base [fld]
            roExprFieldSubAllParamPaths ctx st fnSums root (chain ++ flds)
          else []
        | c@(.call _ _) | c@(.callInd _ _) =>
          (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
            let sum := fnSums.getD tgt {}
            let fromRet := sum.retParamFields.flatMap fun (i, sf) =>
              match rArgs[i]? with
              | some a => roExprFieldSubAllParamPaths ctx st fnSums a (roCapFlds (sf ++ flds))
              | none => []
            let fromFieldRet := sum.retFieldParamFields.flatMap fun (rf, i, sf) =>
              match rArgs[i]? with
              | some a =>
                if rf.isPrefixOf flds then
                  roExprFieldSubAllParamPaths ctx st fnSums a
                    (roCapFlds (sf ++ flds.drop rf.length))
                else if flds.isPrefixOf rf then
                  roExprFieldSubAllParamPaths ctx st fnSums a (roCapFlds sf)
                else []
              | none => []
            fromRet ++ fromFieldRet
        | _ => []
      direct ++ structSub ++ extra

  private partial def roExprAllParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) : List RoParamPath :=
    let base := (roExprParamPaths ctx st fnSums e).toList
    let structSub := roStructSubParamPaths ctx st fnSums e
    let extra : List RoParamPath := match e with
      | .cast _ sub => roExprAllParamPaths ctx st fnSums sub
      | .ternary _ t el =>
        roExprAllParamPaths ctx st fnSums t ++ roExprAllParamPaths ctx st fnSums el
      | .field base _ =>
        if (roFieldKeyOfExpr ctx st e).isNone then roExprAllParamPaths ctx st fnSums base else []
      | c@(.call _ _) | c@(.callInd _ _) =>
        (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
          let sum := fnSums.getD tgt {}
          let fromRet := sum.retParamFields.flatMap fun (i, srcFlds) =>
            match rArgs[i]? with
            | some a => roExprFieldSubAllParamPaths ctx st fnSums a srcFlds
            | none => []
          let fromFieldRet := sum.retFieldParamFields.flatMap fun (_, i, srcFlds) =>
            match rArgs[i]? with
            | some a => roExprFieldSubAllParamPaths ctx st fnSums a srcFlds
            | none => []
          fromRet ++ fromFieldRet
      | _ => []
    base ++ structSub ++ extra
end

private def roKeyReachableMayBeRo (ctx : RoCheckCtx) (st : RoCheckFnState)
    (roParamReached : Std.HashSet (String × Nat)) (curFn : String)
    (initKeys : List String) : Bool := Id.run do
  if initKeys.isEmpty then return false
  let mut visited : Std.HashSet String := {}
  let mut work : List String := initKeys
  while !work.isEmpty do
    let k :: rest := work | break
    work := rest
    if !visited.contains k then
      visited := visited.insert k
      if ctx.roSyms.contains k || roKeyOrPrefixIsRo st k || roKeySubfieldIsRo st k then
        return true
      let pfx := k ++ "."
      for (ak, pSet) in st.paramAliases.toList do
        if ak == k || ak.startsWith pfx then
          if pSet.toList.any (fun idx => roParamReached.contains (curFn, idx)) then
            return true
      for (ak, pfSet) in st.paramFieldAliases.toList do
        if ak == k || ak.startsWith pfx then
          if pfSet.toList.any (fun (idx, _) => roParamReached.contains (curFn, idx)) then
            return true
      for (ak, pdSet) in st.paramDerefFields.toList do
        if ak == k || ak.startsWith pfx then
          if pdSet.toList.any (fun (idx, _) => roParamReached.contains (curFn, idx)) then
            return true
      for (ak, paSet) in st.paramAccessPaths.toList do
        if ak == k || ak.startsWith pfx then
          if paSet.toList.any (fun p => roParamReached.contains (curFn, p.paramIdx)) then
            return true
      for (ak, nextSet) in st.addrOfLocal.toList do
        if ak == k || ak.startsWith pfx then
          for nk in nextSet.toList do
            if !visited.contains nk then
              work := nk :: work
  return false

private partial def roArgMayCarryRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
    (roParamReached : Std.HashSet (String × Nat)) (curFn : String) (e : Expr) : Bool :=
  let direct :=
    roExprHasAnySubfieldRo ctx roRet fnSums st e ||
    (roExprParamFields ctx st fnSums e).toList.any
      (fun (idx, _) => roParamReached.contains (curFn, idx)) ||
    (roExprParamDerefFields ctx st fnSums e).toList.any
      (fun (idx, _) => roParamReached.contains (curFn, idx)) ||
    (roExprParamPaths ctx st fnSums e).toList.any
      (fun p => roParamReached.contains (curFn, p.paramIdx)) ||
    roKeyReachableMayBeRo ctx st roParamReached curFn
      (roDedup (roExprAddrTargets ctx st fnSums e ++ roExprStructKeys ctx st fnSums e)) ||
    (roExprIsStructVal ctx st e &&
      (roCollectStructExprTaint ctx roRet fnSums st e).2.any
        (fun (_, idx, _) => roParamReached.contains (curFn, idx)))
  direct ||
  match e with
  | .cast _ sub | .unary .pos sub | .unary .neg sub | .unary .bitnot sub
  | .unary .deref sub =>
    roArgMayCarryRo ctx roRet fnSums st roParamReached curFn sub
  | .ternary _ t el =>
    roArgMayCarryRo ctx roRet fnSums st roParamReached curFn t ||
    roArgMayCarryRo ctx roRet fnSums st roParamReached curFn el
  | .binary op l r =>
    roPreservingBinOp op &&
    (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn l ||
     roArgMayCarryRo ctx roRet fnSums st roParamReached curFn r)
  | .field base _ =>
    (roFieldKeyOfExpr ctx st e).isNone &&
    roArgMayCarryRo ctx roRet fnSums st roParamReached curFn base
  | .index arr _ =>
    roArgMayCarryRo ctx roRet fnSums st roParamReached curFn arr
  | .arrow base _ =>
    match base with
    | .call _ _ | .callInd _ _ | .field _ _ | .ternary _ _ _ | .cast _ _
    | .index _ _ | .unary .deref _ | .arrow _ _ | .binary _ _ _ =>
      roArgMayCarryRo ctx roRet fnSums st roParamReached curFn base
    | _ => false
  | c@(.call _ _) | c@(.callInd _ _) =>
    if let some args := roVecLoaduArgs? ctx st c then
      args.any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)
    else if let some args := roDirectIntrinsicArgs? ctx st false c then
      args.any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)
    else
      (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
        let sum := fnSums.getD tgt {}
        roRet.contains tgt || sum.retRo || !sum.retRoFields.isEmpty ||
        sum.retParamFields.any (fun (i, _) =>
          (rArgs[i]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)) ||
        sum.retFieldParamFields.any (fun (_, i, _) =>
          (rArgs[i]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn))
  | _ => false

private def roApplyCalleeSummary (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (disp : String) (args : List Expr) (sum : RoFnSummary) : Except String RoCheckFnState := do
  let mut cur := st0
  let allMut := sum.mutFields ++
    (sum.mutFlags.zipIdx.filterMap fun (isMut, i) => if isMut then some (i, []) else none)
  for (i, flds) in allMut do
    if let some a := args[i]? then
      let bad :=
        if flds.isEmpty then roExprHasAnySubfieldRo ctx roRet fnSums cur a
        else roExprFieldIsRo ctx roRet fnSums cur a flds
      if bad then
        throw s!"cannot pass read-only .rodata pointer to mutating call '{disp}'"
      let ovfPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else (roExprParamPaths ctx cur fnSums a).toList ++
             (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if roPathsHaveReachedOvf ctx ovfPaths then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only pointer to mutating call '{disp}'"
      let aPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else
          (roExprParamPaths ctx cur fnSums a).toList.map (roIdxPathAppendFields · flds) ++
            (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if flds.isEmpty then
        for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
          cur := roMarkParamMut cur cIdx cFlds
        if roExprIsStructVal ctx cur a then
          for (_, cIdx, cFlds) in (roCollectStructExprTaint ctx roRet fnSums cur a).2 do
            cur := roMarkParamMut cur cIdx cFlds
      else
        for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
          cur := roMarkParamMut cur cIdx (roAppendFldsNoCycle cFlds flds)
        for (cIdx, cFlds) in (roExprFieldParamFields ctx cur fnSums a flds).toList do
          cur := roMarkParamMut cur cIdx cFlds
      for p in aPaths do
        let effLen := (if p.pendingAddr then p.segs.dropLast else p.segs).length
        if effLen ≥ 2 || (flds.isEmpty && effLen == 1) then
          cur := roRecordMutPath cur p
      if aPaths.isEmpty then
        let pds := (roExprParamDerefFields ctx cur fnSums a).toList
        if flds.isEmpty then
          for (cIdx, cFlds) in pds do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
        else
          for (cIdx, cFlds) in pds do
            let dm := cur.derefMutFields.insert (cIdx, roAppendFldsNoCycle cFlds flds)
            cur := { cur with derefMutFields := dm }
          for (cIdx, cFlds) in (roExprFieldParamDerefFields ctx cur fnSums a flds).toList do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
  for (i, flds) in sum.derefMutFields do
    if let some a := args[i]? then
      let valBad := !flds.isEmpty && roExprIsStructVal ctx cur a &&
        (roFieldValueExprTargets ctx cur fnSums a flds).1.any fun k =>
          ctx.roSyms.contains k || roKeyOrPrefixIsRo cur k || roKeySubfieldIsRo cur k
      if roExprAddrFieldContentIsRo ctx roRet fnSums cur a flds || valBad then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      let segs :=
        if flds.isEmpty then [[], []]
        else if roExprIsStructVal ctx cur a then [flds, []]
        else [[], flds]
      let (resKeys, resPaths) := roResolveSegsTargets ctx cur fnSums a segs
      let keyPaths := resKeys.flatMap fun k => (cur.paramAccessPaths.getD k {}).toList
      let aPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else (roExprParamPaths ctx cur fnSums a).toList ++
             (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if roPathsHaveReachedDerefOvf ctx (aPaths ++ resPaths ++ keyPaths) then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only contents to mutating call '{disp}'"
      let mutPaths := resPaths ++ keyPaths
      for p in mutPaths do
        cur := roRecordMutPath cur p
      if mutPaths.isEmpty then
        let pfs0 := roUnionPSet (roExprParamFields ctx cur fnSums a)
          (roExprParamDerefFields ctx cur fnSums a)
        if flds.isEmpty then
          for (cIdx, cFlds) in pfs0.toList do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
          if roExprIsStructVal ctx cur a then
            for (_, cIdx, cFlds) in (roCollectStructExprTaint ctx roRet fnSums cur a).2 do
              cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
            for p in aPaths do
              cur := roRecordMutPath cur (roIdxPathDeref p)
        else
          for (cIdx, cFlds) in pfs0.toList do
            let dm := cur.derefMutFields.insert (cIdx, roAppendFldsNoCycle cFlds flds)
            cur := { cur with derefMutFields := dm }
          let fpfs := roUnionPSet (roExprFieldParamFields ctx cur fnSums a flds)
            (roExprFieldParamDerefFields ctx cur fnSums a flds)
          for (cIdx, cFlds) in fpfs.toList do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
  for (i, segs) in sum.derefMutSegs do
    if let some a := args[i]? then
      if roExprSegsIsRo ctx roRet fnSums cur a segs then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      let (resKeys, resPaths) := roResolveSegsTargets ctx cur fnSums a segs
      let keyPaths := resKeys.flatMap fun k => (cur.paramAccessPaths.getD k {}).toList
      let allPaths := resPaths ++ keyPaths
      if roPathsHaveReachedDerefOvf ctx allPaths then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only contents to mutating call '{disp}'"
      for p in allPaths do
        cur := roRecordMutPath cur p
  for (i, flds) in sum.outRoFields do
    if let some a := args[i]? then
      for tgt in roExprAddrTargets ctx cur fnSums a do
        let k := roAppendFieldSuffix ctx cur.varTys tgt flds
        cur := { cur with roVars := cur.roVars.insert k }
      for p in (roExprParamPaths ctx cur fnSums a).toList do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && tOvf then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          cur := roRecordOutRo cur p.paramIdx tSegs
  let mut outPCache : Std.HashMap (Nat × List String) RoExtractedAliases := {}
  let mut outPDstCache : Std.HashMap Nat (List String × List RoParamPath) := {}
  let mut outPSrcPathCache : Std.HashMap Nat (List RoParamPath) := {}
  for (dstIdx, dstFlds, srcIdx, srcFlds) in sum.outParamFields do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let (dstTgts, dstPaths) ← match outPDstCache.get? dstIdx with
        | some v => pure v
        | none =>
          let v := (roExprAddrTargets ctx cur fnSums dstA,
            (roExprParamPaths ctx cur fnSums dstA).toList)
          outPDstCache := outPDstCache.insert dstIdx v
          pure v
      if !dstTgts.isEmpty || !dstPaths.isEmpty then
        let info ← match outPCache.get? (srcIdx, srcFlds) with
          | some i => pure i
          | none =>
            let i := roExtractFieldAliases ctx fnSums roRet cur srcA srcFlds
            outPCache := outPCache.insert (srcIdx, srcFlds) i
            pure i
        for tgt in dstTgts do
          let dk := roAppendFieldSuffix ctx cur.varTys tgt dstFlds
          cur := roApplyExtractedAliases cur dk info
          if dstFlds.isEmpty && srcFlds.isEmpty then
            for sk in roExprStructKeys ctx cur fnSums srcA do
              cur := roCopyStructSubfields ctx cur sk dk
        let (subRo, subP) :=
          if srcFlds.isEmpty && roExprIsStructVal ctx cur srcA then
            roCollectStructExprTaint ctx roRet fnSums cur srcA
          else ([], [])
        let srcPaths ← match outPSrcPathCache.get? srcIdx with
          | some ps => pure ps
          | none =>
            let ps := (roExprParamPaths ctx cur fnSums srcA).toList
            outPSrcPathCache := outPSrcPathCache.insert srcIdx ps
            pure ps
        let srcFieldPaths :=
          if srcFlds.isEmpty then []
          else (roFieldValueExprTargets ctx cur fnSums srcA srcFlds).2
        let srcAllPaths :=
          if srcFlds.isEmpty then roExprAllParamPaths ctx cur fnSums srcA else srcPaths
        if roPathsHaveReachedOvf ctx srcAllPaths || roPathsHaveReachedOvf ctx srcFieldPaths then
          throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
        let srcMayCarryRo :=
          info.srcRo || !subRo.isEmpty || roPathsHaveReached ctx srcPaths ||
          roPathsHaveReached ctx srcFieldPaths ||
          subP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
          roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn srcA
        for dp in dstPaths do
          let (dSegs, dPend, dOvf) := roPathDerefFields dp dstFlds
          if !dPend && dOvf then
            if srcMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          else if !dPend && dSegs.length ≥ 2 then
            if info.srcRo then
              cur := roRecordOutRo cur dp.paramIdx dSegs
            for sp in srcPaths do
              if !sp.pendingAddr then
                let (sSegs, _, _) :=
                  roPathAppendFields (sp.segs, false, sp.overflow) (roCapFlds srcFlds)
                cur := roRecordOutParam ctx cur dp.paramIdx dSegs sp.paramIdx sSegs
            for sp in srcFieldPaths do
              if !sp.pendingAddr then
                cur := roRecordOutParam ctx cur dp.paramIdx dSegs sp.paramIdx sp.segs
            cur := roRecordSubOutTaintSegs ctx cur dp.paramIdx dSegs subRo subP
  for (i, dstSegs) in sum.derefOutRoFields do
    if let some a := args[i]? then
      let (localKeys, outPaths) := roResolveSegsTargets ctx cur fnSums a dstSegs
      for k in localKeys do
        cur := { cur with roVars := cur.roVars.insert k }
      for p in outPaths do
        if !p.pendingAddr && p.overflow then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if !p.pendingAddr && !p.overflow && p.segs.length ≥ 2 then
          cur := roRecordOutRo cur p.paramIdx p.segs
  let mut dDstCache : Std.HashMap (Nat × List (List String))
      (List String × List RoParamPath) := {}
  let mut dSrcCache : Std.HashMap (Nat × List (List String))
      (Bool × List String × List RoParamPath) := {}
  for (dstIdx, dstSegs, srcIdx, srcSegs) in sum.derefOutParamFields do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let (dstLocalKeys, dstOutPaths) ← match dDstCache.get? (dstIdx, dstSegs) with
        | some v => pure v
        | none =>
          let v := roResolveSegsTargets ctx cur fnSums dstA dstSegs
          dDstCache := dDstCache.insert (dstIdx, dstSegs) v
          pure v
      if !dstLocalKeys.isEmpty || !dstOutPaths.isEmpty then
        let (srcRo, srcLocalKeys, srcOutPaths) ← match dSrcCache.get? (srcIdx, srcSegs) with
          | some v => pure v
          | none =>
            let sRo := roExprSegsIsRo ctx roRet fnSums cur srcA srcSegs (checkSubfields := false)
            let (sKs, sPs) :=
              if srcSegs == [[]] then
                (roExprAddrTargets ctx cur fnSums srcA,
                  (roExprParamPaths ctx cur fnSums srcA).toList)
              else if srcSegs.length == 1 then
                let sf := srcSegs.headD []
                let (ks, ps) := roFieldValueExprTargets ctx cur fnSums srcA sf
                let ps' := ps ++ (roExprParamPaths ctx cur fnSums srcA).toList.map
                  (roIdxPathAppendFields · sf)
                (ks, ps')
              else roResolveSegsTargets ctx cur fnSums srcA srcSegs
            let v := (sRo, sKs, sPs)
            dSrcCache := dSrcCache.insert (srcIdx, srcSegs) v
            pure v
        if roPathsHaveReachedOvf ctx srcOutPaths then
          throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
        for dk in dstLocalKeys do
          if srcSegs == [[]] then
            cur := roApplyStoreAliases ctx cur fnSums roRet dk srcA
          else if srcSegs.length == 1 then
            let info := roExtractFieldAliases ctx fnSums roRet cur srcA (srcSegs.headD [])
            cur := roApplyExtractedAliases cur dk info
          else
            if srcRo then
              cur := { cur with roVars := cur.roVars.insert dk }
            for sk in srcLocalKeys do
              if sk != dk then
                cur := roCopyStructSubfields ctx cur sk dk
            let srcPSet := srcOutPaths.foldl (fun s p => s.insert p.paramIdx) {}
            let srcPASet := srcOutPaths.foldl (fun s p => s.insert p) {}
            let filteredKeys := srcLocalKeys.filter (· != dk)
            cur := roRecordKeyAliases cur dk srcPSet {} {} filteredKeys srcPASet
        let (subRo, subP, subPAs) :=
          if srcSegs == [[]] && roExprIsStructVal ctx cur srcA then
            let (sr, sp) := roCollectStructExprTaint ctx roRet fnSums cur srcA
            (sr, sp, ([] : List (List String × RoParamPath)))
          else if srcSegs.length ≥ 2 then Id.run do
            let mut sr : List (List String) := []
            let mut sp : List (List String × Nat × List String) := []
            let mut spas : List (List String × RoParamPath) := []
            for sk in srcLocalKeys do
              let pfx := sk ++ "."
              for k in cur.roVars.toList do
                if k.startsWith pfx then
                  sr := roCapFlds (roDropDotPrefixFlds pfx k) :: sr
              for (k, pfSet) in cur.paramFieldAliases.toList do
                if k.startsWith pfx then
                  let rf := roCapFlds (roDropDotPrefixFlds pfx k)
                  for (cIdx, cFlds) in pfSet.toList do
                    sp := (rf, cIdx, cFlds) :: sp
              for (k, paSet) in cur.paramAccessPaths.toList do
                if k.startsWith pfx then
                  let rf := roCapFlds (roDropDotPrefixFlds pfx k)
                  for p in paSet.toList do
                    if !p.pendingAddr then
                      spas := (rf, p) :: spas
            (sr, sp, spas)
          else ([], [], [])
        let srcMayCarryRo :=
          srcRo || !subRo.isEmpty || roPathsHaveReached ctx srcOutPaths ||
          subP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
          subPAs.any (fun (_, p) => ctx.roParamReached.contains (ctx.curFn, p.paramIdx)) ||
          roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn srcA
        for dp in dstOutPaths do
          if !dp.pendingAddr && dp.overflow then
            if srcMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          else if !dp.pendingAddr && dp.segs.length ≥ 2 then
            if srcRo then
              cur := roRecordOutRo cur dp.paramIdx dp.segs
            for sp in srcOutPaths do
              if !sp.pendingAddr then
                cur := roRecordOutParam ctx cur dp.paramIdx dp.segs sp.paramIdx sp.segs
            cur := roRecordSubOutTaintSegs ctx cur dp.paramIdx dp.segs subRo subP
            for (rf, sp) in subPAs do
              let p := roPathAppendFields (dp.segs, false, false) rf
              cur := roRecordOutParam ctx cur dp.paramIdx p.1 sp.paramIdx sp.segs
  pure cur

mutual
  private partial def roCheckExprCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) (e : Expr) :
      Except String RoCheckFnState := do
    match e with
    | .cast _ sub | .unary _ sub | .field sub _ | .arrow sub _ =>
      roCheckExprCalls ctx st fnSums roRet sub
    | .binary _ l r | .index l r =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet l
      roCheckExprCalls ctx st1 fnSums roRet r
    | .ternary c t el =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet c
      let st2 ← roCheckExprCalls ctx st1 fnSums roRet t
      roCheckExprCalls ctx st2 fnSums roRet el
    | c@(.call _ _) | c@(.callInd _ _) =>
      let mut cur := st
      let args := match c with
        | .call _ as => as
        | .callInd callee as => callee :: as
        | _ => []
      for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
      match c with
      | .call fn [p, v] =>
        if !roIsFnPtrVar ctx cur fn && (fn == "c0_v4f64_storeu" || fn == "c0_v8f64_storeu") then
          if roExprIsRo ctx roRet fnSums cur p then
            throw s!"cannot pass read-only .rodata pointer to mutating call '{fn}'"
          let pPFs := (roExprParamFields ctx cur fnSums p).toList
          for (pIdx, flds) in pPFs do
            cur := roMarkParamMut cur pIdx flds
          let pPaths := (roExprParamPaths ctx cur fnSums p).toList
          let vPaths := (roExprParamPaths ctx cur fnSums v).toList
          if roPathsHaveReachedOvf ctx vPaths then
            throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
          let vMayCarryRo := roExprIsRo ctx roRet fnSums cur v ||
            roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn v
          for dp in pPaths do
            let (_, tPend, tOvf) := roPathDerefFields dp
            if !tPend && tOvf && vMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          if roExprIsRo ctx roRet fnSums cur v then
            for tgt in roExprAddrTargets ctx cur fnSums p do
              cur := { cur with roVars := cur.roVars.insert tgt }
            for dp in pPaths do
              let (tSegs, tPend, tOvf) := roPathDerefFields dp
              if !tPend && !tOvf && tSegs.length ≥ 2 then
                cur := roRecordOutRo cur dp.paramIdx tSegs
          for sp in vPaths do
            if !sp.pendingAddr then
              for dp in pPaths do
                let (tSegs, tPend, tOvf) := roPathDerefFields dp
                if !tPend && !tOvf && tSegs.length ≥ 2 then
                  cur := roRecordOutParam ctx cur dp.paramIdx tSegs sp.paramIdx sp.segs
          return cur
      | _ => pure ()
      for (disp, tgt, rArgs) in roCalleeTargetsWithDisp ctx cur c do
        for (a, aIdx) in rArgs.zipIdx do
          if !ctx.roParamReached.contains (tgt, aIdx) &&
              roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn a then
            cur := { cur with newReached := cur.newReached.insert (tgt, aIdx) }
        cur ← roApplyCalleeSummary ctx cur fnSums roRet disp rArgs (fnSums.getD tgt {})
      pure cur
    | _ => pure st

  private partial def roCheckLValCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) :
      LVal → Except String RoCheckFnState
    | .var _ => pure st
    | .deref ptr | .arrow ptr _ => roCheckExprCalls ctx st fnSums roRet ptr
    | .index arr idx => do
      let st1 ← roCheckExprCalls ctx st fnSums roRet arr
      roCheckExprCalls ctx st1 fnSums roRet idx
    | .dot base _ => roCheckLValCalls ctx st fnSums roRet base
end

private def roCheckStoreThroughLVal (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (lv : LVal) (rhs? : Option Expr) : Except String RoCheckFnState := do
  let mut cur := st0
  let rhsIsRo := rhs?.any (roExprIsRo ctx roRet fnSums cur)
  if let some ptrE := roLValStorePtr? ctx cur lv then
    if roExprIsRo ctx roRet fnSums cur ptrE then
      throw "cannot write through read-only .rodata pointer"
    let steps := roLValFieldSteps ctx cur lv
    let flds := steps.map Prod.fst
    let ptrPFs := (roExprParamFields ctx cur fnSums ptrE).toList
    for (pIdx, pFlds) in ptrPFs do
      cur := roMarkParamMut cur pIdx (roAppendFldsNoCycle pFlds flds)
    let ptrPaths := (roExprParamPaths ctx cur fnSums ptrE).toList
    for p in ptrPaths do
      let effLen := (if p.pendingAddr then p.segs.dropLast else p.segs).length
      if effLen ≥ 2 then
        cur := roRecordMutPath cur p
    if ptrPaths.isEmpty then
      for (pIdx, pFlds) in (roExprParamDerefFields ctx cur fnSums ptrE).toList do
        let dm := cur.derefMutFields.insert (pIdx, roAppendFldsNoCycle pFlds flds)
        cur := { cur with derefMutFields := dm }
    let tgts := roExprAddrTargets ctx cur fnSums ptrE
    let rhsPaths := match rhs? with
      | some rhs => (roExprParamPaths ctx cur fnSums rhs).toList
      | none => []
    let (rhsSubRo, rhsSubP) := match rhs? with
      | some rhs =>
        if roExprIsStructVal ctx cur rhs then roCollectStructExprTaint ctx roRet fnSums cur rhs
        else ([], [])
      | none => ([], [])
    let rhsAllPaths := match rhs? with
      | some rhs => roExprAllParamPaths ctx cur fnSums rhs
      | none => []
    if roPathsHaveReachedOvf ctx rhsAllPaths then
      throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} levels of indirection"
    let rhsMayCarryRo := rhs?.any fun rhs =>
      rhsIsRo || !rhsSubRo.isEmpty || roPathsHaveReached ctx rhsPaths ||
      rhsSubP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
      roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn rhs
    for p in ptrPaths do
      let (_, tPend, tOvf) := roPathDerefFields p flds
      if !tPend && tOvf then
        if rhsIsRo then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if ctx.roParamReached.contains (ctx.curFn, p.paramIdx) then
          throw s!"cannot write through >={roMaxDerefDepth} derefs on potentially read-only param"
        if rhsMayCarryRo then
          throw s!"cannot store potentially read-only pointer through >={roMaxDerefDepth} derefs"
    if rhsIsRo then
      for v in tgts do
        cur := { cur with roVars := cur.roVars.insert (roAppendLValSuffix ctx cur.varTys v steps) }
      for p in ptrPaths do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          cur := roRecordOutRo cur p.paramIdx tSegs
    if let some rhs := rhs? then
      for v in tgts do
        cur := roApplyStoreAliases ctx cur fnSums roRet
          (roAppendLValSuffix ctx cur.varTys v steps) rhs
      for p in ptrPaths do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          for sp in rhsPaths do
            if !sp.pendingAddr then
              cur := roRecordOutParam ctx cur p.paramIdx tSegs sp.paramIdx sp.segs
          cur := roRecordSubOutTaintSegs ctx cur p.paramIdx tSegs rhsSubRo rhsSubP
  else if let some key := roFieldKeyOfLVal ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only constant .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
  else if let some key := roLValFallbackKey? ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only constant .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
  pure cur

private def roCheckCallStmtTargets (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (lhs : List CallTarget) (callExpr : Expr) : Except String RoCheckFnState := do
  let mut cur ← roCheckExprCalls ctx st0 fnSums roRet callExpr
  for tgt in lhs do
    match tgt with
    | .decl ty nm =>
      cur := { cur with varTys := cur.varTys.insert nm ty }
      cur := roApplyStoreAliases ctx cur fnSums roRet nm callExpr
    | .lval lv =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some callExpr)
    | .discard => pure ()
  pure cur

private partial def roWalkStmts (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) (ss : List Stmt) :
    Except String RoCheckFnState := do
  let mut cur := st0
  for s in ss do
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => pure ()
    | .block bs => cur ← roWalkStmts ctx cur fnSums roRet bs
    | .labelStmt _ inner => cur ← roWalkStmts ctx cur fnSums roRet [inner]
    | .decl ty nm init =>
      cur := { cur with varTys := cur.varTys.insert nm ty }
      if let .expr e := init then
        cur ← roCheckExprCalls ctx cur fnSums roRet e
        cur ← roCheckStoreThroughLVal ctx cur fnSums roRet (.var nm) (some e)
    | .assign lv _ rhs =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckExprCalls ctx cur fnSums roRet rhs
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some rhs)
    | .incDec lv _ =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv none
    | .callStmt lhs fn args =>
      let ce := if roIsFnPtrVar ctx cur fn then .callInd (.var fn) args else .call fn args
      cur ← roCheckCallStmtTargets ctx cur fnSums roRet lhs ce
    | .callIndStmt lhs callee args =>
      cur ← roCheckCallStmtTargets ctx cur fnSums roRet lhs (.callInd callee args)
    | .ifStmt c t e? =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
      cur ← roWalkStmts ctx cur fnSums roRet [t]
      if let some el := e? then cur ← roWalkStmts ctx cur fnSums roRet [el]
    | .whileStmt c b | .doWhileStmt b c =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
      cur ← roWalkStmts ctx cur fnSums roRet [b]
    | .forStmt i? c? stp? b =>
      if let some i := i? then cur ← roWalkStmts ctx cur fnSums roRet [i]
      if let some c := c? then cur ← roCheckExprCalls ctx cur fnSums roRet c
      if let some stp := stp? then cur ← roWalkStmts ctx cur fnSums roRet [stp]
      cur ← roWalkStmts ctx cur fnSums roRet [b]
    | .switchStmt sc arms =>
      cur ← roCheckExprCalls ctx cur fnSums roRet sc
      for arm in arms do cur ← roWalkStmts ctx cur fnSums roRet arm.body
    | .retStmt vs =>
      for v in vs do
        cur ← roCheckExprCalls ctx cur fnSums roRet v
        if roPathsHaveReachedOvf ctx (roExprAllParamPaths ctx cur fnSums v) then
          throw s!"cannot return read-only pointer from >={roMaxDerefDepth} levels of indirection"
        if roExprIsRo ctx roRet fnSums cur v then
          cur := { cur with retRo := true }
        let pfs := roExprParamFields ctx cur fnSums v
        cur := { cur with retParamFields := roUnionPSet cur.retParamFields pfs }
        if roExprIsStructVal ctx cur v then
          let (subRo, subP) := roCollectStructExprTaint ctx roRet fnSums cur v
          for rf in subRo do
            if rf.isEmpty then
              cur := { cur with retRo := true }
            else
              cur := { cur with retRoFields := cur.retRoFields.insert rf }
          for (rf, srcIdx, srcFlds) in subP do
            if rf.isEmpty then
              cur := { cur with retParamFields := cur.retParamFields.insert (srcIdx, srcFlds) }
            else
              let rfp := cur.retFieldParamFields.insert (rf, srcIdx, srcFlds)
              cur := { cur with retFieldParamFields := rfp }
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
  pure cur

private def roStateMeasure (st : RoCheckFnState) : Nat :=
  st.roVars.size + st.mutFields.size + st.derefMutFields.size + st.derefMutSegs.size +
  st.retRoFields.size + st.retParamFields.size + st.retFieldParamFields.size +
  st.outRoFields.size + st.outParamFields.size +
  st.derefOutRoFields.size + st.derefOutParamFields.size +
  st.addrOfLocal.fold (fun a _ s => a + s.size) 0 +
  st.paramAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramFieldAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramDerefFields.fold (fun a _ s => a + s.size) 0 +
  st.paramAccessPaths.fold (fun a _ s => a + s.size) 0

private def roSummaryOfState (st : RoCheckFnState) : RoFnSummary := {
  mutFlags := st.mutFlags.toList
  mutFields := st.mutFields.toList
  derefMutFields := st.derefMutFields.toList
  derefMutSegs := st.derefMutSegs.toList
  retRo := st.retRo
  retRoFields := st.retRoFields.toList
  retParamFields := st.retParamFields.toList
  retFieldParamFields := st.retFieldParamFields.toList
  outRoFields := st.outRoFields.toList
  outParamFields := st.outParamFields.toList
  derefOutRoFields := st.derefOutRoFields.toList
  derefOutParamFields := st.derefOutParamFields.toList
}

private def roSumSize (s : RoFnSummary) : Nat :=
  s.mutFields.length + s.derefMutFields.length + s.derefMutSegs.length + s.retRoFields.length +
  s.retParamFields.length + s.retFieldParamFields.length +
  s.outRoFields.length + s.outParamFields.length +
  s.derefOutRoFields.length + s.derefOutParamFields.length + (if s.retRo then 1 else 0)

private partial def roExprDirectCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String) :
    Expr → List String
  | .cast _ s | .unary _ s | .field s _ | .arrow s _ => roExprDirectCallees ctx fnVars s
  | .binary _ l r | .index l r =>
    roExprDirectCallees ctx fnVars l ++ roExprDirectCallees ctx fnVars r
  | .ternary c t e =>
    roExprDirectCallees ctx fnVars c ++ roExprDirectCallees ctx fnVars t ++
      roExprDirectCallees ctx fnVars e
  | .call fn args =>
    let sub := args.flatMap (roExprDirectCallees ctx fnVars)
    let here :=
      if fnVars.contains fn then ctx.addrTaken.toList
      else if let some tblNm := parseCallTableCallee? fn then
        match ctx.callTableMap.get? tblNm with | some ct => ct.tbl.targets | none => []
      else [fn]
    here ++ sub
  | .callInd callee args =>
    let sub := roExprDirectCallees ctx fnVars callee ++
      args.flatMap (roExprDirectCallees ctx fnVars)
    let here := match callee with
      | .index (.var tblNm) _ =>
        if !fnVars.contains tblNm then
          match ctx.callTableMap.get? tblNm with | some ct => ct.tbl.targets | none => []
        else ctx.addrTaken.toList
      | _ => ctx.addrTaken.toList
    here ++ sub
  | _ => []

private partial def roLValCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String) :
    LVal → List String
  | .var _ => []
  | .deref p | .arrow p _ => roExprDirectCallees ctx fnVars p
  | .index a i =>
    roExprDirectCallees ctx fnVars a ++ roExprDirectCallees ctx fnVars i
  | .dot b _ => roLValCallees ctx fnVars b

private partial def roCollectStmtVarNames (ss : List Stmt) (acc : Std.HashSet String) :
    Std.HashSet String :=
  ss.foldl (fun a s =>
    match s with
    | .decl _ nm _ => a.insert nm
    | .callStmt lhs _ _ | .callIndStmt lhs _ _ =>
      lhs.foldl (fun a' t => match t with | .decl _ nm => a'.insert nm | _ => a') a
    | .block bs => roCollectStmtVarNames bs a
    | .labelStmt _ inner => roCollectStmtVarNames [inner] a
    | .ifStmt _ t e? =>
      let a1 := roCollectStmtVarNames [t] a
      match e? with | some el => roCollectStmtVarNames [el] a1 | none => a1
    | .whileStmt _ b | .doWhileStmt b _ => roCollectStmtVarNames [b] a
    | .forStmt i? _ stp? b =>
      let a1 := match i? with | some i => roCollectStmtVarNames [i] a | none => a
      let a2 := match stp? with | some stp => roCollectStmtVarNames [stp] a1 | none => a1
      roCollectStmtVarNames [b] a2
    | .switchStmt _ arms =>
      arms.foldl (fun a' arm => roCollectStmtVarNames arm.body a') a
    | _ => a) acc

private partial def roCollectStmtsCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String)
    (ss : List Stmt) : List String :=
  ss.flatMap fun s =>
    match s with
    | .decl _ _ (.expr e) => roExprDirectCallees ctx fnVars e
    | .assign lv _ rhs =>
      roLValCallees ctx fnVars lv ++ roExprDirectCallees ctx fnVars rhs
    | .incDec lv _ => roLValCallees ctx fnVars lv
    | .callStmt lhs fn args =>
      let ce := if fnVars.contains fn then .callInd (.var fn) args else .call fn args
      let lcs := lhs.flatMap fun t =>
        match t with | .lval lv => roLValCallees ctx fnVars lv | _ => []
      roExprDirectCallees ctx fnVars ce ++ lcs
    | .callIndStmt lhs callee args =>
      let lcs := lhs.flatMap fun t =>
        match t with | .lval lv => roLValCallees ctx fnVars lv | _ => []
      roExprDirectCallees ctx fnVars (.callInd callee args) ++ lcs
    | .block bs => roCollectStmtsCallees ctx fnVars bs
    | .labelStmt _ inner => roCollectStmtsCallees ctx fnVars [inner]
    | .ifStmt c t e? =>
      roExprDirectCallees ctx fnVars c ++ roCollectStmtsCallees ctx fnVars [t] ++
        (match e? with | some el => roCollectStmtsCallees ctx fnVars [el] | none => [])
    | .whileStmt c b | .doWhileStmt b c =>
      roExprDirectCallees ctx fnVars c ++ roCollectStmtsCallees ctx fnVars [b]
    | .forStmt i? c? stp? b =>
      (match i? with | some i => roCollectStmtsCallees ctx fnVars [i] | none => []) ++
      (match c? with | some c => roExprDirectCallees ctx fnVars c | none => []) ++
      (match stp? with | some stp => roCollectStmtsCallees ctx fnVars [stp] | none => []) ++
      roCollectStmtsCallees ctx fnVars [b]
    | .switchStmt sc arms =>
      roExprDirectCallees ctx fnVars sc ++
        arms.flatMap (fun arm => roCollectStmtsCallees ctx fnVars arm.body)
    | .retStmt vs => vs.flatMap (roExprDirectCallees ctx fnVars)
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      roExprDirectCallees ctx fnVars c
    | _ => []

public section

/-- Whole-TU pre-lowering flow-insensitive `.rodata` write-protection pass. Returns the converged
`RoUnitSummary` (`fnMutatedParams`, `roRetFns`, and per-function field/out-param/passthrough
summaries) for downstream lowering. -/
def checkRoWritesInUnit (layout : LayoutEnv) (allFns : List FnDef)
    (roSyms : Std.HashSet String) (roSymTys : Std.HashMap String C0Type)
    (addrTaken : Std.HashSet String)
    (callTableMap : Std.HashMap String ResolvedCallTable) :
    Except String RoUnitSummary := do
  if roSyms.isEmpty then
    return {}
  let mut fnMut : Std.HashMap String (List Bool) := {}
  let mut fnSums : Std.HashMap String RoFnSummary := {}
  let mut roRet : Std.HashSet String := {}
  for fd in allFns do
    let m0 := List.replicate fd.params.length false
    fnMut := fnMut.insert fd.name m0
    fnSums := fnSums.insert fd.name { mutFlags := m0 }
  let fnArity : Std.HashMap String Nat :=
    allFns.foldl (fun m fd => m.insert fd.name fd.params.length) {}
  let fnSigs : Std.HashMap String (C0Type × List C0Type) :=
    allFns.foldl (fun m fd =>
      match roResolveSig layout fd.retTy (fd.params.map Prod.fst) with
      | some sig => m.insert fd.name sig
      | none => m) {}
  let fnParamAbi : Std.HashMap String (List Ty) :=
    allFns.foldl (fun m fd =>
      match fd.params.flatMapM (fun (t, _) => (lowerParamTys layout t).toOption) with
      | some abi => m.insert fd.name abi
      | none => m) {}
  let ctxBase : RoCheckCtx := {
    layout, roSyms, roSymTys, addrTaken, callTableMap, fnArity, fnSigs, fnParamAbi
  }
  let mut callersOf : Std.HashMap String (List String) := {}
  let roKeys := roSymTys.fold (fun s k _ => s.insert k) {}
  for fd in allFns do
    let v0 := fd.params.foldl (fun s (_, nm) => s.insert nm) roKeys
    let fnVars := roCollectStmtVarNames fd.body v0
    for callee in roDedup (roCollectStmtsCallees ctxBase fnVars fd.body) do
      let prev := callersOf.getD callee []
      if !prev.contains fd.name then
        callersOf := callersOf.insert callee (fd.name :: prev)
  let fnIdxMap : Std.HashMap String Nat :=
    allFns.zipIdx.foldl (fun m (fd, i) => m.insert fd.name i) {}
  let mut dirty : Std.HashSet String := allFns.foldl (fun s fd => s.insert fd.name) {}
  let mut roParamReached : Std.HashSet (String × Nat) := {}
  let maxRounds := 4 * allFns.length + 16
  for _ in [:maxRounds] do
    let mut nextDirty : Std.HashSet String := {}
    for (fd, curIdx) in allFns.zipIdx do
      if dirty.contains fd.name then
        let ctx : RoCheckCtx := { ctxBase with curFn := fd.name, roParamReached }
        let prevSum := fnSums.getD fd.name {}
        let mut st : RoCheckFnState := {
          mutFlags := prevSum.mutFlags.toArray
          mutFields := prevSum.mutFields.foldl (fun s x => s.insert x) {}
          derefMutFields := prevSum.derefMutFields.foldl (fun s x => s.insert x) {}
          derefMutSegs := prevSum.derefMutSegs.foldl (fun s x => s.insert x) {}
          retRo := prevSum.retRo
          retRoFields := prevSum.retRoFields.foldl (fun s x => s.insert x) {}
          retParamFields := prevSum.retParamFields.foldl (fun s x => s.insert x) {}
          retFieldParamFields := prevSum.retFieldParamFields.foldl (fun s x => s.insert x) {}
          outRoFields := prevSum.outRoFields.foldl (fun s x => s.insert x) {}
          outParamFields := prevSum.outParamFields.foldl (fun s x => s.insert x) {}
          derefOutRoFields := prevSum.derefOutRoFields.foldl (fun s x => s.insert x) {}
          derefOutParamFields := prevSum.derefOutParamFields.foldl (fun s x => s.insert x) {}
        }
        for ((pty, pnm), idx) in fd.params.zipIdx do
          st := {
            st with
            varTys := st.varTys.insert pnm pty
            paramAliases := st.paramAliases.insert pnm (({} : Std.HashSet Nat).insert idx)
            paramFieldAliases :=
              let s0 : Std.HashSet (Nat × List String) := {}
              st.paramFieldAliases.insert pnm (s0.insert (idx, []))
            paramAccessPaths :=
              let s0 : Std.HashSet RoParamPath := {}
              st.paramAccessPaths.insert pnm (s0.insert { paramIdx := idx, segs := [[]] })
          }
        let mut converged := false
        let mut iter := 0
        let mut maxInner := max 64 (fd.params.length + st.varTys.size * 4 + 16)
        while iter < maxInner do
          let prevM := roStateMeasure st
          let prevMut := st.mutFlags
          let prevRet := st.retRo
          st ← roWalkStmts ctx st fnSums roRet fd.body
          if iter == 0 then
            maxInner := max 64 (fd.params.length + st.varTys.size * 4 + 16)
          if roStateMeasure st == prevM && st.mutFlags == prevMut && st.retRo == prevRet then
            converged := true
            break
          iter := iter + 1
        if !converged then
          throw <|
            s!"rodata write-check intra-function fixpoint did not converge in '{fd.name}' " ++
            s!"within {maxInner} iterations"
        for (tgt, aIdx) in st.newReached.toList do
          if !roParamReached.contains (tgt, aIdx) then
            roParamReached := roParamReached.insert (tgt, aIdx)
            if fnIdxMap.contains tgt then
              if fnIdxMap.getD tgt 0 ≤ curIdx then
                nextDirty := nextDirty.insert tgt
              else
                dirty := dirty.insert tgt
        let newSum := roSummaryOfState st
        let mut fnChanged := false
        if newSum.mutFlags != prevSum.mutFlags || newSum.retRo != prevSum.retRo ||
            roSumSize newSum != roSumSize prevSum then
          fnSums := fnSums.insert fd.name newSum
          fnMut := fnMut.insert fd.name newSum.mutFlags
          fnChanged := true
        if st.retRo && !roRet.contains fd.name then
          roRet := roRet.insert fd.name
          fnChanged := true
        if fnChanged then
          for caller in callersOf.getD fd.name [] do
            if fnIdxMap.contains caller then
              if fnIdxMap.getD caller 0 ≤ curIdx then
                nextDirty := nextDirty.insert caller
              else
                dirty := dirty.insert caller
    dirty := nextDirty
    if dirty.isEmpty then break
  if !dirty.isEmpty then
    throw s!"rodata write-check fixpoint did not converge within {maxRounds} rounds"
  pure { fnMutatedParams := fnMut, roRetFns := roRet, fnSummaries := fnSums }

end

end LeanQbe.T.Frontend.C0
