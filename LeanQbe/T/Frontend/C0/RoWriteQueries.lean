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
- forward-declared, private partial def roAddrOfHasNonZeroIndex : Expr → Bool
  | .index _ idx => !roIsZeroIndex idx
  | .field base _ => roAddrOfHasNonZeroIndex base
  | _ => false

private def roWidenedRootIsRo (ctx : RoCheckCtx) (st : RoCheckFnState) (tgts : List String)
    (idx : Expr) : Bool :=
  tgts.any fun v =>
    let w := roWidenKeyToStructRoot ctx st v (some idx)
    w != v &&
      (roKeyOrPrefixIsRo st w || roKeySubfieldIsRo st w ||
        (roKeyOrPrefixIsRoSym ctx w && roKeyRootContainsPtr ctx w))

mutually recursive, address-taken-parameter, `call_table`, `static const`
  fn-ptr, indirect, out-param, passthrough, and integer-typed pointer-to-pointer calls.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

structure RoCheckCtx where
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
  roDerefParamReached : Std.HashSet (String × Nat) := {}

structure RoCheckFnState where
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
  derefMutSiblingParams : Std.HashSet Nat := {}
  retRo : Bool := false
  retRoFields : Std.HashSet (List String) := {}
  retParamFields : Std.HashSet (Nat × List String) := {}
  retFieldParamFields : Std.HashSet (List String × Nat × List String) := {}
  retParamPaths : Std.HashSet RoParamPath := {}
  retFieldParamPaths : Std.HashSet (List String × RoParamPath) := {}
  outRoFields : Std.HashSet (Nat × List String) := {}
  outParamFields : Std.HashSet (Nat × List String × Nat × List String) := {}
  outRoSiblingParams : Std.HashSet Nat := {}
  outParamSiblingParams : Std.HashSet (Nat × Nat × List String) := {}
  derefOutRoFields : Std.HashSet (Nat × List (List String)) := {}
  derefOutParamFields :
    Std.HashSet (Nat × List (List String) × Nat × List (List String) × Bool) := {}
  newReached : Std.HashSet (String × Nat) := {}
  newDerefReached : Std.HashSet (String × Nat) := {}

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

def roResolveKeyType? (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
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

def roAppendFieldSuffix (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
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

def roDropDotPrefixFlds (pfx k : String) : List String :=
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

partial def roFieldKeyOfLVal (ctx : RoCheckCtx) (st : RoCheckFnState) :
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

partial def roLValRootVar : LVal → Option String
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

def roIsFnPtrVar (ctx : RoCheckCtx) (st : RoCheckFnState) (fn : String) : Bool :=
  st.varTys.contains fn || ctx.roSymTys.contains fn

private def roCallReturnsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String) (fn : String) : Bool :=
  let key := (parseCallTableCallee? fn).getD fn
  roRet.contains key ||
  match ctx.callTableMap.get? key with
  | some ct => ct.tbl.targets.any roRet.contains
  | none => false

def roResolveSig (layout : LayoutEnv) (ret : C0Type) (ps : List C0Type) :
    Option (C0Type × List C0Type) :=
  match resolveType layout ret, ps.mapM (resolveType layout) with
  | .ok r, .ok rs => some (r, rs)
  | _, _ => none

def roCalleeFnSig? (ctx : RoCheckCtx) (st : RoCheckFnState) (callee : Expr) :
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
    | .ok (.ptr _) | .ok (.array _ _) | .ok (.int _ 64) | .ok (.fnPtr _ _) => true
    | _ => false
  | none => true

def roExprIsStructVal (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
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
    | .ok (.ptr _) | .ok (.int _ 64) | .ok (.fnPtr _ _) =>
      if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct
    | _ => direct
  | none =>
    if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct

private def roFieldAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (e : Expr) (keys structKeys : List String) : List String :=
  roTypedKeysAddrTargets ctx st (roInferExprType? ctx st e false) keys (keys ++ structKeys)

private def roExtendParamFields (s : Std.HashSet (Nat × List String))
    (flds : List String) (skip : Bool := false) : Std.HashSet (Nat × List String) :=
  if skip || flds.isEmpty then s
  else s.fold (fun acc (i, fs) => acc.insert (i, roAppendFldsNoCycle fs flds)) {}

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

def roCalleeTargetsWithDisp (ctx : RoCheckCtx) (st : RoCheckFnState) :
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

def roCallCallerSig? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → Option (C0Type × List C0Type)
  | e@(.call fn _) =>
    if roIsFnPtrVar ctx st fn then roCalleeFnSig? ctx st (.var fn)
    else if let some (ct, _) := roLookupCallTable? ctx st e then some (ct.retTy, ct.paramTys)
    else none
  | e@(.callInd callee _) =>
    if let some (ct, _) := roLookupCallTable? ctx st e then some (ct.retTy, ct.paramTys)
    else roCalleeFnSig? ctx st callee
  | _ => none

def roEffectiveFnSum (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (c : Expr) (tgt : String) : RoFnSummary :=
  let raw := fnSums.getD tgt {}
  match roCallCallerSig? ctx st c with
  | some cSig => roAdaptSummaryForCaller ctx.layout (some cSig) (ctx.fnSigs.get? tgt) raw
  | none => raw

private def roCalleeRetArgFields (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (c : Expr) : List (Expr × List String) :=
  (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
    (roEffectiveFnSum ctx st fnSums c tgt).retParamFields.filterMap fun (i, flds) =>
      rArgs[i]?.map (·, flds)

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

def roKeySubfieldIsRo (st : RoCheckFnState) (key : String) : Bool :=
  st.roVars.contains key ||
  st.roVars.toList.any fun k => k.startsWith (key ++ ".")

def roKeyOrPrefixIsRo (st : RoCheckFnState) (key : String) : Bool :=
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

def roExprIsIntLt64 (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferResolvedType? ctx st e false with
  | some (.int _ w) => w < 64
  | _ => false

def roIsZeroIndex : Expr → Bool
  | .intLit 0 _ _ => true
  | .cast _ sub => roIsZeroIndex sub
  | _ => false

def roConstNonNegIndex? (layout : LayoutEnv) : Expr → Option Nat
  | .intLit n _ _ => if n ≥ 0 then some n.toNat else none
  | .unary .pos sub => roConstNonNegIndex? layout sub
  | .cast ty sub =>
    match roConstNonNegIndex? layout sub with
    | some n =>
      match resolveType layout ty with
      | .ok (.int signed w) =>
        let limit := if signed then (if w > 0 then 1 <<< (w - 1) else 0) else (1 <<< w)
        if n < limit then some n else none
      | _ => none
    | none => none
  | _ => none

def roKeyIsIntDeref (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (key : String) : Bool :=
  let chars := key.toList
  let nStars := (chars.takeWhile (· == '*')).length
  if nStars == 0 then false
  else
    let core := String.ofList (chars.drop nStars)
    match core.splitOn "." with
    | [] => false
    | root :: _ =>
      match varTys.get? root <|> ctx.roSymTys.get? root with
      | none => false
      | some ty0 =>
        let rec peelHitsInt (t : C0Type) : Nat → Bool
          | 0 => false
          | k + 1 =>
            match resolveType ctx.layout t with
            | .ok (.ptr elem) | .ok (.array elem _) => peelHitsInt elem k
            | .ok (.int _ _) => true
            | _ => false
        peelHitsInt ty0 nStars ||
          (roResolveKeyType? ctx varTys core matches some (.int _ _))

private partial def roTypeContainsPtr (layout : LayoutEnv) (ty : C0Type)
    (fuel : Nat := 16) : Bool :=
  if fuel == 0 then true
  else match resolveType layout ty with
    | .ok (.ptr _) => true
    | .ok (.array elem _) => roTypeContainsPtr layout elem (fuel - 1)
    | .ok (.structRef _) | .ok (.unionRef _) | .ok (.anonAggregate _ _) =>
      match getAggregateLayout layout ty with
      | .ok lay =>
        lay.fields.any fun (_, loc) =>
          match loc with
          | .regular _ fty _ => roTypeContainsPtr layout fty (fuel - 1)
          | .bitfield _ _ _ _ _ => false
      | .error _ => true
    | _ => false

private def roStripLeadingStars (k : String) : String :=
  String.ofList (k.toList.dropWhile (· == '*'))

private def roStarCount (k : String) : Nat :=
  (k.toList.takeWhile (· == '*')).length

private def roKeyOrPrefixIsRoSym (ctx : RoCheckCtx) (key : String) : Bool :=
  let core := roStripLeadingStars key
  let rec go (pfx : String) : List String → Bool
    | [] => false
    | part :: rest =>
      let cur := if pfx.isEmpty then part else s!"{pfx}.{part}"
      ctx.roSyms.contains cur || go cur rest
  go "" (core.splitOn ".")

private def roKeyRootContainsPtr (ctx : RoCheckCtx) (key : String) : Bool :=
  let core := roStripLeadingStars key
  match core.splitOn "." with
  | [] => false
  | root :: _ =>
    match ctx.roSymTys.get? root with
    | some ty => roTypeContainsPtr ctx.layout ty
    | none => true

private def roSymFieldMayOverlapPtr (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (key : String) : Bool :=
  roKeyOrPrefixIsRoSym ctx key &&
  match roResolveKeyType? ctx varTys key with
  | some ty => roIsUnionType ctx.layout ty && roTypeContainsPtr ctx.layout ty
  | none => roKeyRootContainsPtr ctx key

def roWidenKeyToStructRoot (ctx : RoCheckCtx) (st : RoCheckFnState) (key : String)
    (idx? : Option Expr := none) : String :=
  if roStarCount key > 0 then key
  else match key.splitOn "." with
    | root :: _ :: _ =>
      match roResolveKeyType? ctx st.varTys key with
      | some (.array _ (some n)) =>
        match idx?.bind (roConstNonNegIndex? ctx.layout) with
        | some i => if i < n then key else root
        | none => root
      | _ => root
    | _ => key

def roPtrTargetTypeMismatch (ctx : RoCheckCtx) (st : RoCheckFnState)
    (ptrE : Expr) (tgt : String) : Bool :=
  match roInferResolvedType? ctx st ptrE true, roResolveKeyType? ctx st.varTys tgt with
  | some (.ptr .void), _ => true
  | some (.int _ 64), _ => true
  | some (.ptr elemTy), some tgtTy =>
    match tgtTy with
    | .array ae _ => elemTy != ae
    | _ => elemTy != tgtTy
  | _, none => roKeyIsIntDeref ctx st.varTys tgt
  | _, _ => false

private def roKeyTargetTypeMismatch (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (ptrKey tgtKey : String) : Bool :=
  match roResolveKeyType? ctx varTys ptrKey, roResolveKeyType? ctx varTys tgtKey with
  | some (.ptr .void), _ => true
  | some (.int _ 64), _ => true
  | some (.ptr elemTy), some tgtTy =>
    match tgtTy with
    | .array ae _ => elemTy != ae
    | _ => elemTy != tgtTy
  | _, none => roKeyIsIntDeref ctx varTys tgtKey
  | _, _ => false

private def roStructValTypeMismatch (ctx : RoCheckCtx) (st : RoCheckFnState)
    (valE : Expr) (tgtKey : String) : Bool :=
  let directMismatch :=
    match roInferResolvedType? ctx st valE false, roResolveKeyType? ctx st.varTys tgtKey with
    | some vTy, some tTy =>
      match tTy with
      | .array ae _ => vTy != ae
      | _ => vTy != tTy
    | _, none => roKeyIsIntDeref ctx st.varTys tgtKey
    | _, _ => false
  let ptrMismatch := match valE with
    | .unary .deref ptrE => roPtrTargetTypeMismatch ctx st ptrE tgtKey
    | .index arrE idxE =>
      if roInferResolvedType? ctx st arrE false matches some (.ptr _) then
        let effTgt := if roIsZeroIndex idxE then tgtKey
          else roWidenKeyToStructRoot ctx st tgtKey (some idxE)
        roPtrTargetTypeMismatch ctx st arrE effTgt
      else false
    | _ => false
  directMismatch || ptrMismatch

private def roKeyMatchesStars (ctx : RoCheckCtx) (st : RoCheckFnState)
    (k : String) (checkSubfields : Bool) : Bool :=
  let nStars := roStarCount k
  let core := roStripLeadingStars k
  let starHit := (List.range (nStars + 1)).any fun m =>
    let km := String.ofList (List.replicate m '*') ++ core
    ctx.roSyms.contains km || roKeyOrPrefixIsRo st km
  starHit ||
  (if checkSubfields then roKeySubfieldIsRo st k || roKeySubfieldIsRo st core else false)

def roKeyReachableMayBeRo (ctx : RoCheckCtx) (st : RoCheckFnState)
    (roParamReached : Std.HashSet (String × Nat)) (curFn : String)
    (initKeys : List String)
    (roDerefParamReached : Std.HashSet (String × Nat) := ctx.roDerefParamReached)
    (roSymCheckPtrOnly : Bool := false) :
    Bool := Id.run do
  if initKeys.isEmpty then return false
  let mut visited : Std.HashSet String := {}
  let mut work : List String := initKeys
  while !work.isEmpty do
    let k :: rest := work | break
    work := rest
    if !visited.contains k then
      visited := visited.insert k
      let roSymHit :=
        if roSymCheckPtrOnly then roKeyOrPrefixIsRoSym ctx k && roKeyRootContainsPtr ctx k
        else ctx.roSyms.contains k
      if roSymHit || roKeyOrPrefixIsRo st k || roKeySubfieldIsRo st k then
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
          if pdSet.toList.any (fun (idx, _) => roDerefParamReached.contains (curFn, idx)) then
            return true
      for (ak, paSet) in st.paramAccessPaths.toList do
        if ak == k || ak.startsWith pfx then
          if paSet.toList.any (fun p =>
              if p.segs.length ≤ 1 && !p.pendingAddr then
                roParamReached.contains (curFn, p.paramIdx)
              else roDerefParamReached.contains (curFn, p.paramIdx)) then
            return true
      for (ak, nextSet) in st.addrOfLocal.toList do
        if ak == k || ak.startsWith pfx then
          for nk in nextSet.toList do
            if !visited.contains nk then
              work := nk :: work
  return false

private partial def roAddrOfHasNonZeroIndex : Expr → Bool
  | .index _ idx => !roIsZeroIndex idx
  | .field base _ => roAddrOfHasNonZeroIndex base
  | _ => false

private def roWidenedRootIsRo (ctx : RoCheckCtx) (st : RoCheckFnState) (tgts : List String)
    (idx : Expr) : Bool :=
  tgts.any fun v =>
    let w := roWidenKeyToStructRoot ctx st v (some idx)
    w != v &&
      (roKeyOrPrefixIsRo st w || roKeySubfieldIsRo st w ||
        (roKeyOrPrefixIsRoSym ctx w && roKeyRootContainsPtr ctx w))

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
    | .index arr idx =>
      match roInferResolvedType? ctx st arr false with
      | some (.ptr _) =>
        let ts := roExprAddrTargets ctx st fnSums arr
        if roIsZeroIndex idx then ts
        else roDedup (ts.map (roWidenKeyToStructRoot ctx st · (some idx)))
      | some (.array _ _) => roAddrOfBaseTargets ctx st fnSums arr
      | _ => (roExprRootVar arr).toList
    | .unary .deref p => roExprAddrTargets ctx st fnSums p
    | .arrow p fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st p true
      (roExprAddrTargets ctx st fnSums p).map (roAppendFieldKey ctx st.varTys · fld isUA)
    | _ => []

  partial def roExprStructKeys (ctx : RoCheckCtx) (st : RoCheckFnState)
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
    | .index arr idx =>
      if roInferResolvedType? ctx st arr false matches some (.array _ _) then
        roAddrOfBaseTargets ctx st fnSums arr
      else
        let ts := roExprAddrTargets ctx st fnSums arr
        if roIsZeroIndex idx then ts
        else roDedup (ts.map (roWidenKeyToStructRoot ctx st · (some idx)))
    | .ternary _ t f =>
      roDedup (roExprStructKeys ctx st fnSums t ++ roExprStructKeys ctx st fnSums f)
    | .cast _ e => roExprStructKeys ctx st fnSums e
    | c@(.call _ _) | c@(.callInd _ _) =>
      roDedup <| (roCalleeRetArgFields ctx st fnSums c).flatMap fun (a, flds) =>
        let ks := roExprStructKeys ctx st fnSums a
        if flds.isEmpty then ks else ks.map (roAppendFieldSuffix ctx st.varTys · flds)
    | _ => []

  partial def roExprAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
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
    | e@(.index base idx) =>
      match roInferResolvedType? ctx st base false with
      | some (.array elemTy _) =>
        let keys := roAddrOfBaseTargets ctx st fnSums base
        roTypedKeysAddrTargets ctx st (some elemTy) keys keys
      | _ =>
        let baseTgts := roExprAddrTargets ctx st fnSums base
        let effTgts :=
          if roIsZeroIndex idx then baseTgts
          else roDedup (baseTgts.map (roWidenKeyToStructRoot ctx st · (some idx)))
        roDerefAddrTargets st effTgts
          (roExprIsPtrLike ctx st e) (!roExprIsStructVal ctx st e)
    | .unary .addrOf sub =>
      let ts := roDedup (roAddrOfBaseTargets ctx st fnSums sub)
      if roAddrOfHasNonZeroIndex sub then
        roDedup (ts.map (roWidenKeyToStructRoot ctx st))
      else ts
    | e@(.unary .deref sub) =>
      roDerefAddrTargets st (roExprAddrTargets ctx st fnSums sub)
        (roExprIsPtrLike ctx st e) (!roExprIsStructVal ctx st e)
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprAddrTargets ctx st fnSums e
    | .ternary _ t e =>
      roDedup (roExprAddrTargets ctx st fnSums t ++ roExprAddrTargets ctx st fnSums e)
    | .binary op l r =>
      if roPreservingBinOp op then
        let ts := roDedup (roExprAddrTargets ctx st fnSums l ++ roExprAddrTargets ctx st fnSums r)
        let isOff := (op == .add && !roIsZeroIndex l && !roIsZeroIndex r) ||
          (op == .sub && !roIsZeroIndex r)
        if isOff then roDedup (ts.map (roWidenKeyToStructRoot ctx st)) else ts
      else []
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roDirectIntrinsicArgs? ctx st true c then
        roDedup (args.flatMap (roExprAddrTargets ctx st fnSums))
      else
        let fromPF := (roCalleeRetArgFields ctx st fnSums c).flatMap fun (a, flds) =>
          if flds.isEmpty then roExprAddrTargets ctx st fnSums a
          else
            let sks := roExprStructKeys ctx st fnSums a
            roFieldAddrTargets ctx st c (sks.map (roAppendFieldSuffix ctx st.varTys · flds)) sks
        let fromRP := (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
          let sum := roEffectiveFnSum ctx st fnSums c tgt
          let ps1 := sum.retParamPaths.flatMap fun rp =>
            match rArgs[rp.paramIdx]? with
            | some a => (roResolveRetPath ctx {} fnSums st a rp).2.1
            | none => []
          let ps2 := sum.retFieldParamPaths.flatMap fun (rf, rp) =>
            if rf.isEmpty then
              match rArgs[rp.paramIdx]? with
              | some a => (roResolveRetPath ctx {} fnSums st a rp).2.1
              | none => []
            else []
          ps1 ++ ps2
        roDedup (fromPF ++ fromRP)
    | _ => []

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

  partial def roExprFieldIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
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
          let sum := roEffectiveFnSum ctx st fnSums c tgt
          sum.retRoFields.any (fun rf => rf.isPrefixOf flds || (isCapped && flds.isPrefixOf rf)) ||
          sum.retParamFields.any (fun (srcIdx, srcFlds) =>
            (rArgs[srcIdx]?).any fun a =>
              roExprFieldIsRo ctx roRet fnSums st a (roCapFlds (srcFlds ++ flds)) isCapped) ||
          sum.retFieldParamFields.any (fun (retFlds, srcIdx, srcFlds) =>
            match roStripPrefix? retFlds flds, rArgs[srcIdx]? with
            | some rem, some a =>
              roExprFieldIsRo ctx roRet fnSums st a (roCapFlds (srcFlds ++ rem)) isCapped
            | _, _ =>
              if isCapped && flds.isPrefixOf retFlds then
                (rArgs[srcIdx]?).any fun a =>
                  roExprFieldIsRo ctx roRet fnSums st a (roCapFlds srcFlds) true
              else false) ||
          sum.retParamPaths.any (fun rp =>
            (rArgs[rp.paramIdx]?).any fun a =>
              (roResolveRetPath ctx roRet fnSums st a rp flds).1) ||
          sum.retFieldParamPaths.any (fun (retFlds, rp) =>
            match roStripPrefix? retFlds flds, rArgs[rp.paramIdx]? with
            | some rem, some a => (roResolveRetPath ctx roRet fnSums st a rp rem).1
            | _, _ =>
              if isCapped && flds.isPrefixOf retFlds then
                (rArgs[rp.paramIdx]?).any fun a =>
                  (roResolveRetPath ctx roRet fnSums st a rp).1
              else false) ||
          sum.retAnySubfieldParams.any fun (retFlds, srcIdx) =>
            (retFlds.isPrefixOf flds || (isCapped && flds.isPrefixOf retFlds)) &&
            (rArgs[srcIdx]?).any fun a =>
              let ks := roDedup
                (roExprAddrTargets ctx st fnSums a ++ roExprStructKeys ctx st fnSums a)
              roExprIsRo ctx roRet fnSums st a ||
              roKeyReachableMayBeRo ctx st ctx.roParamReached ctx.curFn ks
      | _ => false

  private partial def roExprContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) : Bool :=
    roExprIsRo ctx roRet fnSums st e ||
    (roExprAddrTargets ctx st fnSums e).any fun k =>
      ctx.roSyms.contains k || roKeyOrPrefixIsRo st k || roKeySubfieldIsRo st k

  partial def roExprAddrFieldContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
      (ptrE : Expr) (flds : List String) : Bool :=
    roExprIsRo ctx roRet fnSums st ptrE ||
    (roExprAddrTargets ctx st fnSums ptrE).any fun tgt =>
      if flds.isEmpty || roPtrTargetTypeMismatch ctx st ptrE tgt then
        ctx.roSyms.contains tgt || roKeyOrPrefixIsRo st tgt || roKeySubfieldIsRo st tgt
      else
        let k := roAppendFieldSuffix ctx st.varTys tgt flds
        let kCap := roAppendFieldSuffix ctx st.varTys tgt (roCapFlds flds)
        let hit (c : String) :=
          ctx.roSyms.contains c || roKeyOrPrefixIsRo st c || roKeySubfieldIsRo st c
        hit k || hit kCap

  partial def roExprIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) : Expr → Bool
    | .var nm =>
      ctx.roSyms.contains nm || (!roIsLocalArrayVar ctx st nm && st.roVars.contains nm)
    | .cast _ e => roExprIsRo ctx roRet fnSums st e
    | .unary .addrOf sub => roAddrOfIsRo ctx roRet fnSums st sub
    | e@(.unary .deref sub) =>
      if !roExprMayHoldPtr ctx st e then
        if roExprIsIntLt64 ctx st e then
          (roExprAddrTargets ctx st fnSums sub).any fun v =>
            roKeyOrPrefixIsRo st v ||
            (roPtrTargetTypeMismatch ctx st sub v &&
              (roKeySubfieldIsRo st v ||
                (roKeyOrPrefixIsRoSym ctx v && roKeyRootContainsPtr ctx v)))
        else false
      else
        let checkKey (v : String) : Bool :=
          ctx.roSyms.contains v || roKeyOrPrefixIsRo st v ||
          ((!roExprIsStructVal ctx st e || roPtrTargetTypeMismatch ctx st sub v) &&
            roKeySubfieldIsRo st v)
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
      if !roExprMayHoldPtr ctx st e then
        if roExprIsIntLt64 ctx st e then
          match roFieldKeyOfExpr ctx st e with
          | some key =>
            roKeyOrPrefixIsRo st key || roSymFieldMayOverlapPtr ctx st.varTys key
          | none =>
            let (root, chain) := collectFieldChain base [fld]
            let skHit := (roExprStructKeys ctx st fnSums root).any fun sk =>
              roKeyOrPrefixIsRo st (roAppendFieldSuffix ctx st.varTys sk chain) ||
              (roStructValTypeMismatch ctx st root sk &&
                (roKeySubfieldIsRo st sk ||
                  (roKeyOrPrefixIsRoSym ctx sk && roKeyRootContainsPtr ctx sk)))
            let callHit := match root with
              | c@(.call _ _) | c@(.callInd _ _) =>
                (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
                  let sum := roEffectiveFnSum ctx st fnSums c tgt
                  sum.retRoFields.any (·.isPrefixOf chain) ||
                  sum.retFieldParamFields.any (fun (rf, i, sf) =>
                    (roStripPrefix? rf chain).any fun rem =>
                      (rArgs[i]?).any
                        (roExprFieldIsRo ctx roRet fnSums st · (roCapFlds (sf ++ rem)))) ||
                  sum.retFieldParamPaths.any fun (rf, rp) =>
                    (roStripPrefix? rf chain).any fun rem =>
                      (rArgs[rp.paramIdx]?).any fun a =>
                        (roResolveRetPath ctx roRet fnSums st a rp rem).1
              | _ => false
            skHit || callHit
        else false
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
          let punHit := (roExprStructKeys ctx st fnSums root).any fun sk =>
            roStructValTypeMismatch ctx st root sk && roKeySubfieldIsRo st sk
          roExprIsRo ctx roRet fnSums st base ||
          roExprFieldIsRo ctx roRet fnSums st root chain ||
          punHit ||
          keys.any (fun k => ctx.roSyms.contains k || roKeyOrPrefixIsRo st k) ||
          baseKeys.any (fun bk => ctx.roSyms.contains bk || roKeyOrPrefixIsRo st bk)
    | e@(.arrow base fld) =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      if !roExprMayHoldPtr ctx st e then
        if roExprIsIntLt64 ctx st e then
          (roExprAddrTargets ctx st fnSums base).any fun v =>
            let key := roAppendFieldKey ctx st.varTys v fld isUA
            roKeyOrPrefixIsRo st key ||
            roSymFieldMayOverlapPtr ctx st.varTys key ||
            (roPtrTargetTypeMismatch ctx st base v &&
              (roKeySubfieldIsRo st v ||
                (roKeyOrPrefixIsRoSym ctx v && roKeyRootContainsPtr ctx v)))
        else false
      else
        roExprIsRo ctx roRet fnSums st base ||
        (roExprAddrTargets ctx st fnSums base).any fun v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          ctx.roSyms.contains v || roKeyOrPrefixIsRo st v || roKeyOrPrefixIsRo st key ||
          (roPtrTargetTypeMismatch ctx st base v && roKeySubfieldIsRo st v)
    | e@(.index arr idx) =>
      if !roExprMayHoldPtr ctx st e then
        if roExprIsIntLt64 ctx st e then
          match roInferExprType? ctx st arr false with
          | some ty =>
            if resolveType ctx.layout ty matches .ok (.ptr _) then
              let tgts := roExprAddrTargets ctx st fnSums arr
              tgts.any (fun v =>
                roKeyOrPrefixIsRo st v ||
                (roPtrTargetTypeMismatch ctx st arr v &&
                  (roKeySubfieldIsRo st v ||
                    (roKeyOrPrefixIsRoSym ctx v && roKeyRootContainsPtr ctx v)))) ||
              (!roIsZeroIndex idx && roWidenedRootIsRo ctx st tgts idx)
            else
              let ts := roAddrOfBaseTargets ctx st fnSums arr
              let oobConst := match resolveType ctx.layout ty,
                  roConstNonNegIndex? ctx.layout idx with
                | .ok (.array _ (some n)), some i => i ≥ n
                | _, _ => false
              ts.any (roKeyOrPrefixIsRo st) ||
              (oobConst && roWidenedRootIsRo ctx st ts idx)
          | none =>
            (roExprAddrTargets ctx st fnSums arr).any fun v =>
              roKeyOrPrefixIsRo st v ||
              (roPtrTargetTypeMismatch ctx st arr v &&
                (roKeySubfieldIsRo st v ||
                  (roKeyOrPrefixIsRoSym ctx v && roKeyRootContainsPtr ctx v)))
        else false
      else
        let isPtr := roInferExprType? ctx st arr false matches some (.ptr _) ||
          (roInferExprType? ctx st arr false).isNone
        let checkKey (k : String) : Bool :=
          ctx.roSyms.contains k || roKeyOrPrefixIsRo st k ||
          ((!roExprIsStructVal ctx st e ||
            (isPtr && roPtrTargetTypeMismatch ctx st arr k)) && roKeySubfieldIsRo st k)
        roExprIsRo ctx roRet fnSums st arr ||
        (match roInferExprType? ctx st arr false with
         | some ty =>
           if resolveType ctx.layout ty matches .ok (.ptr _) then
             let tgts := roExprAddrTargets ctx st fnSums arr
             let eff := if roIsZeroIndex idx then tgts
               else roDedup (tgts.map (roWidenKeyToStructRoot ctx st · (some idx)))
             eff.any checkKey
           else
             let ts := roAddrOfBaseTargets ctx st fnSums arr
             let eff := match resolveType ctx.layout ty,
                 roConstNonNegIndex? ctx.layout idx with
               | .ok (.array _ (some n)), some i =>
                 if i < n then ts
                 else roDedup (ts.map (roWidenKeyToStructRoot ctx st · (some idx)))
               | _, _ => ts
             eff.any checkKey
         | none => (roExprAddrTargets ctx st fnSums arr).any checkKey)
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roVecLoaduArgs? ctx st c then
        args.any (roExprContentIsRo ctx roRet fnSums st)
      else if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.any (roExprIsRo ctx roRet fnSums st)
      else
        (match c with | .call fn _ => roCallReturnsRo ctx roRet fn | _ => false) ||
        (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
          let sum := roEffectiveFnSum ctx st fnSums c tgt
          roRet.contains tgt || sum.retRo || sum.retRoFields.any (·.isEmpty) ||
          sum.retParamFields.any (fun (i, flds) =>
            (rArgs[i]?).any (roExprFieldIsRo ctx roRet fnSums st · flds)) ||
          sum.retFieldParamFields.any (fun (retFlds, i, flds) =>
            retFlds.isEmpty && (rArgs[i]?).any (roExprFieldIsRo ctx roRet fnSums st · flds)) ||
          sum.retParamPaths.any (fun rp =>
            (rArgs[rp.paramIdx]?).any fun a =>
              (roResolveRetPath ctx roRet fnSums st a rp).1) ||
          sum.retFieldParamPaths.any (fun (retFlds, rp) =>
            retFlds.isEmpty && (rArgs[rp.paramIdx]?).any fun a =>
              (roResolveRetPath ctx roRet fnSums st a rp).1) ||
          sum.retAnySubfieldParams.any fun (retFlds, i) =>
            retFlds.isEmpty && (rArgs[i]?).any fun a =>
              let ks := roDedup
                (roExprAddrTargets ctx st fnSums a ++ roExprStructKeys ctx st fnSums a)
              roExprIsRo ctx roRet fnSums st a ||
              roKeyReachableMayBeRo ctx st ctx.roParamReached ctx.curFn ks
    | _ => false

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
          let sum := roEffectiveFnSum ctx st fnSums c tgt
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

  partial def roExprFieldParamFields (ctx : RoCheckCtx) (st : RoCheckFnState)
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

  partial def roExprFieldParamDerefFields (ctx : RoCheckCtx) (st : RoCheckFnState)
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

  partial def roExprFieldParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String)
      (capped : Bool := false) : Std.HashSet RoParamPath :=
    let base := roFoldExprFieldTarget ctx st fnSums {} roUnionPSet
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
    match e with
    | c@(.call _ _) | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
        let sum := roEffectiveFnSum ctx st fnSums c tgt
        let acc1 := sum.retParamPaths.foldl (fun a2 rp =>
          match rArgs[rp.paramIdx]? with
          | some a =>
            (roResolveRetPath ctx {} fnSums st a rp flds).2.2.foldl (·.insert ·) a2
          | none => a2) acc
        sum.retFieldParamPaths.foldl (fun a2 (retFlds, rp) =>
          match roStripPrefix? retFlds flds, rArgs[rp.paramIdx]? with
          | some rem, some a =>
            (roResolveRetPath ctx {} fnSums st a rp rem).2.2.foldl (·.insert ·) a2
          | _, _ => a2) acc1) base
    | _ => base

  partial def roExprParamFields (ctx : RoCheckCtx) (st : RoCheckFnState)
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
      if !roExprMayHoldPtr ctx st e && !roExprIsIntLt64 ctx st e then {}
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
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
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
      if !roExprMayHoldPtr ctx st e && !roExprIsIntLt64 ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          roUnionPSet acc (st.paramFieldAliases.getD key {})) {}
    | e@(.index arr _) =>
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
      else
        match roInferExprType? ctx st arr false with
        | some ty =>
          if resolveType ctx.layout ty matches .ok (.ptr _) then
            let acc0 := if mayPtr then roExprParamFields ctx st fnSums arr else {}
            (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramFieldAliases.getD v {})) acc0
          else
            let acc0 := roExprParamFields ctx st fnSums arr
            (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramFieldAliases.getD v {})) acc0
        | none => if mayPtr then roExprParamFields ctx st fnSums arr else {}
    | c@(.call _ _) | c@(.callInd _ _) =>
      if let some args := roDirectIntrinsicArgs? ctx st false c then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamFields ctx st fnSums a)) {}
      else
        (roCalleeRetArgFields ctx st fnSums c).foldl (fun acc (a, flds) =>
          roUnionPSet acc (roExtendParamFields (roExprParamFields ctx st fnSums a) flds)) {}
    | _ => {}

  partial def roExprParamDerefFields (ctx : RoCheckCtx) (st : RoCheckFnState)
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
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
      else
        let acc0 := roUnionPSet (roExprParamDerefFields ctx st fnSums sub)
          (roExprParamFields ctx st fnSums sub)
        (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
          roUnionPSet acc (st.paramDerefFields.getD v {})) acc0
    | e@(.field base fld) =>
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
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
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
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
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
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
            (roEffectiveFnSum ctx st fnSums c tgt).retFieldParamFields.foldl
              (fun acc2 (retFlds, i, _) =>
                if retFlds.isEmpty then
                  match rArgs[i]? with
                  | some a => roUnionPSet acc2 (roExprParamDerefFields ctx st fnSums a)
                  | none => acc2
                else acc2) acc) fromRet
    | _ => {}

  partial def roExprParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) :
      Expr → Std.HashSet RoParamPath
    | .var nm => st.paramAccessPaths.getD nm {}
    | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
      roExprParamPaths ctx st fnSums e
    | .binary op l r =>
      if roPreservingBinOp op then
        let ps := roUnionPSet (roExprParamPaths ctx st fnSums l) (roExprParamPaths ctx st fnSums r)
        let isOff := (op == .add && !roIsZeroIndex l && !roIsZeroIndex r) ||
          (op == .sub && !roIsZeroIndex r)
        if isOff then roMarkWidenSibling ps else ps
      else {}
    | .ternary _ t e =>
      roUnionPSet (roExprParamPaths ctx st fnSums t) (roExprParamPaths ctx st fnSums e)
    | e@(.unary .deref sub) =>
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
      else
        let acc0 := roMapDerefPaths (roExprParamPaths ctx st fnSums sub)
        let acc1 := (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
          roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
        let isPun := (roExprAddrTargets ctx st fnSums sub).any (roPtrTargetTypeMismatch ctx st sub)
        if isPun then roMarkTypePun acc1 else acc1
    | .unary .addrOf sub =>
      match sub with
      | .unary .deref p => roExprParamPaths ctx st fnSums p
      | .arrow p fld =>
        let isUA := roBaseExprIsUnionOrArr ctx st p true
        roMarkPendingAddr (roMapArrowPaths (roExprParamPaths ctx st fnSums p) fld isUA)
      | .index arr idx =>
        match roInferResolvedType? ctx st arr false with
        | some (.ptr _) =>
          let ps := roExprParamPaths ctx st fnSums arr
          if roIsZeroIndex idx then ps else roMarkWidenSibling ps
        | some (.array _ _) => roMarkPendingAddr (roExprParamPaths ctx st fnSums arr)
        | _ => {}
      | .field base fld =>
        let isUA := roBaseExprIsUnionOrArr ctx st base false
        roMarkPendingAddr (roMapFieldPaths (roExprParamPaths ctx st fnSums base) fld isUA)
      | .var nm => roMarkPendingAddr (st.paramAccessPaths.getD nm {})
      | _ => {}
    | e@(.field base fld) =>
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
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
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
      else
        let isUA := roBaseExprIsUnionOrArr ctx st base true
        let acc0 := roMapArrowPaths (roExprParamPaths ctx st fnSums base) fld isUA
        let acc1 := (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx st.varTys v fld isUA
          roUnionPSet acc (st.paramAccessPaths.getD key {})) acc0
        let isPun :=
          (roExprAddrTargets ctx st fnSums base).any (roPtrTargetTypeMismatch ctx st base)
        if isPun then roMarkTypePun acc1 else acc1
    | e@(.index arr idx) =>
      let mayPtr := roExprMayHoldPtr ctx st e
      if !mayPtr && !roExprIsIntLt64 ctx st e then {}
      else
        match roInferExprType? ctx st arr false with
        | some ty =>
          if resolveType ctx.layout ty matches .ok (.ptr _) then
            let basePs := roExprParamPaths ctx st fnSums arr
            let basePs' := if roIsZeroIndex idx then basePs else roMarkWidenSibling basePs
            let acc0 := roMapDerefPaths basePs'
            let acc1 := (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
            let isPun :=
              (roExprAddrTargets ctx st fnSums arr).any (roPtrTargetTypeMismatch ctx st arr)
            if isPun then roMarkTypePun acc1 else acc1
          else
            let acc0 := roExprParamPaths ctx st fnSums arr
            (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
              roUnionPSet acc (st.paramAccessPaths.getD v {})) acc0
        | none =>
          let basePs := roExprParamPaths ctx st fnSums arr
          let basePs' := if roIsZeroIndex idx then basePs else roMarkWidenSibling basePs
          roMapDerefPaths basePs'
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
            let sum := roEffectiveFnSum ctx st fnSums c tgt
            let acc1 := sum.retFieldParamFields.foldl (fun acc2 (retFlds, i, srcFlds) =>
              if retFlds.isEmpty then
                match rArgs[i]? with
                | some a =>
                  roUnionPSet acc2 (roMapAppendFields (roExprParamPaths ctx st fnSums a) srcFlds)
                | none => acc2
              else acc2) acc
            let acc2 := sum.retParamPaths.foldl (fun a2 rp =>
              match rArgs[rp.paramIdx]? with
              | some a => (roResolveRetPath ctx {} fnSums st a rp).2.2.foldl (·.insert ·) a2
              | none => a2) acc1
            sum.retFieldParamPaths.foldl (fun a2 (retFlds, rp) =>
              if retFlds.isEmpty then
                match rArgs[rp.paramIdx]? with
                | some a => (roResolveRetPath ctx {} fnSums st a rp).2.2.foldl (·.insert ·) a2
                | none => a2
              else a2) acc2) fromRet
    | _ => {}

  partial def roFieldValueExprTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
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
        let paramPs := fKeys.foldl
          (fun acc fk => roUnionPSet acc (st.paramAccessPaths.getD fk {})) {}
        (found, paramPs.toList)
    | c@(.call _ _) | c@(.callInd _ _) => Id.run do
      let mut keys : List String := []
      let mut paths : Std.HashSet RoParamPath := {}
      for (tgt, rArgs) in roCalleeTargets ctx st c do
        let sum := roEffectiveFnSum ctx st fnSums c tgt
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
        for rp in sum.retParamPaths do
          if let some srcA := rArgs[rp.paramIdx]? then
            let (_, ks, ps) := roResolveRetPath ctx {} fnSums st srcA rp flds
            keys := keys ++ ks
            for p in ps do paths := paths.insert p
        for (retFlds, rp) in sum.retFieldParamPaths do
          if let (some rem, some srcA) := (roStripPrefix? retFlds flds, rArgs[rp.paramIdx]?) then
            let (_, ks, ps) := roResolveRetPath ctx {} fnSums st srcA rp rem
            keys := keys ++ ks
            for p in ps do paths := paths.insert p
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

  private partial def roResolveSegsTargetsFull (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (segs : List (List String)) :
      List String × List RoParamPath × List String × List String × List String := Id.run do
    match segs with
    | [] | [_] => ([], [], [], [], [])
    | seg0 :: rest =>
      let mut keys : List String := []
      let mut intermKeys : List String := []
      let mut punIntermKeys : List String := []
      let mut pPaths : Std.HashSet RoParamPath := {}
      let ePaths := (roExprParamPaths ctx st fnSums e).toList
      if seg0.isEmpty then
        keys := roExprAddrTargets ctx st fnSums e
        for p in ePaths do
          pPaths := pPaths.insert (roIdxPathDeref p)
      else
        let (fKeys, fPaths) := roFieldValueExprTargets ctx st fnSums e seg0
        let fSrcKeys := (roExprStructKeys ctx st fnSums e).map
          (roAppendFieldSuffix ctx st.varTys · seg0)
        for fk in fSrcKeys do
          for nk in fKeys do
            if roKeyTargetTypeMismatch ctx st.varTys fk nk then
              punIntermKeys := nk :: punIntermKeys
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
        let mut nextKeys : List String := []
        for fk in nextFieldKeys do
          let tgts := roDerefAddrTargets st [fk] true true
          for nk in tgts do
            if roKeyTargetTypeMismatch ctx st.varTys fk nk then
              punIntermKeys := nk :: punIntermKeys
            if !nextKeys.contains nk then
              nextKeys := nextKeys ++ [nk]
        keys := nextKeys
        intermKeys := intermKeys ++ keys
        pPaths := nextPPaths
      let finalKeys := roDedup <|
        if lastSeg.isEmpty then keys
        else keys.map (roAppendFieldSuffix ctx st.varTys · lastSeg)
      let finalPaths := pPaths.toList.map fun p => roIdxPathAppendFields p lastSeg
      (finalKeys, finalPaths, roDedup intermKeys, roDedup punIntermKeys, roDedup keys)

  partial def roResolveSegsTargetsWithInterm (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (segs : List (List String)) :
      List String × List RoParamPath × List String :=
    let (ks, ps, iks, _, _) := roResolveSegsTargetsFull ctx st fnSums e segs
    (ks, ps, iks)

  partial def roExprSegsIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr)
      (segs : List (List String)) (checkSubfields : Bool := true)
      (typePun : Bool := false) (widenSibling : Bool := false)
      (isLt64 : Bool := false) : Bool :=
    match segs with
    | [] => roExprIsRo ctx roRet fnSums st e
    | [flds] => roExprFieldIsRo ctx roRet fnSums st e flds
    | _ =>
      let lastCapped := (segs.getLastD []).length ≥ 4
      let (ks, _, intermKs, punIntermKs, preLastKs) :=
        roResolveSegsTargetsFull ctx st fnSums e segs
      let eTgts := roExprAddrTargets ctx st fnSums e
      let effTgts :=
        if widenSibling then roDedup (eTgts.map (roWidenKeyToStructRoot ctx st)) else eTgts
      let widenHit := widenSibling && effTgts.any fun t =>
        eTgts.all (· != t) &&
        (roKeyOrPrefixIsRo st t || roKeySubfieldIsRo st t ||
          (roKeyOrPrefixIsRoSym ctx t && roKeyRootContainsPtr ctx t))
      let punHit := effTgts.any fun tgt =>
        roPtrTargetTypeMismatch ctx st e tgt &&
        (roKeyMatchesStars ctx st tgt true ||
          (roKeyOrPrefixIsRoSym ctx tgt && roKeyRootContainsPtr ctx tgt))
      let ksAllLt64 := isLt64 || (!ks.isEmpty && ks.all fun k =>
        match roResolveKeyType? ctx st.varTys k with
        | some (.int _ w) => w < 64
        | some (.array (.int _ w) _) => (segs.getLastD []).isEmpty && w < 64
        | _ => false)
      let safeRoSymLt64 := ksAllLt64 && !punHit && !typePun && !widenHit &&
        punIntermKs.isEmpty && !eTgts.isEmpty && eTgts.all fun t =>
          roKeyOrPrefixIsRoSym ctx t && !roKeyOrPrefixIsRo st t && !roKeySubfieldIsRo st t
      if safeRoSymLt64 then
        intermKs.any (roKeyOrPrefixIsRo st) ||
        ks.any fun k => roKeyOrPrefixIsRo st k || roSymFieldMayOverlapPtr ctx st.varTys k
      else
        roExprIsRo ctx roRet fnSums st e ||
        punHit || widenHit ||
        punIntermKs.any (roKeyMatchesStars ctx st · true) ||
        (typePun && preLastKs.any (roKeyMatchesStars ctx st · true)) ||
        intermKs.any (roKeyMatchesStars ctx st · false) ||
        ks.any fun k =>
          roKeyMatchesStars ctx st k
            (checkSubfields || typePun || widenSibling || lastCapped || roKeyDotCount k ≥ 4)

  private partial def roResolveRetPath (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (a : Expr)
      (rp : RoParamPath) (extraFlds : List String := []) :
      Bool × List String × List RoParamPath :=
    let rp' := if extraFlds.isEmpty then rp else roIdxPathAppendFields rp extraFlds
    if rp'.segs.length ≤ 1 then
      let flds := rp'.segs.headD []
      if rp'.pendingAddr then
        let isRo := flds.isEmpty && roExprIsRo ctx roRet fnSums st a
        let addrs :=
          if flds.isEmpty then roExprAddrTargets ctx st fnSums a
          else (roExprStructKeys ctx st fnSums a).map (roAppendFieldSuffix ctx st.varTys · flds)
        let paths := (roExprParamPaths ctx st fnSums a).toList.map fun p =>
          { roIdxPathAppendFields p flds with pendingAddr := true }
        (isRo, addrs, paths)
      else
        let isRo := roExprFieldIsRo ctx roRet fnSums st a flds
        let addrs :=
          if flds.isEmpty then roExprAddrTargets ctx st fnSums a
          else (roFieldValueExprTargets ctx st fnSums a flds).1
        let paths :=
          if flds.isEmpty then (roExprParamPaths ctx st fnSums a).toList
          else
            (roExprParamPaths ctx st fnSums a).toList.map (roIdxPathAppendFields · flds) ++
              (roExprFieldParamPaths ctx st fnSums a flds).toList
        (isRo, addrs, paths)
    else
      let (resKeys, resPaths, _) := roResolveSegsTargetsWithInterm ctx st fnSums a rp'.segs
      if rp'.pendingAddr then
        let effSegs := rp'.segs.dropLast
        let isRo := effSegs.length ≥ 2 &&
          roExprSegsIsRo ctx roRet fnSums st a effSegs true rp'.typePun rp'.widenSibling
        let paths := resPaths.map fun p => { p with pendingAddr := true }
        (isRo, resKeys, paths)
      else
        let isRo := roExprSegsIsRo ctx roRet fnSums st a rp'.segs true
          rp'.typePun rp'.widenSibling
        let addrs := roDerefAddrTargets st resKeys true true
        let keyPs := resKeys.flatMap fun k => (st.paramAccessPaths.getD k {}).toList
        let paths := (resPaths ++ keyPs).map fun p =>
          if rp'.overflow then { p with overflow := true } else p
        (isRo, addrs, paths)
end

partial def roLValStorePtr? (ctx : RoCheckCtx) (st : RoCheckFnState) :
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

def roLValHasNonZeroPtrIndex (ctx : RoCheckCtx) (st : RoCheckFnState) : LVal → Bool
  | .index arr idx =>
    !(roInferResolvedType? ctx st arr false matches some (.array _ _)) && !roIsZeroIndex idx
  | .dot base _ => roLValHasNonZeroPtrIndex ctx st base
  | _ => false

def roLValSingleIndex? : LVal → Option Expr
  | .index _ idx => some idx
  | .dot base _ => roLValSingleIndex? base
  | _ => none

def roLValFieldSteps (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → List (String × Bool)
  | .arrow base fld => [(fld, roBaseExprIsUnionOrArr ctx st base true)]
  | .dot base fld =>
    let isUA := match roLValExpr? base with
      | some e => roBaseExprIsUnionOrArr ctx st e false
      | none => false
    roLValFieldSteps ctx st base ++ [(fld, isUA)]
  | _ => []

def roAppendLValSuffix (ctx : RoCheckCtx) (varTys : Std.HashMap String C0Type)
    (baseKey : String) (steps : List (String × Bool)) : String :=
  steps.foldl (fun acc (f, isUA) => roAppendFieldKey ctx varTys acc f isUA) baseKey

partial def roLValFallbackKey? (ctx : RoCheckCtx) (st : RoCheckFnState) :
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

def roRecordKeyAliases (st : RoCheckFnState) (key : String)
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

def roCopyStructSubfields (ctx : RoCheckCtx) (st : RoCheckFnState)
    (srcKey dstKey : String) : RoCheckFnState :=
  let pfx := srcKey ++ "."
  let tyMismatch :=
    roKeyIsIntDeref ctx st.varTys srcKey || roKeyIsIntDeref ctx st.varTys dstKey ||
    match roResolveKeyType? ctx st.varTys srcKey, roResolveKeyType? ctx st.varTys dstKey with
    | some stTy, some dtTy =>
      stTy != dtTy || roIsUnionType ctx.layout stTy || roIsUnionType ctx.layout dtTy
    | _, _ => false
  let mapKey (k : String) : Option String :=
    if k == srcKey then some dstKey
    else if k.startsWith pfx then
      if tyMismatch then some dstKey
      else some (roAppendFieldSuffix ctx st.varTys dstKey (roDropDotPrefixFlds pfx k))
    else none
  let ro0 :=
    if ctx.roSyms.contains srcKey ||
        (roKeyOrPrefixIsRoSym ctx srcKey && roKeyRootContainsPtr ctx srcKey) then
      st.roVars.insert dstKey
    else st.roVars
  let roVars := st.roVars.toList.foldl (fun acc k =>
    match mapKey k with | some dk => acc.insert dk | none => acc) ro0
  { st with
    roVars
    paramAliases := roCopyMapPrefix mapKey st.paramAliases
    paramFieldAliases := roCopyMapPrefix mapKey st.paramFieldAliases
    paramDerefFields := roCopyMapPrefix mapKey st.paramDerefFields
    paramAccessPaths := roCopyMapPrefix mapKey st.paramAccessPaths
    addrOfLocal := roCopyMapPrefix mapKey st.addrOfLocal }

structure RoExtractedAliases where
  srcRo : Bool
  srcPSet : Std.HashSet Nat
  srcPFs : Std.HashSet (Nat × List String)
  srcPDs : Std.HashSet (Nat × List String)
  srcPAs : Std.HashSet RoParamPath
  srcAddrs : List String

def roExtractFieldAliases (ctx : RoCheckCtx) (fnSums : Std.HashMap String RoFnSummary)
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

def roApplyExtractedAliases (cur : RoCheckFnState) (dk : String)
    (info : RoExtractedAliases) : RoCheckFnState :=
  let cur1 := if info.srcRo then { cur with roVars := cur.roVars.insert dk } else cur
  roRecordKeyAliases cur1 dk info.srcPSet info.srcPFs info.srcPDs info.srcAddrs info.srcPAs

partial def roCollectStructExprTaint (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) :
    List (List String) × List (List String × Nat × List String) ×
      List (List String × RoParamPath) := Id.run do
  let mut roPaths : List (List String) := []
  let mut paramPaths : List (List String × Nat × List String) := []
  let mut accPaths : List (List String × RoParamPath) := []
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
    for (k, paSet) in st.paramAccessPaths.toList do
      if k.startsWith pfx then
        let rf := roCapFlds (roDropDotPrefixFlds pfx k)
        for p in paSet.toList do
          if p.segs.length ≥ 2 || p.overflow || p.pendingAddr then
            accPaths := (rf, p) :: accPaths
  let rec collectExpr : Expr →
      List (List String) × List (List String × Nat × List String) ×
        List (List String × RoParamPath)
    | .cast _ sub => collectExpr sub
    | .ternary _ t el =>
      let (r1, p1, a1) := collectExpr t
      let (r2, p2, a2) := collectExpr el
      (r1 ++ r2, p1 ++ p2, a1 ++ a2)
    | f@(.field base fld) =>
      if (roFieldKeyOfExpr ctx st f).isNone then
        let (root, chain) := collectFieldChain base [fld]
        let (subRo, subP, subA) := roCollectStructExprTaint ctx roRet fnSums st root
        let r' := subRo.filterMap fun rf =>
          if rf.isPrefixOf chain then some []
          else (roStripPrefix? chain rf).map roCapFlds
        let p' := subP.filterMap fun (rf, cIdx, cFlds) =>
          if rf.isPrefixOf chain then
            some ([], cIdx, roCapFlds (cFlds ++ chain.drop rf.length))
          else (roStripPrefix? chain rf).map fun rest => (roCapFlds rest, cIdx, cFlds)
        let a' := subA.filterMap fun (rf, p) =>
          if rf.isPrefixOf chain then
            some ([], roIdxPathAppendFields p (chain.drop rf.length))
          else (roStripPrefix? chain rf).map fun rest => (roCapFlds rest, p)
        (r', p', a')
      else ([], [], [])
    | c@(.call _ _) | c@(.callInd _ _) => Id.run do
      let mut rAcc : List (List String) := []
      let mut pAcc : List (List String × Nat × List String) := []
      let mut aAcc : List (List String × RoParamPath) := []
      for (tgt, rArgs) in roCalleeTargets ctx st c do
        let sum := roEffectiveFnSum ctx st fnSums c tgt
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
              let (subRo, subP, subA) := roCollectStructExprTaint ctx roRet fnSums st srcA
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
              for (rf, rp) in subA do
                if rf.isPrefixOf srcFlds then
                  aAcc := (roCapFlds retFlds,
                    roIdxPathAppendFields rp (srcFlds.drop rf.length)) :: aAcc
                else if let some rest := roStripPrefix? srcFlds rf then
                  aAcc := (roCapFlds (retFlds ++ rest), rp) :: aAcc
        let allRetPaths := sum.retParamPaths.map (fun rp => ([], rp)) ++ sum.retFieldParamPaths
        for (retFlds, rp) in allRetPaths do
          if let some srcA := rArgs[rp.paramIdx]? then
            let (isRo, _, ps) := roResolveRetPath ctx roRet fnSums st srcA rp
            if isRo then rAcc := roCapFlds retFlds :: rAcc
            for p in ps do aAcc := (roCapFlds retFlds, p) :: aAcc
        for (retFlds, srcIdx) in sum.retAnySubfieldParams do
          if let some srcA := rArgs[srcIdx]? then
            let ks := roDedup (roExprAddrTargets ctx st fnSums srcA ++
              roExprStructKeys ctx st fnSums srcA)
            if roExprIsRo ctx roRet fnSums st srcA ||
                roKeyReachableMayBeRo ctx st ctx.roParamReached ctx.curFn ks then
              rAcc := roCapFlds retFlds :: rAcc
      return (rAcc, pAcc, aAcc)
    | _ => ([], [], [])
  let (eRo, eP, eA) := collectExpr e
  (roPaths ++ eRo, paramPaths ++ eP, accPaths ++ eA)

def roExprHasAnySubfieldRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) : Bool :=
  roExprIsRo ctx roRet fnSums st e ||
  (roExprIsStructVal ctx st e &&
    !(roCollectStructExprTaint ctx roRet fnSums st e).1.isEmpty)

partial def roApplyCallStructAliases (ctx : RoCheckCtx) (roRet : Std.HashSet String)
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
      let sum := roEffectiveFnSum ctx st fnSums c tgt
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
      let allRetPaths := sum.retParamPaths.map (fun rp => ([], rp)) ++ sum.retFieldParamPaths
      for (retFlds, rp) in allRetPaths do
        let rel? :=
          if stripPfx.isEmpty then some (retFlds, ([] : List String))
          else if retFlds.isPrefixOf stripPfx then
            some ([], stripPfx.drop retFlds.length)
          else (roStripPrefix? stripPfx retFlds).map (·, [])
        if let (some (rel, extra), some srcA) := (rel?, rArgs[rp.paramIdx]?) then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          let (isRo, addrs, paths) := roResolveRetPath ctx roRet fnSums cur srcA rp extra
          if isRo then
            cur := { cur with roVars := cur.roVars.insert dk }
          let pSet := paths.foldl (fun s p => s.insert p.paramIdx) {}
          let paSet := paths.foldl (fun s p => s.insert p) {}
          cur := roRecordKeyAliases cur dk pSet {} {} addrs paSet
      for (retFlds, srcIdx) in sum.retAnySubfieldParams do
        let rel? :=
          if stripPfx.isEmpty then some retFlds
          else if retFlds.isPrefixOf stripPfx then some []
          else roStripPrefix? stripPfx retFlds
        if let (some rel, some srcA) := (rel?, rArgs[srcIdx]?) then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          let ks := roDedup (roExprAddrTargets ctx cur fnSums srcA ++
            roExprStructKeys ctx cur fnSums srcA)
          if roExprHasAnySubfieldRo ctx roRet fnSums cur srcA ||
              roKeyReachableMayBeRo ctx cur ctx.roParamReached ctx.curFn ks then
            cur := { cur with roVars := cur.roVars.insert dk }
      return cur) st
  | _ => st

def roMarkParamMut (st : RoCheckFnState) (idx : Nat) (flds : List String) :
    RoCheckFnState :=
  let st := { st with mutFields := st.mutFields.insert (idx, flds) }
  if flds.isEmpty && idx < st.mutFlags.size then
    { st with mutFlags := st.mutFlags.set! idx true }
  else st

def roRecordMutPath (cur : RoCheckFnState) (p : RoParamPath) : RoCheckFnState :=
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

def roRecordOutRo (cur : RoCheckFnState) (idx : Nat)
    (segs : List (List String)) : RoCheckFnState :=
  match segs with
  | [[], flds] => { cur with outRoFields := cur.outRoFields.insert (idx, roCapFlds flds) }
  | _ :: _ :: _ =>
    let capped := segs.map roCapFlds
    { cur with derefOutRoFields := cur.derefOutRoFields.insert (idx, capped) }
  | _ => cur

def roRecordOutParam (ctx : RoCheckCtx) (cur : RoCheckFnState) (dstIdx : Nat)
    (dstSegs : List (List String)) (srcIdx : Nat) (srcSegs : List (List String))
    (isLt64 : Bool := false) : RoCheckFnState :=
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
      let dop := cur.derefOutParamFields.insert (dstIdx, dCapped, srcIdx, sCapped, isLt64)
      { cur with derefOutParamFields := dop }
    | _, _ => cur

def roRecordSubOutTaintSegs (ctx : RoCheckCtx) (cur : RoCheckFnState) (dstIdx : Nat)
    (dstSegs : List (List String)) (subRo : List (List String))
    (subP : List (List String × Nat × List String))
    (subA : List (List String × RoParamPath) := []) : RoCheckFnState :=
  let c1 := subRo.foldl (fun s rf =>
    let p := roPathAppendFields (dstSegs, false, false) rf
    roRecordOutRo s dstIdx p.1) cur
  let c2 := subP.foldl (fun s (rf, cSrc, cSrcFlds) =>
    let p := roPathAppendFields (dstSegs, false, false) rf
    roRecordOutParam ctx s dstIdx p.1 cSrc [roCapFlds cSrcFlds]) c1
  subA.foldl (fun s (rf, sp) =>
    if sp.pendingAddr then s
    else
      let p := roPathAppendFields (dstSegs, false, false) rf
      roRecordOutParam ctx s dstIdx p.1 sp.paramIdx sp.segs) c2

def roApplyStoreAliases (ctx : RoCheckCtx) (cur0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (dstKey : String) (rhs : Expr) : RoCheckFnState :=
  let cur2 := roApplyExtractedAliases cur0 dstKey
    (roExtractFieldAliases ctx fnSums roRet cur0 rhs [])
  let isAggVal := match roInferResolvedType? ctx cur2 rhs false with
    | some (.structRef _) | some (.unionRef _) | some (.anonAggregate _ _) => true
    | some _ => false
    | none => !roExprIsIntLt64 ctx cur2 rhs
  let cur3 :=
    if isAggVal then
      (roExprStructKeys ctx cur2 fnSums rhs).foldl
        (fun acc sk => roCopyStructSubfields ctx acc sk dstKey) cur2
    else cur2
  if roExprIsStructVal ctx cur3 rhs then
    roApplyCallStructAliases ctx roRet fnSums cur3 dstKey rhs
  else cur3

def roPathsHaveReached (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
  ps.any fun p => !p.pendingAddr && ctx.roParamReached.contains (ctx.curFn, p.paramIdx)

def roPathsHaveReachedOvf (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
  ps.any fun p => p.overflow && ctx.roParamReached.contains (ctx.curFn, p.paramIdx)

def roPathsHaveReachedDerefOvf (ctx : RoCheckCtx) (ps : List RoParamPath) : Bool :=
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
            let sum := roEffectiveFnSum ctx st fnSums c tgt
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
            let fromRetP := sum.retParamPaths.flatMap fun rp =>
              match rArgs[rp.paramIdx]? with
              | some a => (roResolveRetPath ctx {} fnSums st a rp flds).2.2
              | none => []
            let fromFieldRetP := sum.retFieldParamPaths.flatMap fun (rf, rp) =>
              match rArgs[rp.paramIdx]? with
              | some a =>
                if rf.isPrefixOf flds then
                  (roResolveRetPath ctx {} fnSums st a rp (flds.drop rf.length)).2.2
                else if flds.isPrefixOf rf then
                  (roResolveRetPath ctx {} fnSums st a rp).2.2
                else []
              | none => []
            fromRet ++ fromFieldRet ++ fromRetP ++ fromFieldRetP
        | _ => []
      direct ++ structSub ++ extra

  partial def roExprAllParamPaths (ctx : RoCheckCtx) (st : RoCheckFnState)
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
          let sum := roEffectiveFnSum ctx st fnSums c tgt
          let fromRet := sum.retParamFields.flatMap fun (i, srcFlds) =>
            match rArgs[i]? with
            | some a => roExprFieldSubAllParamPaths ctx st fnSums a srcFlds
            | none => []
          let fromFieldRet := sum.retFieldParamFields.flatMap fun (_, i, srcFlds) =>
            match rArgs[i]? with
            | some a => roExprFieldSubAllParamPaths ctx st fnSums a srcFlds
            | none => []
          let fromRetP := sum.retParamPaths.flatMap fun rp =>
            match rArgs[rp.paramIdx]? with
            | some a => (roResolveRetPath ctx {} fnSums st a rp).2.2
            | none => []
          let fromFieldRetP := sum.retFieldParamPaths.flatMap fun (_, rp) =>
            match rArgs[rp.paramIdx]? with
            | some a => (roResolveRetPath ctx {} fnSums st a rp).2.2
            | none => []
          fromRet ++ fromFieldRet ++ fromRetP ++ fromFieldRetP
      | _ => []
    base ++ structSub ++ extra
end

partial def roArgMayCarryRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
    (roParamReached : Std.HashSet (String × Nat)) (curFn : String) (e : Expr) : Bool :=
  let structTaint :=
    if roExprIsStructVal ctx st e then roCollectStructExprTaint ctx roRet fnSums st e
    else ([], [], [])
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
    structTaint.2.1.any (fun (_, idx, _) => roParamReached.contains (curFn, idx)) ||
    structTaint.2.2.any (fun (_, p) => roParamReached.contains (curFn, p.paramIdx))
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
        let sum := roEffectiveFnSum ctx st fnSums c tgt
        roRet.contains tgt || sum.retRo || !sum.retRoFields.isEmpty ||
        sum.retParamFields.any (fun (i, _) =>
          (rArgs[i]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)) ||
        sum.retFieldParamFields.any (fun (_, i, _) =>
          (rArgs[i]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)) ||
        sum.retParamPaths.any (fun rp =>
          (rArgs[rp.paramIdx]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)) ||
        sum.retFieldParamPaths.any (fun (_, rp) =>
          (rArgs[rp.paramIdx]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn)) ||
        sum.retAnySubfieldParams.any (fun (_, i) =>
          (rArgs[i]?).any (roArgMayCarryRo ctx roRet fnSums st roParamReached curFn))
  | _ => false

partial def roArgDerefMayCarryRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
    (roParamReached roDerefParamReached : Std.HashSet (String × Nat))
    (curFn : String) (e : Expr) : Bool :=
  let ks := roDedup (roExprAddrTargets ctx st fnSums e ++
    (if roExprIsStructVal ctx st e then roExprStructKeys ctx st fnSums e else []))
  if ks.isEmpty then
    roArgMayCarryRo ctx roRet fnSums st roDerefParamReached curFn e ||
    roExprHasAnySubfieldRo ctx roRet fnSums st e
  else
    ks.any (fun k =>
      roKeyOrPrefixIsRo st k || roKeySubfieldIsRo st k ||
      (roKeyOrPrefixIsRoSym ctx k && roKeyRootContainsPtr ctx k)) ||
    roKeyReachableMayBeRo ctx st roParamReached curFn ks roDerefParamReached
      (roSymCheckPtrOnly := true) ||
    (roExprParamPaths ctx st fnSums e).toList.any (fun p =>
      roDerefParamReached.contains (curFn, p.paramIdx)) ||
    (roExprIsStructVal ctx st e &&
      !(roCollectStructExprTaint ctx roRet fnSums st e).1.isEmpty)


end LeanQbe.T.Frontend.C0
