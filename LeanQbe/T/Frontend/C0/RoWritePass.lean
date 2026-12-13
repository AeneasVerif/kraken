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

private structure RoCheckFnState where
  roVars : Std.HashSet String := {}
  varTys : Std.HashMap String C0Type := {}
  paramAliases : Std.HashMap String (Std.HashSet Nat) := {}
  paramFieldAliases : Std.HashMap String (Std.HashSet (Nat × List String)) := {}
  paramDerefFields : Std.HashMap String (Std.HashSet (Nat × List String)) := {}
  addrOfLocal : Std.HashMap String (Std.HashSet String) := {}
  mutFlags : Array Bool := #[]
  mutFields : Std.HashSet (Nat × List String) := {}
  derefMutFields : Std.HashSet (Nat × List String) := {}
  retRo : Bool := false
  retRoFields : Std.HashSet (List String) := {}
  retParamFields : Std.HashSet (Nat × List String) := {}
  retFieldParamFields : Std.HashSet (List String × Nat × List String) := {}
  outRoFields : Std.HashSet (Nat × List String) := {}
  outParamFields : Std.HashSet (Nat × List String × Nat × List String) := {}

private def roCapFlds (fs : List String) : List String :=
  fs.take 8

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

private def roBaseExprIsUnionOrArr (ctx : RoCheckCtx) (st : RoCheckFnState)
    (base : Expr) (isArrow : Bool) : Bool :=
  match roInferExprType? ctx st base (decayArray := isArrow) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok rty =>
      if isArrow then
        match rty with
        | .ptr agg => roIsUnionOrArrayType ctx.layout agg
        | _ => false
      else
        roIsUnionOrArrayType ctx.layout rty
    | .error _ => false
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
  match st.varTys.get? nm with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) => true
    | _ => false
  | none => false

private def roIsLocalArrayExpr (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) => !(roExprRootVar e).any ctx.roSyms.contains
    | _ => false
  | none => false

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
    Option (C0Type × List C0Type) := do
  let ty ← roInferExprType? ctx st callee
  match resolveType ctx.layout ty with
  | .ok (.fnPtr r ps) | .ok (.ptr (.fnPtr r ps)) => some (r, ps)
  | _ => none

private def roCallIndTargetMatches (ctx : RoCheckCtx) (st : RoCheckFnState)
    (callee : Expr) (arity : Nat) (tgt : String) : Bool :=
  match roCalleeFnSig? ctx st callee with
  | some sig => ctx.fnSigs.get? tgt == some sig
  | none => ctx.fnArity.get? tgt == some arity

private def roPtrSymTarget (v : String) : String :=
  if v.startsWith "**" then v else s!"*{v}"

private def roExprIsPtrLike (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.ptr _) | .ok (.array _ _) | .ok (.int _ _) | .ok (.fnPtr _ _) => true
    | _ => false
  | none => true

private def roExprIsStructVal (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.structRef _) | .ok (.anonAggregate false _) => true
    | _ => false
  | none => false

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

private def roFieldAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (e : Expr) (keys structKeys : List String) : List String :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) => roDedup keys
    | .ok (.ptr _) | .ok (.int _ _) | .ok (.fnPtr _ _) =>
      let direct := roDedup <| (keys ++ structKeys).flatMap fun k =>
        (st.addrOfLocal.getD k {}).toList
      if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct
    | _ => roDedup <| (keys ++ structKeys).flatMap fun k => (st.addrOfLocal.getD k {}).toList
  | none =>
    let direct := roDedup <| (keys ++ structKeys).flatMap fun k =>
      (st.addrOfLocal.getD k {}).toList
    if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct

private def roUnionPSet {α : Type} [BEq α] [Hashable α]
    (a b : Std.HashSet α) : Std.HashSet α :=
  b.fold (fun acc x => acc.insert x) a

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

private def roCalleeTargets (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → List (String × List Expr)
  | e@(.call fn args) =>
    if roIsFnPtrVar ctx st fn then
      let tgts := ctx.addrTaken.toList.filter (roCallIndTargetMatches ctx st (.var fn) args.length)
      tgts.map (·, args)
    else if let some (ct, realArgs) := roLookupCallTable? ctx st e then
      ct.tbl.targets.map (·, realArgs)
    else [(fn, args)]
  | e@(.callInd callee args) =>
    if let some (ct, realArgs) := roLookupCallTable? ctx st e then
      ct.tbl.targets.map (·, realArgs)
    else
      let tgts := ctx.addrTaken.toList.filter (roCallIndTargetMatches ctx st callee args.length)
      tgts.map (·, args)
  | _ => []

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
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.ptr _) => roExprAddrTargets ctx st fnSums arr
        | .ok (.array _ _) => roAddrOfBaseTargets ctx st fnSums arr
        | _ => (roExprRootVar arr).toList
      | none => (roExprRootVar arr).toList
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
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array _ _) => roAddrOfBaseTargets ctx st fnSums arr
        | _ => roExprAddrTargets ctx st fnSums arr
      | none => roExprAddrTargets ctx st fnSums arr
    | .ternary _ t f =>
      roDedup (roExprStructKeys ctx st fnSums t ++ roExprStructKeys ctx st fnSums f)
    | .cast _ e => roExprStructKeys ctx st fnSums e
    | c@(.call _ _) | c@(.callInd _ _) =>
      roDedup <| (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
        (fnSums.getD tgt {}).retParamFields.flatMap fun (i, flds) =>
          match rArgs[i]? with
          | some a =>
            let ks := roExprStructKeys ctx st fnSums a
            if flds.isEmpty then ks else ks.map (roAppendFieldSuffix ctx st.varTys · flds)
          | none => []
    | _ => []

  private partial def roExprAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) : Expr → List String
    | .var nm =>
      match roInferExprType? ctx st (.var nm) (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array _ _) => [nm]
        | .ok (.ptr _) | .ok (.int _ _) | .ok (.fnPtr _ _) =>
          let direct := (st.addrOfLocal.getD nm {}).toList
          if direct.isEmpty then [roPtrSymTarget nm] else direct
        | _ => (st.addrOfLocal.getD nm {}).toList
      | none =>
        let direct := (st.addrOfLocal.getD nm {}).toList
        if direct.isEmpty then [roPtrSymTarget nm] else direct
    | e@(.field base _) =>
      let keys := roAddrOfBaseTargets ctx st fnSums e
      let structKeys := roAddrOfBaseTargets ctx st fnSums base
      roFieldAddrTargets ctx st e keys structKeys
    | e@(.arrow base fld) =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      let structKeys := roExprAddrTargets ctx st fnSums base
      let keys := structKeys.map (roAppendFieldKey ctx st.varTys · fld isUA)
      roFieldAddrTargets ctx st e keys structKeys
    | e@(.index base _) =>
      match roInferExprType? ctx st base (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array elemTy _) =>
          let keys := roAddrOfBaseTargets ctx st fnSums base
          match resolveType ctx.layout elemTy with
          | .ok (.array _ _) => roDedup keys
          | .ok (.ptr _) | .ok (.int _ _) | .ok (.fnPtr _ _) =>
            let vals := roDedup <| keys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
            if vals.isEmpty then roDedup (keys.map roPtrSymTarget) else vals
          | _ => roDedup <| keys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
        | _ =>
          roDerefAddrTargets st (roExprAddrTargets ctx st fnSums base)
            (roExprIsPtrLike ctx st e) (!roExprIsStructVal ctx st e)
      | none =>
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
    | c@(.call fn args) =>
      if !roIsFnPtrVar ctx st fn && roPreservingIntrinsic fn then
        roDedup (args.flatMap (roExprAddrTargets ctx st fnSums))
      else
        roDedup <| (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
          (fnSums.getD tgt {}).retParamFields.flatMap fun (i, flds) =>
            match rArgs[i]? with
            | some a =>
              if flds.isEmpty then roExprAddrTargets ctx st fnSums a
              else
                let keys := (roExprStructKeys ctx st fnSums a).map
                  (roAppendFieldSuffix ctx st.varTys · flds)
                roFieldAddrTargets ctx st c keys (roExprStructKeys ctx st fnSums a)
            | none => []
    | c@(.callInd _ _) =>
      roDedup <| (roCalleeTargets ctx st c).flatMap fun (tgt, rArgs) =>
        (fnSums.getD tgt {}).retParamFields.flatMap fun (i, flds) =>
          match rArgs[i]? with
          | some a =>
            if flds.isEmpty then roExprAddrTargets ctx st fnSums a
            else
              let keys := (roExprStructKeys ctx st fnSums a).map
                (roAppendFieldSuffix ctx st.varTys · flds)
              roFieldAddrTargets ctx st c keys (roExprStructKeys ctx st fnSums a)
          | none => []
    | _ => []
end

private def roExprLocalArrayKey? (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) :
    Option String :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) =>
      match roFieldKeyOfExpr ctx st e with
      | some key => some key
      | none =>
        match roExprRootVar e with
        | some rootNm =>
          match st.varTys.get? rootNm with
          | some rty =>
            match resolveType ctx.layout rty with
            | .ok (.ptr _) => none
            | _ => some rootNm
          | none => none
        | none => none
    | _ => none
  | none => none

private def roStripPrefix? (pfx xs : List String) : Option (List String) :=
  if pfx.length ≤ xs.length && xs.take pfx.length == pfx then
    some (xs.drop pfx.length)
  else none

private def roKeySubfieldIsRo (st : RoCheckFnState) (key : String) : Bool :=
  st.roVars.contains key ||
  st.roVars.toList.any fun k => k.startsWith (key ++ ".")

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
      (e : Expr) (flds : List String) : Bool :=
    if flds.isEmpty then roExprIsRo ctx roRet fnSums st e
    else if roExprIsRo ctx roRet fnSums st e then true
    else
      ((roExprStructKeys ctx st fnSums e).any fun sk =>
        let k := roAppendFieldSuffix ctx st.varTys sk flds
        ctx.roSyms.contains k || st.roVars.contains k) ||
      match e with
      | .cast _ sub => roExprFieldIsRo ctx roRet fnSums st sub flds
      | .ternary _ t el =>
        roExprFieldIsRo ctx roRet fnSums st t flds || roExprFieldIsRo ctx roRet fnSums st el flds
      | .field base fld =>
        if (roFieldKeyOfExpr ctx st e).isNone then
          let (root, chain) := collectFieldChain base [fld]
          roExprFieldIsRo ctx roRet fnSums st root (chain ++ flds)
        else false
      | c@(.call _ _) | c@(.callInd _ _) =>
        (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
          let sum := fnSums.getD tgt {}
          sum.retRoFields.any (·.isPrefixOf flds) ||
          sum.retFieldParamFields.any fun (retFlds, srcIdx, srcFlds) =>
            match roStripPrefix? retFlds flds, rArgs[srcIdx]? with
            | some rem, some a =>
              roExprFieldIsRo ctx roRet fnSums st a (roCapFlds (srcFlds ++ rem))
            | _, _ => false
      | _ => false

  private partial def roExprContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) : Bool :=
    roExprIsRo ctx roRet fnSums st e ||
    (roExprAddrTargets ctx st fnSums e).any fun k =>
      ctx.roSyms.contains k || roKeySubfieldIsRo st k

  private partial def roExprAddrFieldContentIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState)
      (ptrE : Expr) (flds : List String) : Bool :=
    roExprIsRo ctx roRet fnSums st ptrE ||
    (roExprAddrTargets ctx st fnSums ptrE).any fun tgt =>
      let k := roAppendFieldSuffix ctx st.varTys tgt flds
      ctx.roSyms.contains k || roKeySubfieldIsRo st k

  private partial def roExprIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) : Expr → Bool
    | .var nm =>
      ctx.roSyms.contains nm || (!roIsLocalArrayVar ctx st nm && st.roVars.contains nm)
    | .cast _ e => roExprIsRo ctx roRet fnSums st e
    | .unary .addrOf sub => roAddrOfIsRo ctx roRet fnSums st sub
    | e@(.unary .deref sub) =>
      let checkKey (v : String) : Bool :=
        ctx.roSyms.contains v ||
        (if roExprIsStructVal ctx st e then st.roVars.contains v else roKeySubfieldIsRo st v)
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
      if roIsLocalArrayExpr ctx st e then
        roExprIsRo ctx roRet fnSums st base
      else
        match roFieldKeyOfExpr ctx st e with
        | some key =>
          st.roVars.contains key || roExprIsRo ctx roRet fnSums st base
        | none =>
          let keys := roAddrOfBaseTargets ctx st fnSums e
          let baseKeys := roAddrOfBaseTargets ctx st fnSums base
          let (root, chain) := collectFieldChain base [fld]
          roExprIsRo ctx roRet fnSums st base ||
          roExprFieldIsRo ctx roRet fnSums st root chain ||
          keys.any (fun k => ctx.roSyms.contains k || st.roVars.contains k) ||
          baseKeys.any (fun bk => ctx.roSyms.contains bk || st.roVars.contains bk)
    | .arrow base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      roExprIsRo ctx roRet fnSums st base ||
      (roExprAddrTargets ctx st fnSums base).any fun v =>
        let key := roAppendFieldKey ctx st.varTys v fld isUA
        ctx.roSyms.contains v || st.roVars.contains v || st.roVars.contains key
    | e@(.index arr _) =>
      let checkKey (k : String) : Bool :=
        ctx.roSyms.contains k ||
        (if roExprIsStructVal ctx st e then st.roVars.contains k else roKeySubfieldIsRo st k)
      roExprIsRo ctx roRet fnSums st arr ||
      (match roInferExprType? ctx st arr (decayArray := false) with
       | some ty =>
         match resolveType ctx.layout ty with
         | .ok (.ptr _) => (roExprAddrTargets ctx st fnSums arr).any checkKey
         | _ => (roAddrOfBaseTargets ctx st fnSums arr).any checkKey
       | none => (roExprAddrTargets ctx st fnSums arr).any checkKey)
    | c@(.call fn args) =>
      if !roIsFnPtrVar ctx st fn &&
          (fn == "c0_v4f64_loadu" || fn == "c0_v4f64_loadu_f32" || fn == "c0_v8f64_loadu") then
        args.any (roExprContentIsRo ctx roRet fnSums st)
      else if !roIsFnPtrVar ctx st fn && (parseCallTableCallee? fn).isNone &&
          roPreservingIntrinsic fn then
        args.any (roExprIsRo ctx roRet fnSums st)
      else
        roCallReturnsRo ctx roRet fn ||
        (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
          let sum := fnSums.getD tgt {}
          roRet.contains tgt ||
          sum.retRoFields.any (·.isEmpty) ||
          sum.retParamFields.any (fun (i, flds) =>
            match rArgs[i]? with
            | some a => roExprFieldIsRo ctx roRet fnSums st a flds
            | none => false) ||
          sum.retFieldParamFields.any fun (retFlds, i, flds) =>
            retFlds.isEmpty && match rArgs[i]? with
              | some a => roExprFieldIsRo ctx roRet fnSums st a flds
              | none => false
    | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).any fun (tgt, rArgs) =>
        let sum := fnSums.getD tgt {}
        roRet.contains tgt ||
        sum.retRoFields.any (·.isEmpty) ||
        sum.retParamFields.any (fun (i, flds) =>
          match rArgs[i]? with
          | some a => roExprFieldIsRo ctx roRet fnSums st a flds
          | none => false) ||
        sum.retFieldParamFields.any fun (retFlds, i, flds) =>
          retFlds.isEmpty && match rArgs[i]? with
            | some a => roExprFieldIsRo ctx roRet fnSums st a flds
            | none => false
    | _ => false
end

mutual
  private partial def roExprFieldParamFields (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (e : Expr) (flds : List String) :
      Std.HashSet (Nat × List String) :=
    match e with
    | .cast _ sub => roExprFieldParamFields ctx st fnSums sub flds
    | .ternary _ t el =>
      roUnionPSet (roExprFieldParamFields ctx st fnSums t flds)
        (roExprFieldParamFields ctx st fnSums el flds)
    | .field base fld =>
      if (roFieldKeyOfExpr ctx st e).isNone then
        let (root, chain) := collectFieldChain base [fld]
        roExprFieldParamFields ctx st fnSums root (chain ++ flds)
      else {}
    | c@(.call _ _) | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
        let sum := fnSums.getD tgt {}
        let acc1 := sum.retParamFields.foldl (fun acc2 (i, pFlds) =>
          match rArgs[i]? with
          | some a =>
            let s := roExprParamFields ctx st fnSums a
            let app := roCapFlds (pFlds ++ flds)
            let s' := if app.isEmpty then s else s.fold (fun m (idx, fs) =>
              m.insert (idx, roCapFlds (fs ++ app))) {}
            roUnionPSet acc2 s'
          | none => acc2) acc
        sum.retFieldParamFields.foldl (fun acc2 (retFlds, i, srcFlds) =>
          match roStripPrefix? retFlds flds, rArgs[i]? with
          | some rem, some a =>
            let s := roExprParamFields ctx st fnSums a
            let app := roCapFlds (srcFlds ++ rem)
            let s' := if app.isEmpty then s else s.fold (fun m (idx, fs) =>
              m.insert (idx, roCapFlds (fs ++ app))) {}
            roUnionPSet acc2 s'
          | _, _ => acc2) acc1) {}
    | _ => {}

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
    | .unary .deref sub =>
      (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
        roUnionPSet acc (st.paramFieldAliases.getD v {})) {}
    | .unary .addrOf sub =>
      match sub with
      | .unary .deref p => roExprParamFields ctx st fnSums p
      | .arrow p fld =>
        let isUA := roBaseExprIsUnionOrArr ctx st p true
        if isUA then roExprParamFields ctx st fnSums p
        else (roExprParamFields ctx st fnSums p).fold (fun acc (i, fs) =>
          acc.insert (i, roCapFlds (fs ++ [fld]))) {}
      | .index arr _ =>
        match roInferExprType? ctx st arr (decayArray := false) with
        | some ty =>
          match resolveType ctx.layout ty with
          | .ok (.ptr _) => roExprParamFields ctx st fnSums arr
          | _ => {}
        | none => {}
      | .field base _ => roExprParamFields ctx st fnSums (.unary .addrOf base)
      | _ => {}
    | .field base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base false
      let fromBase : Std.HashSet (Nat × List String) :=
        if isUA then roExprParamFields ctx st fnSums base
        else (roExprParamFields ctx st fnSums base).fold (fun acc (i, fs) =>
          acc.insert (i, roCapFlds (fs ++ [fld]))) {}
      match roFieldKeyOfExpr ctx st (.field base fld) with
      | some key => roUnionPSet (st.paramFieldAliases.getD key {}) fromBase
      | none =>
        let keys := roAddrOfBaseTargets ctx st fnSums (.field base fld)
        let (root, chain) := collectFieldChain base [fld]
        let fromCall := roExprFieldParamFields ctx st fnSums root chain
        let acc0 := roUnionPSet (roUnionPSet fromBase fromCall)
          (roExprParamFields ctx st fnSums (.unary .addrOf base))
        keys.foldl (fun acc k => roUnionPSet acc (st.paramFieldAliases.getD k {})) acc0
    | .arrow base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      let acc0 : Std.HashSet (Nat × List String) :=
        if isUA then roExprParamFields ctx st fnSums base
        else (roExprParamFields ctx st fnSums base).fold (fun acc (i, fs) =>
          acc.insert (i, roCapFlds (fs ++ [fld]))) {}
      (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
        let key := roAppendFieldKey ctx st.varTys v fld isUA
        roUnionPSet acc (st.paramFieldAliases.getD key {})) acc0
    | .index arr _ =>
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.ptr _) =>
          let acc0 := roExprParamFields ctx st fnSums arr
          (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
            roUnionPSet acc (st.paramFieldAliases.getD v {})) acc0
        | _ =>
          (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
            roUnionPSet acc (st.paramFieldAliases.getD v {})) {}
      | none => roExprParamFields ctx st fnSums arr
    | c@(.call fn args) =>
      if !roIsFnPtrVar ctx st fn && (parseCallTableCallee? fn).isNone &&
          roPreservingIntrinsic fn then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamFields ctx st fnSums a)) {}
      else
        (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
          (fnSums.getD tgt {}).retParamFields.foldl (fun acc2 (i, flds) =>
            match rArgs[i]? with
            | some a =>
              let s := roExprParamFields ctx st fnSums a
              let s' := if flds.isEmpty then s else s.fold (fun m (idx, fs) =>
                m.insert (idx, roCapFlds (fs ++ flds))) {}
              roUnionPSet acc2 s'
            | none => acc2) acc) {}
    | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
        (fnSums.getD tgt {}).retParamFields.foldl (fun acc2 (i, flds) =>
          match rArgs[i]? with
          | some a =>
            let s := roExprParamFields ctx st fnSums a
            let s' := if flds.isEmpty then s else s.fold (fun m (idx, fs) =>
              m.insert (idx, roCapFlds (fs ++ flds))) {}
            roUnionPSet acc2 s'
          | none => acc2) acc) {}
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
    | .unary .deref sub =>
      let acc0 := roUnionPSet (roExprParamDerefFields ctx st fnSums sub)
        (roExprParamFields ctx st fnSums sub)
      (roExprAddrTargets ctx st fnSums sub).foldl (fun acc v =>
        roUnionPSet acc (st.paramDerefFields.getD v {})) acc0
    | .field base fld =>
      let acc0 := roExprParamDerefFields ctx st fnSums base
      match roFieldKeyOfExpr ctx st (.field base fld) with
      | some key => roUnionPSet acc0 (st.paramDerefFields.getD key {})
      | none =>
        (roAddrOfBaseTargets ctx st fnSums (.field base fld)).foldl (fun acc k =>
          roUnionPSet acc (st.paramDerefFields.getD k {})) acc0
    | .arrow base fld =>
      let isUA := roBaseExprIsUnionOrArr ctx st base true
      let fromPtr :=
        if isUA then roExprParamFields ctx st fnSums base
        else (roExprParamFields ctx st fnSums base).fold (fun acc (i, fs) =>
          acc.insert (i, roCapFlds (fs ++ [fld]))) {}
      let acc0 := roUnionPSet (roExprParamDerefFields ctx st fnSums base) fromPtr
      (roExprAddrTargets ctx st fnSums base).foldl (fun acc v =>
        let key := roAppendFieldKey ctx st.varTys v fld isUA
        roUnionPSet acc (st.paramDerefFields.getD key {})) acc0
    | .index arr _ =>
      let acc0 := roExprParamDerefFields ctx st fnSums arr
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.ptr _) =>
          let acc1 := roUnionPSet acc0 (roExprParamFields ctx st fnSums arr)
          (roExprAddrTargets ctx st fnSums arr).foldl (fun acc v =>
            roUnionPSet acc (st.paramDerefFields.getD v {})) acc1
        | _ =>
          (roAddrOfBaseTargets ctx st fnSums arr).foldl (fun acc v =>
            roUnionPSet acc (st.paramDerefFields.getD v {})) acc0
      | none => acc0
    | c@(.call fn args) =>
      if !roIsFnPtrVar ctx st fn &&
          (fn == "c0_v4f64_loadu" || fn == "c0_v4f64_loadu_f32" || fn == "c0_v8f64_loadu") then
        args.foldl (fun acc a =>
          roUnionPSet (roUnionPSet acc (roExprParamDerefFields ctx st fnSums a))
            (roExprParamFields ctx st fnSums a)) {}
      else if !roIsFnPtrVar ctx st fn && (parseCallTableCallee? fn).isNone &&
          roPreservingIntrinsic fn then
        args.foldl (fun acc a => roUnionPSet acc (roExprParamDerefFields ctx st fnSums a)) {}
      else
        (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
          (fnSums.getD tgt {}).retParamFields.foldl (fun acc2 (i, _) =>
            match rArgs[i]? with
            | some a => roUnionPSet acc2 (roExprParamDerefFields ctx st fnSums a)
            | none => acc2) acc) {}
    | c@(.callInd _ _) =>
      (roCalleeTargets ctx st c).foldl (fun acc (tgt, rArgs) =>
        (fnSums.getD tgt {}).retParamFields.foldl (fun acc2 (i, _) =>
          match rArgs[i]? with
          | some a => roUnionPSet acc2 (roExprParamDerefFields ctx st fnSums a)
          | none => acc2) acc) {}
    | _ => {}
end

private def roExprParamDirect (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (e : Expr) : Std.HashSet Nat :=
  (roExprParamFields ctx st fnSums e).fold (fun acc (i, _) => acc.insert i) {}

private partial def roLValStorePtr? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → Option Expr
  | .deref p => some p
  | .arrow p _ => some p
  | .index (.var nm) _ =>
    match st.varTys.get? nm with
    | some ty =>
      match resolveType ctx.layout ty with
      | .ok (.ptr _) => some (.var nm)
      | _ => if ctx.roSyms.contains nm then some (.var nm) else none
    | none => if ctx.roSyms.contains nm then some (.var nm) else none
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

private def roRecordKeyAliases (st : RoCheckFnState) (key : String)
    (pSet : Std.HashSet Nat) (pfSet pdSet : Std.HashSet (Nat × List String))
    (addrs : List String) : RoCheckFnState :=
  let st1 :=
    if pSet.isEmpty then st
    else
      let m := roUnionPSet (st.paramAliases.getD key {}) pSet
      { st with paramAliases := st.paramAliases.insert key m }
  let st2 :=
    if pfSet.isEmpty then st1
    else
      let m := roUnionPSet (st1.paramFieldAliases.getD key {}) pfSet
      { st1 with paramFieldAliases := st1.paramFieldAliases.insert key m }
  let st3 :=
    if pdSet.isEmpty then st2
    else
      let m := roUnionPSet (st2.paramDerefFields.getD key {}) pdSet
      { st2 with paramDerefFields := st2.paramDerefFields.insert key m }
  if addrs.isEmpty then st3
  else
    let prev := st3.addrOfLocal.getD key {}
    let merged := addrs.foldl (fun a w => a.insert w) prev
    { st3 with addrOfLocal := st3.addrOfLocal.insert key merged }

private def roCopyStructSubfields (ctx : RoCheckCtx) (st : RoCheckFnState)
    (srcKey dstKey : String) : RoCheckFnState := Id.run do
  let pfx := srcKey ++ "."
  let mut cur := st
  if ctx.roSyms.contains srcKey || st.roVars.contains srcKey then
    cur := { cur with roVars := cur.roVars.insert dstKey }
  for k in st.roVars.toList do
    if k.startsWith pfx then
      let rest := (String.ofList (k.toList.drop pfx.length)).splitOn "."
      let dk := roAppendFieldSuffix ctx cur.varTys dstKey rest
      cur := { cur with roVars := cur.roVars.insert dk }
  for (k, pSet) in st.paramAliases.toList do
    if k == srcKey || k.startsWith pfx then
      let dk :=
        if k == srcKey then dstKey
        else roAppendFieldSuffix ctx cur.varTys dstKey
          ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
      let m := roUnionPSet (cur.paramAliases.getD dk {}) pSet
      cur := { cur with paramAliases := cur.paramAliases.insert dk m }
  for (k, pfSet) in st.paramFieldAliases.toList do
    if k == srcKey || k.startsWith pfx then
      let dk :=
        if k == srcKey then dstKey
        else roAppendFieldSuffix ctx cur.varTys dstKey
          ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
      let m := roUnionPSet (cur.paramFieldAliases.getD dk {}) pfSet
      cur := { cur with paramFieldAliases := cur.paramFieldAliases.insert dk m }
  for (k, pdSet) in st.paramDerefFields.toList do
    if k == srcKey || k.startsWith pfx then
      let dk :=
        if k == srcKey then dstKey
        else roAppendFieldSuffix ctx cur.varTys dstKey
          ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
      let m := roUnionPSet (cur.paramDerefFields.getD dk {}) pdSet
      cur := { cur with paramDerefFields := cur.paramDerefFields.insert dk m }
  for (k, addrs) in st.addrOfLocal.toList do
    if k == srcKey || k.startsWith pfx then
      let dk :=
        if k == srcKey then dstKey
        else roAppendFieldSuffix ctx cur.varTys dstKey
          ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
      let m := roUnionPSet (cur.addrOfLocal.getD dk {}) addrs
      cur := { cur with addrOfLocal := cur.addrOfLocal.insert dk m }
  cur

private partial def roCollectStructExprTaint (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (fnSums : Std.HashMap String RoFnSummary) (st : RoCheckFnState) (e : Expr) :
    List (List String) × List (List String × Nat × List String) := Id.run do
  let mut roPaths : List (List String) := []
  let mut paramPaths : List (List String × Nat × List String) := []
  for sk in roExprStructKeys ctx st fnSums e do
    if ctx.roSyms.contains sk || st.roVars.contains sk then
      roPaths := [] :: roPaths
    let pfx := sk ++ "."
    for k in st.roVars.toList do
      if k.startsWith pfx then
        let rf := roCapFlds ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
        roPaths := rf :: roPaths
    for (k, pfSet) in st.paramFieldAliases.toList do
      if k.startsWith pfx then
        let rf := roCapFlds ((String.ofList (k.toList.drop pfx.length)).splitOn ".")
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
        for (retFlds, srcIdx, srcFlds) in sum.retFieldParamFields do
          if let some srcA := rArgs[srcIdx]? then
            if roExprFieldIsRo ctx roRet fnSums st srcA srcFlds then
              rAcc := roCapFlds retFlds :: rAcc
            for (cIdx, cFlds) in (roExprParamFields ctx st fnSums srcA).toList do
              pAcc := (roCapFlds retFlds, cIdx, roCapFlds (cFlds ++ srcFlds)) :: pAcc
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
      for rf in sum.retRoFields do
        let rel? :=
          if stripPfx.isEmpty then some rf
          else if rf.isPrefixOf stripPfx then some []
          else roStripPrefix? stripPfx rf
        if let some rel := rel? then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          cur := { cur with roVars := cur.roVars.insert dk }
      for (retFlds, srcIdx, srcFlds) in sum.retFieldParamFields do
        let rel? :=
          if stripPfx.isEmpty then some (retFlds, srcFlds)
          else if retFlds.isPrefixOf stripPfx then
            some ([], roCapFlds (srcFlds ++ stripPfx.drop retFlds.length))
          else (roStripPrefix? stripPfx retFlds).map (·, srcFlds)
        if let (some (rel, srcFlds'), some srcA) := (rel?, rArgs[srcIdx]?) then
          let dk := if rel.isEmpty then dstKey else roAppendFieldSuffix ctx cur.varTys dstKey rel
          let srcRo := roExprFieldIsRo ctx roRet fnSums cur srcA srcFlds'
          let srcAddrs :=
            if srcFlds'.isEmpty then roExprAddrTargets ctx cur fnSums srcA
            else (roExprStructKeys ctx cur fnSums srcA).map
              (roAppendFieldSuffix ctx cur.varTys · srcFlds')
          let srcPFs :=
            if srcFlds'.isEmpty then roExprParamFields ctx cur fnSums srcA
            else (roExprParamFields ctx cur fnSums srcA).fold (fun m (idx, fs) =>
              m.insert (idx, roCapFlds (fs ++ srcFlds'))) {}
          let srcPSet := srcPFs.fold (fun m (idx, _) => m.insert idx) {}
          let srcPDs := roExprParamDerefFields ctx cur fnSums srcA
          if srcRo then cur := { cur with roVars := cur.roVars.insert dk }
          cur := roRecordKeyAliases cur dk srcPSet srcPFs srcPDs srcAddrs
          for sk in roExprStructKeys ctx cur fnSums srcA do
            let srcSk :=
              if srcFlds'.isEmpty then sk else roAppendFieldSuffix ctx cur.varTys sk srcFlds'
            cur := roCopyStructSubfields ctx cur srcSk dk
      return cur) st
  | _ => st

private def roApplyCalleeSummary (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (disp : String) (args : List Expr) (sum : RoFnSummary) : Except String RoCheckFnState := do
  let mut cur := st0
  for (i, flds) in sum.mutFields do
    if let some a := args[i]? then
      let bad :=
        if flds.isEmpty then roExprHasAnySubfieldRo ctx roRet fnSums cur a
        else roExprFieldIsRo ctx roRet fnSums cur a flds
      if bad then
        throw s!"cannot pass read-only .rodata pointer to mutating call '{disp}'"
      for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
        let comb := roCapFlds (cFlds ++ flds)
        cur := { cur with mutFields := cur.mutFields.insert (cIdx, comb) }
        if comb.isEmpty && cIdx < cur.mutFlags.size then
          cur := { cur with mutFlags := cur.mutFlags.set! cIdx true }
  for (isMut, i) in sum.mutFlags.zipIdx do
    if isMut then
      if let some a := args[i]? then
        if roExprHasAnySubfieldRo ctx roRet fnSums cur a then
          throw s!"cannot pass read-only .rodata pointer to mutating call '{disp}'"
        for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
          cur := { cur with mutFields := cur.mutFields.insert (cIdx, cFlds) }
          if cFlds.isEmpty && cIdx < cur.mutFlags.size then
            cur := { cur with mutFlags := cur.mutFlags.set! cIdx true }
  for (i, flds) in sum.derefMutFields do
    if let some a := args[i]? then
      if roExprAddrFieldContentIsRo ctx roRet fnSums cur a flds then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
        let dm := cur.derefMutFields.insert (cIdx, roCapFlds (cFlds ++ flds))
        cur := { cur with derefMutFields := dm }
      for (cIdx, cFlds) in (roExprParamDerefFields ctx cur fnSums a).toList do
        let dm := cur.derefMutFields.insert (cIdx, roCapFlds (cFlds ++ flds))
        cur := { cur with derefMutFields := dm }
  for (i, flds) in sum.outRoFields do
    if let some a := args[i]? then
      for tgt in roExprAddrTargets ctx cur fnSums a do
        let k := roAppendFieldSuffix ctx cur.varTys tgt flds
        cur := { cur with roVars := cur.roVars.insert k }
      for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
        cur := { cur with outRoFields := cur.outRoFields.insert (cIdx, roCapFlds (cFlds ++ flds)) }
  for (dstIdx, dstFlds, srcIdx, srcFlds) in sum.outParamFields do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let srcRo := roExprFieldIsRo ctx roRet fnSums cur srcA srcFlds
      let srcAddrs :=
        if srcFlds.isEmpty then roExprAddrTargets ctx cur fnSums srcA
        else (roExprStructKeys ctx cur fnSums srcA).map
          (roAppendFieldSuffix ctx cur.varTys · srcFlds)
      let srcPFs :=
        if srcFlds.isEmpty then roExprParamFields ctx cur fnSums srcA
        else (roExprParamFields ctx cur fnSums srcA).fold (fun acc (idx, fs) =>
          acc.insert (idx, roCapFlds (fs ++ srcFlds))) {}
      let srcPSet := srcPFs.fold (fun acc (idx, _) => acc.insert idx) {}
      let srcPDs := roExprParamDerefFields ctx cur fnSums srcA
      for tgt in roExprAddrTargets ctx cur fnSums dstA do
        let dk := roAppendFieldSuffix ctx cur.varTys tgt dstFlds
        if srcRo then cur := { cur with roVars := cur.roVars.insert dk }
        cur := roRecordKeyAliases cur dk srcPSet srcPFs srcPDs srcAddrs
        if dstFlds.isEmpty && srcFlds.isEmpty then
          for sk in roExprStructKeys ctx cur fnSums srcA do
            cur := roCopyStructSubfields ctx cur sk dk
      for (cDst, cDstFlds) in (roExprParamFields ctx cur fnSums dstA).toList do
        let dFlds := roCapFlds (cDstFlds ++ dstFlds)
        if srcRo then
          cur := { cur with outRoFields := cur.outRoFields.insert (cDst, dFlds) }
        for (cSrc, cSrcFlds) in srcPFs.toList do
          let op := cur.outParamFields.insert (cDst, dFlds, cSrc, cSrcFlds)
          cur := { cur with outParamFields := op }
        if dstFlds.isEmpty && srcFlds.isEmpty && roExprIsStructVal ctx cur srcA then
          let (subRo, subP) := roCollectStructExprTaint ctx roRet fnSums cur srcA
          for rf in subRo do
            let oRf := cur.outRoFields.insert (cDst, roCapFlds (dFlds ++ rf))
            cur := { cur with outRoFields := oRf }
          for (rf, cSrc, cSrcFlds) in subP do
            let op := cur.outParamFields.insert (cDst, roCapFlds (dFlds ++ rf), cSrc, cSrcFlds)
            cur := { cur with outParamFields := op }
  pure cur

mutual
  private partial def roCheckExprCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) (e : Expr) :
      Except String RoCheckFnState := do
    match e with
    | .cast _ sub | .unary _ sub | .field sub _ | .arrow sub _ =>
      roCheckExprCalls ctx st fnSums roRet sub
    | .binary _ l r =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet l
      roCheckExprCalls ctx st1 fnSums roRet r
    | .ternary c t el =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet c
      let st2 ← roCheckExprCalls ctx st1 fnSums roRet t
      roCheckExprCalls ctx st2 fnSums roRet el
    | .index a i =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet a
      roCheckExprCalls ctx st1 fnSums roRet i
    | c@(.call fn args) =>
      if roIsFnPtrVar ctx st fn then
        roCheckExprCalls ctx st fnSums roRet (.callInd (.var fn) args)
      else if let some (ct, realArgs) := roLookupCallTable? ctx st c then
        let mut cur := st
        for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
        let disp := (parseCallTableCallee? fn).getD fn
        for tgt in ct.tbl.targets do
          cur ← roApplyCalleeSummary ctx cur fnSums roRet disp realArgs (fnSums.getD tgt {})
        pure cur
      else
        let mut cur := st
        for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
        if (fn == "c0_v4f64_storeu" || fn == "c0_v8f64_storeu") && args.length == 2 then
          let p := args[0]!
          let v := args[1]!
          if roExprIsRo ctx roRet fnSums cur p then
            throw s!"cannot pass read-only .rodata pointer to mutating call '{fn}'"
          for (pIdx, flds) in (roExprParamFields ctx cur fnSums p).toList do
            cur := { cur with mutFields := cur.mutFields.insert (pIdx, flds) }
            if flds.isEmpty && pIdx < cur.mutFlags.size then
              cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
          if roExprIsRo ctx roRet fnSums cur v then
            for tgt in roExprAddrTargets ctx cur fnSums p do
              cur := { cur with roVars := cur.roVars.insert tgt }
            for (pIdx, flds) in (roExprParamFields ctx cur fnSums p).toList do
              cur := { cur with outRoFields := cur.outRoFields.insert (pIdx, flds) }
          for (srcIdx, srcFlds) in (roExprParamFields ctx cur fnSums v).toList do
            for (dstIdx, dstFlds) in (roExprParamFields ctx cur fnSums p).toList do
              cur := { cur with
                outParamFields := cur.outParamFields.insert (dstIdx, dstFlds, srcIdx, srcFlds) }
          pure cur
        else
          roApplyCalleeSummary ctx cur fnSums roRet fn args (fnSums.getD fn {})
    | c@(.callInd callee args) =>
      if let some (ct, realArgs) := roLookupCallTable? ctx st c then
        let mut cur ← roCheckExprCalls ctx st fnSums roRet callee
        for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
        for tgt in ct.tbl.targets do
          cur ← roApplyCalleeSummary ctx cur fnSums roRet ct.tbl.name realArgs (fnSums.getD tgt {})
        pure cur
      else
        let mut cur ← roCheckExprCalls ctx st fnSums roRet callee
        for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
        let ar := args.length
        for tgt in ctx.addrTaken.toList do
          if roCallIndTargetMatches ctx cur callee ar tgt then
            cur ← roApplyCalleeSummary ctx cur fnSums roRet "<indirect>" args
              (fnSums.getD tgt {})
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

private def roApplyStoreAliases (ctx : RoCheckCtx) (cur0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (dstKey : String) (rhs : Expr) : RoCheckFnState :=
  let rhsIsRo := roExprIsRo ctx roRet fnSums cur0 rhs
  let pSet := roExprParamDirect ctx cur0 fnSums rhs
  let pfSet := roExprParamFields ctx cur0 fnSums rhs
  let pdSet := roExprParamDerefFields ctx cur0 fnSums rhs
  let addrs := roExprAddrTargets ctx cur0 fnSums rhs
  let cur1 := if rhsIsRo then { cur0 with roVars := cur0.roVars.insert dstKey } else cur0
  let cur2 := roRecordKeyAliases cur1 dstKey pSet pfSet pdSet addrs
  let cur3 := (roExprStructKeys ctx cur2 fnSums rhs).foldl
    (fun acc sk => roCopyStructSubfields ctx acc sk dstKey) cur2
  if roExprIsStructVal ctx cur3 rhs then
    roApplyCallStructAliases ctx roRet fnSums cur3 dstKey rhs
  else cur3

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
    for (pIdx, pFlds) in (roExprParamFields ctx cur fnSums ptrE).toList do
      let comb := roCapFlds (pFlds ++ flds)
      cur := { cur with mutFields := cur.mutFields.insert (pIdx, comb) }
      if comb.isEmpty && pIdx < cur.mutFlags.size then
        cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
    for (pIdx, pFlds) in (roExprParamDerefFields ctx cur fnSums ptrE).toList do
      let dm := cur.derefMutFields.insert (pIdx, roCapFlds (pFlds ++ flds))
      cur := { cur with derefMutFields := dm }
    let tgts := roExprAddrTargets ctx cur fnSums ptrE
    if rhsIsRo then
      for v in tgts do
        let key := roAppendLValSuffix ctx cur.varTys v steps
        cur := { cur with roVars := cur.roVars.insert key }
      for (pIdx, pFlds) in (roExprParamFields ctx cur fnSums ptrE).toList do
        cur := { cur with outRoFields := cur.outRoFields.insert (pIdx, roCapFlds (pFlds ++ flds)) }
    if let some rhs := rhs? then
      for v in tgts do
        let key := roAppendLValSuffix ctx cur.varTys v steps
        cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
      let rhsPFs := roExprParamFields ctx cur fnSums rhs
      let (rhsSubRo, rhsSubP) :=
        if roExprIsStructVal ctx cur rhs then roCollectStructExprTaint ctx roRet fnSums cur rhs
        else ([], [])
      for (dstIdx, dstFlds) in (roExprParamFields ctx cur fnSums ptrE).toList do
        let dFlds := roCapFlds (dstFlds ++ flds)
        for (srcIdx, srcFlds) in rhsPFs.toList do
          let op := cur.outParamFields.insert (dstIdx, dFlds, srcIdx, srcFlds)
          cur := { cur with outParamFields := op }
        for rf in rhsSubRo do
          let oRf := cur.outRoFields.insert (dstIdx, roCapFlds (dFlds ++ rf))
          cur := { cur with outRoFields := oRf }
        for (rf, srcIdx, srcFlds) in rhsSubP do
          let op := cur.outParamFields.insert (dstIdx, roCapFlds (dFlds ++ rf), srcIdx, srcFlds)
          cur := { cur with outParamFields := op }
  else if let some key := roFieldKeyOfLVal ctx cur lv then
    if ctx.roSyms.contains key then
      throw s!"cannot write to read-only .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
  else if let some key := roLValFallbackKey? ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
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
      if roIsFnPtrVar ctx cur fn then
        cur ← roWalkStmts ctx cur fnSums roRet [.callIndStmt lhs (.var fn) args]
      else
        cur ← roCheckExprCalls ctx cur fnSums roRet (.call fn args)
        let callExpr := Expr.call fn args
        for tgt in lhs do
          match tgt with
          | .decl ty nm =>
            cur := { cur with varTys := cur.varTys.insert nm ty }
            cur := roApplyStoreAliases ctx cur fnSums roRet nm callExpr
          | .lval lv =>
            cur ← roCheckLValCalls ctx cur fnSums roRet lv
            cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some callExpr)
          | .discard => pure ()
    | .callIndStmt lhs callee args =>
      cur ← roCheckExprCalls ctx cur fnSums roRet (.callInd callee args)
      let callExpr := Expr.callInd callee args
      for tgt in lhs do
        match tgt with
        | .decl ty nm =>
          cur := { cur with varTys := cur.varTys.insert nm ty }
          cur := roApplyStoreAliases ctx cur fnSums roRet nm callExpr
        | .lval lv =>
          cur ← roCheckLValCalls ctx cur fnSums roRet lv
          cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some callExpr)
        | .discard => pure ()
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
  st.roVars.size + st.mutFields.size + st.derefMutFields.size +
  st.retRoFields.size + st.retParamFields.size + st.retFieldParamFields.size +
  st.outRoFields.size + st.outParamFields.size +
  st.addrOfLocal.fold (fun a _ s => a + s.size) 0 +
  st.paramAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramFieldAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramDerefFields.fold (fun a _ s => a + s.size) 0

private def roSummaryOfState (st : RoCheckFnState) : RoFnSummary := {
  mutFlags := st.mutFlags.toList
  mutFields := st.mutFields.toList
  derefMutFields := st.derefMutFields.toList
  retRo := st.retRo
  retRoFields := st.retRoFields.toList
  retParamFields := st.retParamFields.toList
  retFieldParamFields := st.retFieldParamFields.toList
  outRoFields := st.outRoFields.toList
  outParamFields := st.outParamFields.toList
}

private def roSumSize (s : RoFnSummary) : Nat :=
  s.mutFields.length + s.derefMutFields.length + s.retRoFields.length +
  s.retParamFields.length + s.retFieldParamFields.length +
  s.outRoFields.length + s.outParamFields.length + (if s.retRo then 1 else 0)

public section

/-- Whole-TU pre-lowering flow-insensitive `.rodata` write-protection pass. Returns the converged
`RoUnitSummary` (`fnMutatedParams`, `roRetFns`, and per-function field/out-param/passthrough
summaries) for downstream lowering. -/
def checkRoWritesInUnit (layout : LayoutEnv) (allFns : List FnDef)
    (roSyms : Std.HashSet String) (roSymTys : Std.HashMap String C0Type)
    (addrTaken : Std.HashSet String)
    (callTableMap : Std.HashMap String ResolvedCallTable) :
    Except String RoUnitSummary := do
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
  let ctx : RoCheckCtx := { layout, roSyms, roSymTys, addrTaken, callTableMap, fnArity, fnSigs }
  let maxRounds := allFns.length + 2
  for _ in [:maxRounds] do
    let mut changed := false
    for fd in allFns do
      let prevSum := fnSums.getD fd.name {}
      let mut st : RoCheckFnState := {
        mutFlags := prevSum.mutFlags.toArray
        mutFields := prevSum.mutFields.foldl (fun s x => s.insert x) {}
        derefMutFields := prevSum.derefMutFields.foldl (fun s x => s.insert x) {}
        retRo := prevSum.retRo
        retRoFields := prevSum.retRoFields.foldl (fun s x => s.insert x) {}
        retParamFields := prevSum.retParamFields.foldl (fun s x => s.insert x) {}
        retFieldParamFields := prevSum.retFieldParamFields.foldl (fun s x => s.insert x) {}
        outRoFields := prevSum.outRoFields.foldl (fun s x => s.insert x) {}
        outParamFields := prevSum.outParamFields.foldl (fun s x => s.insert x) {}
      }
      for ((pty, pnm), idx) in fd.params.zipIdx do
        st := {
          st with
          varTys := st.varTys.insert pnm pty
          paramAliases := st.paramAliases.insert pnm (({} : Std.HashSet Nat).insert idx)
          paramFieldAliases :=
            let s0 : Std.HashSet (Nat × List String) := {}
            st.paramFieldAliases.insert pnm (s0.insert (idx, []))
        }
      for _ in [:16] do
        let prevM := roStateMeasure st
        let prevMut := st.mutFlags
        let prevRet := st.retRo
        st ← roWalkStmts ctx st fnSums roRet fd.body
        if roStateMeasure st == prevM && st.mutFlags == prevMut && st.retRo == prevRet then
          break
      let newSum := roSummaryOfState st
      if newSum.mutFlags != prevSum.mutFlags || newSum.retRo != prevSum.retRo ||
          roSumSize newSum != roSumSize prevSum then
        fnSums := fnSums.insert fd.name newSum
        fnMut := fnMut.insert fd.name newSum.mutFlags
        changed := true
      if st.retRo && !roRet.contains fd.name then
        roRet := roRet.insert fd.name
        changed := true
    if !changed then break
  pure { fnMutatedParams := fnMut, roRetFns := roRet, fnSummaries := fnSums }

end

end LeanQbe.T.Frontend.C0
