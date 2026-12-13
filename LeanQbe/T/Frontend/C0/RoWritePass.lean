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
- stack slots (`&slot`), array slots, field-sensitive struct slots (zero false positives on mixed
  `const`/output structs), and union punning;
- forward-declared, mutually recursive, address-taken-parameter, `call_table`, and indirect calls.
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
  addrOfLocal : Std.HashMap String (Std.HashSet String) := {}
  mutFlags : Array Bool := #[]
  retRo : Bool := false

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

private def roAppendFieldKey (layout : LayoutEnv) (varTys : Std.HashMap String C0Type)
    (baseKey fld : String) : String :=
  if baseKey.startsWith "*" then
    let stars := if baseKey.startsWith "**" then "**" else "*"
    let core := baseKey.drop stars.length
    if core.contains '.' then s!"{stars}sym.{fld}" else s!"{stars}{core}.{fld}"
  else
    match varTys.get? baseKey with
    | some ty => if roIsUnionOrArrayType layout ty then baseKey else s!"{baseKey}.{fld}"
    | none => s!"{baseKey}.{fld}"

private def roAppendFieldSuffix (layout : LayoutEnv) (varTys : Std.HashMap String C0Type)
    (baseKey : String) (flds : List String) : String :=
  flds.foldl (roAppendFieldKey layout varTys) baseKey

private partial def roFieldKeyOfExpr (layout : LayoutEnv) (varTys : Std.HashMap String C0Type) :
    Expr → Option String
  | .var nm => some nm
  | .field base fld =>
    (roFieldKeyOfExpr layout varTys base).map (roAppendFieldKey layout varTys · fld)
  | _ => none

private partial def roFieldKeyOfLVal (layout : LayoutEnv) (varTys : Std.HashMap String C0Type) :
    LVal → Option String
  | .var nm => some nm
  | .dot base fld =>
    (roFieldKeyOfLVal layout varTys base).map (roAppendFieldKey layout varTys · fld)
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

private def roCallReturnsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String) (fn : String) : Bool :=
  roRet.contains fn ||
  match ctx.callTableMap.get? fn with
  | some ct => ct.tbl.targets.any roRet.contains
  | none => false

private def roResolveSig (layout : LayoutEnv) (ret : C0Type) (ps : List C0Type) :
    Option (C0Type × List C0Type) :=
  match resolveType layout ret, ps.mapM (resolveType layout) with
  | .ok r, .ok rs => some (r, rs)
  | _, _ => none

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

private def roCallIndReturnsRo (ctx : RoCheckCtx) (st : RoCheckFnState)
    (roRet : Std.HashSet String) (callee : Expr) (arity : Nat) : Bool :=
  ctx.addrTaken.toList.any fun tgt =>
    roCallIndTargetMatches ctx st callee arity tgt && roRet.contains tgt

private def roPtrSymTarget (v : String) : String :=
  if v.startsWith "**" then v else s!"*{v}"

private def roExprIsPtrLike (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) : Bool :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.ptr _) | .ok (.array _ _) => true
    | _ => false
  | none => true

private def roDerefAddrTargets (st : RoCheckFnState)
    (tgts : List String) (isPtrLike : Bool) : List String :=
  let direct := roDedup <| tgts.flatMap fun v => (st.addrOfLocal.getD v {}).toList
  if direct.isEmpty && isPtrLike then roDedup (tgts.map roPtrSymTarget) else direct

private def roFieldAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState)
    (e : Expr) (keys structKeys : List String) : List String :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) => roDedup keys
    | .ok (.ptr _) =>
      let direct := roDedup <| (keys ++ structKeys).flatMap fun k =>
        (st.addrOfLocal.getD k {}).toList
      if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct
    | _ => roDedup <| (keys ++ structKeys).flatMap fun k => (st.addrOfLocal.getD k {}).toList
  | none =>
    let direct := roDedup <| (keys ++ structKeys).flatMap fun k =>
      (st.addrOfLocal.getD k {}).toList
    if direct.isEmpty then roDedup (keys.map roPtrSymTarget) else direct

mutual
  private partial def roAddrOfBaseTargets (ctx : RoCheckCtx) (st : RoCheckFnState) :
      Expr → List String
    | .var nm => [nm]
    | .field base fld =>
      match roFieldKeyOfExpr ctx.layout st.varTys (.field base fld) with
      | some key => [key]
      | none => (roAddrOfBaseTargets ctx st base).map (roAppendFieldKey ctx.layout st.varTys · fld)
    | .index arr _ =>
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.ptr _) => roExprAddrTargets ctx st arr
        | .ok (.array _ _) => roAddrOfBaseTargets ctx st arr
        | _ => (roExprRootVar arr).toList
      | none => (roExprRootVar arr).toList
    | .unary .deref p => roExprAddrTargets ctx st p
    | .arrow p fld =>
      (roExprAddrTargets ctx st p).map (roAppendFieldKey ctx.layout st.varTys · fld)
    | _ => []

  private partial def roExprAddrTargets (ctx : RoCheckCtx) (st : RoCheckFnState) :
      Expr → List String
    | .var nm =>
      match roInferExprType? ctx st (.var nm) (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array _ _) => [nm]
        | .ok (.ptr _) =>
          let direct := (st.addrOfLocal.getD nm {}).toList
          if direct.isEmpty then [roPtrSymTarget nm] else direct
        | _ => (st.addrOfLocal.getD nm {}).toList
      | none =>
        let direct := (st.addrOfLocal.getD nm {}).toList
        if direct.isEmpty then [roPtrSymTarget nm] else direct
    | e@(.field base _) =>
      let keys := roAddrOfBaseTargets ctx st e
      let structKeys := roAddrOfBaseTargets ctx st base
      roFieldAddrTargets ctx st e keys structKeys
    | e@(.arrow base fld) =>
      let structKeys := roExprAddrTargets ctx st base
      let keys := structKeys.map (roAppendFieldKey ctx.layout st.varTys · fld)
      roFieldAddrTargets ctx st e keys structKeys
    | e@(.index base _) =>
      match roInferExprType? ctx st base (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array elemTy _) =>
          let keys := roAddrOfBaseTargets ctx st base
          match resolveType ctx.layout elemTy with
          | .ok (.array _ _) => roDedup keys
          | .ok (.ptr _) =>
            let vals := roDedup <| keys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
            if vals.isEmpty then roDedup (keys.map roPtrSymTarget) else vals
          | _ => roDedup <| keys.flatMap fun k => (st.addrOfLocal.getD k {}).toList
        | _ => roDerefAddrTargets st (roExprAddrTargets ctx st base) (roExprIsPtrLike ctx st e)
      | none => roDerefAddrTargets st (roExprAddrTargets ctx st base) (roExprIsPtrLike ctx st e)
    | .unary .addrOf sub => roDedup (roAddrOfBaseTargets ctx st sub)
    | e@(.unary .deref sub) =>
      roDerefAddrTargets st (roExprAddrTargets ctx st sub) (roExprIsPtrLike ctx st e)
    | .cast _ e => roExprAddrTargets ctx st e
    | .ternary _ t e => roDedup (roExprAddrTargets ctx st t ++ roExprAddrTargets ctx st e)
    | .binary op l r =>
      if roPreservingBinOp op then
        roDedup (roExprAddrTargets ctx st l ++ roExprAddrTargets ctx st r)
      else []
    | .call fn args =>
      if !st.varTys.contains fn && roPreservingIntrinsic fn then
        roDedup (args.flatMap (roExprAddrTargets ctx st))
      else []
    | _ => []
end

private def roExprLocalArrayKey? (ctx : RoCheckCtx) (st : RoCheckFnState) (e : Expr) :
    Option String :=
  match roInferExprType? ctx st e (decayArray := false) with
  | some ty =>
    match resolveType ctx.layout ty with
    | .ok (.array _ _) =>
      match roFieldKeyOfExpr ctx.layout st.varTys e with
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

mutual
  private partial def roAddrOfIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (st : RoCheckFnState) : Expr → Bool
    | .var nm => ctx.roSyms.contains nm
    | .field base fld =>
      match roFieldKeyOfExpr ctx.layout st.varTys (.field base fld) with
      | some _ => (roExprRootVar base).any ctx.roSyms.contains
      | none => roAddrOfIsRo ctx roRet st base
    | .index arr _ =>
      if (roExprLocalArrayKey? ctx st arr).isSome then
        (roExprRootVar arr).any ctx.roSyms.contains
      else
        roExprIsRo ctx roRet st arr
    | .unary .deref p | .arrow p _ => roExprIsRo ctx roRet st p
    | sub => roExprIsRo ctx roRet st sub

  private partial def roExprIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
      (st : RoCheckFnState) : Expr → Bool
    | .var nm => ctx.roSyms.contains nm || st.roVars.contains nm
    | .cast _ e => roExprIsRo ctx roRet st e
    | .unary .addrOf sub => roAddrOfIsRo ctx roRet st sub
    | .unary .deref sub =>
      roExprIsRo ctx roRet st sub ||
      (roExprAddrTargets ctx st sub).any fun v => st.roVars.contains v
    | .unary _ e => roExprIsRo ctx roRet st e
    | .binary op l r =>
      if roPreservingBinOp op then
        roExprIsRo ctx roRet st l || roExprIsRo ctx roRet st r
      else false
    | .ternary _ t e =>
      roExprIsRo ctx roRet st t || roExprIsRo ctx roRet st e
    | .field base fld =>
      match roFieldKeyOfExpr ctx.layout st.varTys (.field base fld) with
      | some key =>
        st.roVars.contains key ||
        (match base with
         | .var nm =>
           ctx.roSyms.contains nm ||
           ((st.varTys.get? nm).any (roIsUnionOrArrayType ctx.layout) && st.roVars.contains nm)
         | _ => roExprIsRo ctx roRet st base)
      | none =>
        let keys := roAddrOfBaseTargets ctx st (.field base fld)
        let baseKeys := roAddrOfBaseTargets ctx st base
        roExprIsRo ctx roRet st base ||
        keys.any (fun k => ctx.roSyms.contains k || st.roVars.contains k) ||
        baseKeys.any (fun bk =>
          ctx.roSyms.contains bk ||
          ((st.varTys.get? bk).any (roIsUnionOrArrayType ctx.layout) && st.roVars.contains bk))
    | .arrow base fld =>
      roExprIsRo ctx roRet st base ||
      (roExprAddrTargets ctx st base).any fun v =>
        let key := roAppendFieldKey ctx.layout st.varTys v fld
        st.roVars.contains key ||
        ((st.varTys.get? v).any (roIsUnionOrArrayType ctx.layout) && st.roVars.contains v)
    | .index arr _ =>
      roExprIsRo ctx roRet st arr ||
      (match roInferExprType? ctx st arr (decayArray := false) with
       | some ty =>
         match resolveType ctx.layout ty with
         | .ok (.ptr _) => (roExprAddrTargets ctx st arr).any st.roVars.contains
         | _ => (roAddrOfBaseTargets ctx st arr).any st.roVars.contains
       | none => (roExprAddrTargets ctx st arr).any st.roVars.contains)
    | .call fn args =>
      if st.varTys.contains fn then roCallIndReturnsRo ctx st roRet (.var fn) args.length
      else if roPreservingIntrinsic fn then args.any (roExprIsRo ctx roRet st)
      else roCallReturnsRo ctx roRet fn
    | .callInd callee args => roCallIndReturnsRo ctx st roRet callee args.length
    | _ => false
end

private partial def roExprParamDirect (ctx : RoCheckCtx) (st : RoCheckFnState) :
    Expr → Std.HashSet Nat
  | .var nm => st.paramAliases.getD nm {}
  | .cast _ e | .unary .pos e | .unary .neg e | .unary .bitnot e =>
    roExprParamDirect ctx st e
  | .binary op l r =>
    if roPreservingBinOp op then
      let sl := roExprParamDirect ctx st l
      (roExprParamDirect ctx st r).fold (fun acc i => acc.insert i) sl
    else {}
  | .ternary _ t e =>
    let st1 := roExprParamDirect ctx st t
    (roExprParamDirect ctx st e).fold (fun acc i => acc.insert i) st1
  | .unary .deref sub =>
    (roExprAddrTargets ctx st sub).foldl (fun acc v =>
      (st.paramAliases.getD v {}).fold (fun a i => a.insert i) acc) {}
  | .unary .addrOf sub =>
    match sub with
    | .unary .deref p | .arrow p _ => roExprParamDirect ctx st p
    | .index arr _ =>
      match roInferExprType? ctx st arr (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.ptr _) => roExprParamDirect ctx st arr
        | _ => {}
      | none => {}
    | .field base _ => roExprParamDirect ctx st (.unary .addrOf base)
    | _ => {}
  | .field base fld =>
    match roFieldKeyOfExpr ctx.layout st.varTys (.field base fld) with
    | some key => st.paramAliases.getD key {}
    | none =>
      match roInferExprType? ctx st (.field base fld) (decayArray := false) with
      | some ty =>
        match resolveType ctx.layout ty with
        | .ok (.array _ _) => roExprParamDirect ctx st (.unary .addrOf base)
        | _ =>
          let keys := roAddrOfBaseTargets ctx st (.field base fld)
          let acc0 := roExprParamDirect ctx st (.unary .addrOf base)
          keys.foldl (fun acc k =>
            (st.paramAliases.getD k {}).fold (fun a i => a.insert i) acc) acc0
      | none => {}
  | .arrow base fld =>
    match roInferExprType? ctx st (.arrow base fld) (decayArray := false) with
    | some ty =>
      match resolveType ctx.layout ty with
      | .ok (.array _ _) => roExprParamDirect ctx st base
      | _ =>
        let acc0 := roExprParamDirect ctx st base
        (roExprAddrTargets ctx st base).foldl (fun acc v =>
          let key := roAppendFieldKey ctx.layout st.varTys v fld
          (st.paramAliases.getD key {}).fold (fun a i => a.insert i) acc) acc0
    | none => roExprParamDirect ctx st base
  | .index arr _ =>
    match roInferExprType? ctx st arr (decayArray := false) with
    | some ty =>
      match resolveType ctx.layout ty with
      | .ok (.ptr _) =>
        let acc0 := roExprParamDirect ctx st arr
        (roExprAddrTargets ctx st arr).foldl (fun acc v =>
          (st.paramAliases.getD v {}).fold (fun a i => a.insert i) acc) acc0
      | _ =>
        (roAddrOfBaseTargets ctx st arr).foldl (fun acc v =>
          (st.paramAliases.getD v {}).fold (fun a i => a.insert i) acc) {}
    | none => roExprParamDirect ctx st arr
  | .call fn args =>
    if !st.varTys.contains fn && roPreservingIntrinsic fn then
      args.foldl (fun acc a =>
        (roExprParamDirect ctx st a).fold (fun s i => s.insert i) acc) {}
    else {}
  | _ => {}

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

private def roLValFieldSuffix : LVal → List String
  | .arrow _ fld => [fld]
  | .dot base fld => roLValFieldSuffix base ++ [fld]
  | _ => []

private partial def roLValFallbackKey? (ctx : RoCheckCtx) (st : RoCheckFnState) :
    LVal → Option String
  | .dot base _ => roLValFallbackKey? ctx st base
  | .index arr _ =>
    match roExprLocalArrayKey? ctx st arr with
    | some key => some key
    | none => roExprRootVar arr
  | lv => roLValRootVar lv

private partial def roCheckExprCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
    (fnMut : Std.HashMap String (List Bool)) (roRet : Std.HashSet String) (e : Expr) :
    Except String RoCheckFnState := do
  match e with
  | .cast _ sub | .unary _ sub | .field sub _ | .arrow sub _ =>
    roCheckExprCalls ctx st fnMut roRet sub
  | .binary _ l r =>
    let st1 ← roCheckExprCalls ctx st fnMut roRet l
    roCheckExprCalls ctx st1 fnMut roRet r
  | .ternary c t el =>
    let st1 ← roCheckExprCalls ctx st fnMut roRet c
    let st2 ← roCheckExprCalls ctx st1 fnMut roRet t
    roCheckExprCalls ctx st2 fnMut roRet el
  | .index a i =>
    let st1 ← roCheckExprCalls ctx st fnMut roRet a
    roCheckExprCalls ctx st1 fnMut roRet i
  | .call fn args =>
    if st.varTys.contains fn then
      roCheckExprCalls ctx st fnMut roRet (.callInd (.var fn) args)
    else
      let mut cur := st
      for a in args do cur ← roCheckExprCalls ctx cur fnMut roRet a
      let mutFlags? : Option (List Bool) :=
        match fnMut.get? fn with
        | some fs => some fs
        | none =>
          match ctx.callTableMap.get? fn with
          | some ct =>
            let ar := args.length
            some ((List.range ar).map fun idx =>
              ct.tbl.targets.any fun tgt => ((fnMut.getD tgt [])[idx]?).getD false)
          | none => none
      if let some mfs := mutFlags? then
        for (a, isMut) in args.zip mfs do
          if isMut then
            if roExprIsRo ctx roRet cur a then
              throw s!"cannot pass read-only .rodata pointer to mutating call '{fn}'"
            for pIdx in (roExprParamDirect ctx cur a).toList do
              if pIdx < cur.mutFlags.size then
                cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
      if (fn == "c0_v4f64_storeu" || fn == "c0_v8f64_storeu") && args.length == 2 then
        let p := args[0]!
        if roExprIsRo ctx roRet cur p then
          throw s!"cannot pass read-only .rodata pointer to mutating call '{fn}'"
        for pIdx in (roExprParamDirect ctx cur p).toList do
          if pIdx < cur.mutFlags.size then
            cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
      pure cur
  | .callInd callee args =>
    let mut cur ← roCheckExprCalls ctx st fnMut roRet callee
    for a in args do cur ← roCheckExprCalls ctx cur fnMut roRet a
    let ar := args.length
    for i in [:ar] do
      let anyAddrTakenMut := ctx.addrTaken.toList.any fun tgt =>
        roCallIndTargetMatches ctx cur callee ar tgt && ((fnMut.getD tgt [])[i]?).getD false
      if anyAddrTakenMut then
        let a := args[i]!
        if roExprIsRo ctx roRet cur a then
          throw "cannot pass read-only .rodata pointer to potentially mutating indirect call"
        for pIdx in (roExprParamDirect ctx cur a).toList do
          if pIdx < cur.mutFlags.size then
            cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
    pure cur
  | _ => pure st

private def roRecordKeyAliases (st : RoCheckFnState) (key : String)
    (pSet : Std.HashSet Nat) (addrs : List String) : RoCheckFnState :=
  let st1 :=
    if pSet.isEmpty then st
    else
      let prev := st.paramAliases.getD key {}
      let merged := pSet.fold (fun a i => a.insert i) prev
      { st with paramAliases := st.paramAliases.insert key merged }
  if addrs.isEmpty then st1
  else
    let prev := st1.addrOfLocal.getD key {}
    let merged := addrs.foldl (fun a w => a.insert w) prev
    { st1 with addrOfLocal := st1.addrOfLocal.insert key merged }

private def roCheckStoreThroughLVal (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (roRet : Std.HashSet String) (lv : LVal) (rhs? : Option Expr) :
    Except String RoCheckFnState := do
  let mut cur := st0
  let rhsIsRo := rhs?.any (roExprIsRo ctx roRet cur)
  if let some ptrE := roLValStorePtr? ctx cur lv then
    if roExprIsRo ctx roRet cur ptrE then
      throw "cannot write through read-only .rodata pointer"
    for pIdx in (roExprParamDirect ctx cur ptrE).toList do
      if pIdx < cur.mutFlags.size then
        cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
    let flds := roLValFieldSuffix lv
    let tgts := roExprAddrTargets ctx cur ptrE
    if rhsIsRo then
      for v in tgts do
        let key := roAppendFieldSuffix ctx.layout cur.varTys v flds
        cur := { cur with roVars := cur.roVars.insert key }
    if let some rhs := rhs? then
      let pSet := roExprParamDirect ctx cur rhs
      let addrs := roExprAddrTargets ctx cur rhs
      if !pSet.isEmpty || !addrs.isEmpty then
        for v in tgts do
          let key := roAppendFieldSuffix ctx.layout cur.varTys v flds
          cur := roRecordKeyAliases cur key pSet addrs
  else if let some key := roFieldKeyOfLVal ctx.layout cur.varTys lv then
    if ctx.roSyms.contains key then
      throw s!"cannot write to read-only .rodata object '{key}'"
    if rhsIsRo then
      cur := { cur with roVars := cur.roVars.insert key }
    if let some rhs := rhs? then
      cur := roRecordKeyAliases cur key (roExprParamDirect ctx cur rhs)
        (roExprAddrTargets ctx cur rhs)
  else if let some key := roLValFallbackKey? ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only .rodata object '{key}'"
    if rhsIsRo then
      cur := { cur with roVars := cur.roVars.insert key }
    if let some rhs := rhs? then
      cur := roRecordKeyAliases cur key (roExprParamDirect ctx cur rhs)
        (roExprAddrTargets ctx cur rhs)
  pure cur

private partial def roWalkStmts (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnMut : Std.HashMap String (List Bool)) (roRet : Std.HashSet String) (ss : List Stmt) :
    Except String RoCheckFnState := do
  let mut cur := st0
  for s in ss do
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => pure ()
    | .block bs => cur ← roWalkStmts ctx cur fnMut roRet bs
    | .labelStmt _ inner => cur ← roWalkStmts ctx cur fnMut roRet [inner]
    | .decl ty nm init =>
      cur := { cur with varTys := cur.varTys.insert nm ty }
      if let .expr e := init then
        cur ← roCheckExprCalls ctx cur fnMut roRet e
        cur ← roCheckStoreThroughLVal ctx cur roRet (.var nm) (some e)
    | .assign lv _ rhs =>
      cur ← roCheckExprCalls ctx cur fnMut roRet rhs
      cur ← roCheckStoreThroughLVal ctx cur roRet lv (some rhs)
    | .incDec lv _ =>
      cur ← roCheckStoreThroughLVal ctx cur roRet lv none
    | .callStmt lhs fn args =>
      if cur.varTys.contains fn then
        cur ← roWalkStmts ctx cur fnMut roRet [.callIndStmt lhs (.var fn) args]
      else
        cur ← roCheckExprCalls ctx cur fnMut roRet (.call fn args)
        let callExpr := Expr.call fn args
        let callIsRo := roExprIsRo ctx roRet cur callExpr
        let pSet := roExprParamDirect ctx cur callExpr
        let addrs := roExprAddrTargets ctx cur callExpr
        for tgt in lhs do
          match tgt with
          | .decl ty nm =>
            cur := { cur with varTys := cur.varTys.insert nm ty }
            if callIsRo then cur := { cur with roVars := cur.roVars.insert nm }
            cur := roRecordKeyAliases cur nm pSet addrs
          | .lval lv =>
            cur ← roCheckStoreThroughLVal ctx cur roRet lv
              (if callIsRo || !pSet.isEmpty || !addrs.isEmpty then some callExpr else none)
          | .discard => pure ()
    | .callIndStmt lhs callee args =>
      cur ← roCheckExprCalls ctx cur fnMut roRet (.callInd callee args)
      let callIsRo := roCallIndReturnsRo ctx cur roRet callee args.length
      for tgt in lhs do
        match tgt with
        | .decl ty nm =>
          cur := { cur with varTys := cur.varTys.insert nm ty }
          if callIsRo then cur := { cur with roVars := cur.roVars.insert nm }
        | .lval lv =>
          cur ← roCheckStoreThroughLVal ctx cur roRet lv
            (if callIsRo then some (.callInd callee args) else none)
        | .discard => pure ()
    | .ifStmt c t e? =>
      cur ← roCheckExprCalls ctx cur fnMut roRet c
      cur ← roWalkStmts ctx cur fnMut roRet [t]
      if let some el := e? then cur ← roWalkStmts ctx cur fnMut roRet [el]
    | .whileStmt c b | .doWhileStmt b c =>
      cur ← roCheckExprCalls ctx cur fnMut roRet c
      cur ← roWalkStmts ctx cur fnMut roRet [b]
    | .forStmt i? c? stp? b =>
      if let some i := i? then cur ← roWalkStmts ctx cur fnMut roRet [i]
      if let some c := c? then cur ← roCheckExprCalls ctx cur fnMut roRet c
      if let some stp := stp? then cur ← roWalkStmts ctx cur fnMut roRet [stp]
      cur ← roWalkStmts ctx cur fnMut roRet [b]
    | .switchStmt sc arms =>
      cur ← roCheckExprCalls ctx cur fnMut roRet sc
      for arm in arms do cur ← roWalkStmts ctx cur fnMut roRet arm.body
    | .retStmt vs =>
      for v in vs do
        cur ← roCheckExprCalls ctx cur fnMut roRet v
        if roExprIsRo ctx roRet cur v then
          cur := { cur with retRo := true }
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      cur ← roCheckExprCalls ctx cur fnMut roRet c
  pure cur

public section

/-- Whole-TU pre-lowering flow-insensitive `.rodata` write-protection pass. Returns the converged
`(fnMutatedParams, roRetFns)` maps for downstream lowering. -/
def checkRoWritesInUnit (layout : LayoutEnv) (allFns : List FnDef)
    (roSyms : Std.HashSet String) (roSymTys : Std.HashMap String C0Type)
    (addrTaken : Std.HashSet String)
    (callTableMap : Std.HashMap String ResolvedCallTable) :
    Except String (Std.HashMap String (List Bool) × Std.HashSet String) := do
  let mut fnMut : Std.HashMap String (List Bool) := {}
  let mut roRet : Std.HashSet String := {}
  for fd in allFns do
    fnMut := fnMut.insert fd.name (List.replicate fd.params.length false)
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
      let mut st : RoCheckFnState := { mutFlags := (fnMut.getD fd.name []).toArray }
      for ((pty, pnm), idx) in fd.params.zipIdx do
        st := {
          st with
          varTys := st.varTys.insert pnm pty
          paramAliases := st.paramAliases.insert pnm (({} : Std.HashSet Nat).insert idx)
        }
      for _ in [:16] do
        let prevRo := st.roVars.size
        let prevMut := st.mutFlags
        let prevRet := st.retRo
        let prevAddr := st.addrOfLocal.fold (fun a _ s => a + s.size) 0
        let prevParam := st.paramAliases.fold (fun a _ s => a + s.size) 0
        st ← roWalkStmts ctx st fnMut roRet fd.body
        let curAddr := st.addrOfLocal.fold (fun a _ s => a + s.size) 0
        let curParam := st.paramAliases.fold (fun a _ s => a + s.size) 0
        if st.roVars.size == prevRo && st.mutFlags == prevMut &&
            st.retRo == prevRet && curAddr == prevAddr && curParam == prevParam then
          break
      let newMut := st.mutFlags.toList
      if fnMut.getD fd.name [] != newMut then
        fnMut := fnMut.insert fd.name newMut
        changed := true
      if st.retRo && !roRet.contains fd.name then
        roRet := roRet.insert fd.name
        changed := true
    if !changed then break
  pure (fnMut, roRet)

end

end LeanQbe.T.Frontend.C0
