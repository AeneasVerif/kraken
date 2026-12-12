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

private partial def roFieldKeyOfExpr (layout : LayoutEnv) (varTys : Std.HashMap String C0Type) :
    Expr → Option String
  | .var nm => some nm
  | .field base fld =>
    match roFieldKeyOfExpr layout varTys base with
    | some baseKey =>
      match varTys.get? baseKey with
      | some ty => if roIsUnionType layout ty then some baseKey else some s!"{baseKey}.{fld}"
      | none => some s!"{baseKey}.{fld}"
    | none => none
  | _ => none

private partial def roFieldKeyOfLVal (layout : LayoutEnv) (varTys : Std.HashMap String C0Type) :
    LVal → Option String
  | .var nm => some nm
  | .dot base fld =>
    match roFieldKeyOfLVal layout varTys base with
    | some baseKey =>
      match varTys.get? baseKey with
      | some ty => if roIsUnionType layout ty then some baseKey else some s!"{baseKey}.{fld}"
      | none => some s!"{baseKey}.{fld}"
    | none => none
  | _ => none

private partial def roLValRootVar : LVal → Option String
  | .var nm => some nm
  | .dot base _ => roLValRootVar base
  | .index (.var nm) _ => some nm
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

private def roCalleeFnSig? (ctx : RoCheckCtx) (st : RoCheckFnState) (callee : Expr) :
    Option (C0Type × List C0Type) :=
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
  match inferExprType ctx.layout lookupVar lookupFnRet callee (isFnSym := ctx.fnSigs.contains) with
  | .ok ty =>
    match resolveType ctx.layout ty with
    | .ok (.fnPtr r ps) | .ok (.ptr (.fnPtr r ps)) => some (r, ps)
    | _ => none
  | .error _ => none

private def roCallIndTargetMatches (ctx : RoCheckCtx) (st : RoCheckFnState)
    (callee : Expr) (arity : Nat) (tgt : String) : Bool :=
  match roCalleeFnSig? ctx st callee with
  | some sig => ctx.fnSigs.get? tgt == some sig
  | none => ctx.fnArity.get? tgt == some arity

private def roCallIndReturnsRo (ctx : RoCheckCtx) (st : RoCheckFnState)
    (roRet : Std.HashSet String) (callee : Expr) (arity : Nat) : Bool :=
  ctx.addrTaken.toList.any fun tgt =>
    roCallIndTargetMatches ctx st callee arity tgt && roRet.contains tgt

private partial def roExprIsRo (ctx : RoCheckCtx) (roRet : Std.HashSet String)
    (st : RoCheckFnState) : Expr → Bool
  | .var nm => ctx.roSyms.contains nm || st.roVars.contains nm
  | .cast _ e => roExprIsRo ctx roRet st e
  | .unary .addrOf sub => roExprIsRo ctx roRet st sub
  | .unary .deref sub =>
    match sub with
    | .var pp =>
      roExprIsRo ctx roRet st sub ||
      (st.addrOfLocal.getD pp {}).toList.any fun v => st.roVars.contains v
    | _ => roExprIsRo ctx roRet st sub
  | .unary _ e => roExprIsRo ctx roRet st e
  | .binary op l r =>
    match op with
    | .add | .sub | .bitand | .bitor | .bitxor =>
      roExprIsRo ctx roRet st l || roExprIsRo ctx roRet st r
    | _ => false
  | .ternary _ t e =>
    roExprIsRo ctx roRet st t || roExprIsRo ctx roRet st e
  | .field base fld =>
    match roFieldKeyOfExpr ctx.layout st.varTys (.field base fld) with
    | some key =>
      st.roVars.contains key ||
      (match base with
       | .var nm =>
         ctx.roSyms.contains nm ||
         ((st.varTys.get? nm).any (roIsUnionType ctx.layout) && st.roVars.contains nm)
       | _ => roExprIsRo ctx roRet st base)
    | none => roExprIsRo ctx roRet st base
  | .arrow base fld =>
    match base with
    | .var pp =>
      roExprIsRo ctx roRet st base ||
      (st.addrOfLocal.getD pp {}).toList.any fun v =>
        st.roVars.contains s!"{v}.{fld}" ||
        ((st.varTys.get? v).any (roIsUnionType ctx.layout) && st.roVars.contains v)
    | _ => roExprIsRo ctx roRet st base
  | .index arr _ => roExprIsRo ctx roRet st arr
  | .call fn args =>
    if st.varTys.contains fn then roCallIndReturnsRo ctx st roRet (.var fn) args.length
    else roCallReturnsRo ctx roRet fn
  | .callInd callee args => roCallIndReturnsRo ctx st roRet callee args.length
  | _ => false

private partial def roExprParamDirect (st : RoCheckFnState) : Expr → Std.HashSet Nat
  | .var nm => st.paramAliases.getD nm {}
  | .cast _ e => roExprParamDirect st e
  | .binary op l r =>
    match op with
    | .add | .sub | .bitand | .bitor | .bitxor =>
      let sl := roExprParamDirect st l
      (roExprParamDirect st r).fold (fun acc i => acc.insert i) sl
    | _ => {}
  | .ternary _ t e =>
    let st1 := roExprParamDirect st t
    (roExprParamDirect st e).fold (fun acc i => acc.insert i) st1
  | .unary .deref (.var pp) =>
    (st.addrOfLocal.getD pp {}).fold (fun acc v =>
      (st.paramAliases.getD v {}).fold (fun a i => a.insert i) acc) {}
  | _ => {}

private partial def roLValStorePtr? : LVal → Option Expr
  | .deref p => some p
  | .arrow p _ => some p
  | .index arr _ =>
    match arr with
    | .var _ => none
    | _ => some arr
  | .dot base _ => roLValStorePtr? base
  | .var _ => none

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
            for pIdx in (roExprParamDirect cur a).toList do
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
        for pIdx in (roExprParamDirect cur a).toList do
          if pIdx < cur.mutFlags.size then
            cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
    pure cur
  | _ => pure st

private def roCheckStoreThroughLVal (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (roRet : Std.HashSet String) (lv : LVal) (rhs? : Option Expr) :
    Except String RoCheckFnState := do
  let mut cur := st0
  let rhsIsRo := rhs?.any (roExprIsRo ctx roRet cur)
  let storePtr? : Option Expr :=
    match roLValStorePtr? lv with
    | some p => some p
    | none =>
      match lv with
      | .index (.var nm) _ =>
        match cur.varTys.get? nm with
        | some ty =>
          match resolveType ctx.layout ty with
          | .ok (.ptr _) => some (.var nm)
          | _ => if ctx.roSyms.contains nm then some (.var nm) else none
        | none => if ctx.roSyms.contains nm then some (.var nm) else none
      | _ => none
  if let some ptrE := storePtr? then
    if roExprIsRo ctx roRet cur ptrE then
      throw "cannot write through read-only .rodata pointer"
    for pIdx in (roExprParamDirect cur ptrE).toList do
      if pIdx < cur.mutFlags.size then
        cur := { cur with mutFlags := cur.mutFlags.set! pIdx true }
    if rhsIsRo then
      match ptrE with
      | .var pp =>
        for v in (cur.addrOfLocal.getD pp {}).toList do
          match lv with
          | .arrow _ fld =>
            let key :=
              if (cur.varTys.get? v).any (roIsUnionType ctx.layout) then v else s!"{v}.{fld}"
            cur := { cur with roVars := cur.roVars.insert key }
          | _ => cur := { cur with roVars := cur.roVars.insert v }
      | _ => pure ()
  else if let some key := roFieldKeyOfLVal ctx.layout cur.varTys lv then
    if ctx.roSyms.contains key then
      throw s!"cannot write to read-only .rodata object '{key}'"
    if rhsIsRo then
      cur := { cur with roVars := cur.roVars.insert key }
    if let (.var nm, some rhs) := (lv, rhs?) then
      let pSet := roExprParamDirect cur rhs
      if !pSet.isEmpty then
        let prev := cur.paramAliases.getD nm {}
        cur := { cur with
          paramAliases := cur.paramAliases.insert nm (pSet.fold (fun a i => a.insert i) prev) }
      if let .unary .addrOf (.var targetVar) := rhs then
        let prev := cur.addrOfLocal.getD nm {}
        cur := { cur with addrOfLocal := cur.addrOfLocal.insert nm (prev.insert targetVar) }
      else if let .cast _ (.unary .addrOf (.var targetVar)) := rhs then
        let prev := cur.addrOfLocal.getD nm {}
        cur := { cur with addrOfLocal := cur.addrOfLocal.insert nm (prev.insert targetVar) }
  else if let some rootNm := roLValRootVar lv then
    if ctx.roSyms.contains rootNm then
      throw s!"cannot write to read-only .rodata object '{rootNm}'"
    if rhsIsRo then
      cur := { cur with roVars := cur.roVars.insert rootNm }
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
        let callIsRo := roCallReturnsRo ctx roRet fn
        for tgt in lhs do
          match tgt with
          | .decl ty nm =>
            cur := { cur with varTys := cur.varTys.insert nm ty }
            if callIsRo then cur := { cur with roVars := cur.roVars.insert nm }
          | .lval lv =>
            cur ← roCheckStoreThroughLVal ctx cur roRet lv
              (if callIsRo then some (.call fn args) else none)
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
