/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemAlias
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Closure / `function_ref` Capture Alias Tracking & Alias-Map Updates (`MoveSemCapAlias`)

Factored out of `MoveSemAlias.lean` to keep every module compact:
* Closure and `cpp0::function_ref` `capAliases` extraction (`closureCapAliasesWithUnk`,
  `capKeysForClosureCtor`), access-key resolution (`resolveCapLeafKeys`,
  `capTargetsAndUnkForAccessKey`), and wildcard/struct-field propagation.
* Declaration, constructor, and assignment `MoveAliasMap` updates (`updateAliasMapForExprInit`,
  `updateAliasMapForArgsInit`, `updateIndirectAliasMapForAssign`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Closure & `cpp0::function_ref` Capture Alias Resolution -/

private def closureClassOfQual? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  match classNameOfQualType? sym qt.stripRef with
  | some cls =>
    match sym.classes.get? cls with
    | some ci => if ci.isLambdaClosure then some ci else none
    | none => none
  | none => none

private def capAliasesOfAccessedVar (am : MoveAliasMap) (nm : String) : List MoveConflictKey :=
  let direct := am.capAliases.getD nm []
  let viaRefs := (am.refAliases.getD nm []).flatMap fun
    | .wholeVar r => am.capAliases.getD r []
    | .fieldPath r fs => capAliasesLookup am (synthFieldKey r fs)
    | _ => []
  let viaBfs := (expandRefAliasWholeVars am nm).flatMap fun r => am.capAliases.getD r []
  dedupConflictKeys (direct ++ viaRefs ++ viaBfs)

private def resolveCapLeafKeys (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (k : MoveConflictKey) : List String × List String × Bool :=
  let arrElemKey (r : String) (off? : Option Int) (fs : List String) : Option String :=
    if (localTys.get? r).any (fun qt => qt.stripRef.ty matches .array _ _) then
      some (synthFieldKey r (optIdxSeg off? :: fs))
    else none
  match k with
  | .wholeVar r => ([r], [], derefRootExplicitlyUnknown am r)
  | .fieldPath r fs =>
    let (chains, widened) := expandStructFieldChains localTys am r fs
    let directFks := chains.map fun (r2, fs2) => synthFieldKey r2 fs2
    let extraFks :=
      if widened then chains.flatMap fun (r2, _) => syntheticCapFieldKeysOf am r2
      else []
    let fks := dedupStrings (directFks ++ extraFks)
    let unk := widened || am.mayAliasUnknown.contains r || chains.isEmpty ||
      fks.any (derefRootExplicitlyUnknown am)
    ([], fks, unk)
  | .derefElem r off? fs =>
    match arrElemKey r off? fs with
    | some fk => ([], [fk], derefRootExplicitlyUnknown am fk)
    | none =>
      let (expanded, widened) :=
        expandConflictKeyWithWidened am (.derefElem r off? fs) (includeCap := false)
      let vars := dedupStrings (expanded.filterMap fun | .wholeVar r2 => some r2 | _ => none)
      let baseFks := expanded.filterMap fun
        | .fieldPath r2 fs2 => some (synthFieldKey r2 fs2)
        | .derefElem r2 o2? fs2 => arrElemKey r2 o2? fs2
        | _ => none
      let extraFks :=
        if widened then vars.flatMap (syntheticCapFieldKeysOf am)
        else []
      let fks := dedupStrings (baseFks ++ extraFks)
      let unk := widened || derefRootExplicitlyUnknown am r ||
        vars.any (derefRootExplicitlyUnknown am) || fks.any (derefRootExplicitlyUnknown am)
      (vars, fks, unk)
  | _ => ([], [], false)

private def capAliasesAndUnkForAccessKey (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (k : MoveConflictKey) : List MoveConflictKey × Bool :=
  let (vars, fks, unk) := resolveCapLeafKeys localTys am0 k
  let ks := vars.flatMap (capAliasesOfAccessedVar am0) ++ fks.flatMap (capAliasesLookup am0)
  (dedupConflictKeys ks, unk)

private def callLikeArgs? : CppExpr → Option (List CppExpr)
  | .call _ _ as | .stdCall _ _ as | .ctorCall _ as => some as
  | .methodCall r _ as | .arrowMethodCall r _ as => some (r :: as)
  | _ => none

private def callArgsCapAliasKeys (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
    (args : List CppExpr) (capFn : QualType → CppExpr → List MoveConflictKey) :
    List MoveConflictKey :=
  let nonClosureArgs := args.filter fun a =>
    !(inferMoveExprTyIn sym encl? thisIsConst localTys a).any (isClosureOrFnRefType sym ·)
  let raw := callArgAliasTargets localTys am0 none nonClosureArgs (some sym) encl? thisIsConst
  let capKs := args.flatMap fun a =>
    match inferMoveExprTyIn sym encl? thisIsConst localTys a with
    | some aTy => if isClosureOrFnRefType sym aTy then capFn aTy a else []
    | none => []
  dedupConflictKeys (raw ++ capKs)

mutual
  private partial def capKeysForClosureCtor (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ci : ClassInfo) (capArgs : List CppExpr) : List MoveConflictKey :=
    if ci.fields.length != capArgs.length then
      dedupConflictKeys (capArgs.flatMap (collectReadKeysInExpr localTys am0 · (some sym)
        encl? thisIsConst))
    else
      dedupConflictKeys <| (ci.fields.zip capArgs).flatMap fun (fld, arg) =>
        let fty := fld.ty.stripRef
        if fty.isPtr then
          let (pks, _) := ptrTargetsOfExpr localTys am0 arg (some sym) encl? thisIsConst
          if !pks.isEmpty then pks
          else match peelCastsForAlias arg with
            | .thisExpr | .arrow .thisExpr _ =>
              collectReadKeysInExpr localTys am0 arg (some sym) encl? thisIsConst
            | _ => []
        else if fty.ty matches .span _ then
          (spanTargetsOfExpr localTys am0 arg (some sym) encl? thisIsConst).1
        else if isClosureOrFnRefType sym fty then
          closureCapAliasesForExpr sym encl? thisIsConst localTys am0 fty arg
        else if qualTyHasPtrOrSpanField sym fty then
          let arg1 := peelCastsForAlias (peelStdMove arg)
          let (chains, _) :=
            structExprTargetChains (some sym) encl? thisIsConst localTys am0 arg1
          if !chains.isEmpty then
            chains.flatMap fun (r, fs) =>
              let pfx := synthFieldKey r fs
              let fks := pfx :: (syntheticFieldKeysOf am0 r).filter fun k =>
                k == pfx || k.startsWith s!"{pfx}."
              fks.flatMap fun fk => ptrAliasesLookup am0 fk ++ capAliasesLookup am0 fk
          else match callLikeArgs? arg1 with
            | some cArgs =>
              callArgsCapAliasKeys sym encl? thisIsConst localTys am0 cArgs
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
            | none => []
        else []

  private partial def closureCapAliasesWithUnk (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ty : QualType) (e : CppExpr) : List MoveConflictKey × Bool :=
    let isFnRef := isFnRefStructQual ty
    let ci? := if isFnRef then none else closureClassOfQual? sym ty
    if !isFnRef && ci?.isNone then
      (dedupConflictKeys (collectReadKeysInExpr localTys am0 e (some sym) encl? thisIsConst),
       false)
    else
      let e1 := peelCastsForAlias (peelStdMove e)
      let derefCaps (p : CppExpr) (flds : List String) : List MoveConflictKey × Bool :=
        let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p flds
        let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
        (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
      let fallbackAccess (expr : CppExpr) : List MoveConflictKey × Bool :=
        match exprAccessKey? localTys expr (some am0) (some sym) encl? thisIsConst with
        | some (.wholeVar r) =>
          let ks :=
            if (localTys.get? r).any (isClosureOrFnRefType sym) then
              capAliasesOfAccessedVar am0 r
            else collectReadKeysInExpr localTys am0 expr (some sym) encl? thisIsConst
          (dedupConflictKeys ks, derefRootExplicitlyUnknown am0 r)
        | some k => capAliasesAndUnkForAccessKey localTys am0 k
        | none =>
          match expr with
          | .field b fld =>
            let (bs, bUnk) := structExprTargetChains (some sym) encl? thisIsConst localTys am0 b
            let res := bs.map fun (r, fs) =>
              capAliasesAndUnkForAccessKey localTys am0 (.fieldPath r (fs ++ [fld]))
            (dedupConflictKeys (res.flatMap (·.1)), bUnk || bs.isEmpty || res.any (·.2))
          | .arrow p fld => derefCaps p [fld]
          | _ =>
            (dedupConflictKeys (collectReadKeysInExpr localTys am0 expr (some sym) encl?
              thisIsConst),
             ptrDerefIsExplicitUnknown (some sym) encl? thisIsConst localTys am0 expr)
      match e1 with
      | .ternary _ t f =>
        let (kt, ut) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty t
        let (kf, uf) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty f
        (dedupConflictKeys (kt ++ kf), ut || uf)
      | .unary .deref p => derefCaps p []
      | _ =>
        if isFnRef then
          match e1 with
          | .call [fn] _ args =>
            if fn.startsWith fnRefBindNullPfx || fn.startsWith fnRefBindStaticPfx then
              ([], false)
            else if fn.startsWith fnRefBindTempPfx then
              let ks := dedupConflictKeys <| args.flatMap fun a =>
                match peelCastsForAlias (peelStdMove a) with
                | .ctorCall cTy cArgs =>
                  match closureClassOfQual? sym cTy with
                  | some ci => capKeysForClosureCtor sym encl? thisIsConst localTys am0 ci cArgs
                  | none => collectReadKeysInExpr localTys am0 a (some sym) encl? thisIsConst
                | _ => collectReadKeysInExpr localTys am0 a (some sym) encl? thisIsConst
              (ks, false)
            else if fn.startsWith fnRefBindObjPfx then
              let ks := dedupConflictKeys (args.flatMap
                (collectReadKeysInExpr localTys am0 · (some sym) encl? thisIsConst))
              let unk := args.any fun a => (fallbackAccess (peelCastsForAlias (peelStdMove a))).2
              (ks, unk)
            else
              (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 args
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0),
               true)
          | _ => fallbackAccess e1
        else
          match ci?, e1 with
          | some ci, .ctorCall _ capArgs =>
            (capKeysForClosureCtor sym encl? thisIsConst localTys am0 ci capArgs, false)
          | some _, _ =>
            match callLikeArgs? e1 with
            | some cArgs =>
              (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 cArgs
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0),
               true)
            | none => fallbackAccess e1
          | none, _ => fallbackAccess e1

  private partial def closureCapAliasesForExpr (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ty : QualType) (e : CppExpr) : List MoveConflictKey :=
    (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty e).1
end

def capTargetsAndUnkForAccessKey (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (k : MoveConflictKey) : List String × Bool :=
  let (vars, fks, unk) := resolveCapLeafKeys localTys am k
  let directTgts := (vars ++ fks).flatMap (expandCapAliasWholeVars am)
  let (ks, _) := capAliasesAndUnkForAccessKey localTys am k
  let extraTgts := ks.flatMap fun
    | .wholeVar r | .dotRoot r | .fieldPath r _ | .derefElem r _ _ =>
      r :: expandCapAliasWholeVars am r
  let subUnk := unk || (vars ++ fks).any (capRootExplicitlyUnknown am)
  let _ := (sym, encl?, thisIsConst)
  (dedupStrings (directTgts ++ extraTgts), subUnk)

/-! ## 2. Declaration, Constructor & Assignment Alias-Map Updates -/

private def assignStructChainAlias (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 am : MoveAliasMap)
    (dstRoot : String) (dstSegs : List String) (rhs? : Option CppExpr) (eraseDst : Bool)
    (dstHasCap : Bool := false) :
    MoveAliasMap :=
  match rhs? with
  | some rhs =>
    let rhs1 := peelStdMove (peelCastsForAlias rhs)
    if isPureAliasLiteral rhs1 then
      copyStructAliasMap am0 am dstRoot dstSegs [] false eraseDst
    else
      let (srcs, srcUnk) := structExprTargetChains (some sym) encl? thisIsConst localTys am0 rhs1
      let markUnk := srcUnk || srcs.isEmpty
      let am1 := copyStructAliasMap am0 am dstRoot dstSegs srcs markUnk eraseDst
      if srcs.isEmpty && dstHasCap then
        match callLikeArgs? rhs1 with
        | some cArgs =>
          let capKs := callArgsCapAliasKeys sym encl? thisIsConst localTys am0 cArgs
            (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
          let wk := s!"{synthFieldKey dstRoot dstSegs}.*"
          let capKs' := stripSelfAliasKeys dstRoot capKs
          { am1 with capAliases := mergeSelfFilteredAliases am1.capAliases wk capKs' }
        | none => am1
      else am1
  | none =>
    copyStructAliasMap am0 am dstRoot dstSegs [] true eraseDst

def updateAliasMapForExprInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (e : CppExpr)
    (enclosingClass? : Option String := none) (thisIsConst : Bool := false) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.isAnyRef then
    let (ks0, unk) := refTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let (m, u) := setStrongSelfFilteredAliases am.refAliases am.mayAliasUnknown nm ks0 unk true
    { am with refAliases := m, mayAliasUnknown := u }
  else if ty.isPtr || (ty.stripRef.ty matches .span _) then
    let (ks0, unk) :=
      if ty.isPtr then ptrTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
      else spanTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let (m, u) := setStrongSelfFilteredAliases am.ptrAliases am.mayAliasUnknown nm ks0 unk true
    { am with ptrAliases := m, mayAliasUnknown := u }
  else if isClosureOrFnRefType sym ty then
    let (ks0, unk) :=
      closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty e
    let (m, u) := setStrongSelfFilteredAliases am.capAliases am.mayAliasUnknown nm ks0 unk false
    { am with capAliases := m, mayAliasUnknown := u }
  else if qualTyHasPtrOrSpanField sym ty then
    assignStructChainAlias sym enclosingClass? thisIsConst localTys am0 am nm [] (some e) true
      (qualTyHasClosureOrFnRefField sym ty)
  else am

def updateAliasMapForArgsInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (args : List CppExpr)
    (enclosingClass? : Option String := none) (thisIsConst : Bool := false) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.stripRef.ty matches .span _ then
    match args.head? with
    | some p =>
      let (ks, unk) := ptrTargetsOfExpr localTys am0 p (some sym) enclosingClass? thisIsConst
      let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
      if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
      else am1
    | none => { am with mayAliasUnknown := am.mayAliasUnknown.insert nm }
  else if isClosureOrFnRefType sym ty then
    let (ks0, unk) :=
      if isFnRefStructQual ty then
        match args with
        | [singleArg] =>
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty singleArg
        | _ =>
          (dedupConflictKeys (args.flatMap
            (collectReadKeysInExpr localTys am0 · (some sym) enclosingClass? thisIsConst)), true)
      else
        let ctorArgs := match args with
          | [.call _ _ innerArgs] => innerArgs
          | _ => args
        let copyArg? : Option CppExpr := match ctorArgs with
          | [singleArg] =>
            let isCopy : Bool := (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys
              singleArg).any fun aqt => canonTypeEq sym aqt.stripRef.ty ty.stripRef.ty
            if isCopy then some singleArg else none
          | _ => none
        match copyArg? with
        | some singleArg =>
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty singleArg
        | none =>
          match closureClassOfQual? sym ty with
          | some ci =>
            (capKeysForClosureCtor sym enclosingClass? thisIsConst localTys am0 ci ctorArgs, false)
          | none =>
            (dedupConflictKeys (ctorArgs.flatMap
              (collectReadKeysInExpr localTys am0 · (some sym) enclosingClass? thisIsConst)), true)
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
    if unk then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm } else am1
  else if qualTyHasPtrOrSpanField sym ty then
    let ctorArgs := match args with
      | [.call _ _ innerArgs] => innerArgs
      | _ => args
    if ctorArgs.all isPureAliasLiteral then am
    else
      let isCopyArg : Bool := match ctorArgs with
        | [singleArg] =>
          (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys singleArg).any fun aqt =>
            canonTypeEq sym aqt.stripRef.ty ty.stripRef.ty
        | _ => false
      if isCopyArg then
        assignStructChainAlias sym enclosingClass? thisIsConst localTys am0 am nm []
          ctorArgs.head? true (qualTyHasClosureOrFnRefField sym ty)
      else if qualTyHasClosureOrFnRefField sym ty then
        let capKs := stripSelfAliasKeys nm (callArgsCapAliasKeys sym enclosingClass? thisIsConst
          localTys am0 ctorArgs
          (closureCapAliasesForExpr sym enclosingClass? thisIsConst localTys am0))
        let capA := if capKs.isEmpty then am.capAliases else am.capAliases.insert s!"{nm}.*" capKs
        { am with capAliases := capA, mayAliasUnknown := am.mayAliasUnknown.insert s!"{nm}.*" }
      else
        { am with mayAliasUnknown := am.mayAliasUnknown.insert s!"{nm}.*" }
  else am

private def updateDirectFieldAliasMap (am : MoveAliasMap)
    (localTys : Std.HashMap String QualType) (addrTakenLocals : Std.HashSet String)
    (s : String) (flds : List String) (isRefBase hasWild isCap : Bool)
    (newKs : List MoveConflictKey) (newUnk : Bool) : MoveAliasMap := Id.run do
  let mut fieldMap := if isCap then am.capAliases else am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  if isRefBase || hasWild then
    let (chains, widened) :=
      if isRefBase then expandStructFieldChains localTys am s flds else ([(s, flds)], false)
    let directFks := chains.map fun (r2, fs2) => synthFieldKey r2 fs2
    let refUnk := isRefBase && (widened || directFks.isEmpty || am.mayAliasUnknown.contains s)
    let extraFks :=
      if refUnk then
        (addrTakenLocals.toList.map fun root => synthFieldKey root flds) ++
          (if widened then chains.flatMap fun (r2, _) => syntheticFieldKeysOf am r2 else [])
      else []
    for fk in dedupStrings (directFks ++ extraFks) do
      let ks := stripSelfAliasKeys fk newKs
      if !ks.isEmpty then fieldMap := fieldMap.insert fk (mergeKeyLists (fieldMap.getD fk []) ks)
      if newUnk || hasWild || (if isCap then refUnk else (isRefBase || ks.isEmpty)) then
        unkA := unkA.insert fk
    if hasWild then
      for (r2, fs2) in chains do
        for (seg, idx) in fs2.zipIdx do
          if seg == "[*]" then
            unkA := unkA.insert (synthFieldKey r2 (fs2.take idx ++ ["*"]))
            unkA := unkA.insert (synthFieldKey r2 (fs2.take (idx + 1)))
            unkA := unkA.insert (synthFieldKey r2 (fs2.take (idx + 1) ++ ["*"]))
      let fkW := synthFieldKey s flds
      for (ek, _) in fieldMap.toList do
        if wildBracketVariant? ek == some fkW then
          fieldMap := mergeSelfFilteredAliases fieldMap ek newKs
          unkA := unkA.insert ek
  else
    (fieldMap, unkA) := setStrongSelfFilteredAliases fieldMap unkA (synthFieldKey s flds) newKs
      newUnk (!isCap)
  if isCap then return { am with capAliases := fieldMap, mayAliasUnknown := unkA }
  else return { am with ptrAliases := fieldMap, mayAliasUnknown := unkA }

def updateIndirectAliasMapForAssign (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (addrTakenLocals : Std.HashSet String) (am : MoveAliasMap) (lv : CppLVal)
    (rhs? : Option CppExpr) : MoveAliasMap := Id.run do
  -- Track direct struct/inline-array field/elem chains (`pb.p = &a`, `arr[0].p = &a`,
  -- `pb.arr[0] = &p`), and aggregate field copies `outer.pb = pb`
  if let some (s, flds, hasWild) :=
      directElemChainLVal? (some sym) enclosingClass? thisIsConst localTys (some am) lv then
    if !flds.isEmpty then
      if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
        let isRefBase := (localTys.get? s).any (·.isAnyRef) || am.refAliases.contains s
        if lty.stripRef.isPtr || (lty.stripRef.ty matches .span _) then
          let (newKs, newUnk) := match rhs? with
            | some rhs =>
              if lty.stripRef.isPtr then
                ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
              else spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
            | none => ([], true)
          return updateDirectFieldAliasMap am localTys addrTakenLocals s flds isRefBase hasWild
            false newKs newUnk
        else if isClosureOrFnRefType sym lty then
          let (newKs, newUnk) := match rhs? with
            | some rhs =>
              closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am lty rhs
            | none => ([], true)
          return updateDirectFieldAliasMap am localTys addrTakenLocals s flds isRefBase hasWild
            true newKs newUnk
        else if qualTyHasPtrOrSpanField sym lty then
          if isRefBase || hasWild then
            let (chains, widened) :=
              if isRefBase then expandStructFieldChains localTys am s flds else ([(s, flds)], false)
            let mut cur := am
            for (r2, fs2) in chains do
              cur := assignStructChainAlias sym enclosingClass? thisIsConst localTys am cur r2 fs2
                rhs? false (qualTyHasClosureOrFnRefField sym lty)
              if hasWild || widened then
                cur := { cur with mayAliasUnknown :=
                  cur.mayAliasUnknown.insert s!"{synthFieldKey r2 fs2}.*" }
            if chains.isEmpty || widened then
              cur := { cur with mayAliasUnknown :=
                cur.mayAliasUnknown.insert s!"{synthFieldKey s flds}.*" }
            return cur
          else
            return assignStructChainAlias sym enclosingClass? thisIsConst localTys am am s flds
              rhs? true (qualTyHasClosureOrFnRefField sym lty)
  -- Plain non-pointer/non-aggregate scalar stores (`*u32_ptr = 0u`) cannot rebind pointer locals.
  if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
    if !qualTyCanStorePtrOrSpan lty && !qualTyHasPtrOrSpanField sym lty then
      return am
  -- Handle chains ending in `.arrow p fld` or `(*p).fld`
  let rec extractExprArrowTail? : CppExpr → List String → Option (CppExpr × List String)
    | .arrow p fld, suf => some (p, fld :: suf)
    | .field (.unary .deref p) fld, suf => some (p, fld :: suf)
    | .field b fld, suf => extractExprArrowTail? b (fld :: suf)
    | .index a idxE, suf =>
      if isInlineArrayBaseExpr (some sym) enclosingClass? thisIsConst localTys (some am) a then
        extractExprArrowTail? a ((exprIdxSeg idxE).1 :: suf)
      else none
    | _, _ => none
  if let some (basePtr, tailSegs) :=
      (lvalToDirectExpr? lv).bind (extractExprArrowTail? · []) then
    let (pKs, pUnk, pW) :=
      ptrTargetsOfExprAux localTys am basePtr (some sym) enclosingClass? thisIsConst
    let isExpUnk := pW || ptrDerefIsExplicitUnknown (some sym) enclosingClass? thisIsConst localTys
      am basePtr
    let chains := pKs.filterMap (conflictKeyToStructChains localTys)
    let lvTy? := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv
    let lvIsCap := lvTy?.any (isClosureOrFnRefType sym)
    let (fallbackKs, rhsCapUnk) : List MoveConflictKey × Bool := match rhs? with
      | some rhs =>
        if lvIsCap then
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am
            (lvTy?.getD (QualType.plain .void)) rhs
        else
          let (rk, _) := ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          (if rk.isEmpty then
             collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst
           else rk, false)
      | none => ([], true)
    let hasWildTail := tailSegs.any (· == "[*]")
    let isMustOne := !pUnk && !isExpUnk && !hasWildTail && chains.length == 1
    let mut fieldA := if lvIsCap then am.capAliases else am.ptrAliases
    let mut unkA := am.mayAliasUnknown
    for (tR, tFs) in chains do
      let fk := synthFieldKey tR (tFs ++ tailSegs)
      let fks := stripSelfAliasKeys fk fallbackKs
      if isMustOne then
        fieldA := if fks.isEmpty then fieldA.erase fk else fieldA.insert fk fks
      else if !fks.isEmpty then
        fieldA := fieldA.insert fk (mergeKeyLists (fieldA.getD fk []) fks)
      if !isMustOne || rhsCapUnk || (!lvIsCap && fks.isEmpty) then unkA := unkA.insert fk
      if hasWildTail || !isMustOne || rhs?.isNone then
        unkA := unkA.insert s!"{synthFieldKey tR tFs}.*"
      for exFk in syntheticFieldKeysOf am tR do
        if exFk == fk || exFk.startsWith s!"{fk}." then
          if !fks.isEmpty then
            fieldA := fieldA.insert exFk (mergeKeyLists (fieldA.getD exFk []) fks)
          unkA := unkA.insert exFk
    if pUnk || isExpUnk || chains.isEmpty || chains.length != pKs.length then
      for tR in addrTakenLocals.toList do
        if !isPtrOrSpanLocal localTys tR then
          let fk := synthFieldKey tR tailSegs
          fieldA := mergeSelfFilteredAliases fieldA fk fallbackKs
          unkA := unkA.insert fk
          unkA := unkA.insert s!"{tR}.*"
    if lvIsCap then return { am with capAliases := fieldA, mayAliasUnknown := unkA }
    else return { am with ptrAliases := fieldA, mayAliasUnknown := unkA }
  let rec unwrapDotRoot : CppLVal → CppLVal
    | .dot b _ => unwrapDotRoot b
    | other => other
  let baseLv := unwrapDotRoot lv
  let isDotField := lv matches .dot _ _
  let (tgts, mustTgt?, isUnkIndirect) : List String × Option String × Bool := match baseLv with
    | .deref .thisExpr =>
      (["__this__"], if isDotField then none else some "__this__", false)
    | .deref p =>
      match unwrapPtrArithRoot? localTys p with
      | some (root, off?) =>
        let ts := expandDerefAliasWholeVars am root off?
        let unk := ts.isEmpty || am.mayAliasUnknown.contains root
        (ts, if isDotField then none else mustDerefTargetWholeVar? am root off?, unk)
      | none => ([], none, true)
    | .index a i =>
      match unwrapPtrArithRoot? localTys a with
      | some (root, baseOff?) =>
        let off? := addOptInt baseOff? (constIntLitOf? i)
        let ts := expandDerefAliasWholeVars am root off?
        let isLocArr := (localTys.get? root).any fun qt => qt.stripRef.ty matches .array _ _
        let unk := !isLocArr && (ts.isEmpty || am.mayAliasUnknown.contains root)
        (if isLocalRawPtrArray localTys root then dedupStrings (root :: ts) else ts,
          if isDotField then none else mustDerefTargetWholeVar? am root off?, unk)
      | none => ([], none, true)
    | .var nm =>
      if (localTys.get? nm).any (·.isAnyRef) then
        let ts := expandRefAliasWholeVars am nm
        (ts, if isDotField then none else mustRefTargetWholeVar? am nm,
          ts.isEmpty || am.mayAliasUnknown.contains nm)
      else if isDotField then ([nm], none, false)
      else ([], none, false)
    | .arrow p _ =>
      match unwrapPtrArithRoot? localTys p with
      | some (root, off?) =>
        let ts := expandDerefAliasWholeVars am root off?
        (ts, none, true)
      | none => ([], none, true)
    | .exprDot _ _ => ([], none, true)
    | _ => ([], none, false)
  let computeKs (tgt : String) : List MoveConflictKey × Bool :=
    match rhs?, localTys.get? tgt with
    | some rhs, some ty =>
      let leaf := match ty.stripRef.ty with | .array elem _ => elem.stripRef | _ => ty.stripRef
      if leaf.isPtr then ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else if leaf.ty matches .span _ then
        spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else (collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst, true)
    | none, some ty =>
      if ty.stripRef.isPtr || (ty.stripRef.ty matches .span _) then ([], true) else ([], false)
    | _, none => ([], false)
  let rhsFallbackKs : List MoveConflictKey := match rhs? with
    | some rhs =>
      let (pks, _) := ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      if pks.isEmpty then
        collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else pks
    | none => []
  if !isUnkIndirect then
    if let some tgt := mustTgt? then
      if isPtrOrSpanLocal localTys tgt then
        let (newKs0, newUnk) := computeKs tgt
        let (ptrA, unkA) := setStrongSelfFilteredAliases am.ptrAliases am.mayAliasUnknown tgt
          newKs0 newUnk true
        return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
      else if (localTys.get? tgt).any (isClosureOrFnRefType sym) then
        let (newKs0, newUnk) := match rhs?, localTys.get? tgt with
          | some rhs, some tty =>
            closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am tty rhs
          | _, _ => ([], true)
        let (capA, unkA) := setStrongSelfFilteredAliases am.capAliases am.mayAliasUnknown tgt
          newKs0 newUnk false
        return { am with capAliases := capA, mayAliasUnknown := unkA }
      else if (localTys.get? tgt).any (qualTyHasPtrOrSpanField sym) then
        let hasCap := (localTys.get? tgt).any (qualTyHasClosureOrFnRefField sym)
        return assignStructChainAlias sym enclosingClass? thisIsConst localTys am am tgt []
          rhs? true hasCap
  let mut ptrA := am.ptrAliases
  let mut capA := am.capAliases
  let mut unkA := am.mayAliasUnknown
  let allRoots :=
    if isUnkIndirect then dedupStrings (tgts ++ addrTakenLocals.toList)
    else tgts
  if allRoots.isEmpty then return am
  for tgt in allRoots do
    let isRawArr := isLocalRawPtrArray localTys tgt
    let isCapLoc := (localTys.get? tgt).any (isClosureOrFnRefType sym)
    if isPtrOrSpanLocal localTys tgt || isRawArr then
      ptrA := mergeSelfFilteredAliases ptrA tgt (computeKs tgt).1
      unkA := unkA.insert tgt
    else if isCapLoc then
      let newKs0 := match rhs?, localTys.get? tgt with
        | some rhs, some tty =>
          closureCapAliasesForExpr sym enclosingClass? thisIsConst localTys am tty rhs
        | _, _ => []
      capA := mergeSelfFilteredAliases capA tgt newKs0
      unkA := unkA.insert tgt
    (ptrA, unkA) := taintSynthFieldsForRoot localTys am ptrA unkA tgt rhsFallbackKs
      (!isRawArr && !isCapLoc && (isUnkIndirect || mustTgt?.isNone))
  return { am with ptrAliases := ptrA, capAliases := capA, mayAliasUnknown := unkA }

end LeanQbe.T.Frontend.C0.Cpp
