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
      let seg := match off? with | some i => s!"[{i}]" | none => "[*]"
      some (synthFieldKey r (seg :: fs))
    else none
  let fieldChains (r : String) (fs : List String) : List (String × List String) × Bool :=
    if (localTys.get? r).any (·.isAnyRef) || am.refAliases.contains r then
      let (expanded, widened) :=
        expandConflictKeyWithWidened am (.fieldPath r fs) (includeCap := false)
      (expanded.filterMap (conflictKeyToStructChains localTys), widened)
    else ([(r, fs)], false)
  match k with
  | .wholeVar r => ([r], [], derefRootExplicitlyUnknown am r)
  | .fieldPath r fs =>
    let (chains, widened) := fieldChains r fs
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
          else match arg1 with
            | .call _ _ cArgs | .stdCall _ _ cArgs | .ctorCall _ cArgs =>
              callArgsCapAliasKeys sym encl? thisIsConst localTys am0 cArgs
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
            | .methodCall recv _ cArgs | .arrowMethodCall recv _ cArgs =>
              callArgsCapAliasKeys sym encl? thisIsConst localTys am0 (recv :: cArgs)
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
            | _ => []
        else []

  private partial def closureCapAliasesWithUnk (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ty : QualType) (e : CppExpr) : List MoveConflictKey × Bool :=
    let go (x : CppExpr) := (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty x).1
    let e1 := peelCastsForAlias (peelStdMove e)
    let fallbackAccess (expr : CppExpr) : List MoveConflictKey × Bool :=
      match exprAccessKey? localTys expr (some am0) (some sym) encl? thisIsConst with
      | some (.wholeVar r) =>
        if (localTys.get? r).any (isClosureOrFnRefType sym) then
          (dedupConflictKeys (capAliasesOfAccessedVar am0 r), derefRootExplicitlyUnknown am0 r)
        else
          (dedupConflictKeys (collectReadKeysInExpr localTys am0 expr (some sym) encl?
            thisIsConst), derefRootExplicitlyUnknown am0 r)
      | some k => capAliasesAndUnkForAccessKey localTys am0 k
      | none =>
        match expr with
        | .field b fld =>
          let (bs, bUnk) := structExprTargetChains (some sym) encl? thisIsConst localTys am0 b
          let res := bs.map fun (r, fs) =>
            capAliasesAndUnkForAccessKey localTys am0 (.fieldPath r (fs ++ [fld]))
          (dedupConflictKeys (res.flatMap (·.1)), bUnk || bs.isEmpty || res.any (·.2))
        | .arrow p fld =>
          let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p [fld]
          let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
          (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
        | _ =>
          (dedupConflictKeys (collectReadKeysInExpr localTys am0 expr (some sym) encl?
            thisIsConst), ptrDerefIsExplicitUnknown (some sym) encl? thisIsConst localTys am0 expr)
    if isFnRefStructQual ty then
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
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
      | .ternary _ t f =>
        let (kt, ut) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty t
        let (kf, uf) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty f
        (dedupConflictKeys (kt ++ kf), ut || uf)
      | .unary .deref p =>
        let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p []
        let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
        (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
      | _ => fallbackAccess e1
    else
      match closureClassOfQual? sym ty with
      | none =>
        (dedupConflictKeys (collectReadKeysInExpr localTys am0 e (some sym) encl? thisIsConst),
         false)
      | some ci =>
        match e1 with
        | .ctorCall _ capArgs =>
          (capKeysForClosureCtor sym encl? thisIsConst localTys am0 ci capArgs, false)
        | .ternary _ t f =>
          let (kt, ut) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty t
          let (kf, uf) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty f
          (dedupConflictKeys (kt ++ kf), ut || uf)
        | .unary .deref p =>
          let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p []
          let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
          (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
        | .call _ _ args | .stdCall _ _ args =>
          (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 args
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
        | .methodCall recv _ args | .arrowMethodCall recv _ args =>
          let _ := go
          (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 (recv :: args)
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
        | _ => fallbackAccess e1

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
        let callArgs? := match rhs1 with
          | .call _ _ as | .stdCall _ _ as | .ctorCall _ as => some as
          | .methodCall r _ as | .arrowMethodCall r _ as => some (r :: as)
          | _ => none
        match callArgs? with
        | some cArgs =>
          let capKs := stripSelfAliasKeys dstRoot (callArgsCapAliasKeys sym encl? thisIsConst
            localTys am0 cArgs (closureCapAliasesForExpr sym encl? thisIsConst localTys am0))
          if capKs.isEmpty then am1
          else
            let wk := s!"{synthFieldKey dstRoot dstSegs}.*"
            let merged := mergeKeyLists (am1.capAliases.getD wk []) capKs
            { am1 with capAliases := am1.capAliases.insert wk merged }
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
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with refAliases := am.refAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.isPtr then
    let (ks0, unk) := ptrTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.stripRef.ty matches .span _ then
    let (ks0, unk) := spanTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if isClosureOrFnRefType sym ty then
    let (ks0, unk) :=
      closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
    if unk then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm } else am1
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
    let initK := if flds.isEmpty then .wholeVar s else .fieldPath s flds
    let (chains, widened) := if isRefBase then
        let (expanded, w) := expandConflictKeyWithWidened am initK (includeCap := false)
        (expanded.filterMap (conflictKeyToStructChains localTys), w)
      else ([(s, flds)], false)
    let directFks := chains.map fun (r2, fs2) => synthFieldKey r2 fs2
    let extraFks :=
      if isRefBase && (widened || directFks.isEmpty || am.mayAliasUnknown.contains s) then
        (addrTakenLocals.toList.map fun root => synthFieldKey root flds) ++
          (if widened then chains.flatMap fun (r2, _) => syntheticFieldKeysOf am r2 else [])
      else []
    let refUnk := isRefBase && (widened || directFks.isEmpty || am.mayAliasUnknown.contains s)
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
      for (ek, _) in fieldMap.toList do
        let fkW := synthFieldKey s flds
        if wildBracketVariant? ek == some fkW then
          let ks := stripSelfAliasKeys ek newKs
          if !ks.isEmpty then
            fieldMap := fieldMap.insert ek (mergeKeyLists (fieldMap.getD ek []) ks)
          unkA := unkA.insert ek
  else
    let fk := synthFieldKey s flds
    let ks := stripSelfAliasKeys fk newKs
    fieldMap := if ks.isEmpty then fieldMap.erase fk else fieldMap.insert fk ks
    let markUnk := newUnk || (!isCap && ks.isEmpty)
    unkA := if markUnk then unkA.insert fk else unkA.erase fk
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
            let initK := .fieldPath s flds
            let (chains, widened) := if isRefBase then
                let (expanded, w) := expandConflictKeyWithWidened am initK (includeCap := false)
                (expanded.filterMap (conflictKeyToStructChains localTys), w)
              else ([(s, flds)], false)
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
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        extractExprArrowTail? a (seg :: suf)
      else none
    | _, _ => none
  let rec extractArrowTail? : CppLVal → List String → Option (CppExpr × List String)
    | .arrow p fld, suf => some (p, fld :: suf)
    | .dot (.deref p) fld, suf => some (p, fld :: suf)
    | .dot b fld, suf => extractArrowTail? b (fld :: suf)
    | .index a idxE, suf =>
      if isInlineArrayBaseExpr (some sym) enclosingClass? thisIsConst localTys (some am) a then
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        extractExprArrowTail? a (seg :: suf)
      else none
    | _, _ => none
  if let some (basePtr, tailSegs) := extractArrowTail? lv [] then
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
      let fullSegs := tFs ++ tailSegs
      let fk := synthFieldKey tR fullSegs
      let fks := stripSelfAliasKeys fk fallbackKs
      if isMustOne then
        if fks.isEmpty then fieldA := fieldA.erase fk else fieldA := fieldA.insert fk fks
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
          let fks := stripSelfAliasKeys fk fallbackKs
          if !fks.isEmpty then fieldA := fieldA.insert fk (mergeKeyLists (fieldA.getD fk []) fks)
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
        let isPtrArr := (localTys.get? root).any fun qt =>
          match qt.stripRef.ty with
          | .array elem _ => elem.stripRef.isPtr || (elem.stripRef.ty matches .span _)
          | _ => false
        let unk := !isLocArr && (ts.isEmpty || am.mayAliasUnknown.contains root)
        (if isPtrArr then dedupStrings (root :: ts) else ts,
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
      if ty.stripRef.isPtr then
        ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else if ty.stripRef.ty matches .span _ then
        spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else match ty.stripRef.ty with
        | .array elem _ =>
          if elem.stripRef.isPtr then
            ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          else if elem.stripRef.ty matches .span _ then
            spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          else
            (collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst, true)
        | _ => (collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst, true)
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
        let newKs := stripSelfAliasKeys tgt newKs0
        let ptrA :=
          if newKs.isEmpty then am.ptrAliases.erase tgt else am.ptrAliases.insert tgt newKs
        let unkA :=
          if newUnk || newKs.isEmpty then am.mayAliasUnknown.insert tgt
          else am.mayAliasUnknown.erase tgt
        return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
      else if (localTys.get? tgt).any (isClosureOrFnRefType sym) then
        let (newKs0, newUnk) := match rhs?, localTys.get? tgt with
          | some rhs, some tty =>
            closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am tty rhs
          | _, _ => ([], true)
        let newKs := stripSelfAliasKeys tgt newKs0
        let capA :=
          if newKs.isEmpty then am.capAliases.erase tgt else am.capAliases.insert tgt newKs
        let unkA := if newUnk then am.mayAliasUnknown.insert tgt else am.mayAliasUnknown.erase tgt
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
  let isRawPtrArr (nm : String) : Bool :=
    (localTys.get? nm).any fun qt =>
      match qt.stripRef.ty with
      | .array elem _ => elem.stripRef.isPtr || (elem.stripRef.ty matches .span _)
      | _ => false
  for tgt in allRoots do
    if isPtrOrSpanLocal localTys tgt || isRawPtrArr tgt then
      let (newKs0, _) := computeKs tgt
      let newKs := stripSelfAliasKeys tgt newKs0
      if !newKs.isEmpty then
        ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) newKs)
      unkA := unkA.insert tgt
    else if (localTys.get? tgt).any (isClosureOrFnRefType sym) then
      let newKs0 := match rhs?, localTys.get? tgt with
        | some rhs, some tty =>
          closureCapAliasesForExpr sym enclosingClass? thisIsConst localTys am tty rhs
        | _, _ => []
      let newKs := stripSelfAliasKeys tgt newKs0
      if !newKs.isEmpty then
        capA := capA.insert tgt (mergeKeyLists (capA.getD tgt []) newKs)
      unkA := unkA.insert tgt
    for fk in syntheticFieldKeysOf am tgt do
      let fks := stripSelfAliasKeys fk rhsFallbackKs
      if !fks.isEmpty then
        ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) fks)
      unkA := unkA.insert fk
    if !isPtrOrSpanLocal localTys tgt && !isRawPtrArr tgt &&
        !(localTys.get? tgt).any (isClosureOrFnRefType sym) &&
        (isUnkIndirect || mustTgt?.isNone) then
      unkA := unkA.insert s!"{tgt}.*"
  return { am with ptrAliases := ptrA, capAliases := capA, mayAliasUnknown := unkA }

end LeanQbe.T.Frontend.C0.Cpp
