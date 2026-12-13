/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import LeanQbe.T.Frontend.C0.Cpp.TemplateMangle
public import LeanQbe.T.Frontend.C0.Cpp.TemplateSubst
public import LeanQbe.T.Frontend.C0.Cpp.TemplateDeduce
public import LeanQbe.T.Frontend.C0.Cpp.MonoState
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Pass 0.6 Phase-1 Collectors, Out-of-Line Helpers & Post-Pass Utilities (`MonoPhase1`)

Pure (non-`meta`) Phase-1 template/declaration collectors, out-of-line definition matching and
merging, class constant/alias scope builders, and late member attachment helpers shared by
`MonoTemplates`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Out-of-Line, Class-Scope & Post-Pass Helpers -/

public def hasAnyPackParam (params : List TemplateParam) : Bool :=
  params.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

public def stripTopValueConst (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

def sameTmplParamKind : TemplateParam → TemplateParam → Bool
  | .typeParam _ _, .typeParam _ _ => true
  | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _ => stripTopValueConst t1 == stripTopValueConst t2
  | .typePackParam _, .typePackParam _ => true
  | .nonTypePackParam t1 _, .nonTypePackParam t2 _ => stripTopValueConst t1 == stripTopValueConst t2
  | _, _ => false

public def mkDeduceScope (st : MonoState) (defNs : List String)
    (defUsings : ScopeUsings) : DeduceScope :=
  {
    resolveTmplPath := fun p isG =>
      lookupInNsTable st.nsClassTmpls st.nsUsings defNs defUsings p isG
    expandAliasApp := expandAliasAppInDeduce st defNs defUsings
    constScope? := some (st.toConstEvalScope defNs defUsings)
  }

/-- Unified lookup of concrete functions (`nsFns`) and function templates (`nsFnTmpls`) at the
same innermost enclosing scope per ISO C++17 `[basic.lookup.unqual]` (Audit R93 `P0-9`, `P1-14`).
Stops at the FIRST scope level declaring EITHER a concrete function or a function template (or both
if declared/imported at the same scope level), so inner concrete hides outer template and inner
template hides outer concrete. -/
public def lookupFnAndTmplInScope (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool) : Option String × Option String := Id.run do
  let directFn (ns : List String) (nm : String) : Option String :=
    (st.nsFns.get? (manglePath ns)).bind (·.get? nm)
  let directTmpl (ns : List String) (nm : String) : Option String :=
    (st.nsFnTmpls.get? (manglePath ns)).bind (·.get? nm)
  let probeBoth (fp : List String) : Option (Option String × Option String) :=
    match fp.reverse with
    | [] => none
    | last :: revInit =>
      let ns := revInit.reverse
      let f? := directFn ns last
      let t? := directTmpl ns last
      if f?.isSome || t?.isSome then some (f?, t?) else none
  match path.reverse with
  | [] => return (none, none)
  | last :: revInit =>
    let nsRel := revInit.reverse
    if isG then
      return (directFn nsRel last, directTmpl nsRel last)
    if !nsRel.isEmpty then
      for pfx in enclosingNsPrefixes curNs do
        let f? := directFn (pfx ++ nsRel) last
        let t? := directTmpl (pfx ++ nsRel) last
        if f?.isSome || t?.isSome then return (f?, t?)
      return (none, none)
    -- Unqualified `[last]`: block-local `using`, point-in-time snapshot `defUsings`, then
    -- per-scope `(direct, symbolImports)`, then `using namespace` directives.
    if let some symP := usings.localSymbolImports.get? last then
      if let some hit := probeBoth symP then return hit
    let nsActive := activeUsingsOf st.nsUsings curNs
    if let some symP := usings.symbolImports.get? last then
      if nsActive.symbolImports.get? last != some symP then
        if let some hit := probeBoth symP then return hit
    for pfx in enclosingNsPrefixes curNs do
      let fDir := directFn pfx last
      let tDir := directTmpl pfx last
      let (fImp, tImp) :=
        match (st.nsUsings.get? (manglePath pfx)).bind (·.symbolImports.get? last) with
        | some symP =>
          match probeBoth symP with
          | some pair => pair
          | none => (none, none)
        | none => (none, none)
      let f? := fDir.orElse fun () => fImp
      let t? := tDir.orElse fun () => tImp
      if f?.isSome || t?.isSome then return (f?, t?)
    for uns in usings.usingNamespaces do
      if let some hit := probeBoth (uns ++ [last]) then return hit
    return (none, none)

/-- Scope of compile-time constant locals, shadowed non-constant names, and local variable types
threaded through `if constexpr` pruning and class constant evaluation (`P0-10`). -/
public structure PruneScope where
  constLocs : Std.HashMap String (QualType × Int) := {}
  shadowedConsts : Std.HashSet String := {}
  localTys : Std.HashMap String QualType := {}
  deriving Inhabited

public def PruneScope.ofConstLocs (locs : Std.HashMap String (QualType × Int)) : PruneScope :=
  {
    constLocs := locs
    localTys := locs.toList.foldl (fun m (k, (qt, _)) => m.insert k qt) {}
  }

public def PruneScope.addConst (ps : PruneScope) (nm : String) (ty : QualType) (v : Int)
    : PruneScope :=
  {
    constLocs := ps.constLocs.insert nm (ty, v)
    shadowedConsts := ps.shadowedConsts.erase nm
    localTys := ps.localTys.insert nm ty
  }

public def PruneScope.shadowVar (ps : PruneScope) (nm : String) (ty? : Option QualType := none) :
    PruneScope :=
  {
    constLocs := ps.constLocs.erase nm
    shadowedConsts := ps.shadowedConsts.insert nm
    localTys := match ty? with
      | some t => ps.localTys.insert nm t
      | none => ps.localTys.erase nm
  }

public def PruneScope.shadowParams (ps : PruneScope) (params : List ParamDecl) : PruneScope :=
  params.foldl (fun acc p =>
    match p.name with
    | some nm => acc.shadowVar nm (some p.ty)
    | none => acc) ps

public def PruneScope.shadowFields (ps : PruneScope) (fields : List CppFieldDecl) : PruneScope :=
  fields.foldl (fun acc f =>
    match f.name with
    | some nm => acc.shadowVar nm (some f.ty)
    | none => acc) ps

/-- Overlay inner/base `PruneScope` `hi` onto outer `lo` (entries in `hi` win; shadowed names in
`hi` erase outer constants). -/
public def PruneScope.mergeOver (lo hi : PruneScope) : PruneScope :=
  let s1 := hi.constLocs.toList.foldl (fun acc (k, (ty, v)) => acc.addConst k ty v) lo
  hi.shadowedConsts.toList.foldl (fun acc nm => acc.shadowVar nm (hi.localTys.get? nm)) s1

public def PruneScope.toConstEvalScope (ps : PruneScope) (st : MonoState)
    (curNs : List String) (usings : ScopeUsings) : ConstEvalScope :=
  let base := st.toConstEvalScope curNs usings
  { base with shadowedConsts := ps.shadowedConsts, localTys := ps.localTys }

public def PruneScope.toMiniEnv (ps : PruneScope) (encCls? : Option String := none) : MiniTypeEnv :=
  let locs0 := ps.constLocs.toList.foldl (fun m (k, (qt, _)) => m.insert k qt) {}
  let locs1 := ps.localTys.toList.foldl (fun m (k, qt) => m.insert k qt) locs0
  { locals := locs1, enclosingClass? := encCls? }

/-- Outcome of ISO C++ `[over.match.best]` Pareto arbitration between concrete and template
overloads (`P0-5`, `P0-9`). -/
public inductive OverloadArbitration (α : Type) where
  | pickTemplate (winner : α) (fullArgs : List CanonTemplateArg)
  | pickConcrete
  | fail (err : String)

public def arbitrateConcreteVsTemplate {α : Type} (label : String)
    (concFrontier : List (List ConvRank)) (hasConcreteArity : Bool) (hasUnknownArg : Bool)
    (tmplRes : Except String (α × List CanonTemplateArg × List ConvRank)) :
    OverloadArbitration α :=
  match concFrontier, tmplRes with
  | [], .ok (winner, fullArgs, _) => .pickTemplate winner fullArgs
  | [], .error err =>
    if hasUnknownArg && hasConcreteArity then .pickConcrete else .fail err
  | _ :: _, .error _ => .pickConcrete
  | cr :: crs, .ok (winner, fullArgs, tr) =>
    let allConc := cr :: crs
    if allConc.all (fun c => isBetterRankList tr c) then
      .pickTemplate winner fullArgs
    else if allConc.any (fun c => isNoWorseRankList c tr) then
      .pickConcrete
    else
      .fail s!"ambiguous call to overloaded {label}"

private def alphaCanonSubstEnv (tps : List TemplateParam) :
    SubstEnv × Std.HashSet String := Id.run do
  let mut tmap : Std.HashMap String QualType := {}
  let mut emap : Std.HashMap String CppExpr := {}
  let mut tpNames : Std.HashSet String := {}
  for i in [:tps.length] do
    match tps[i]! with
    | .typeParam nm _ | .typePackParam nm =>
      let dnm := s!"__alpha_T_{i}"
      tmap := tmap.insert nm (QualType.plain (.named [dnm] false))
      tpNames := tpNames.insert dnm
    | .nonTypeParam _ nm _ | .nonTypePackParam _ nm =>
      let dnm := s!"__alpha_V_{i}"
      emap := emap.insert nm (.var dnm)
  return ({ typeMap := tmap, exprMap := emap }, tpNames)

private def alphaCanonParamTy (st : MonoState) (ns : List String) (u : ScopeUsings)
    (aEnv : SubstEnv) (aNames : Std.HashSet String) (qt : QualType) : QualType :=
  let sub := (substQualType aEnv qt).toOption.getD qt
  let qual := qualifyPatternQualType st ns u aNames sub
  stripTopValueConst qual

def sameTmplParamKindIn (st : MonoState) (nsA : List String) (uA : ScopeUsings)
    (nsB : List String) (uB : ScopeUsings) : TemplateParam → TemplateParam → Bool
  | .typeParam _ _, .typeParam _ _ => true
  | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _ =>
    let r1 := stripTopValueConst (resolveTypeInMono st nsA uA t1)
    let r2 := stripTopValueConst (resolveTypeInMono st nsB uB t2)
    canonQualEq r1 r2
  | .typePackParam _, .typePackParam _ => true
  | .nonTypePackParam t1 _, .nonTypePackParam t2 _ =>
    let r1 := stripTopValueConst (resolveTypeInMono st nsA uA t1)
    let r2 := stripTopValueConst (resolveTypeInMono st nsB uB t2)
    canonQualEq r1 r2
  | _, _ => false

/-- Alpha-equivalent function-template signature match modulo template parameter
renaming (`P2-2`). -/
def sameFnTmplSigIn (st : MonoState) (ns1 : List String) (u1 : ScopeUsings)
    (ps1 : List TemplateParam) (fd1 : FnDecl) (ns2 : List String) (u2 : ScopeUsings)
    (ps2 : List TemplateParam) (fd2 : FnDecl) : Bool :=
  if ps1.length != ps2.length || fd1.params.length != fd2.params.length then false
  else
    let (aEnv1, aNames1) := alphaCanonSubstEnv ps1
    let (aEnv2, aNames2) := alphaCanonSubstEnv ps2
    let paramsKindOk := (ps1.zip ps2).all fun (a, b) =>
      match a, b with
      | .typeParam _ _, .typeParam _ _ | .typePackParam _, .typePackParam _ => true
      | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _
      | .nonTypePackParam t1 _, .nonTypePackParam t2 _ =>
        let r1 := alphaCanonParamTy st ns1 u1 aEnv1 aNames1 t1
        let r2 := alphaCanonParamTy st ns2 u2 aEnv2 aNames2 t2
        canonQualEq r1 r2
      | _, _ => false
    paramsKindOk &&
      (fd1.params.zip fd2.params).all fun (a, b) =>
        a.isPack == b.isPack &&
        canonQualEq (alphaCanonParamTy st ns1 u1 aEnv1 aNames1 a.ty)
                    (alphaCanonParamTy st ns2 u2 aEnv2 aNames2 b.ty)

def sameRawFnTmplSig (ps1 ps2 : List TemplateParam) (fd1 fd2 : FnDecl) : Bool :=
  ps1.length == ps2.length &&
  (ps1.zip ps2).all (fun (a, b) => sameTmplParamKind a b) &&
  fd1.params.length == fd2.params.length &&
  (fd1.params.zip fd2.params).all fun (a, b) =>
    stripTopValueConst a.ty == stripTopValueConst b.ty

def sameMethodSigWith (resolveTy : QualType → QualType) (e m : MethodDecl) : Bool :=
  e.name == m.name && e.isConst == m.isConst &&
  e.params.length == m.params.length &&
  (e.params.zip m.params).all fun (a, b) =>
    canonQualEq (stripTopValueConst (resolveTy a.ty)) (stripTopValueConst (resolveTy b.ty))

public def buildMemberTmplEntries (clsCanon : String) (defNs : List String)
    (defUsings : ScopeUsings) (localName : String)
    (clsConstLocs : Std.HashMap String (QualType × Int) := {})
    (tms : List (List TemplateParam × MethodDecl)) : List MemberTmplEntry := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  let mut out : List MemberTmplEntry := []
  for (mtps, md) in tms do
    let k := counts.getD md.name 0
    counts := counts.insert md.name (k + 1)
    out := out ++ [{
      clsCanon, clsDefNs := defNs, clsDefUsings := defUsings
      clsLocalName := localName, tparams := mtps, md, ovIdx := k, clsConstLocs
    }]
  return out

def phase1ExplicitArgsMatch (st : MonoState) (nsA : List String) (uA : ScopeUsings)
    (argsA : List TemplateArg) (nsB : List String) (uB : ScopeUsings)
    (argsB : List TemplateArg) : Bool :=
  let scA := st.toConstEvalScope nsA uA
  let scB := st.toConstEvalScope nsB uB
  argsA.length == argsB.length &&
  (argsA.zip argsB).all fun (a, b) =>
    match a, b with
    | .typeArg t1, .typeArg t2 =>
      let q1 := resolveTypeInMono st nsA uA (qualifyPatternQualType st nsA uA {} t1)
      let q2 := resolveTypeInMono st nsB uB (qualifyPatternQualType st nsB uB {} t2)
      canonQualEq q1 q2
    | .exprArg e1, .exprArg e2 =>
      match evalConstIntWithScope scA nsA {} 1024 e1,
            evalConstIntWithScope scB nsB {} 1024 e2 with
      | .ok v1, .ok v2 => v1 == v2
      | _, _ => e1 == e2
    | _, _ => a == b

public def qualPatternArg (st : MonoState) (ns : List String) (u : ScopeUsings)
    (tpNames : Std.HashSet String) : TemplateArg → TemplateArg
  | .typeArg t => .typeArg (qualifyPatternQualType st ns u tpNames t)
  | .packExpandType t => .packExpandType (qualifyPatternQualType st ns u tpNames t)
  | other => other

public def tparamNameSet (tps : List TemplateParam) : Std.HashSet String :=
  tps.foldl (fun s tp => match tp with
    | .typeParam n _ | .typePackParam n | .nonTypeParam _ n _ | .nonTypePackParam _ n =>
      s.insert n) {}

def phase1PartialArgsMatch (st : MonoState) (nsA : List String) (uA : ScopeUsings)
    (tpsA : List TemplateParam) (argsA : List TemplateArg) (nsB : List String) (uB : ScopeUsings)
    (tpsB : List TemplateParam) (argsB : List TemplateArg) : Bool :=
  if tpsA.length != tpsB.length ||
     !(tpsA.zip tpsB).all (fun (a, b) => sameTmplParamKindIn st nsA uA nsB uB a b)
  then false
  else
    let qA := argsA.map (qualPatternArg st nsA uA (tparamNameSet tpsA))
    let qB := argsB.map (qualPatternArg st nsB uB (tparamNameSet tpsB))
    let scA := mkDeduceScope st nsA uA
    let scB := mkDeduceScope st nsB uB
    classSpecSubsumes st.mangleReg.instOrigin st.constEnv scA tpsA qA scB tpsB qB &&
    classSpecSubsumes st.mangleReg.instOrigin st.constEnv scB tpsB qB scA tpsA qA

/-- Merge an out-of-line method definition `fdSub` into a class method list (carrying per-method
definition scope `(defNs, defUsings)` for `P2-3`). -/
public def mergeOolMethodNormalizedWithScope (resInCls resInOol : QualType → QualType)
    (normClsMs : List ((MethodDecl × List String × ScopeUsings) × List ParamDecl))
    (fdSub : FnDecl) (normOolPs : List ParamDecl)
    (omDefNs : List String) (omDefUsings : ScopeUsings) :
    Except String (List (MethodDecl × List String × ScopeUsings)) := do
  let mut matched := false
  let mut nextMs : List (MethodDecl × List String × ScopeUsings) := []
  for ((m, mNs, mU), mPs) in normClsMs do
    let sigOk := m.name == fdSub.name && m.isConst == fdSub.isConstMethod &&
      mPs.length == normOolPs.length &&
      (mPs.zip normOolPs).all fun (a, b) =>
        canonQualEq (stripTopValueConst (resInCls a.ty)) (stripTopValueConst (resInOol b.ty))
    if !matched && sigOk then
      if m.body.isSome && fdSub.body.isSome then
        throw s!"duplicate definition of template class method '{m.name}'"
      matched := true
      let mergedPs := (m.params.zip fdSub.params).map fun (op, fp) => {
        fp with
        name := fp.name.orElse (fun () => op.name)
        defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
      }
      let mergedM : MethodDecl := {
        m with
        retTy := fdSub.retTy, params := mergedPs, body := fdSub.body.orElse (fun () => m.body)
        isInline := true, isConst := m.isConst || fdSub.isConstMethod
        isConstexpr := m.isConstexpr || fdSub.isConstexpr
        pragmas := m.pragmas ++ fdSub.pragmas
      }
      let useScope := if fdSub.body.isSome then (omDefNs, omDefUsings) else (mNs, mU)
      nextMs := nextMs ++ [(mergedM, useScope.1, useScope.2)]
    else
      nextMs := nextMs ++ [(m, mNs, mU)]
  if !matched then
    let added : MethodDecl := {
      name := fdSub.name, retTy := fdSub.retTy, params := fdSub.params, body := fdSub.body
      access := .public_, isConst := fdSub.isConstMethod, isStatic := fdSub.isStatic
      isInline := true, isConstexpr := fdSub.isConstexpr, pragmas := fdSub.pragmas
    }
    nextMs := nextMs ++ [(added, omDefNs, omDefUsings)]
  pure nextMs

/-- Merge an out-of-line method definition `fdSub` into a class method list using pre-normalized
parameter signatures for exact overload + `const` matching. -/
def mergeOolMethodNormalized (resInCls resInOol : QualType → QualType)
    (normClsMs : List (MethodDecl × List ParamDecl)) (fdSub : FnDecl)
    (normOolPs : List ParamDecl) : Except String (List MethodDecl) := do
  let mut matched := false
  let mut nextMs : List MethodDecl := []
  for (m, mPs) in normClsMs do
    let sigOk := m.name == fdSub.name && m.isConst == fdSub.isConstMethod &&
      mPs.length == normOolPs.length &&
      (mPs.zip normOolPs).all fun (a, b) =>
        canonQualEq (stripTopValueConst (resInCls a.ty)) (stripTopValueConst (resInOol b.ty))
    if !matched && sigOk then
      if m.body.isSome && fdSub.body.isSome then
        throw s!"duplicate definition of template class method '{m.name}'"
      matched := true
      let mergedPs := (m.params.zip fdSub.params).map fun (op, fp) => {
        fp with
        name := fp.name.orElse (fun () => op.name)
        defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
      }
      nextMs := nextMs ++ [{
        m with
        retTy := fdSub.retTy, params := mergedPs, body := fdSub.body.orElse (fun () => m.body)
        isInline := true, isConst := m.isConst || fdSub.isConstMethod
        isConstexpr := m.isConstexpr || fdSub.isConstexpr
        pragmas := m.pragmas ++ fdSub.pragmas
      }]
    else
      nextMs := nextMs ++ [m]
  if !matched then
    nextMs := nextMs ++ [{
      name := fdSub.name, retTy := fdSub.retTy, params := fdSub.params, body := fdSub.body
      access := .public_, isConst := fdSub.isConstMethod, isStatic := fdSub.isStatic
      isInline := true, isConstexpr := fdSub.isConstexpr, pragmas := fdSub.pragmas
    }]
  pure nextMs

public def mkClassMiniEnv (defNs : List String) (localName : String) (isUnion : Bool)
    (clsCanon : String) (fields : List CppFieldDecl)
    (isConstThis : Bool) (params : List ParamDecl) (isStatic : Bool := false) :
    MiniTypeEnv := Id.run do
  let (fp, fg) := instFullPath defNs localName
  let mut locs : Std.HashMap String QualType := {}
  if !isStatic then
    let thisInner : QualType := {
      ty := if isUnion then .unionTag fp fg else .structTag fp fg
      isConst := isConstThis
    }
    locs := locs.insert "this" (QualType.plain (.ptr thisInner))
    for f in fields do
      if let some fnm := f.name then
        locs := locs.insert fnm { f.ty with isConst := isConstThis || f.ty.isConst }
  for p in params do
    if let some pnm := p.name then locs := locs.insert pnm p.ty
  return { locals := locs, enclosingClass? := some clsCanon, memBacked := mkMemBackedSet params }

public def mkOutOfLineMiniEnv (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (isStatic isConstThis : Bool) (params : List ParamDecl) : MiniTypeEnv :=
  let clsCanon? := resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false))
  match clsCanon? with
  | some clsCanon =>
    let cd? := lookupClassDeclAny? st clsCanon
    let cNs := st.concreteClassNs.getD clsCanon curNs
    let rawNm := cd?.map (·.name) |>.getD clsCanon
    let isU := cd?.map (·.isUnion) |>.getD false
    let flds := cd?.map (·.fields) |>.getD []
    mkClassMiniEnv cNs rawNm isU clsCanon flds isConstThis params isStatic
  | none =>
    {
      locals := params.foldl (fun m p =>
        match p.name with | some nm => m.insert nm p.ty | none => m) {}
      memBacked := mkMemBackedSet params
    }

/-- Effective `ScopeUsings` for an out-of-line concrete class member definition, including
inherited and class-local `typeAliases`. -/
partial def collectClassAliasMap (st : MonoState) (clsCanon : String) (fuel : Nat := 16) :
    Std.HashMap String QualType :=
  if fuel == 0 then {}
  else
    let baseMap := match lookupClassBaseCanon? st clsCanon with
      | some bc => collectClassAliasMap st bc (fuel - 1)
      | none => {}
    match lookupClassDeclAny? st clsCanon with
    | none => baseMap
    | some cd =>
      let m1 := cd.typeAliases.foldl (fun acc (a, t) => acc.insert a t) baseMap
      cd.nestedDecls.foldl (fun acc nd => match nd with
        | .typedefDecl a t => acc.insert a t
        | _ => acc) m1

public def inheritBaseClassUsings (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (baseCls? : Option (Bool × List String)) : ScopeUsings :=
  match baseCls? with
  | none => usings
  | some (bIsG, bPath) =>
    match resolveClassNameCanon? st curNs usings (QualType.plain (.named bPath bIsG)) with
    | none => usings
    | some bc =>
      let bm := collectClassAliasMap st bc
      let merged := bm.toList.foldl (fun acc (k, v) => acc.insert k v) usings.typeAliases
      { usings with typeAliases := merged }

public def outOfLineClassUsings (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : ScopeUsings :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon =>
    let am := collectClassAliasMap st clsCanon
    let merged := am.toList.foldl (fun acc (k, v) => acc.insert k v) usings.typeAliases
    { usings with typeAliases := merged }
  | none => usings

public partial def collectClassFieldsInHierarchy (st : MonoState) (clsCanon : String)
    (fuel : Nat := 16) : List CppFieldDecl :=
  if fuel == 0 then []
  else
    let baseFlds := match lookupClassBaseCanon? st clsCanon with
      | some bc => collectClassFieldsInHierarchy st bc (fuel - 1)
      | none => []
    match lookupClassDeclAny? st clsCanon with
    | some cd => baseFlds ++ cd.fields
    | none => baseFlds

partial def classConstLocsOfCanon (st : MonoState) (clsCanon : String)
    (fuel : Nat := 16) : Std.HashMap String (QualType × Int) :=
  if fuel == 0 then {}
  else
    let baseLocs := match lookupClassBaseCanon? st clsCanon with
      | some bc => classConstLocsOfCanon st bc (fuel - 1)
      | none => {}
    match lookupClassDeclAny? st clsCanon with
    | none => baseLocs
    | some cd =>
      let cNs := st.concreteClassNs.getD clsCanon []
      let cU := st.classDefUsings.getD clsCanon (activeUsingsAt st cNs)
      let sc := st.toConstEvalScope cNs cU
      cd.consts.foldl (fun m c =>
        let rty := resolveTypeInMono st cNs cU c.ty
        match evalConstIntWithScopeTypedLocals sc cNs m 1024 c.init with
        | .ok v =>
          let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase rty v
            (some (sc.lookupEnumBaseAt none))
          m.insert c.name (rty, nv)
        | .error _ => m) baseLocs

public def classPruneScopeOfCanon (st : MonoState) (clsCanon : String) : PruneScope :=
  let base := PruneScope.ofConstLocs (classConstLocsOfCanon st clsCanon)
  base.shadowFields (collectClassFieldsInHierarchy st clsCanon)

/-- Build initial `PruneScope` inheriting base-class `static constexpr`s and fields (`P1-13`). -/
public def inheritBaseClassPruneScope (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (baseCls? : Option (Bool × List String)) : PruneScope :=
  match baseCls? with
  | none => {}
  | some (bIsG, bPath) =>
    match resolveClassNameCanon? st curNs usings (QualType.plain (.named bPath bIsG)) with
    | some bc => classPruneScopeOfCanon st bc
    | none => {}

def classConstLocsAt (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : Std.HashMap String (QualType × Int) :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon => classConstLocsOfCanon st clsCanon
  | none => {}

public def classPruneScopeAt (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : PruneScope :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon => classPruneScopeOfCanon st clsCanon
  | none => {}

def eraseParamsFromConstLocs (locs : Std.HashMap String (QualType × Int))
    (ps : List ParamDecl) : Std.HashMap String (QualType × Int) :=
  ps.foldl (fun m p => match p.name with | some nm => m.erase nm | none => m) locs

def eraseFieldsFromConstLocs (locs : Std.HashMap String (QualType × Int))
    (flds : List CppFieldDecl) : Std.HashMap String (QualType × Int) :=
  flds.foldl (fun m f => match f.name with | some nm => m.erase nm | none => m) locs

def miniEnvOfConstLocs (locs : Std.HashMap String (QualType × Int))
    (encCls? : Option String := none) : MiniTypeEnv :=
  {
    locals := locs.toList.foldl (fun m (k, (qt, _)) => m.insert k qt) {}
    enclosingClass? := encCls?
  }

public def recordClassConstInState (defNs : List String) (localName canonName cName : String)
    (evalTy : QualType) (nv : Int) : MonoM Unit := do
  let qk := String.intercalate "::" (defNs ++ [localName, cName])
  modify fun s =>
    let c0 := s.constEnv.consts.insert qk nv
      |>.insert s!"{canonName}::{cName}" nv |>.insert s!"{canonName}__{cName}" nv
    let ct0 := s.constEnv.constTys.insert qk evalTy
      |>.insert s!"{canonName}::{cName}" evalTy |>.insert s!"{canonName}__{cName}" evalTy
    let c1 := if defNs.isEmpty then c0.insert s!"{localName}::{cName}" nv else c0
    let ct1 := if defNs.isEmpty then ct0.insert s!"{localName}::{cName}" evalTy else ct0
    { s with constEnv := { s.constEnv with consts := c1, constTys := ct1 } }

public def recordTopConstexprInState (curNs : List String) (name : String) (evalTy : QualType)
    (nv : Int) : MonoM Unit := do
  let canon := manglePath (curNs ++ [name])
  let qual := String.intercalate "::" (curNs ++ [name])
  modify fun s =>
    let c0 := s.constEnv.consts.insert canon nv |>.insert qual nv
    let ct0 := s.constEnv.constTys.insert canon evalTy |>.insert qual evalTy
    let c1 := if curNs.isEmpty then c0.insert name nv else c0
    let ct1 := if curNs.isEmpty then ct0.insert name evalTy else ct0
    {
      s with
      nsConstVars := insertNsMap s.nsConstVars (manglePath curNs) name evalTy
      constEnv := { s.constEnv with consts := c1, constTys := ct1 }
    }

public def recordConstTableTyInState (curNs : List String) (name : String) (tblTy : QualType) :
    MonoM Unit := do
  let canon := manglePath (curNs ++ [name])
  let qual := String.intercalate "::" (curNs ++ [name])
  modify fun s =>
    let ct0 := s.constEnv.constTys.insert canon tblTy |>.insert qual tblTy
    let ct1 := if curNs.isEmpty then ct0.insert name tblTy else ct0
    {
      s with
      nsConstVars := insertNsMap s.nsConstVars (manglePath curNs) name tblTy
      constEnv := { s.constEnv with constTys := ct1 }
    }

/-- Record evaluated enum items, enum base type, scoped-enum tag, and user-name guard onto fresh
state (`P0-3`, `P0-4`, `P1-2`, `P1-6`). -/
public def recordEnumDeltasInState (curNs : List String) (ed : EnumClassDecl) (evalBaseTy
    : QualType)
    (itemTy : QualType) (resolvedItems : List (String × Int))
    (recordNsEnumAndUser : Bool) : MonoM Unit := do
  let nsKey := manglePath curNs
  let mut constDeltas : List (String × Int) := []
  let mut constTyDeltas : List (String × QualType) := []
  let mut nsCvDeltas : List (String × QualType) := []
  for (itNm, nv) in resolvedItems do
    if !ed.isScoped then
      let uQual := String.intercalate "::" (curNs ++ [itNm])
      let uMang := manglePath (curNs ++ [itNm])
      nsCvDeltas := nsCvDeltas ++ [(itNm, itemTy)]
      constDeltas := constDeltas ++ [(uQual, nv), (uMang, nv)]
      constTyDeltas := constTyDeltas ++ [(uQual, itemTy), (uMang, itemTy)]
      if curNs.isEmpty then
        constDeltas := constDeltas ++ [(itNm, nv)]
        constTyDeltas := constTyDeltas ++ [(itNm, itemTy)]
    if let some enm := ed.name then
      let qk := String.intercalate "::" (curNs ++ [enm, itNm])
      let mk := manglePath (curNs ++ [enm, itNm])
      constDeltas := constDeltas ++ [(qk, nv), (mk, nv)]
      constTyDeltas := constTyDeltas ++ [(qk, itemTy), (mk, itemTy)]
      if curNs.isEmpty then
        constDeltas := constDeltas ++ [(s!"{enm}::{itNm}", nv)]
        constTyDeltas := constTyDeltas ++ [(s!"{enm}::{itNm}", itemTy)]
  modify fun s =>
    let consts' := constDeltas.foldl (fun m (k, v) => m.insert k v) s.constEnv.consts
    let constTys' := constTyDeltas.foldl (fun m (k, t) => m.insert k t) s.constEnv.constTys
    let nsCV' := nsCvDeltas.foldl (fun m (k, t) => insertNsMap m nsKey k t) s.nsConstVars
    let ce1 := { s.constEnv with consts := consts', constTys := constTys' }
    match ed.name with
    | some enm =>
      let ec := manglePath (curNs ++ [enm])
      let qEnm := String.intercalate "::" (curNs ++ [enm])
      let eb0 := ce1.enumBases.insert ec evalBaseTy |>.insert qEnm evalBaseTy
      let eb1 := if curNs.isEmpty then eb0.insert enm evalBaseTy else eb0
      let se1 :=
        if ed.isScoped then
          let se0 := ce1.scopedEnums.insert ec |>.insert qEnm
          if curNs.isEmpty then se0.insert enm else se0
        else ce1.scopedEnums
      {
        s with
        nsConstVars := nsCV'
        nsEnums := if recordNsEnumAndUser then insertNsMap s.nsEnums nsKey enm ec else s.nsEnums
        concreteEnumPath := if recordNsEnumAndUser then s.concreteEnumPath.insert ec (curNs, enm)
          else s.concreteEnumPath
        mangleReg := if recordNsEnumAndUser then s.mangleReg.recordUserName ec else s.mangleReg
        constEnv := { ce1 with enumBases := eb1, scopedEnums := se1 }
      }
    | none => { s with nsConstVars := nsCV', constEnv := ce1 }

public def structBindMiniEnv (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (mEnv : MiniTypeEnv) (isC isR : Bool) (vars : List StructBindVar) (init' : CppExpr) :
    MiniTypeEnv := Id.run do
  let elemTys? : Option (List QualType) :=
    (inferMiniExprTy st curNs usings mEnv init').bind fun rt =>
      let rv := resolveTypeInMono st curNs usings rt.stripRef
      match rv.ty with
      | .tuple ts => if ts.length == vars.length then some ts else none
      | _ =>
        (resolveClassNameCanon? st curNs usings rv mEnv.enclosingClass?).bind fun cc =>
          (lookupClassDeclAny? st cc).bind fun cd =>
            if cd.fields.length == vars.length then some (cd.fields.map (·.ty)) else none
  let mut locs := mEnv.locals
  let mut mem := mEnv.memBacked
  for i in [:vars.length] do
    let v := vars[i]!
    if !v.isDiscard then
      match elemTys?.bind (·[i]?) with
      | some ety =>
        let inner := { ety.stripRef with isConst := isC || ety.stripRef.isConst }
        let bty := if isR then QualType.plain (.ref inner) else inner
        locs := locs.insert v.name bty
        mem := if isR then mem.insert v.name else mem.erase v.name
      | none =>
        locs := locs.erase v.name
        mem := mem.erase v.name
  return { mEnv with locals := locs, memBacked := mem }

public def lambdaBodyMiniEnv (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (mEnv : MiniTypeEnv) (caps' : List LambdaCapture) (ps' : List ParamDecl) :
    MiniTypeEnv := Id.run do
  let mut innerLocs := mEnv.locals
  for c in caps' do
    match c with
    | .initVal nm ie =>
      if let some it := inferMiniExprTy st curNs usings mEnv ie then
        innerLocs := innerLocs.insert nm it.stripRef
    | .initRef nm ie =>
      if let some it := inferMiniExprTy st curNs usings mEnv ie then
        innerLocs := innerLocs.insert nm (QualType.plain (.ref it.stripRef))
    | _ => pure ()
  for p in ps' do
    if let some pnm := p.name then innerLocs := innerLocs.insert pnm p.ty
  return { mEnv with locals := innerLocs }

/-- True iff `path`/`isG` denotes a known type in `(curNs, usings)` (and is not shadowed by a
local variable/parameter/const in `pScope`), used to disambiguate `sizeof(Inner)` parsed as
`.sizeofExpr (.var/.qualVar)`. -/
public def isUnshadowedTypePathInMono (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (pScope : PruneScope) (path : List String) (isG : Bool) : Bool :=
  let shadowedLocal := !isG && match path with
    | [nm] =>
      pScope.constLocs.contains nm || pScope.localTys.contains nm ||
        pScope.shadowedConsts.contains nm
    | _ => false
  if shadowedLocal then false
  else
    (!isG && match path with | [nm] => usings.typeAliases.contains nm | _ => false) ||
    (resolveClassNameCanon? st curNs usings (QualType.plain (.named path isG))).isSome ||
    (lookupInNsTable st.nsEnums st.nsUsings curNs usings path isG).isSome ||
    (lookupInNsTable st.nsAliases st.nsUsings curNs usings path isG).isSome

public def insertConstexprFnOverload (ce : ConstEvalEnv) (keys : List String)
    (ent : ConstEvalFn) : ConstEvalEnv := Id.run do
  let mut fns := ce.fns
  let mut fovs := ce.fnOverloads
  let sameSig (a b : ConstEvalFn) : Bool :=
    a.params.length == b.params.length &&
    (a.params.zip b.params).all fun (x, y) =>
      stripTopValueConst x.ty == stripTopValueConst y.ty
  for k in keys do
    fns := fns.insert k ent
    let prev := fovs.getD k []
    let next :=
      if prev.any (sameSig · ent) then
        prev.map fun old => if sameSig old ent then ent else old
      else prev ++ [ent]
    fovs := fovs.insert k next
  return { ce with fns, fnOverloads := fovs }

public def registerConstexprMethodInEnv (ce : ConstEvalEnv) (curNs : List String)
    (canonCls localCls : String) (md : MethodDecl) : ConstEvalEnv :=
  if md.isConstexpr && md.isStatic then
    match md.body with
    | some body =>
      let ent : ConstEvalFn := {
        name := md.name, curNs, retTy := md.retTy, params := md.params, body
      }
      let q := String.intercalate "::" (curNs ++ [localCls, md.name])
      let keys := [s!"{canonCls}__{md.name}", s!"{canonCls}::{md.name}", q] ++
        (if curNs.isEmpty then [s!"{localCls}::{md.name}"] else [])
      insertConstexprFnOverload ce keys ent
    | none => ce
  else ce

public def drainPending : MonoM (List CppDecl × List CppDecl) := do
  let st ← get
  let clsDecls := st.pendingClasses.map fun (ns, d) => wrapInNs ns d
  let fnDecls := st.pendingFns.map fun (ns, d) => wrapInNs ns d
  modify fun s => { s with pendingClasses := [], pendingFns := [] }
  pure (clsDecls, fnDecls)

public def wrapInScope (ns : List String) (inExternC : Bool) (d : CppDecl) : CppDecl :=
  let d1 := if inExternC then .externCDecl [d] else d
  wrapInNs ns d1

public partial def attachLateMemberMethods (st : MonoState) (extra : Std.HashMap String
    (List MethodDecl))
    (curNs : List String) (decls : List CppDecl) : List CppDecl :=
  if extra.isEmpty then decls
  else decls.map fun d =>
    match d with
    | .namespaceDecl p inner =>
      .namespaceDecl p (attachLateMemberMethods st extra (curNs ++ p) inner)
    | .externCDecl inner => .externCDecl (attachLateMemberMethods st extra curNs inner)
    | .classDecl cd =>
      if cd.isForwardDecl then d
      else
        let canon := manglePath (curNs ++ [cd.name])
        let nested' :=
          if cd.nestedDecls.isEmpty then cd.nestedDecls
          else attachLateMemberMethods st extra (curNs ++ [cd.name]) cd.nestedDecls
        let cd0 := if nested' == cd.nestedDecls then cd else { cd with nestedDecls := nested' }
        match extra.get? canon with
        | none => CppDecl.classDecl cd0
        | some ms =>
          let cU := st.classDefUsings.getD canon (activeUsingsAt st curNs)
          let rTy := resolveTypeInMono st curNs cU
          let merged := ms.foldl (fun acc m =>
            if acc.any (sameMethodSigWith rTy · m) then acc else acc ++ [m]) cd0.methods
          CppDecl.classDecl { cd0 with methods := merged }
    | other => other

/-- Selected implementation of a class template instantiation (explicit spec, partial spec,
or primary template). -/
public structure SelectedClassImpl where
  cd : ClassDecl
  defNs : List String
  defUsings : ScopeUsings
  substEnv : SubstEnv
  oolMethods : List OutOfLineTmplMethod
  oolCtors : List OutOfLineTmplCtor
  oolDtors : List OutOfLineTmplDtor
  oolAssigns : List OutOfLineTmplAssign
  oolOps : List OutOfLineTmplOp
  oolBindMode : Bool -- true => use `substEnv` directly for out-of-line defs (spec); false => args

public def buildOolSubstEnv (sel : SelectedClassImpl)
    (canonArgs : List CanonTemplateArg) (selfInfo : String × List String × Bool)
    (oolDefNs : List String) (oolDefUsings : ScopeUsings)
    (oolParams : List TemplateParam) (oolClsArgs : List TemplateArg) : MonoM SubstEnv := do
  let st ← get
  if !sel.oolBindMode then
    return buildSubstEnvFromArgs oolParams canonArgs (some selfInfo) st.constEnv
  if oolParams.isEmpty then
    return { sel.substEnv with constEnv := st.constEnv }
  let resolveTmpl (p : List String) (isG : Bool) : Option String :=
    lookupInNsTable st.nsClassTmpls st.nsUsings oolDefNs oolDefUsings p isG
  let expAlias := expandAliasAppInDeduce st oolDefNs oolDefUsings
  let qClsArgs := oolClsArgs.map
    (qualPatternArg st oolDefNs oolDefUsings (tparamNameSet oolParams))
  let sc := some (st.toConstEvalScope oolDefNs oolDefUsings)
  let binds ← MonadExcept.ofExcept (matchClassPartialSpec st.mangleReg.instOrigin resolveTmpl
    st.constEnv oolParams qClsArgs canonArgs expAlias sc)
  pure (buildSubstEnvFromBinds binds (some selfInfo) st.constEnv)

public def updateScopeUsings (u : ScopeUsings) (decl : UsingDecl) : ScopeUsings :=
  match decl with
  | .typeAlias alias tgt => { u with typeAliases := u.typeAliases.insert alias tgt }
  | .namespaceDirective path _ =>
    if u.usingNamespaces.contains path then u
    else { u with usingNamespaces := u.usingNamespaces ++ [path] }
  | .symbolImport path _ =>
    match path.getLast? with
    | some shortNm => {
        u with
        symbolImports := u.symbolImports.insert shortNm path
        localSymbolImports := u.localSymbolImports.insert shortNm path
      }
    | none => u

public def withPreNestedUsings (outerNs : List String) (usings : ScopeUsings)
    (nestedDecls : List CppDecl) : ScopeUsings :=
  nestedDecls.foldl (fun u nd =>
    match nd with
    | .classDecl subCd =>
      let (sfp, sfg) := instFullPath outerNs subCd.name
      let tag := if subCd.isUnion then CppType.unionTag sfp sfg else CppType.structTag sfp sfg
      { u with typeAliases := u.typeAliases.insert subCd.name (QualType.plain tag) }
    | .enumDecl ed =>
      match ed.name with
      | some enm =>
        let (efp, efg) := instFullPath outerNs enm
        { u with typeAliases := u.typeAliases.insert enm (QualType.plain (.enumTag efp efg)) }
      | none => u
    | _ => u) usings

public def rewriteBaseInitIfRenamed (oldShort newShort : String) (flds : List CppFieldDecl)
    (ctors : List CtorDecl) : List CtorDecl :=
  if oldShort == newShort || flds.any (·.name == some oldShort) then ctors
  else ctors.map fun c =>
    { c with inits := c.inits.map fun mi =>
        if mi.fieldName == oldShort then { mi with fieldName := newShort } else mi }

/-- Select the unique best template candidate from `viable` via Pareto conversion-rank
dominance followed by ISO C++ skolemized partial ordering (`isMoreSpecializedFn`). -/
public def pickUniqueBestTemplate {α : Type} (st : MonoState) (ambigMsg : String)
    (getDefNs : α → List String) (getDefUsings : α → ScopeUsings)
    (getTParams : α → List TemplateParam) (getFnParams : α → List ParamDecl)
    (viable : List (α × List CanonTemplateArg × List ConvRank)) :
    Except String (α × List CanonTemplateArg × List ConvRank) := do
  match viable with
  | [] => throw ambigMsg
  | [one] => pure one
  | _ =>
    let bestCands := viable.filter fun (_, _, rA) =>
      !viable.any fun (_, _, rB) => isBetterRankList rB rA
    match bestCands with
    | [] => throw ambigMsg
    | [one] => pure one
    | (_, _, r0) :: _ =>
      let sameRank := bestCands.all fun (_, _, r) =>
        isNoWorseRankList r r0 && isNoWorseRankList r0 r
      if !sameRank then throw ambigMsg
      let qualFnPs (defNs : List String) (defU : ScopeUsings)
          (tps : List TemplateParam) (ps : List ParamDecl) : List ParamDecl :=
        let tpSet := tparamNameSet tps
        ps.map fun p => { p with ty := qualifyPatternQualType st defNs defU tpSet p.ty }
      let indexed := bestCands.zipIdx
      let winners := indexed.filter fun ((cA, _, _), idxA) =>
        let scA := mkDeduceScope st (getDefNs cA) (getDefUsings cA)
        let psA := qualFnPs (getDefNs cA) (getDefUsings cA) (getTParams cA) (getFnParams cA)
        indexed.all fun ((cB, _, _), idxB) =>
          idxA == idxB ||
          let scB := mkDeduceScope st (getDefNs cB) (getDefUsings cB)
          let psB := qualFnPs (getDefNs cB) (getDefUsings cB) (getTParams cB) (getFnParams cB)
          isMoreSpecializedFn st.mangleReg.instOrigin st.constEnv
            scA (getTParams cA) psA scB (getTParams cB) psB
      match winners with
      | [(one, _)] => pure one
      | _ => throw ambigMsg

/-! ## Phase 1 Declaration Collectors -/

def attachOutOfLineToClass (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (tparams : List TemplateParam) (clsArgs : List TemplateArg)
    (attachPrimary : ClassTemplateDef → ClassTemplateDef)
    (attachSpec : ClassSpecDef → ClassSpecDef) : MonoM Unit := do
  let st ← get
  let some tmplCanon := lookupInNsTable st.nsClassTmpls st.nsUsings curNs usings qc false
    | throw s!"unknown class template '{String.intercalate "::" qc}' in out-of-line definition"
  let some td := st.classTmpls.get? tmplCanon
    | throw s!"internal error: missing class template '{tmplCanon}'"
  if tparams.isEmpty then
    let mut found := false
    let mut explicit' : List ClassSpecDef := []
    for es in td.explicitSpecs do
      if !es.cd.isForwardDecl &&
          phase1ExplicitArgsMatch st es.defNs es.defUsings es.specArgs curNs usings clsArgs then
        found := true
        explicit' := explicit' ++ [attachSpec es]
      else
        explicit' := explicit' ++ [es]
    if found then
      let td' := { td with explicitSpecs := explicit' }
      modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon td' }
      return ()
  let mut matchedPartial := false
  let mut partial' : List ClassSpecDef := []
  for ps in td.partialSpecs do
    if !ps.cd.isForwardDecl &&
        phase1PartialArgsMatch st ps.defNs ps.defUsings ps.params ps.specArgs
          curNs usings tparams clsArgs then
      matchedPartial := true
      partial' := partial' ++ [attachSpec ps]
    else
      partial' := partial' ++ [ps]
  if matchedPartial then
    modify fun s =>
      { s with classTmpls := s.classTmpls.insert tmplCanon { td with partialSpecs := partial' } }
    return ()
  if !hasAnyPackParam td.params &&
      (tparams.length != td.params.length || clsArgs.length != td.params.length) then
    throw (s!"out-of-line definition for '{tmplCanon}' template parameter count mismatch " ++
      s!"(expected {td.params.length})")
  modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon (attachPrimary td) }

def collectPhase1Enum (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (ed : EnumClassDecl) : MonoM Unit := do
  let st ← get
  let sc := st.toConstEvalScope curNs curUsings
  let rawBaseTy := ed.baseTy.getD (QualType.plain CppType.i32)
  let baseTy := resolveTypeInMono st curNs curUsings rawBaseTy
  let mut nextV? : Option Int := some 0
  let mut enumLocs : Std.HashMap String (QualType × Int) := {}
  let mut constDeltas : List (String × Int) := []
  let mut constTyDeltas : List (String × QualType) := []
  let mut nsCvDeltas : List (String × QualType) := []
  for it in ed.items do
    let v? : Option Int := match it.val with
      | some ve => (evalConstIntWithScopeTypedLocals sc curNs enumLocs 512 ve).toOption
      | none => nextV?
    if !ed.isScoped then
      let itemUnscopedTy : QualType := { baseTy with isConst := true }
      let uQual := String.intercalate "::" (curNs ++ [it.name])
      let uMang := manglePath (curNs ++ [it.name])
      nsCvDeltas := nsCvDeltas ++ [(it.name, itemUnscopedTy)]
      constTyDeltas := constTyDeltas ++ [(uQual, itemUnscopedTy), (uMang, itemUnscopedTy)]
      if curNs.isEmpty then constTyDeltas := constTyDeltas ++ [(it.name, itemUnscopedTy)]
    if let some enm := ed.name then
      let (ep, eg) := instFullPath curNs enm
      let qk := String.intercalate "::" (curNs ++ [enm, it.name])
      let mk := manglePath (curNs ++ [enm, it.name])
      let itemTy : QualType :=
        if ed.isScoped then QualType.mkConst (.enumTag ep eg)
        else { baseTy with isConst := true }
      constTyDeltas := constTyDeltas ++ [(qk, itemTy), (mk, itemTy)]
      if curNs.isEmpty then constTyDeltas := constTyDeltas ++ [(s!"{enm}::{it.name}", itemTy)]
    match v? with
    | none => nextV? := none
    | some v =>
      let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase baseTy v
        (some (sc.lookupEnumBaseAt none))
      nextV? := some (nv + 1)
      enumLocs := enumLocs.insert it.name (baseTy, nv)
      if !ed.isScoped then
        let uQual := String.intercalate "::" (curNs ++ [it.name])
        let uMang := manglePath (curNs ++ [it.name])
        constDeltas := constDeltas ++ [(uQual, nv), (uMang, nv)]
        if curNs.isEmpty then constDeltas := constDeltas ++ [(it.name, nv)]
      if let some enm := ed.name then
        let qk := String.intercalate "::" (curNs ++ [enm, it.name])
        let mk := manglePath (curNs ++ [enm, it.name])
        constDeltas := constDeltas ++ [(qk, nv), (mk, nv)]
        if curNs.isEmpty then constDeltas := constDeltas ++ [(s!"{enm}::{it.name}", nv)]
  modify fun s =>
    let consts' := constDeltas.foldl (fun m (k, v) => m.insert k v) s.constEnv.consts
    let constTys' := constTyDeltas.foldl (fun m (k, t) => m.insert k t) s.constEnv.constTys
    let nsCV' := nsCvDeltas.foldl (fun m (k, t) => insertNsMap m nsKey k t) s.nsConstVars
    let ce1 := { s.constEnv with consts := consts', constTys := constTys' }
    match ed.name with
    | some enm =>
      let canon := manglePath (curNs ++ [enm])
      let qEnm := String.intercalate "::" (curNs ++ [enm])
      let eb0 := ce1.enumBases.insert canon baseTy |>.insert qEnm baseTy
      let eb1 := if curNs.isEmpty then eb0.insert enm baseTy else eb0
      let se1 :=
        if ed.isScoped then
          let se0 := ce1.scopedEnums.insert canon |>.insert qEnm
          if curNs.isEmpty then se0.insert enm else se0
        else ce1.scopedEnums
      {
        s with
        nsConstVars := nsCV'
        nsEnums := insertNsMap s.nsEnums nsKey enm canon
        concreteEnumPath := s.concreteEnumPath.insert canon (curNs, enm)
        mangleReg := s.mangleReg.recordUserName canon
        constEnv := { ce1 with enumBases := eb1, scopedEnums := se1 }
      }
    | none => { s with nsConstVars := nsCV', constEnv := ce1 }

def collectPhase1Constexpr (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (cd : ConstexprDecl) : MonoM Unit := do
  let st ← get
  let sc := st.toConstEvalScope curNs curUsings
  let canon := manglePath (curNs ++ [cd.name])
  let qual := String.intercalate "::" (curNs ++ [cd.name])
  let qty := resolveTypeInMono st curNs curUsings
    (qualifyPatternQualType st curNs curUsings {} cd.ty)
  if let .ok v := evalConstIntWithScopeTypedLocals sc curNs {} 1024 cd.init then
    let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase qty v
      (some (sc.lookupEnumBaseAt none))
    modify fun s =>
      let c0 := s.constEnv.consts.insert canon nv |>.insert qual nv
      let ct0 := s.constEnv.constTys.insert canon qty |>.insert qual qty
      let c1 := if curNs.isEmpty then c0.insert cd.name nv else c0
      let ct1 := if curNs.isEmpty then ct0.insert cd.name qty else ct0
      {
        s with
        mangleReg := s.mangleReg.recordUserName canon
        nsConstVars := insertNsMap s.nsConstVars nsKey cd.name qty
        constEnv := { s.constEnv with consts := c1, constTys := ct1 }
      }

def collectPhase1ConstTable (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (td : CppConstTableDecl) : MonoM Unit := do
  let st ← get
  let sc := st.toConstEvalScope curNs curUsings
  let canon := manglePath (curNs ++ [td.name])
  let qual := String.intercalate "::" (curNs ++ [td.name])
  let elemTy := resolveTypeInMono st curNs curUsings
    (qualifyPatternQualType st curNs curUsings {} td.elemTy)
  let tblLen := match td.lenExpr with
    | some le =>
      match evalConstIntWithScopeTypedLocals sc curNs {} 1024 le with
      | .ok v => if v >= 0 then v.toNat else td.init.length
      | .error _ => td.init.length
    | none =>
      match td.strInit with
      | some s => s.utf8ByteSize + 1
      | none => td.init.length
  let tblTy := QualType.mkConst (.array { elemTy with isConst := true } (some tblLen))
  modify fun s =>
    let ct0 := s.constEnv.constTys.insert canon tblTy |>.insert qual tblTy
    let ct1 := if curNs.isEmpty then ct0.insert td.name tblTy else ct0
    {
      s with
      mangleReg := s.mangleReg.recordUserName canon
      nsConstVars := insertNsMap s.nsConstVars nsKey td.name tblTy
      constEnv := { s.constEnv with constTys := ct1 }
    }

partial def collectPhase1Class (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (cd : ClassDecl) : MonoM Unit := do
  let canon := manglePath (curNs ++ [cd.name])
  let st0 ← get
  if let some prevNs := st0.concreteClassNs.get? canon then
    let prevRaw := (lookupClassDeclAny? st0 canon).map (·.name) |>.getD cd.name
    if prevNs != curNs || prevRaw != cd.name then
      let p1 := String.intercalate "::" (prevNs ++ [prevRaw])
      let p2 := String.intercalate "::" (curNs ++ [cd.name])
      throw s!"C++0 class mangling collision at '{canon}': '{p1}' vs '{p2}'"
  let bSpec? := cd.baseClass.orElse fun () =>
    cd.bases.head?.map fun b => (b.isGlobal, b.basePath)
  let baseUsings := inheritBaseClassUsings st0 curNs curUsings bSpec?
  modify fun s => Id.run do
    let mut clsUsings := baseUsings
    for (anm, aty) in cd.typeAliases do
      let qA := qualifyPatternQualType s curNs clsUsings {} aty
      clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm qA }
    return {
      s with
      nsClasses := insertNsMap s.nsClasses nsKey cd.name canon
      concreteClasses := if cd.isForwardDecl then s.concreteClasses
        else s.concreteClasses.insert canon cd
      concreteClassNs := s.concreteClassNs.insert canon curNs
      classDefUsings := s.classDefUsings.insert canon clsUsings
      mangleReg := s.mangleReg.recordUserName canon
    }
  if !cd.isForwardDecl then
    let nestedNs := curNs ++ [cd.name]
    let nestedNsKey := manglePath nestedNs
    let stN ← get
    let nestedU := withPreNestedUsings nestedNs (stN.classDefUsings.getD canon baseUsings)
      cd.nestedDecls
    for nd in cd.nestedDecls do
      match nd with
      | .classDecl subCd => collectPhase1Class nestedNs nestedU nestedNsKey subCd
      | .enumDecl subEd => collectPhase1Enum nestedNs nestedU nestedNsKey subEd
      | _ => pure ()
    modify fun s => Id.run do
      let clsUsings := withPreNestedUsings nestedNs
        (s.classDefUsings.getD canon baseUsings) cd.nestedDecls
      let mut s1 := { s with classDefUsings := s.classDefUsings.insert canon clsUsings }
      s1 := s1.registerClassLayoutInMono curNs clsUsings canon cd
      let mut clsLocs : Std.HashMap String (QualType × Int) := {}
      let mut pScope : PruneScope := {}
      for c in cd.consts do
        let sc := pScope.toConstEvalScope s1 curNs clsUsings
        let cty := resolveTypeInMono s1 curNs clsUsings
          (qualifyPatternQualType s1 curNs clsUsings {} c.ty)
        match evalConstIntWithScopeTypedLocals sc curNs clsLocs 1024 c.init with
        | .ok v =>
          let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase cty v
            (some (sc.lookupEnumBaseAt none))
          clsLocs := clsLocs.insert c.name (cty, nv)
          pScope := pScope.addConst c.name cty nv
          let qk := String.intercalate "::" (curNs ++ [cd.name, c.name])
          let c0 := s1.constEnv.consts.insert qk nv
            |>.insert s!"{canon}::{c.name}" nv |>.insert s!"{canon}__{c.name}" nv
          let ct0 := s1.constEnv.constTys.insert qk cty
            |>.insert s!"{canon}::{c.name}" cty |>.insert s!"{canon}__{c.name}" cty
          let c1 := if curNs.isEmpty then c0.insert s!"{cd.name}::{c.name}" nv else c0
          let ct1 := if curNs.isEmpty then ct0.insert s!"{cd.name}::{c.name}" cty else ct0
          s1 := { s1 with constEnv := { s1.constEnv with consts := c1, constTys := ct1 } }
        | .error _ =>
          pScope := pScope.shadowVar c.name (some cty)
      let mut ce := s1.constEnv
      for md in cd.methods do
        ce := registerConstexprMethodInEnv ce curNs canon cd.name md
      s1 := { s1 with constEnv := ce }
      if !cd.templateMethods.isEmpty then
        let ents :=
          buildMemberTmplEntries canon curNs clsUsings cd.name clsLocs cd.templateMethods
        s1 := { s1 with classTmplMethods := s1.classTmplMethods.insert canon ents }
      return s1

def collectPhase1Fn (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (fd : FnDecl) : MonoM Unit := do
  let st ← get
  if fd.qualClass.isNone then
    let canon := if fd.isExternC then fd.name else manglePath (curNs ++ [fd.name])
    let prev := st.concreteFns.getD canon []
    modify fun s => Id.run do
      let mut ce := s.constEnv
      if fd.isConstexpr then
        if let some body := fd.body then
          let ent : ConstEvalFn := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
          }
          let q := String.intercalate "::" (curNs ++ [fd.name])
          let keys := [canon, q] ++ (if curNs.isEmpty || fd.isExternC then [fd.name] else [])
          ce := insertConstexprFnOverload ce keys ent
      return {
        s with
        nsFns := insertNsMap s.nsFns nsKey fd.name canon
        concreteFns := s.concreteFns.insert canon (prev ++ [fd])
        mangleReg := s.mangleReg.recordUserName canon
        constEnv := ce
      }
  else if fd.isConstexpr && fd.isStatic then
    if let some body := fd.body then
      if let some qc := fd.qualClass then
        let clsCanon? :=
          (lookupInNsTable st.nsClasses st.nsUsings curNs curUsings qc false).orElse fun () =>
            let m := manglePath qc
            if st.concreteClasses.contains m then some m else none
        if let some clsCanon := clsCanon? then
          let ent : ConstEvalFn := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
          }
          let cNs := st.concreteClassNs.getD clsCanon curNs
          let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
          let q := String.intercalate "::" (cNs ++ [rawNm, fd.name])
          let keys := [s!"{clsCanon}__{fd.name}", s!"{clsCanon}::{fd.name}", q]
          modify fun s => {
            s with constEnv := insertConstexprFnOverload s.constEnv keys ent
          }

def collectPhase1TemplateClass (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (tparams : List TemplateParam) (specArgs? : Option (List TemplateArg))
    (cd : ClassDecl) : MonoM Unit := do
  let st ← get
  let canon := String.intercalate "::" (curNs ++ [cd.name])
  if let some rawSpecArgs := specArgs? then
    let some primCanon :=
      (if st.classTmpls.contains canon then some canon
       else lookupInNsTable st.nsClassTmpls st.nsUsings curNs curUsings [cd.name] false)
      | throw s!"specialization of undeclared class template '{cd.name}'"
    let some td := st.classTmpls.get? primCanon
      | throw s!"internal error: missing primary class template '{primCanon}'"
    if tparams.isEmpty then
      let specDef : ClassSpecDef := {
        params := [], specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
      }
      let eqFn (es : ClassSpecDef) :=
        phase1ExplicitArgsMatch st es.defNs es.defUsings es.specArgs curNs curUsings rawSpecArgs
      let updatedSpecs :=
        if cd.isForwardDecl then
          if td.explicitSpecs.any eqFn then td.explicitSpecs else td.explicitSpecs ++ [specDef]
        else if td.explicitSpecs.any (fun es => es.cd.isForwardDecl && eqFn es) then
          Id.run do
            let mut replaced := false
            let mut out : List ClassSpecDef := []
            for es in td.explicitSpecs do
              if !replaced && es.cd.isForwardDecl && eqFn es then
                replaced := true
                out := out ++ [specDef]
              else
                out := out ++ [es]
            pure out
        else td.explicitSpecs ++ [specDef]
      modify fun s =>
        let td' := { td with explicitSpecs := updatedSpecs }
        { s with classTmpls := s.classTmpls.insert primCanon td' }
    else
      MonadExcept.ofExcept (validateTemplateParams cd.name tparams false false false)
      let specDef : ClassSpecDef := {
        params := tparams, specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
      }
      let eqFn (ps : ClassSpecDef) :=
        phase1PartialArgsMatch st ps.defNs ps.defUsings ps.params ps.specArgs
          curNs curUsings tparams rawSpecArgs
      let updatedSpecs :=
        if cd.isForwardDecl then
          if td.partialSpecs.any eqFn then td.partialSpecs else td.partialSpecs ++ [specDef]
        else if td.partialSpecs.any (fun ps => ps.cd.isForwardDecl && eqFn ps) then
          Id.run do
            let mut replaced := false
            let mut out : List ClassSpecDef := []
            for ps in td.partialSpecs do
              if !replaced && ps.cd.isForwardDecl && eqFn ps then
                replaced := true
                out := out ++ [specDef]
              else
                out := out ++ [ps]
            pure out
        else td.partialSpecs ++ [specDef]
      modify fun s =>
        let td' := { td with partialSpecs := updatedSpecs }
        { s with classTmpls := s.classTmpls.insert primCanon td' }
  else
    if tparams.isEmpty then
      throw s!"class template '{cd.name}' with empty 'template<>' requires specialization args"
    MonadExcept.ofExcept (validateTemplateParams cd.name tparams true true true)
    if let some prev := st.classTmpls.get? canon then
      if !prev.cd.isForwardDecl && !cd.isForwardDecl then
        throw s!"redefinition of class template '{canon}'"
      if cd.isForwardDecl then return ()
      let merged : ClassTemplateDef := {
        prev with params := tparams, cd, defUsings := curUsings
      }
      modify fun s => { s with classTmpls := s.classTmpls.insert canon merged }
    else
      let td : ClassTemplateDef := {
        canonPath := canon, rawName := cd.name, defNs := curNs, defUsings := curUsings
        params := tparams, cd
      }
      modify fun s => {
        s with
        classTmpls := s.classTmpls.insert canon td
        nsClassTmpls := insertNsMap s.nsClassTmpls nsKey cd.name canon
      }

def collectPhase1TemplateFn (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (tparams : List TemplateParam) (specArgs? : Option (List TemplateArg))
    (fd : FnDecl) : MonoM Unit := do
  let st ← get
  if let some qc := fd.qualClass then
    let clsArgs := specArgs?.getD []
    let oolEntry : OutOfLineTmplMethod := {
      params := tparams, clsArgs, fd, defNs := curNs, defUsings := curUsings
    }
    attachOutOfLineToClass curNs curUsings qc tparams clsArgs
      (fun td => { td with oolMethods := td.oolMethods ++ [oolEntry] })
      (fun sp => { sp with oolMethods := sp.oolMethods ++ [oolEntry] })
  else if tparams.isEmpty then
    let canon := String.intercalate "::" (curNs ++ [fd.name])
    let some primCanon :=
      (if st.fnTmpls.contains canon then some canon
       else lookupInNsTable st.nsFnTmpls st.nsUsings curNs curUsings [fd.name] false)
      | throw s!"explicit specialization of undeclared function template '{fd.name}'"
    let spec : FnSpecDef := {
      canonPath := primCanon, rawName := fd.name, defNs := curNs, defUsings := curUsings
      specArgs?, fd
    }
    let prev := st.fnSpecs.getD primCanon []
    modify fun s => { s with fnSpecs := s.fnSpecs.insert primCanon (prev ++ [spec]) }
  else if specArgs?.isSome then
    throw (s!"partial specialization of function template '{fd.name}' is forbidden in C++ " ++
      "(use function template overloading instead)")
  else
    MonadExcept.ofExcept (validateTemplateParams fd.name tparams false true true)
    let canon := String.intercalate "::" (curNs ++ [fd.name])
    let prev := st.fnTmpls.getD canon []
    let matchIdx? := prev.findIdx? fun old =>
      sameFnTmplSigIn st old.defNs old.defUsings old.params old.fd curNs curUsings tparams fd
    let updated ← match matchIdx? with
      | some idx =>
        let old := prev[idx]!
        if old.fd.body.isSome && fd.body.isSome then
          throw s!"redefinition of function template '{canon}'"
        else if fd.body.isSome then
          let merged : FnTemplateDef := {
            old with defNs := curNs, defUsings := curUsings, params := tparams, fd
          }
          pure (prev.set idx merged)
        else
          pure prev
      | none =>
        let ftd : FnTemplateDef := {
          canonPath := canon, rawName := fd.name, defNs := curNs, defUsings := curUsings
          params := tparams, fd, ovIdx := prev.length
        }
        pure (prev ++ [ftd])
    modify fun s => {
      s with
      fnTmpls := s.fnTmpls.insert canon updated
      nsFnTmpls := insertNsMap s.nsFnTmpls nsKey fd.name canon
    }

/-- Phase-1 top-level traversal: collect templates, specializations, aliases, enums, constexprs,
concrete classes/functions, and their definition-site scopes. -/
public partial def collectDeclsPhase1 (curNs : List String) (decls : List CppDecl) : MonoM Unit
    := do
  for d in decls do
    let nsKey := manglePath curNs
    let st ← get
    let curUsings := activeUsingsAt st curNs
    match d with
    | .namespaceDecl p inner => collectDeclsPhase1 (curNs ++ p) inner
    | .externCDecl inner => collectDeclsPhase1 curNs inner
    | .usingDecl u =>
      let prevU := st.nsUsings.getD nsKey {}
      match u with
      | .namespaceDirective path _ =>
        let u' := {
          prevU with
          usingNamespaces :=
            if prevU.usingNamespaces.contains path then prevU.usingNamespaces
            else prevU.usingNamespaces ++ [path]
        }
        modify fun s => { s with nsUsings := s.nsUsings.insert nsKey u' }
      | .symbolImport path _ =>
        if let some shortNm := path.getLast? then
          let u' := { prevU with symbolImports := prevU.symbolImports.insert shortNm path }
          modify fun s => { s with nsUsings := s.nsUsings.insert nsKey u' }
      | .typeAlias alias tgt =>
        let canon := manglePath (curNs ++ [alias])
        let qual := String.intercalate "::" (curNs ++ [alias])
        modify fun s =>
          let ta0 := s.constEnv.typeAliases.insert canon tgt |>.insert qual tgt
          let ta1 := if curNs.isEmpty then ta0.insert alias tgt else ta0
          {
            s with
            nsAliases := insertNsMap s.nsAliases nsKey alias (curNs, tgt)
            constEnv := { s.constEnv with typeAliases := ta1 }
          }
    | .typedefDecl alias tgt =>
      let canon := manglePath (curNs ++ [alias])
      let qual := String.intercalate "::" (curNs ++ [alias])
      modify fun s =>
        let ta0 := s.constEnv.typeAliases.insert canon tgt |>.insert qual tgt
        let ta1 := if curNs.isEmpty then ta0.insert alias tgt else ta0
        {
          s with
          nsAliases := insertNsMap s.nsAliases nsKey alias (curNs, tgt)
          constEnv := { s.constEnv with typeAliases := ta1 }
        }
    | .enumDecl ed => collectPhase1Enum curNs curUsings nsKey ed
    | .constexprDecl cd => collectPhase1Constexpr curNs curUsings nsKey cd
    | .constTable td => collectPhase1ConstTable curNs curUsings nsKey td
    | .classDecl cd => collectPhase1Class curNs curUsings nsKey cd
    | .fnDecl fd => collectPhase1Fn curNs curUsings nsKey fd
    | .templateClassDecl tparams specArgs? cd =>
      collectPhase1TemplateClass curNs curUsings nsKey tparams specArgs? cd
    | .templateAliasDecl tparams alias tgt =>
      if tparams.isEmpty then
        throw s!"alias template '{alias}' cannot have an empty template parameter list"
      MonadExcept.ofExcept (validateTemplateParams alias tparams true true true)
      let canon := String.intercalate "::" (curNs ++ [alias])
      let atd : AliasTemplateDef := {
        canonPath := canon, rawName := alias, defNs := curNs, defUsings := curUsings
        params := tparams, target := tgt
      }
      modify fun s => {
        s with
        aliasTmpls := s.aliasTmpls.insert canon atd
        nsAliasTmpls := insertNsMap s.nsAliasTmpls nsKey alias canon
      }
    | .templateFnDecl tparams specArgs? fd =>
      collectPhase1TemplateFn curNs curUsings nsKey tparams specArgs? fd
    | .templateOutOfLineCtor tparams qc clsArgs ctor =>
      let ent : OutOfLineTmplCtor := {
        params := tparams, clsArgs, ctor, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolCtors := td.oolCtors ++ [ent] })
        (fun sp => { sp with oolCtors := sp.oolCtors ++ [ent] })
    | .templateOutOfLineDtor tparams qc clsArgs dtor =>
      let ent : OutOfLineTmplDtor := {
        params := tparams, clsArgs, dtor, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolDtors := td.oolDtors ++ [ent] })
        (fun sp => { sp with oolDtors := sp.oolDtors ++ [ent] })
    | .templateOutOfLineAssignOp tparams qc clsArgs aop =>
      let ent : OutOfLineTmplAssign := {
        params := tparams, clsArgs, aop, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolAssigns := td.oolAssigns ++ [ent] })
        (fun sp => { sp with oolAssigns := sp.oolAssigns ++ [ent] })
    | .templateOperatorDecl tparams classArgs? od =>
      if let (some qc, some cArgs) := (od.qualClass, classArgs?) then
        let ent : OutOfLineTmplOp := {
          params := tparams, clsArgs := cArgs, od, defNs := curNs, defUsings := curUsings
        }
        attachOutOfLineToClass curNs curUsings qc tparams cArgs
          (fun td => { td with oolOps := td.oolOps ++ [ent] })
          (fun sp => { sp with oolOps := sp.oolOps ++ [ent] })
      else
        throw "free template operator overloads are not yet supported in C++0"
    | .templateExplicitInst _ _ _ _ => pure ()
    | _ => pure ()

end LeanQbe.T.Frontend.C0.Cpp
