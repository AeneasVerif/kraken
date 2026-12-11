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

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Out-of-Line, Class-Scope & Post-Pass Helpers -/

def hasAnyPackParam (params : List TemplateParam) : Bool :=
  params.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

def stripTopValueConst (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

def sameTmplParamKind : TemplateParam → TemplateParam → Bool
  | .typeParam _ _, .typeParam _ _ => true
  | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _ => stripTopValueConst t1 == stripTopValueConst t2
  | .typePackParam _, .typePackParam _ => true
  | .nonTypePackParam t1 _, .nonTypePackParam t2 _ => stripTopValueConst t1 == stripTopValueConst t2
  | _, _ => false

def sameRawFnTmplSig (ps1 ps2 : List TemplateParam) (fd1 fd2 : FnDecl) : Bool :=
  ps1.length == ps2.length &&
  (ps1.zip ps2).all (fun (a, b) => sameTmplParamKind a b) &&
  fd1.params.length == fd2.params.length &&
  (fd1.params.zip fd2.params).all fun (a, b) =>
    stripTopValueConst a.ty == stripTopValueConst b.ty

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

def sameMethodSigWith (resolveTy : QualType → QualType) (e m : MethodDecl) : Bool :=
  e.name == m.name && e.isConst == m.isConst &&
  e.params.length == m.params.length &&
  (e.params.zip m.params).all fun (a, b) =>
    canonQualEq (stripTopValueConst (resolveTy a.ty)) (stripTopValueConst (resolveTy b.ty))

def buildMemberTmplEntries (clsCanon : String) (defNs : List String)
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

def qualPatternArg (st : MonoState) (ns : List String) (u : ScopeUsings)
    (tpNames : Std.HashSet String) : TemplateArg → TemplateArg
  | .typeArg t => .typeArg (qualifyPatternQualType st ns u tpNames t)
  | .packExpandType t => .packExpandType (qualifyPatternQualType st ns u tpNames t)
  | other => other

def tparamNameSet (tps : List TemplateParam) : Std.HashSet String :=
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
    let resA := fun p isG => lookupInNsTable st.nsClassTmpls nsA uA p isG
    let resB := fun p isG => lookupInNsTable st.nsClassTmpls nsB uB p isG
    let expA := expandAliasAppInDeduce st nsA uA
    let expB := expandAliasAppInDeduce st nsB uB
    let scA := some (st.toConstEvalScope nsA uA)
    let scB := some (st.toConstEvalScope nsB uB)
    classSpecSubsumes st.mangleReg.instOrigin resA st.constEnv tpsA qA tpsB qB expA scA &&
    classSpecSubsumes st.mangleReg.instOrigin resB st.constEnv tpsB qB tpsA qA expB scB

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

def mkClassMiniEnv (defNs : List String) (localName : String) (isUnion : Bool)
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

def mkOutOfLineMiniEnv (st : MonoState) (curNs : List String) (usings : ScopeUsings)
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

def outOfLineClassUsings (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : ScopeUsings :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon =>
    let am := collectClassAliasMap st clsCanon
    let merged := am.toList.foldl (fun acc (k, v) => acc.insert k v) usings.typeAliases
    { usings with typeAliases := merged }
  | none => usings

private partial def classConstLocsOfCanon (st : MonoState) (clsCanon : String)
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
          m.insert c.name (rty, nv)
        | .error _ => m) baseLocs

def classConstLocsAt (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : Std.HashMap String (QualType × Int) :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon => classConstLocsOfCanon st clsCanon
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

def recordClassConstInState (defNs : List String) (localName canonName cName : String)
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

def registerConstexprMethodInEnv (ce : ConstEvalEnv) (curNs : List String)
    (canonCls localCls : String) (md : MethodDecl) : ConstEvalEnv :=
  if md.isConstexpr && md.isStatic then
    match md.body with
    | some body =>
      let ent : ConstEvalFn := {
        name := md.name, curNs, retTy := md.retTy, params := md.params, body
      }
      let q := String.intercalate "::" (curNs ++ [localCls, md.name])
      let fns0 := ce.fns.insert s!"{canonCls}__{md.name}" ent
        |>.insert s!"{canonCls}::{md.name}" ent
        |>.insert q ent
      let fns1 := if curNs.isEmpty then fns0.insert s!"{localCls}::{md.name}" ent else fns0
      { ce with fns := fns1 }
    | none => ce
  else ce

def drainPending : MonoM (List CppDecl × List CppDecl) := do
  let st ← get
  let clsDecls := st.pendingClasses.map fun (ns, d) => wrapInNs ns d
  let fnDecls := st.pendingFns.map fun (ns, d) => wrapInNs ns d
  modify fun s => { s with pendingClasses := [], pendingFns := [] }
  pure (clsDecls, fnDecls)

def wrapInScope (ns : List String) (inExternC : Bool) (d : CppDecl) : CppDecl :=
  let d1 := if inExternC then .externCDecl [d] else d
  wrapInNs ns d1

partial def attachLateMemberMethods (st : MonoState) (extra : Std.HashMap String (List MethodDecl))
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
structure SelectedClassImpl where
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

def buildOolSubstEnv (sel : SelectedClassImpl)
    (canonArgs : List CanonTemplateArg) (selfInfo : String × List String × Bool)
    (oolDefNs : List String) (oolDefUsings : ScopeUsings)
    (oolParams : List TemplateParam) (oolClsArgs : List TemplateArg) : MonoM SubstEnv := do
  let st ← get
  if !sel.oolBindMode then
    return buildSubstEnvFromArgs oolParams canonArgs (some selfInfo) st.constEnv
  if oolParams.isEmpty then
    return { sel.substEnv with constEnv := st.constEnv }
  let resolveTmpl (p : List String) (isG : Bool) : Option String :=
    lookupInNsTable st.nsClassTmpls oolDefNs oolDefUsings p isG
  let expAlias := expandAliasAppInDeduce st oolDefNs oolDefUsings
  let qClsArgs := oolClsArgs.map
    (qualPatternArg st oolDefNs oolDefUsings (tparamNameSet oolParams))
  let sc := some (st.toConstEvalScope oolDefNs oolDefUsings)
  let binds ← MonadExcept.ofExcept (matchClassPartialSpec st.mangleReg.instOrigin resolveTmpl
    st.constEnv oolParams qClsArgs canonArgs expAlias sc)
  pure (buildSubstEnvFromBinds binds (some selfInfo) st.constEnv)

def updateScopeUsings (u : ScopeUsings) (decl : UsingDecl) : ScopeUsings :=
  match decl with
  | .typeAlias alias tgt => { u with typeAliases := u.typeAliases.insert alias tgt }
  | .namespaceDirective path _ =>
    if u.usingNamespaces.contains path then u
    else { u with usingNamespaces := u.usingNamespaces ++ [path] }
  | .symbolImport path _ =>
    match path.getLast? with
    | some shortNm => { u with symbolImports := u.symbolImports.insert shortNm path }
    | none => u

def withPreNestedUsings (outerNs : List String) (usings : ScopeUsings)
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

def rewriteBaseInitIfRenamed (oldShort newShort : String) (flds : List CppFieldDecl)
    (ctors : List CtorDecl) : List CtorDecl :=
  if oldShort == newShort || flds.any (·.name == some oldShort) then ctors
  else ctors.map fun c =>
    { c with inits := c.inits.map fun mi =>
        if mi.fieldName == oldShort then { mi with fieldName := newShort } else mi }

/-- Select the unique best template candidate from `viable` via Pareto conversion-rank
dominance followed by ISO C++ skolemized partial ordering (`isMoreSpecializedFn`). -/
def pickUniqueBestTemplate {α : Type} (st : MonoState) (ambigMsg : String)
    (sameCand : α → α → Bool) (getDefNs : α → List String) (getDefUsings : α → ScopeUsings)
    (getTParams : α → List TemplateParam) (getFnParams : α → List ParamDecl)
    (viable : List (α × List CanonTemplateArg × List Nat)) :
    Except String (α × List CanonTemplateArg × List Nat) := do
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
      let sameRank := bestCands.all fun (_, _, r) => r == r0
      if !sameRank then throw ambigMsg
      let resolveTmpl (defNs : List String) (defU : ScopeUsings) (p : List String) (isG : Bool) :
          Option String :=
        lookupInNsTable st.nsClassTmpls defNs defU p isG
      let winners := bestCands.filter fun (cA, _, _) =>
        bestCands.all fun (cB, _, _) =>
          sameCand cA cB ||
          isMoreSpecializedFn st.mangleReg.instOrigin
            (resolveTmpl (getDefNs cA) (getDefUsings cA)) st.constEnv
            (getTParams cA) (getFnParams cA) (getTParams cB) (getFnParams cB)
            (expandAliasAppInDeduce st (getDefNs cA) (getDefUsings cA))
            (some (st.toConstEvalScope (getDefNs cA) (getDefUsings cA)))
      match winners with
      | [one] => pure one
      | _ => throw ambigMsg

/-! ## Phase 1 Declaration Collectors -/

def attachOutOfLineToClass (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (tparams : List TemplateParam) (clsArgs : List TemplateArg)
    (attachPrimary : ClassTemplateDef → ClassTemplateDef)
    (attachSpec : ClassSpecDef → ClassSpecDef) : MonoM Unit := do
  let st ← get
  let some tmplCanon := lookupInNsTable st.nsClassTmpls curNs usings qc false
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
  let mut nextV : Int := 0
  let mut enumLocs : Std.HashMap String (QualType × Int) := {}
  let mut consts := st.constEnv.consts
  let mut constTys := st.constEnv.constTys
  let mut nsCV := st.nsConstVars
  for it in ed.items do
    let v := match it.val with
      | some ve =>
        (evalConstIntWithScopeTypedLocals sc curNs enumLocs 512 ve).toOption.getD nextV
      | none => nextV
    let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase baseTy v
    nextV := nv + 1
    enumLocs := enumLocs.insert it.name (baseTy, nv)
    if !ed.isScoped then
      let itemUnscopedTy : QualType := { baseTy with isConst := true }
      let uQual := String.intercalate "::" (curNs ++ [it.name])
      let uMang := manglePath (curNs ++ [it.name])
      nsCV := insertNsMap nsCV nsKey it.name itemUnscopedTy
      consts := consts.insert uQual nv |>.insert uMang nv
      constTys := constTys.insert uQual itemUnscopedTy |>.insert uMang itemUnscopedTy
      if curNs.isEmpty then
        consts := consts.insert it.name nv
        constTys := constTys.insert it.name itemUnscopedTy
    if let some enm := ed.name then
      let (ep, eg) := instFullPath curNs enm
      let qk := String.intercalate "::" (curNs ++ [enm, it.name])
      let mk := manglePath (curNs ++ [enm, it.name])
      let itemTy : QualType :=
        if ed.isScoped then QualType.mkConst (.enumTag ep eg)
        else { baseTy with isConst := true }
      consts := consts.insert qk nv |>.insert mk nv
      constTys := constTys.insert qk itemTy |>.insert mk itemTy
      if curNs.isEmpty then
        consts := consts.insert s!"{enm}::{it.name}" nv
        constTys := constTys.insert s!"{enm}::{it.name}" itemTy
  modify fun s =>
    let ce1 := { s.constEnv with consts, constTys }
    match ed.name with
    | some enm =>
      let canon := manglePath (curNs ++ [enm])
      let qEnm := String.intercalate "::" (curNs ++ [enm])
      let eb0 := ce1.enumBases.insert canon baseTy |>.insert qEnm baseTy
      let eb1 := if curNs.isEmpty then eb0.insert enm baseTy else eb0
      {
        s with
        nsConstVars := nsCV
        nsEnums := insertNsMap s.nsEnums nsKey enm canon
        concreteEnumPath := s.concreteEnumPath.insert canon (curNs, enm)
        mangleReg := s.mangleReg.recordUserName canon
        constEnv := { ce1 with enumBases := eb1 }
      }
    | none => { s with nsConstVars := nsCV, constEnv := ce1 }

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

def collectPhase1Class (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (cd : ClassDecl) : MonoM Unit := do
  let canon := manglePath (curNs ++ [cd.name])
  let st0 ← get
  if let some prevNs := st0.concreteClassNs.get? canon then
    let prevRaw := (lookupClassDeclAny? st0 canon).map (·.name) |>.getD cd.name
    if prevNs != curNs || prevRaw != cd.name then
      let p1 := String.intercalate "::" (prevNs ++ [prevRaw])
      let p2 := String.intercalate "::" (curNs ++ [cd.name])
      throw s!"C++0 class mangling collision at '{canon}': '{p1}' vs '{p2}'"
  modify fun s => Id.run do
    let mut clsUsings := curUsings
    for (anm, aty) in cd.typeAliases do
      let qA := qualifyPatternQualType s curNs clsUsings {} aty
      clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm qA }
    let mut s1 := {
      s with
      nsClasses := insertNsMap s.nsClasses nsKey cd.name canon
      concreteClasses := if cd.isForwardDecl then s.concreteClasses
        else s.concreteClasses.insert canon cd
      concreteClassNs := s.concreteClassNs.insert canon curNs
      classDefUsings := s.classDefUsings.insert canon clsUsings
      mangleReg := s.mangleReg.recordUserName canon
    }
    if !cd.isForwardDecl then
      s1 := s1.registerClassLayoutInMono curNs clsUsings canon cd
      let mut clsLocs : Std.HashMap String (QualType × Int) := {}
      for c in cd.consts do
        let sc := s1.toConstEvalScope curNs clsUsings
        let cty := resolveTypeInMono s1 curNs clsUsings
          (qualifyPatternQualType s1 curNs clsUsings {} c.ty)
        if let .ok v := evalConstIntWithScopeTypedLocals sc curNs clsLocs 1024 c.init then
          let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase cty v
          clsLocs := clsLocs.insert c.name (cty, nv)
          let qk := String.intercalate "::" (curNs ++ [cd.name, c.name])
          let c0 := s1.constEnv.consts.insert qk nv
            |>.insert s!"{canon}::{c.name}" nv |>.insert s!"{canon}__{c.name}" nv
          let ct0 := s1.constEnv.constTys.insert qk cty
            |>.insert s!"{canon}::{c.name}" cty |>.insert s!"{canon}__{c.name}" cty
          let c1 := if curNs.isEmpty then c0.insert s!"{cd.name}::{c.name}" nv else c0
          let ct1 := if curNs.isEmpty then ct0.insert s!"{cd.name}::{c.name}" cty else ct0
          s1 := { s1 with constEnv := { s1.constEnv with consts := c1, constTys := ct1 } }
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
          let f0 := ce.fns.insert canon ent |>.insert q ent
          let f1 := if curNs.isEmpty || fd.isExternC then f0.insert fd.name ent else f0
          ce := { ce with fns := f1 }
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
          (lookupInNsTable st.nsClasses curNs curUsings qc false).orElse fun () =>
            let m := manglePath qc
            if st.concreteClasses.contains m then some m else none
        if let some clsCanon := clsCanon? then
          let ent : ConstEvalFn := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
          }
          let cNs := st.concreteClassNs.getD clsCanon curNs
          let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
          let q := String.intercalate "::" (cNs ++ [rawNm, fd.name])
          modify fun s => {
            s with
            constEnv := {
              s.constEnv with
              fns := s.constEnv.fns.insert s!"{clsCanon}__{fd.name}" ent
                |>.insert s!"{clsCanon}::{fd.name}" ent
                |>.insert q ent
            }
          }

def collectPhase1TemplateClass (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (tparams : List TemplateParam) (specArgs? : Option (List TemplateArg))
    (cd : ClassDecl) : MonoM Unit := do
  let st ← get
  let canon := String.intercalate "::" (curNs ++ [cd.name])
  if let some rawSpecArgs := specArgs? then
    let some primCanon :=
      (if st.classTmpls.contains canon then some canon
       else lookupInNsTable st.nsClassTmpls curNs curUsings [cd.name] false)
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
       else lookupInNsTable st.nsFnTmpls curNs curUsings [fd.name] false)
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
    let matchIdx? := prev.findIdx? fun old => sameRawFnTmplSig old.params tparams old.fd fd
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
partial def collectDeclsPhase1 (curNs : List String) (decls : List CppDecl) : MonoM Unit := do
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
