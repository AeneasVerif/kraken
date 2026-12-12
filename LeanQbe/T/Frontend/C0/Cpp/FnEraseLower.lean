/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.Obj.VTable
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Type-Erased Capturing Callbacks `cpp0::function_ref<Ret(Args...)>` (`Cpp.FnEraseLower`)

Pure (non-`meta`) implementation of `CPP-LAM-3` type-erased capturing callbacks backed by
`CallTable` + an erased `void *` environment pointer:
* **Pass 1b.6 (`prepareFnRefTypes`)**: synthesizes deduplicated 2-field SROA structs
  `__cpp0_fnref_<sigKey>` (`void * __env`, `u32 __fn_idx`) with default + pair constructors,
  bodyless static marker `__fnref_sig`, and `explicit operator bool() const`, and rewrites all
  `isFnRefType?` occurrences and `function_ref` constructor forms across `unit` and `SymbolTable`.
* **Pass 3 (`fnEraseHooks`)**: resolves `function_ref` constructor sentinels, indirect invocations
  `r(args...)` / `(expr)(args...)` / `obj.r(args...)`, `== nullptr` / `!= nullptr`, `!r`, and
  boolean context conversions.
* **Pass 3.5b (`resolveFnRefTables`)**: enforces the 6-GPR (including `void * __env`) and 7-ret
  ABI ceilings, synthesizes non-inline `static` forwarding thunks + `PendingVTable`s, hoists
  temporary callables with full-expression RAII scope blocks, and strips marker methods.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pass 1b.6: `prepareFnRefTypes` -/

private structure FnRefPrepState : Type where
  synOrder : List ClassDecl := []
  seenCls : Std.HashSet String := {}
  stubInfos : Std.HashMap String ClassInfo := {}
  nsClassEntries : List String := []

private abbrev FnRefPrepM := StateT FnRefPrepState (Except String)

private def voidPtrQualTy : QualType :=
  QualType.plain (.ptr (QualType.plain .void))

private def ensureFnRefClass (realFnPtr : Bool) (retTy : QualType)
    (paramTys : List QualType) : FnRefPrepM String := do
  let nRet := normFnPtrRetTy retTy
  let nPs := paramTys.map normFnPtrParamTy
  let sigKey := fnPtrSigKey nRet nPs
  let clsNm := s!"{fnRefClsPrefix}{sigKey}"
  let st ← get
  if st.seenCls.contains clsNm then
    return clsNm
  let fnIdxTy : QualType :=
    if realFnPtr then QualType.plain (.fnPtr nRet (voidPtrQualTy :: nPs))
    else QualType.plain CppType.u32
  let fnIdxC0Ty : C0Type :=
    if realFnPtr then .fnPtr .void [.ptr .void] else C0Type.u32
  let fnNullE : CppExpr :=
    if realFnPtr then .nullptr else .intLit 0 .u true
  let namedPs : List ParamDecl := nPs.zipIdx.map fun (pt, k) =>
    { ty := pt, name := some s!"__fp_{k}" }
  let c0Fields : List FieldDecl := [
    { name := some "__env", ty := .ptr .void },
    { name := some "__fn_idx", ty := fnIdxC0Ty }
  ]
  let lay ← MonadExcept.ofExcept (layoutAggregate {} false c0Fields)
  let cd : ClassDecl := {
    name := clsNm
    isClass := false
    fields := [
      { name := some "__env", ty := voidPtrQualTy },
      { name := some "__fn_idx", ty := fnIdxTy }
    ]
    ctors := [
      {
        className := clsNm
        params := [
          { ty := voidPtrQualTy, name := some "__e", defaultVal := some .nullptr },
          { ty := fnIdxTy, name := some "__i", defaultVal := some fnNullE }
        ]
        inits := [
          { fieldName := "__env", args := [.var "__e"] },
          { fieldName := "__fn_idx", args := [.var "__i"] }
        ]
        body := some []
        isInline := true
      }
    ]
    methods := [{
      name := fnRefSigMethName
      retTy := nRet
      params := namedPs
      body := none
      isStatic := true
      isInline := false
    }]
    operators := [{
      op := .convBool
      retTy := QualType.plain .bool
      params := []
      body := some [.retStmt [.binary .ne (.arrow .thisExpr "__fn_idx") fnNullE]]
      isConst := true
      isInline := true
      isExplicit := true
    }]
  }
  let sigMethInfo : MethodInfo := {
    mangledName := s!"{clsNm}__{fnRefSigMethName}"
    className := clsNm
    methodName := fnRefSigMethName
    retTy := nRet
    params := namedPs
    isStatic := true
    isInline := false
    hasBody := false
  }
  let ciStub : ClassInfo := {
    canonName := clsNm
    nsPath := []
    rawName := clsNm
    isClass := false
    kind := .sroa [("__env", voidPtrQualTy), ("__fn_idx", fnIdxTy)]
    sizeBytes := lay.size
    alignBytes := lay.align
    fieldLocs := lay.fields
    fields := [
      { name := "__env", ty := voidPtrQualTy },
      { name := "__fn_idx", ty := fnIdxTy }
    ]
    methods := ({} : Std.HashMap String (List MethodInfo)).insert fnRefSigMethName [sigMethInfo]
  }
  set ({
    synOrder := st.synOrder ++ [cd]
    seenCls := st.seenCls.insert clsNm
    stubInfos := st.stubInfos.insert clsNm ciStub
    nsClassEntries := st.nsClassEntries ++ [clsNm]
  } : FnRefPrepState)
  pure clsNm

private def applyUsingForPrep (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (u : UsingDecl) (rwQual : ScopeUsings → QualType → FnRefPrepM QualType) :
    FnRefPrepM (UsingDecl × ScopeUsings) := do
  match u with
  | .namespaceDirective path isG =>
    let tgt :=
      if isG then path
      else
        let cand? := (enclosingNsPrefixes curNs).findSome? fun pfx =>
          let full := pfx ++ path
          let k := manglePath full
          if sym.nsFns.contains k || sym.nsTypes.contains k ||
             sym.nsClasses.contains k || sym.nsEnums.contains k ||
             sym.nsConsts.contains k then some full
          else none
        cand?.getD path
    let nsL := if curU.usingNamespaces.contains tgt then curU.usingNamespaces
      else curU.usingNamespaces ++ [tgt]
    pure (u, { curU with usingNamespaces := nsL })
  | .symbolImport path isG =>
    match path.getLast? with
    | some shortNm =>
      let full := resolveSymbolImportPath sym curNs path isG
      pure (u, {
        curU with
        symbolImports := curU.symbolImports.insert shortNm full
        localSymbolImports := curU.localSymbolImports.insert shortNm full
      })
    | none => pure (u, curU)
  | .typeAlias alias tgt =>
    let tgt' ← rwQual curU tgt
    let rty := (resolveTypeInScope sym curNs curU tgt').toOption.getD tgt'
    pure (.typeAlias alias tgt', { curU with typeAliases := curU.typeAliases.insert alias rty })

private partial def prepRewriteQual (sym : SymbolTable) (curNs : List String)
    (curU : ScopeUsings) (qt : QualType) : FnRefPrepM QualType := do
  match isFnRefType? qt with
  | some (retTy, paramTys) =>
    let rRet := (resolveTypeInScope sym curNs curU retTy).toOption.getD retTy
    let rPs := paramTys.map fun pt => (resolveTypeInScope sym curNs curU pt).toOption.getD pt
    let ret' ← prepRewriteQual sym curNs curU rRet
    let ps' ← rPs.mapM (prepRewriteQual sym curNs curU)
    let clsNm ← ensureFnRefClass sym.realFnPtr ret' ps'
    pure { ty := .structTag [clsNm] false, isConst := qt.isConst }
  | none =>
    if qt.ty matches .named _ _ then
      if let .ok rqt := resolveTypeInScope sym curNs curU qt then
        if let some (retTy, paramTys) := isFnRefType? rqt then
          let ret' ← prepRewriteQual sym curNs curU retTy
          let ps' ← paramTys.mapM (prepRewriteQual sym curNs curU)
          let clsNm ← ensureFnRefClass sym.realFnPtr ret' ps'
          return { ty := .structTag [clsNm] false, isConst := qt.isConst || rqt.isConst }
        match rqt.ty with
        | .structTag [clsNm] false | .named [clsNm] false =>
          if clsNm.startsWith fnRefClsPrefix then
            return { ty := .structTag [clsNm] false, isConst := qt.isConst || rqt.isConst }
        | _ => pure ()
    let ty' ← match qt.ty with
      | .ptr e => pure (.ptr (← prepRewriteQual sym curNs curU e))
      | .ref e => pure (.ref (← prepRewriteQual sym curNs curU e))
      | .rvalRef e => pure (.rvalRef (← prepRewriteQual sym curNs curU e))
      | .array e len? => pure (.array (← prepRewriteQual sym curNs curU e) len?)
      | .tuple ts => pure (.tuple (← ts.mapM (prepRewriteQual sym curNs curU)))
      | .optional e => pure (.optional (← prepRewriteQual sym curNs curU e))
      | .expected ok err =>
        pure (.expected (← prepRewriteQual sym curNs curU ok)
          (← prepRewriteQual sym curNs curU err))
      | .span e => pure (.span (← prepRewriteQual sym curNs curU e))
      | .uniquePtr e => pure (.uniquePtr (← prepRewriteQual sym curNs curU e))
      | .boringArray e => pure (.boringArray (← prepRewriteQual sym curNs curU e))
      | .inplaceVector e cap => pure (.inplaceVector (← prepRewriteQual sym curNs curU e) cap)
      | .fnPtr ret ps =>
        pure (.fnPtr (← prepRewriteQual sym curNs curU ret)
          (← ps.mapM (prepRewriteQual sym curNs curU)))
      | .anonAggregate isU fs =>
        let fs' ← fs.mapM fun f => do
          pure { f with ty := ← prepRewriteQual sym curNs curU f.ty }
        pure (.anonAggregate isU fs')
      | .arrayExpr e lenE => pure (.arrayExpr (← prepRewriteQual sym curNs curU e) lenE)
      | .inplaceVectorExpr e capE =>
        pure (.inplaceVectorExpr (← prepRewriteQual sym curNs curU e) capE)
      | other => pure other
    pure { qt with ty := ty' }

private def prepResolveFnRefCls? (sym : SymbolTable) (curNs : List String)
    (curU : ScopeUsings) (qt : QualType) : FnRefPrepM (Option String) := do
  if let some (retTy, paramTys) := isFnRefType? qt then
    let rRet := (resolveTypeInScope sym curNs curU retTy).toOption.getD retTy
    let rPs := paramTys.map fun pt => (resolveTypeInScope sym curNs curU pt).toOption.getD pt
    let ret' ← prepRewriteQual sym curNs curU rRet
    let ps' ← rPs.mapM (prepRewriteQual sym curNs curU)
    return some (← ensureFnRefClass sym.realFnPtr ret' ps')
  if qt.ty matches .named _ _ | .structTag _ _ then
    if let .ok rqt := resolveTypeInScope sym curNs curU qt then
      if let some (retTy, paramTys) := isFnRefType? rqt then
        let ret' ← prepRewriteQual sym curNs curU retTy
        let ps' ← paramTys.mapM (prepRewriteQual sym curNs curU)
        return some (← ensureFnRefClass sym.realFnPtr ret' ps')
      match rqt.ty with
      | .structTag [clsNm] false | .named [clsNm] false =>
        if clsNm.startsWith fnRefClsPrefix then
          return some clsNm
      | _ => pure ()
  pure none

mutual
  private partial def prepRewriteExpr (sym : SymbolTable) (curNs : List String)
      (curU : ScopeUsings) (e : CppExpr) : FnRefPrepM CppExpr := do
    match e with
    | .ctorCall ty args =>
      let args' ← args.mapM (prepRewriteExpr sym curNs curU)
      if let some clsNm ← prepResolveFnRefCls? sym curNs curU ty then
        match args' with
        | [arg] => pure (.call [mkFnRefCtorSentinel clsNm] true [arg])
        | [] => pure (.ctorCall (QualType.plain (.structTag [clsNm] false)) [])
        | _ => pure (.ctorCall { ty := .structTag [clsNm] false, isConst := ty.isConst } args')
      else
        pure (.ctorCall (← prepRewriteQual sym curNs curU ty) args')
    | other =>
      AstMap.mapExprTypesAndChildrenM (prepRewriteQual sym curNs curU)
        (prepRewriteExpr sym curNs curU) other

  private partial def prepRewriteLVal (sym : SymbolTable) (curNs : List String)
      (curU : ScopeUsings) (lv : CppLVal) : FnRefPrepM CppLVal :=
    AstMap.mapLValExprsM (prepRewriteExpr sym curNs curU) lv

  private partial def prepRewriteStmtList (sym : SymbolTable) (curNs : List String)
      (curU0 : ScopeUsings) (ss : List CppStmt) : FnRefPrepM (List CppStmt × ScopeUsings) := do
    let mut curU := curU0
    let mut out : List CppStmt := []
    for s in ss do
      let (s', nextU) ← prepRewriteStmt sym curNs curU s
      curU := nextU
      out := out ++ [s']
    pure (out, curU)

  private partial def prepRewriteStmt (sym : SymbolTable) (curNs : List String)
      (curU : ScopeUsings) (s : CppStmt) : FnRefPrepM (CppStmt × ScopeUsings) := do
    match s with
    | .block ss =>
      let (ss', _) ← prepRewriteStmtList sym curNs curU ss
      pure (.block ss', curU)
    | .ctorDecl ty nm args =>
      let args' ← args.mapM (prepRewriteExpr sym curNs curU)
      if let some clsNm ← prepResolveFnRefCls? sym curNs curU ty then
        let structQt : QualType := { ty := .structTag [clsNm] false, isConst := ty.isConst }
        match args' with
        | [arg] =>
          pure (.decl structQt nm (.expr (.call [mkFnRefCtorSentinel clsNm] true [arg])), curU)
        | [] => pure (.ctorDecl structQt nm [], curU)
        | _ => pure (.ctorDecl structQt nm args', curU)
      else
        pure (.ctorDecl (← prepRewriteQual sym curNs curU ty) nm args', curU)
    | .decl ty nm init =>
      let init' ← AstMap.mapInitValExprsM (prepRewriteExpr sym curNs curU) init
      if let some clsNm ← prepResolveFnRefCls? sym curNs curU ty then
        let structQt : QualType := { ty := .structTag [clsNm] false, isConst := ty.isConst }
        match init' with
        | .ctorArgs [arg] =>
          pure (.decl structQt nm (.expr (.call [mkFnRefCtorSentinel clsNm] true [arg])), curU)
        | _ => pure (.decl structQt nm init', curU)
      else
        pure (.decl (← prepRewriteQual sym curNs curU ty) nm init', curU)
    | .autoDecl ty nm init =>
      pure (.autoDecl (← prepRewriteQual sym curNs curU ty) nm
        (← prepRewriteExpr sym curNs curU init), curU)
    | .rangeFor ty nm r b =>
      let ty' ← prepRewriteQual sym curNs curU ty
      let r' ← prepRewriteExpr sym curNs curU r
      let (b', _) ← prepRewriteStmt sym curNs curU b
      pure (.rangeFor ty' nm r' b', curU)
    | .tryStmt ty nm e =>
      pure (.tryStmt (← prepRewriteQual sym curNs curU ty) nm
        (← prepRewriteExpr sym curNs curU e), curU)
    | .usingStmt u =>
      let (u', nextU) ← applyUsingForPrep sym curNs curU u (prepRewriteQual sym curNs)
      pure (.usingStmt u', nextU)
    | .callStmt tgts fn isG args =>
      let tgts' ← tgts.mapM fun
        | .decl dty nm => do pure (.decl (← prepRewriteQual sym curNs curU dty) nm)
        | .lval lv => do pure (.lval (← prepRewriteLVal sym curNs curU lv))
        | .discard => pure .discard
      pure (.callStmt tgts' fn isG (← args.mapM (prepRewriteExpr sym curNs curU)), curU)
    | .forStmt i? c? st? b =>
      let (i'?, fU) ← match i? with
        | some (.block ss) =>
          let (ss', u') ← prepRewriteStmtList sym curNs curU ss
          pure (some (.block ss'), u')
        | some i0 =>
          let (i', u') ← prepRewriteStmt sym curNs curU i0
          pure (some i', u')
        | none => pure (none, curU)
      let c'? ← c?.mapM (prepRewriteExpr sym curNs fU)
      let st'? ← st?.mapM fun stS => do pure (← prepRewriteStmt sym curNs fU stS).1
      let (b', _) ← prepRewriteStmt sym curNs fU b
      pure (.forStmt i'? c'? st'? b', curU)
    | .switchStmt scrut arms =>
      let scrut' ← prepRewriteExpr sym curNs curU scrut
      let arms' ← arms.mapM fun arm => do
        let vals' ← arm.vals.mapM (prepRewriteExpr sym curNs curU)
        let (body', _) ← prepRewriteStmtList sym curNs curU arm.body
        pure { arm with vals := vals', body := body' }
      pure (.switchStmt scrut' arms', curU)
    | .labelStmt lbl inner =>
      let (inner', nextU) ← prepRewriteStmt sym curNs curU inner
      pure (.labelStmt lbl inner', nextU)
    | other =>
      let s' ← AstMap.mapStmtChildrenM
        (prepRewriteExpr sym curNs curU)
        (prepRewriteLVal sym curNs curU)
        (fun st => do pure (← prepRewriteStmt sym curNs curU st).1) other
      pure (s', curU)
end

private def prepClassScope (sym : SymbolTable) (clsCanon : String) (fallbackNs : List String)
    (fallbackU : ScopeUsings) : List String × ScopeUsings :=
  match sym.classes.get? clsCanon with
  | some ci =>
    let u := (fallbackU.merge (sym.activeUsings ci.nsPath)).merge { typeAliases := ci.typeAliases }
    (ci.nsPath, u)
  | none => (fallbackNs, fallbackU)

private def prepRewriteParam (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (p : ParamDecl) : FnRefPrepM ParamDecl := do
  pure {
    p with
    ty := ← prepRewriteQual sym curNs curU p.ty
    defaultVal := ← p.defaultVal.mapM (prepRewriteExpr sym curNs curU)
  }

private def prepRewriteFnDecl (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (fd : FnDecl) : FnRefPrepM FnDecl := do
  let (fNs, fU) := match fd.qualClass with
    | some [clsCanon] => prepClassScope sym clsCanon curNs curU
    | _ =>
      let ns := sym.fnEnclosingNs.getD fd.name curNs
      let u := sym.fnScopeUsings.getD fd.name (curU.merge (sym.activeUsings ns))
      (ns, u)
  pure {
    fd with
    retTy := ← prepRewriteQual sym fNs fU fd.retTy
    params := ← fd.params.mapM (prepRewriteParam sym fNs fU)
    body := ← fd.body.mapM fun ss => do pure (← prepRewriteStmtList sym fNs fU ss).1
  }

private def prepRewriteCtorDecl (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (c : CtorDecl) : FnRefPrepM CtorDecl := do
  let ps' ← c.params.mapM (prepRewriteParam sym curNs curU)
  let ins' ← c.inits.mapM fun mi => do
    pure { mi with args := ← mi.args.mapM (prepRewriteExpr sym curNs curU) }
  let b' ← c.body.mapM fun ss => do pure (← prepRewriteStmtList sym curNs curU ss).1
  pure { c with params := ps', inits := ins', body := b' }

private def prepRewriteOpDecl (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (od : OperatorDecl) : FnRefPrepM OperatorDecl := do
  pure {
    od with
    retTy := ← prepRewriteQual sym curNs curU od.retTy
    params := ← od.params.mapM (prepRewriteParam sym curNs curU)
    body := ← od.body.mapM fun ss => do pure (← prepRewriteStmtList sym curNs curU ss).1
  }

private def prepRewriteAssignOpDecl (sym : SymbolTable) (curNs : List String) (curU : ScopeUsings)
    (aop : AssignOpDecl) : FnRefPrepM AssignOpDecl := do
  pure {
    aop with
    retTy := ← prepRewriteQual sym curNs curU aop.retTy
    param := ← prepRewriteParam sym curNs curU aop.param
    body := ← aop.body.mapM fun ss => do pure (← prepRewriteStmtList sym curNs curU ss).1
  }

mutual
  private partial def prepRewriteDeclList (sym : SymbolTable) (curNs : List String)
      (curU0 : ScopeUsings) (ds : List CppDecl) : FnRefPrepM (List CppDecl × ScopeUsings) := do
    let mut curU := curU0
    let mut out : List CppDecl := []
    for d in ds do
      let (d', nextU) ← prepRewriteDecl sym curNs curU d
      curU := nextU
      out := out ++ [d']
    pure (out, curU)

  private partial def prepRewriteDecl (sym : SymbolTable) (curNs : List String)
      (curU : ScopeUsings) (d : CppDecl) : FnRefPrepM (CppDecl × ScopeUsings) := do
    match d with
    | .namespaceDecl path inner =>
      let ns' := curNs ++ path
      let u' := curU.merge (sym.activeUsings ns')
      let (inner', _) ← prepRewriteDeclList sym ns' u' inner
      pure (.namespaceDecl path inner', curU)
    | .externCDecl inner =>
      let (inner', nextU) ← prepRewriteDeclList sym curNs curU inner
      pure (.externCDecl inner', nextU)
    | .usingDecl u =>
      let (u', nextU) ← applyUsingForPrep sym curNs curU u (prepRewriteQual sym curNs)
      pure (.usingDecl u', nextU)
    | .typedefDecl nm ty =>
      let ty' ← prepRewriteQual sym curNs curU ty
      let rty := (resolveTypeInScope sym curNs curU ty').toOption.getD ty'
      let nextU := { curU with typeAliases := curU.typeAliases.insert nm rty }
      pure (.typedefDecl nm ty', nextU)
    | .classDecl cd =>
      let (cNs, cU0) := prepClassScope sym cd.name curNs curU
      let mut cU := cU0
      let mut aliases' : List (String × QualType) := []
      for (anm, aty) in cd.typeAliases do
        let aty' ← prepRewriteQual sym cNs cU aty
        let rty := (resolveTypeInScope sym cNs cU aty').toOption.getD aty'
        cU := { cU with typeAliases := cU.typeAliases.insert anm rty }
        aliases' := aliases' ++ [(anm, aty')]
      let fields' ← cd.fields.mapM fun f => do
        pure { f with ty := ← prepRewriteQual sym cNs cU f.ty }
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← prepRewriteExpr sym cNs cU e)
      let ctors' ← cd.ctors.mapM (prepRewriteCtorDecl sym cNs cU)
      let dtor' ← cd.dtor.mapM fun dt => do
        pure { dt with body := ← dt.body.mapM fun ss => do
          pure (← prepRewriteStmtList sym cNs cU ss).1 }
      let methods' ← cd.methods.mapM fun m => do
        pure {
          m with
          retTy := ← prepRewriteQual sym cNs cU m.retTy
          params := ← m.params.mapM (prepRewriteParam sym cNs cU)
          body := ← m.body.mapM fun ss => do pure (← prepRewriteStmtList sym cNs cU ss).1
        }
      let aops' ← cd.assignOps.mapM (prepRewriteAssignOpDecl sym cNs cU)
      let ops' ← cd.operators.mapM (prepRewriteOpDecl sym cNs cU)
      let consts' ← cd.consts.mapM fun c => do
        pure {
          c with
          ty := ← prepRewriteQual sym cNs cU c.ty
          init := ← prepRewriteExpr sym cNs cU c.init
        }
      let (nested', _) ← prepRewriteDeclList sym cNs cU cd.nestedDecls
      let asserts' ← cd.staticAsserts.mapM fun (ce, msg) => do
        pure (← prepRewriteExpr sym cNs cU ce, msg)
      pure (.classDecl {
        cd with
        fields := fields', fieldDefaults := fDefs', ctors := ctors', dtor := dtor'
        methods := methods', assignOps := aops', operators := ops', consts := consts'
        typeAliases := aliases', nestedDecls := nested', staticAsserts := asserts'
      }, curU)
    | .enumDecl ed =>
      let bt' ← ed.baseTy.mapM (prepRewriteQual sym curNs curU)
      let items' ← ed.items.mapM fun it => do
        pure { it with val := ← it.val.mapM (prepRewriteExpr sym curNs curU) }
      pure (.enumDecl { ed with baseTy := bt', items := items' }, curU)
    | .constexprDecl cd =>
      pure (.constexprDecl {
        cd with
        ty := ← prepRewriteQual sym curNs curU cd.ty
        init := ← prepRewriteExpr sym curNs curU cd.init
      }, curU)
    | .fnDecl fd => pure (.fnDecl (← prepRewriteFnDecl sym curNs curU fd), curU)
    | .operatorDecl od => pure (.operatorDecl (← prepRewriteOpDecl sym curNs curU od), curU)
    | .outOfLineCtor qc c =>
      let (cNs, cU) := prepClassScope sym (qc.headD "") curNs curU
      pure (.outOfLineCtor qc (← prepRewriteCtorDecl sym cNs cU c), curU)
    | .outOfLineDtor qc dt =>
      let (cNs, cU) := prepClassScope sym (qc.headD "") curNs curU
      let b' ← dt.body.mapM fun ss => do pure (← prepRewriteStmtList sym cNs cU ss).1
      pure (.outOfLineDtor qc { dt with body := b' }, curU)
    | .outOfLineAssignOp qc aop =>
      let (cNs, cU) := prepClassScope sym (qc.headD "") curNs curU
      pure (.outOfLineAssignOp qc (← prepRewriteAssignOpDecl sym cNs cU aop), curU)
    | .constTable td =>
      pure (.constTable {
        td with
        elemTy := ← prepRewriteQual sym curNs curU td.elemTy
        lenExpr := ← td.lenExpr.mapM (prepRewriteExpr sym curNs curU)
        init := ← td.init.mapM (prepRewriteExpr sym curNs curU)
      }, curU)
    | .staticAssert c msg => pure (.staticAssert (← prepRewriteExpr sym curNs curU c) msg, curU)
    | other => pure (other, curU)
end

private def nsPathOfKey (nsKey : String) : List String :=
  if nsKey.isEmpty then [] else nsKey.splitOn "__"

private def prepRewriteScopeUsings (sym : SymbolTable) (curNs : List String)
    (curU : ScopeUsings) (u : ScopeUsings) : FnRefPrepM ScopeUsings := do
  let mut aliases' : Std.HashMap String QualType := {}
  for (k, t) in u.typeAliases.toList do
    aliases' := aliases'.insert k (← prepRewriteQual sym curNs curU t)
  pure { u with typeAliases := aliases' }

private def prepRewriteFnInfo (sym : SymbolTable) (fi : FnInfo) : FnRefPrepM FnInfo := do
  let fNs := sym.fnEnclosingNs.getD fi.mangledName fi.nsPath
  let fU := sym.fnScopeUsings.getD fi.mangledName (sym.activeUsings fNs)
  pure {
    fi with
    retTy := ← prepRewriteQual sym fNs fU fi.retTy
    params := ← fi.params.mapM (prepRewriteParam sym fNs fU)
  }

private def prepRewriteMethodInfo (sym : SymbolTable) (cNs : List String) (cU : ScopeUsings)
    (mi : MethodInfo) : FnRefPrepM MethodInfo := do
  pure {
    mi with
    retTy := ← prepRewriteQual sym cNs cU mi.retTy
    params := ← mi.params.mapM (prepRewriteParam sym cNs cU)
  }

private def prepRewriteClassInfo (sym : SymbolTable) (ci : ClassInfo) : FnRefPrepM ClassInfo := do
  let cNs := ci.nsPath
  let cU := (sym.activeUsings cNs).merge { typeAliases := ci.typeAliases }
  let kind' ← match ci.kind with
    | .sroa fs =>
      let fs' ← fs.mapM fun (nm, t) => do pure (nm, ← prepRewriteQual sym cNs cU t)
      pure (.sroa fs')
    | other => pure other
  let fields' ← ci.fields.mapM fun f => do
    pure { f with ty := ← prepRewriteQual sym cNs cU f.ty }
  let ctors' ← ci.ctors.mapM fun c => do
    pure { c with params := ← c.params.mapM (prepRewriteParam sym cNs cU) }
  let mut meths' : Std.HashMap String (List MethodInfo) := {}
  for (mNm, mis) in ci.methods.toList do
    meths' := meths'.insert mNm (← mis.mapM (prepRewriteMethodInfo sym cNs cU))
  let ops' ← ci.operators.mapM fun (op, mi) => do
    pure (op, ← prepRewriteMethodInfo sym cNs cU mi)
  let mut consts' : Std.HashMap String (QualType × Int) := {}
  for (k, (t, v)) in ci.consts.toList do
    consts' := consts'.insert k (← prepRewriteQual sym cNs cU t, v)
  let mut aliases' : Std.HashMap String QualType := {}
  for (k, t) in ci.typeAliases.toList do
    aliases' := aliases'.insert k (← prepRewriteQual sym cNs cU t)
  pure {
    ci with
    kind := kind', fields := fields', ctors := ctors'
    methods := meths', operators := ops', consts := consts', typeAliases := aliases'
  }

private def prepRewriteSymbolTable (sym0 : SymbolTable) : FnRefPrepM SymbolTable := do
  let gU := sym0.activeUsings []
  let mut typedefs' : Std.HashMap String QualType := {}
  for (k, t) in sym0.typedefs.toList do
    typedefs' := typedefs'.insert k (← prepRewriteQual sym0 [] gU t)
  let mut nsTypes' : Std.HashMap String (Std.HashMap String QualType) := {}
  for (ns, mp) in sym0.nsTypes.toList do
    let nsP := nsPathOfKey ns
    let nsU := sym0.activeUsings nsP
    let mut mp' : Std.HashMap String QualType := {}
    for (k, t) in mp.toList do
      mp' := mp'.insert k (← prepRewriteQual sym0 nsP nsU t)
    nsTypes' := nsTypes'.insert ns mp'
  let mut consts' : Std.HashMap String (QualType × Int) := {}
  for (k, (t, v)) in sym0.consts.toList do
    consts' := consts'.insert k (← prepRewriteQual sym0 [] gU t, v)
  let mut nsConsts' : Std.HashMap String (Std.HashMap String (QualType × Int)) := {}
  for (ns, mp) in sym0.nsConsts.toList do
    let nsP := nsPathOfKey ns
    let nsU := sym0.activeUsings nsP
    let mut mp' : Std.HashMap String (QualType × Int) := {}
    for (k, (t, v)) in mp.toList do
      mp' := mp'.insert k (← prepRewriteQual sym0 nsP nsU t, v)
    nsConsts' := nsConsts'.insert ns mp'
  let mut constTables' : Std.HashMap String (QualType × Nat) := {}
  for (k, (t, n)) in sym0.constTables.toList do
    constTables' := constTables'.insert k (← prepRewriteQual sym0 [] gU t, n)
  let mut fnOverloads' : Std.HashMap String (List FnInfo) := {}
  for (stem, fis) in sym0.fnOverloads.toList do
    fnOverloads' := fnOverloads'.insert stem (← fis.mapM (prepRewriteFnInfo sym0))
  let mut fnByMangled' : Std.HashMap String FnInfo := {}
  for (mNm, fi) in sym0.fnByMangled.toList do
    fnByMangled' := fnByMangled'.insert mNm (← prepRewriteFnInfo sym0 fi)
  let freeOps' ← sym0.freeOperators.mapM fun (op, fi) => do
    pure (op, ← prepRewriteFnInfo sym0 fi)
  let mut classes' : Std.HashMap String ClassInfo := {}
  for (cNm, ci) in sym0.classes.toList do
    classes' := classes'.insert cNm (← prepRewriteClassInfo sym0 ci)
  let mut enums' : Std.HashMap String EnumInfo := {}
  for (eNm, ei) in sym0.enums.toList do
    enums' := enums'.insert eNm { ei with baseTy := ← prepRewriteQual sym0 [] gU ei.baseTy }
  let mut nsUsings' : Std.HashMap String ScopeUsings := {}
  for (k, u) in sym0.nsUsings.toList do
    let nsP := nsPathOfKey k
    nsUsings' := nsUsings'.insert k (← prepRewriteScopeUsings sym0 nsP (sym0.activeUsings nsP) u)
  let mut fnScopeUsings' : Std.HashMap String ScopeUsings := {}
  for (k, u) in sym0.fnScopeUsings.toList do
    let fNs := sym0.fnEnclosingNs.getD k []
    fnScopeUsings' := fnScopeUsings'.insert k (← prepRewriteScopeUsings sym0 fNs u u)
  let defAsserts' ← sym0.deferredStaticAsserts.mapM fun (ns, us, c, msg) => do
    let us' ← prepRewriteScopeUsings sym0 ns us us
    pure (ns, us', ← prepRewriteExpr sym0 ns us' c, msg)
  pure {
    sym0 with
    classes := classes', enums := enums', typedefs := typedefs'
    consts := consts', constTables := constTables'
    fnOverloads := fnOverloads', fnByMangled := fnByMangled'
    freeOperators := freeOps', nsTypes := nsTypes', nsConsts := nsConsts'
    nsUsings := nsUsings', fnScopeUsings := fnScopeUsings'
    deferredStaticAsserts := defAsserts'
  }

/-- Pass 1b.6 entry point: synthesizes deduplicated `__cpp0_fnref_<sigKey>` SROA struct types and
rewrites all `cpp0::function_ref<Ret(Args...)>` types and constructor invocations across `unit0`
and `sym0`. -/
def prepareFnRefTypes (sym0 : SymbolTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let runPrep : FnRefPrepM (List CppDecl × SymbolTable) := do
    let (decls', _) ← prepRewriteDeclList sym0 [] (sym0.activeUsings []) unit0.decls
    let sym' ← prepRewriteSymbolTable sym0
    pure (decls', sym')
  let ((decls1, sym1), st) ← runPrep.run {}
  if st.synOrder.isEmpty then
    return (unit0, sym0)
  let mut classes := sym1.classes
  for (clsNm, ciStub) in st.stubInfos.toList do
    classes := classes.insert clsNm ciStub
  let mut globalNsCls := sym1.nsClasses.getD "" {}
  for clsNm in st.nsClassEntries do
    globalNsCls := globalNsCls.insert clsNm clsNm
  let nsClasses := sym1.nsClasses.insert "" globalNsCls
  let symFinal : SymbolTable := { sym1 with classes, nsClasses }
  let synDecls := st.synOrder.map CppDecl.classDecl
  pure ({ decls := synDecls ++ decls1 }, symFinal)

/-! ## Pass 3: `fnEraseHooks : ResolveHooks` -/

private def checkFnRefOrStdArg (ctx : CheckCtx) (pt : QualType) (a : TypedExpr)
    (desc : String) (abi? : Option RefAbi) : Except String CppExpr :=
  if let some (frCls, frRet, frPs) := lookupFnRefSig? ctx.sym pt then
    tryCoerceToFnRef ctx.sym frCls frRet frPs a desc ctx.enclosingClass
  else
    checkStdOrBaseCompat ctx.sym pt a desc abi?

private def checkFnRefCallArgs (ctx : CheckCtx) (clsNm : String) (calleeExpr : CppExpr)
    (retTy : QualType) (paramTys : List QualType) (targs : List TypedExpr) :
    Except String TypedExpr := do
  if targs.length != paramTys.length then
    throw (s!"cpp0::function_ref call arity mismatch: " ++
      s!"expected {paramTys.length}, got {targs.length}")
  let envParam : ParamDecl := { ty := voidPtrQualTy, name := some "__env" }
  let sigPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
    { ty := normFnPtrParamTy pt, name := some s!"__fa_{k}" }
  let fullPs := envParam :: sigPs
  let mut finalExprs : List CppExpr := []
  for idx in [:paramTys.length] do
    let pt := sigPs[idx]!.ty
    let a := targs[idx]!
    let abi? := match pt.ty with
      | .ref inner => some (fnParamRefAbiForSig ctx.sym false retTy fullPs (idx + 1) inner)
      | _ => none
    let ce ← checkFnRefOrStdArg ctx pt a "argument to cpp0::function_ref call" abi?
    if !pt.isAnyRef then
      checkValueInitMoveCopy ctx.sym pt a "argument to cpp0::function_ref call"
      classHooks.checkCopyable ctx pt
    finalExprs := finalExprs ++ [ce]
  pure {
    expr := .call [mkFnRefCallSentinel clsNm] true (calleeExpr :: finalExprs)
    ty := retTy
    isLVal := retTy.isRef
    isMemBacked := retTy.isRef
  }

private def fnHasFnRefParam (sym : SymbolTable) (ps : List ParamDecl) : Bool :=
  ps.any fun p => (lookupFnRefSig? sym p.ty).isSome

private def tryResolveFnRefArgCall (ctx : CheckCtx) (cands : List FnInfo)
    (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  if !cands.any (fun fi => fnHasFnRefParam ctx.sym fi.params) then
    return none
  let arityOk := cands.filter fun fi =>
    targs.length <= fi.params.length &&
      (fi.params.drop targs.length).all (·.defaultVal.isSome)
  let checkCand (fi : FnInfo) : Except String (Nat × List CppExpr) := do
    if fi.isDeleted then
      throw s!"cannot call deleted function '{fi.mangledName}'"
    let mut padded : List TypedExpr := targs
    for p in fi.params.drop targs.length do
      let some defE := p.defaultVal
        | throw s!"too few arguments in call to '{fi.mangledName}'"
      padded := padded ++ [{ expr := defE, ty := p.ty }]
    let mut exprs : List CppExpr := []
    let mut maxRank : Nat := 0
    for idx in [:fi.params.length] do
      let p := fi.params[idx]!
      let a := padded[idx]!
      let abi? := match p.ty.ty with
        | .ref inner => some (fnParamRefAbiAt ctx.sym fi.mangledName idx inner)
        | _ => none
      let ce ← checkFnRefOrStdArg ctx p.ty a s!"argument to '{fi.mangledName}'" abi?
      if !p.ty.isAnyRef then
        checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{fi.mangledName}'"
        classHooks.checkCopyable ctx p.ty
      let isExact := canonTypeEq ctx.sym a.ty.stripRef.ty p.ty.stripRef.ty
      if !isExact && maxRank < 1 then maxRank := 1
      exprs := exprs ++ [ce]
    pure (maxRank, exprs)
  let mut ranked : List (Nat × FnInfo × List CppExpr) := []
  let mut firstErr? : Option String := none
  for fi in arityOk do
    match checkCand fi with
    | .ok (r, es) => ranked := ranked ++ [(r, fi, es)]
    | .error err => if firstErr?.isNone then firstErr? := some err
  if ranked.isEmpty then
    if arityOk.length == 1 then
      if let some err := firstErr? then throw err
    return none
  let best := ranked.foldl (fun acc (r, _, _) => Nat.min acc r) 99
  let winners := ranked.filter (·.1 == best)
  match winners with
  | [(_, w, es)] =>
    pure (some {
      expr := .call [w.mangledName] true es
      ty := w.retTy, isLVal := w.retTy.isRef, isMemBacked := w.retTy.isRef
    })
  | _ => throw s!"ambiguous call to function accepting cpp0::function_ref"

/-- Pass 3 `ResolveHooks` for `cpp0::function_ref` constructor sentinels, indirect calls
`r(args...)` / `(expr)(args...)` / `obj.r(args...)`, free calls with `function_ref` params,
`==`/`!= nullptr`, `!r`, and boolean context conversion. -/
def fnEraseHooks : ResolveHooks := {
  resolveCall := fun ctx fnPath isG targs => do
    if fnPath.length == 1 then
      let fn := fnPath.head!
      if fn.startsWith fnRefCtorSentinelPfx then
        let clsNm := (fn.drop fnRefCtorSentinelPfx.length).toString
        let structQt := QualType.plain (.structTag [clsNm] false)
        let some _ := lookupFnRefSig? ctx.sym structQt
          | throw s!"internal error: unknown cpp0::function_ref class '{clsNm}'"
        let [a] := targs
          | throw "cpp0::function_ref constructor expects 1 argument"
        let ce ← coerceAssignCompat ctx.sym structQt a "cpp0::function_ref constructor" none
          ctx.enclosingClass
        return some { expr := ce, ty := structQt }
    if !isG && fnPath.length == 1 then
      let nm := fnPath.head!
      match ctx.lookupLocal nm with
      | some lv =>
        if let some (clsNm, retTy, paramTys) := lookupFnRefSig? ctx.sym lv.ty then
          return some (← checkFnRefCallArgs ctx clsNm (.var nm) retTy paramTys targs)
      | none =>
        if let some clsCanon := ctx.enclosingClass then
          if (lookupClassMethodsInHierarchy ctx.sym clsCanon nm).isNone then
            if let some ci := ctx.sym.classes.get? clsCanon then
              let chain := clsCanon :: ci.ancestors
              for depth in [:chain.length] do
                let anc := chain[depth]!
                if let some ancCi := ctx.sym.classes.get? anc then
                  if let some fi :=
                      ancCi.fields.find? (fun f => f.name == nm && f.name != "__base") then
                    if let some (fnCls, retTy, paramTys) := lookupFnRefSig? ctx.sym fi.ty then
                      if (ctx.lookupLocal "__cpp_static_method").isSome then
                        throw (s!"cannot access non-static member field '{anc}::{nm}' " ++
                          "inside static method")
                      checkMemberAccess ctx.sym ctx.enclosingClass anc fi.access
                        s!"field '{anc}::{nm}'"
                      let fExpr := projectBaseExpr .thisExpr depth nm true
                      return some (← checkFnRefCallArgs ctx fnCls fExpr retTy paramTys targs)
    if let some stem ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings fnPath isG then
      let cands := ctx.sym.fnOverloads.getD stem []
      if let some hit ← tryResolveFnRefArgCall ctx cands targs then
        return some hit
    pure none

  resolveMethodCall := fun ctx recv meth isArrow targs => do
    let clsCanon? :=
      if isArrow then
        match recv.ty.stripRef.ty with
        | .ptr inner => classNameOfQualType? ctx.sym inner
        | _ => none
      else
        classNameOfQualType? ctx.sym recv.ty.stripRef
    let some clsCanon := clsCanon? | return none
    if meth.startsWith "~" || (meth.splitOn "::").length > 1 then
      return none
    if (lookupClassMethodsInHierarchy ctx.sym clsCanon meth).isSome then
      return none
    let some recvCi := ctx.sym.classes.get? clsCanon | return none
    let chain := clsCanon :: recvCi.ancestors
    for depth in [:chain.length] do
      let anc := chain[depth]!
      if let some ancCi := ctx.sym.classes.get? anc then
        if let some fi := ancCi.fields.find? (fun f => f.name == meth && f.name != "__base") then
          if let some (fnCls, retTy, paramTys) := lookupFnRefSig? ctx.sym fi.ty then
            checkMemberAccess ctx.sym ctx.enclosingClass anc fi.access
              s!"member '{anc}::{meth}'"
            let fExpr := projectBaseExpr recv.expr depth meth isArrow
            return some (← checkFnRefCallArgs ctx fnCls fExpr retTy paramTys targs)
    pure none

  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .callExpr callee rawArgs =>
      let tc ← chk ctx callee
      if let some (clsNm, retTy, paramTys) := lookupFnRefSig? ctx.sym tc.ty then
        let targs ← rawArgs.mapM (chk ctx)
        return some (← checkFnRefCallArgs ctx clsNm tc.expr retTy paramTys targs)
      pure none
    | _ => pure none

  resolveBinaryOp := fun ctx op tl tr => do
    if op == .logand || op == .logor then
      return none
    let lIsFnRef := (lookupFnRefSig? ctx.sym tl.ty).isSome
    let rIsFnRef := (lookupFnRefSig? ctx.sym tr.ty).isSome
    if !lIsFnRef && !rIsFnRef then
      return none
    if op != .eq && op != .ne then
      throw "only '==' and '!=' comparisons are supported on cpp0::function_ref"
    let lNull := tl.ty.stripRef.ty == .nullptrTy
    let rNull := tr.ty.stripRef.ty == .nullptrTy
    let nullFnE : CppExpr := if ctx.sym.realFnPtr then .nullptr else .intLit 0 .u true
    if lIsFnRef && rNull then
      return some {
        expr := .binary op (.field tl.expr "__fn_idx") nullFnE
        ty := QualType.plain .bool
      }
    if rIsFnRef && lNull then
      return some {
        expr := .binary op (.field tr.expr "__fn_idx") nullFnE
        ty := QualType.plain .bool
      }
    throw "cpp0::function_ref can only be compared with 'nullptr' using '==' or '!='"

  resolveUnaryOp := fun ctx op ts => do
    if (lookupFnRefSig? ctx.sym ts.ty).isNone then
      return none
    let nullFnE : CppExpr := if ctx.sym.realFnPtr then .nullptr else .intLit 0 .u true
    match op with
    | .lognot =>
      pure (some {
        expr := .binary .eq (.field ts.expr "__fn_idx") nullFnE
        ty := QualType.plain .bool
      })
    | .neg | .pos | .bitnot =>
      throw (s!"cannot apply unary arithmetic/bitwise operator to cpp0::function_ref " ++
        s!"'{ppQualType ts.ty.stripRef}'")
    | _ => pure none

  resolveCondConv := fun ctx te => do
    if (lookupFnRefSig? ctx.sym te.ty).isSome then
      let nullFnE : CppExpr := if ctx.sym.realFnPtr then .nullptr else .intLit 0 .u true
      return some {
        expr := .binary .ne (.field te.expr "__fn_idx") nullFnE
        ty := QualType.plain .bool
      }
    pure none
}

/-! ## Pass 3.5b: `resolveFnRefTables` -/

private def parseFnRefBindNull? (fn : String) : Option String :=
  if fn.startsWith fnRefBindNullPfx then
    some (fn.drop fnRefBindNullPfx.length).toString
  else none

private def parseFnRefBindStatic? (fn : String) : Option (String × String) :=
  if fn.startsWith fnRefBindStaticPfx then
    match ((fn.drop fnRefBindStaticPfx.length).toString).splitOn ":" with
    | [cls, tgt] => some (cls, tgt)
    | _ => none
  else none

private def parseFnRefBindObj? (fn : String) : Option (String × String × String × Bool) :=
  if fn.startsWith fnRefBindObjPfx then
    match ((fn.drop fnRefBindObjPfx.length).toString).splitOn ":" with
    | [cls, callableCls, opCallMangled, cFlag] =>
      some (cls, callableCls, opCallMangled, cFlag == "1")
    | _ => none
  else none

private def parseFnRefBindTemp? (fn : String) : Option (String × String × String) :=
  if fn.startsWith fnRefBindTempPfx then
    match ((fn.drop fnRefBindTempPfx.length).toString).splitOn ":" with
    | [cls, callableCls, opCallMangled] => some (cls, callableCls, opCallMangled)
    | _ => none
  else none

private def parseFnRefCall? (fn : String) : Option String :=
  if fn.startsWith fnRefCallSentinelPfx then
    some (fn.drop fnRefCallSentinelPfx.length).toString
  else none

inductive FnRefTargetSpec : Type
  | staticFn (tgtMangled : String)
  | objMethod (callableCls opCallMangled : String) (isConst : Bool)
  deriving BEq, Hashable, Inhabited

private structure FnRefScan : Type where
  clsOrder : List String := []
  seenCls : Std.HashSet String := {}
  targetsByCls : Std.HashMap String (List FnRefTargetSpec) := {}
  calledCls : Std.HashSet String := {}

private def FnRefScan.touchCls (sc : FnRefScan) (clsNm : String) : FnRefScan :=
  if sc.seenCls.contains clsNm then sc
  else { sc with clsOrder := sc.clsOrder ++ [clsNm], seenCls := sc.seenCls.insert clsNm }

private def FnRefScan.addTarget (sc0 : FnRefScan) (clsNm : String) (tgt : FnRefTargetSpec) :
    FnRefScan :=
  let sc := sc0.touchCls clsNm
  let prev := sc.targetsByCls.getD clsNm []
  let next := if prev.contains tgt then prev else prev ++ [tgt]
  { sc with targetsByCls := sc.targetsByCls.insert clsNm next }

private def FnRefScan.markCalled (sc0 : FnRefScan) (clsNm : String) : FnRefScan :=
  let sc := sc0.touchCls clsNm
  { sc with calledCls := sc.calledCls.insert clsNm }

private def opCallIsConst (sym : SymbolTable) (opCallMangled : String) : Bool :=
  match findMethodByMangled sym opCallMangled with
  | some (_, mi) => mi.isConst
  | none => false

mutual
  private partial def scanFnRefExpr (sym : SymbolTable) (e : CppExpr) (sc : FnRefScan) :
      FnRefScan :=
    let sc1 := match e with
      | .call [fn] _ _ =>
        if let some cls := parseFnRefBindNull? fn then sc.touchCls cls
        else if let some (cls, tgt) := parseFnRefBindStatic? fn then
          sc.addTarget cls (.staticFn tgt)
        else if let some (cls, callableCls, opCallMangled, isConst) := parseFnRefBindObj? fn then
          sc.addTarget cls (.objMethod callableCls opCallMangled isConst)
        else if let some (cls, callableCls, opCallMangled) := parseFnRefBindTemp? fn then
          let isC := opCallIsConst sym opCallMangled
          sc.addTarget cls (.objMethod callableCls opCallMangled isC)
        else if let some cls := parseFnRefCall? fn then
          sc.markCalled cls
        else sc
      | _ => sc
    AstMap.foldExprChildren (fun acc a => scanFnRefExpr sym a acc) sc1 e

  private partial def scanFnRefLVal (sym : SymbolTable) (lv : CppLVal) (sc : FnRefScan) :
      FnRefScan :=
    AstMap.foldLValExprs (fun acc a => scanFnRefExpr sym a acc) sc lv

  private partial def scanFnRefStmt (sym : SymbolTable) (s : CppStmt) (sc : FnRefScan) :
      FnRefScan :=
    let sc1 := match s with
      | .callStmt _ [f0] _ _ =>
        if let some cls := parseFnRefCall? f0 then sc.markCalled cls else sc
      | _ => sc
    AstMap.foldStmtChildren
      (fun acc a => scanFnRefExpr sym a acc)
      (fun acc lv => scanFnRefLVal sym lv acc)
      (fun acc st => scanFnRefStmt sym st acc) sc1 s
end

private def countFnRefArgGprs (sym : SymbolTable) (qt : QualType) : Except String Nat := do
  if isStdSroaQualTy qt then
    let comps ← sroaComponents sym qt
    pure (comps.foldl (fun acc c => acc + abi16BParamGprCount sym c) 0)
  else
    pure (abi16BParamGprCount sym qt)

private def countFnRefRetRegs (sym : SymbolTable) (retTy : QualType) : Except String Nat := do
  if retTy.ty == .void then pure 0
  else if isStdSroaQualTy retTy then
    let comps ← sroaComponents sym retTy
    pure (comps.foldl (fun acc c => acc + if isAbi16BValueQual sym c then 2 else 1) 0)
  else if isAbi16BValueQual sym retTy then
    pure 2
  else if let some (_, flat) := sroaFieldsOfValueQual? sym retTy then
    pure flat.length
  else match retTy.ty with
    | .tuple ts =>
      pure (ts.foldl (fun acc t => acc + if isAbi16BValueQual sym t then 2 else 1) 0)
    | _ => pure 1

private def checkFnRefTableAbi (sym : SymbolTable) (retTy : QualType)
    (paramTys : List QualType) : Except String Unit := do
  let mut gprTotal : Nat := 1
  for pt in paramTys do
    gprTotal := gprTotal + (← countFnRefArgGprs sym pt)
  if gprTotal > 6 then
    throw (s!"cpp0::function_ref requires {gprTotal} GPR arguments (including erased env " ++
      "pointer), exceeding the x86-64 6-register call_table ABI ceiling")
  let retRegs ← countFnRefRetRegs sym retTy
  if retRegs > 7 then
    throw (s!"cpp0::function_ref requires {retRegs} return registers, exceeding " ++
      "the 7-register ABI ceiling")

private structure FnRefRewriteCtx : Type where
  sym : SymbolTable
  tagByClsTarget : Std.HashMap (String × FnRefTargetSpec) Nat := {}
  thunkByClsTarget : Std.HashMap (String × FnRefTargetSpec) String := {}
  tblByCls : Std.HashMap String String := {}
  indCalleeByCls : Std.HashMap String String := {}
  localTys : Std.HashMap String QualType := {}
  enclosingClass? : Option String := none
  thisIsConst : Bool := false

private def FnRefRewriteCtx.withParams (rc : FnRefRewriteCtx) (ps : List ParamDecl)
    (encCls? : Option String := none) (isC : Bool := false) : FnRefRewriteCtx :=
  let loc := ps.foldl (fun mp p => match p.name with | some nm => mp.insert nm p.ty | none => mp) {}
  { rc with localTys := loc, enclosingClass? := encCls?, thisIsConst := isC }

private structure FnRefRewriteState : Type where
  nextId : Nat := 0
  preStmts : List CppStmt := []

private abbrev FnRefRwM := StateT FnRefRewriteState (Except String)

private def freshFnRefTmp (pfx : String) : FnRefRwM String := do
  let st ← get
  set { st with nextId := st.nextId + 1 }
  pure s!"__{pfx}_{st.nextId}"

private def emitFnRefPre (s : CppStmt) : FnRefRwM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

private def withIsolatedFnRefPre {α : Type} (act : FnRefRwM α) :
    FnRefRwM (List CppStmt × α) := do
  let saved := (← get).preStmts
  modify fun st => { st with preStmts := [] }
  let res ← act
  let pre := (← get).preStmts
  modify fun st => { st with preStmts := saved }
  pure (pre, res)

private def unwrapFnRefBlock : CppStmt → List CppStmt
  | .block ss => ss
  | s => [s]

private def wrapFnRefBlock (ss : List CppStmt) : CppStmt :=
  match ss with
  | [one] => one
  | many => .block many

private partial def isPureFnRefCallee : CppExpr → Bool
  | .var _ | .thisExpr => true
  | .field b _ | .arrow b _ | .unary .deref b => isPureFnRefCallee b
  | _ => false

private def buildTempCallableDecl (sym : SymbolTable) (callableCls tmpNm : String)
    (ctorExpr : CppExpr) : Except String CppStmt := do
  let callableQt := QualType.plain (.structTag [callableCls] false)
  match ctorExpr with
  | .call [fn] _ args =>
    let stem? : Option String :=
      if fn.endsWith "__sroa" then some (fn.dropEnd 6).toString
      else if fn.endsWith "__val" || fn.endsWith "__mem" then some (fn.dropEnd 5).toString
      else none
    match stem? with
    | some stem => pure (.decl callableQt tmpNm (.ctorArgs [.call [stem] true args]))
    | none => pure (.decl callableQt tmpNm (.expr ctorExpr))
  | .ctorCall _ args =>
    let ctorStem := match sym.classes.get? callableCls with
      | some ci =>
        let found? :=
          if args.isEmpty then ci.ctors.find? (·.params.all (·.defaultVal.isSome))
          else ci.ctors.find? (·.params.length == args.length)
        (found?.map (·.mangledName)).getD s!"{callableCls}__ctor"
      | none => s!"{callableCls}__ctor"
    pure (.decl callableQt tmpNm (.ctorArgs [.call [ctorStem] true args]))
  | _ => pure (.decl callableQt tmpNm (.expr ctorExpr))

private partial def tyHasRaiiOrNonCopy (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 || qt.isAnyRef || qt.ty == .void || qt.ty == .nullptrTy then true
  else match qt.ty with
  | .array _ _ | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => true
  | .optional el => tyHasRaiiOrNonCopy sym el (fuel - 1)
  | .expected ok er => tyHasRaiiOrNonCopy sym ok (fuel - 1) || tyHasRaiiOrNonCopy sym er (fuel - 1)
  | .tuple ts => ts.any fun t => tyHasRaiiOrNonCopy sym t (fuel - 1)
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if nm.startsWith fnRefClsPrefix then false
    else match sym.classes.get? nm with
      | some ci =>
        ci.needsDtor || ci.isMoveOnly || ci.hasDeletedCopyAssign || ci.hasMoveAssign ||
          ci.isPolymorphic || ci.isAbstract || ci.kind == .memOnly
      | none => false
  | _ => false

private partial def preHasRaiiDtor (sym : SymbolTable) (ss : List CppStmt) : Bool :=
  ss.any fun
    | .decl ty _ _ | .ctorDecl ty _ _ =>
      stdTyNeedsRaiiDtor sym ty ||
      match classNameOfQualType? sym ty.stripRef with
      | some cls => (sym.classes.get? cls).map (·.needsDtor) |>.getD false
      | none => false
    | .block sub => preHasRaiiDtor sym sub
    | _ => false

private def preHasUnscopedTempClosure (ss : List CppStmt) : Bool :=
  ss.any fun
    | .decl _ nm _ | .ctorDecl _ nm _ => nm.startsWith "__fnref_tmp_"
    | _ => false

private def preMustStayScoped (sym : SymbolTable) (ss : List CppStmt) : Bool :=
  preHasRaiiDtor sym ss || preHasUnscopedTempClosure ss

private def lookupFieldTyFnRef? (sym : SymbolTable) (clsNm fld : String) : Option QualType :=
  (sym.classes.get? clsNm).bind fun ci =>
    (clsNm :: ci.ancestors).findSome? fun anc =>
      (sym.classes.get? anc).bind fun aci =>
        (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)

mutual
  private partial def inferFnRefExprTy? (rc : FnRefRewriteCtx) (e : CppExpr) : Option QualType :=
    match e with
    | .intLit v suf isDec => some (QualType.plain (cppTypeOfC0Int (intLitType v suf isDec)))
    | .floatLit _ => some (QualType.plain .f64)
    | .boolLit _ => some (QualType.plain .bool)
    | .nullptr => some (QualType.plain .nullptrTy)
    | .thisExpr =>
      rc.enclosingClass?.map fun c =>
        QualType.plain (.ptr { ty := .structTag [c] false, isConst := rc.thisIsConst })
    | .var nm => rc.localTys.get? nm
    | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some ty
    | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
      some (QualType.plain CppType.u64)
    | .stdMove sub => (inferFnRefExprTy? rc sub).map (·.stripRef)
    | .unary op sub =>
      (inferFnRefExprTy? rc sub).bind fun ts =>
        let sv := ts.stripRef
        match op with
        | .deref => match sv.ty with | .ptr inn => some inn | _ => none
        | .addrOf => some (QualType.plain (.ptr sv))
        | .lognot => some (QualType.plain .bool)
        | .neg | .pos | .bitnot =>
          let ut := unwrapUnscopedEnum rc.sym sv.ty
          some (QualType.plain (if ut == .f64 then .f64 else intPromoteExact ut))
    | .binary op l r =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (QualType.plain .bool)
      | .shl | .shr =>
        (inferFnRefExprTy? rc l).map fun tl =>
          QualType.plain (intPromoteExact (unwrapUnscopedEnum rc.sym tl.stripRef.ty))
      | .add =>
        match inferFnRefExprTy? rc l, inferFnRefExprTy? rc r with
        | some tl, some tr =>
          let lt := unwrapUnscopedEnum rc.sym tl.stripRef.ty
          let rt := unwrapUnscopedEnum rc.sym tr.stripRef.ty
          match lt, rt with
          | .ptr _, _ => some (QualType.plain lt)
          | _, .ptr _ => some (QualType.plain rt)
          | _, _ => (usualArithCpp lt rt).toOption.map QualType.plain
        | _, _ => none
      | .sub =>
        match inferFnRefExprTy? rc l, inferFnRefExprTy? rc r with
        | some tl, some tr =>
          let lt := unwrapUnscopedEnum rc.sym tl.stripRef.ty
          let rt := unwrapUnscopedEnum rc.sym tr.stripRef.ty
          match lt, rt with
          | .ptr _, .ptr _ => some (QualType.plain CppType.i64)
          | .ptr _, _ => some (QualType.plain lt)
          | _, _ => (usualArithCpp lt rt).toOption.map QualType.plain
        | _, _ => none
      | _ =>
        match inferFnRefExprTy? rc l, inferFnRefExprTy? rc r with
        | some tl, some tr =>
          let lt := unwrapUnscopedEnum rc.sym tl.stripRef.ty
          let rt := unwrapUnscopedEnum rc.sym tr.stripRef.ty
          (usualArithCpp lt rt).toOption.map QualType.plain
        | _, _ => none
    | .ternary _ t f => commonFnRefTernaryTy? rc t f
    | .field b fld =>
      (inferFnRefExprTy? rc b).bind fun tb =>
        let bv := tb.stripRef
        (classNameOfQualType? rc.sym bv).bind fun cls =>
          (lookupFieldTyFnRef? rc.sym cls fld).map fun fty =>
            { fty with isConst := bv.isConst || fty.isConst }
    | .arrow p fld =>
      (inferFnRefExprTy? rc p).bind fun tp =>
        match tp.stripRef.ty with
        | .ptr inn =>
          (classNameOfQualType? rc.sym inn).bind fun cls =>
            (lookupFieldTyFnRef? rc.sym cls fld).map fun fty =>
              { fty with isConst := inn.isConst || fty.isConst }
        | _ => none
    | .index a _ =>
      (inferFnRefExprTy? rc a).bind fun ta =>
        match ta.stripRef.ty with
        | .ptr el | .array el _ | .span el => some el
        | _ => none
    | .call [fn] _ _ =>
      if let some cls := parseFnRefBindNull? fn then some (QualType.plain (.structTag [cls] false))
      else if let some (cls, _) := parseFnRefBindStatic? fn then
        some (QualType.plain (.structTag [cls] false))
      else if let some (cls, _, _, _) := parseFnRefBindObj? fn then
        some (QualType.plain (.structTag [cls] false))
      else if let some (cls, _, _) := parseFnRefBindTemp? fn then
        some (QualType.plain (.structTag [cls] false))
      else if let some cls := parseFnRefCall? fn then
        (lookupFnRefSig? rc.sym (QualType.plain (.structTag [cls] false))).map (·.2.1)
      else match rc.sym.fnByMangled.get? fn with
        | some fi => some fi.retTy
        | none => c0BuiltinRetTy? fn
    | .methodCall _ meth _ | .arrowMethodCall _ meth _ =>
      let realM := match parseVirtDispatchTag? meth with | some (_, m) => m | none => meth
      (findMethodByMangled rc.sym realM).map (·.2.retTy)
    | .optSome (some el) _ | .optNone (some el) => some (QualType.plain (.optional el))
    | .expOk (some okT) (some erT) _ | .expErr (some okT) (some erT) _ =>
      some (QualType.plain (.expected okT erT))
    | .spanMake (some el) _ _ => some (QualType.plain (.span el))
    | .tupleLit es => (es.mapM (inferFnRefExprTy? rc)).map fun ts => QualType.plain (.tuple ts)
    | _ => none

  private partial def commonFnRefTernaryTy? (rc : FnRefRewriteCtx) (t f : CppExpr) :
      Option QualType := do
    let tt ← inferFnRefExprTy? rc t
    let tf ← inferFnRefExprTy? rc f
    let t1 := unwrapUnscopedEnum rc.sym tt.stripRef.ty
    let t2 := unwrapUnscopedEnum rc.sym tf.stripRef.ty
    if isArithCppTy t1 && isArithCppTy t2 then
      (usualArithCpp t1 t2).toOption.map QualType.plain
    else match t1, t2 with
    | .ptr p1, .ptr p2 =>
      let mergedC := p1.isConst || p2.isConst
      if p1.ty == .void || p2.ty == .void then
        some (QualType.plain (.ptr { ty := .void, isConst := mergedC }))
      else if p1.ty == p2.ty then
        some (QualType.plain (.ptr { ty := p1.ty, isConst := mergedC }))
      else
        match cppClassOfType? rc.sym p1.ty, cppClassOfType? rc.sym p2.ty with
        | some c1, some c2 =>
          (commonAncestor? rc.sym c1 c2).map fun anc =>
            QualType.plain (.ptr { ty := .structTag [anc] false, isConst := mergedC })
        | _, _ => none
    | .ptr _, .nullptrTy => some (QualType.plain t1)
    | .nullptrTy, .ptr _ => some (QualType.plain t2)
    | _, _ => if t1 == t2 then some (QualType.plain t1) else none
end

private def stmtDeclaresVar : CppStmt → Bool
  | .decl _ _ _ | .autoDecl _ _ _ | .ctorDecl _ _ _ | .structBindDecl _ _ _ _
  | .tryStmt _ _ _ => true
  | .callStmt tgts _ _ _ => tgts.any fun | .decl _ _ => true | _ => false
  | _ => false

private def emitHoistedCondGuard (cPre : List CppStmt) (c' : CppExpr) :
    FnRefRwM (String × List CppStmt) := do
  let cFlag ← freshFnRefTmp "fr_cond"
  let declFlag := CppStmt.decl (QualType.plain .bool) cFlag (.expr (.boolLit false))
  let evalBlk := CppStmt.block (cPre ++ [
    .ifStmt c' (.block [.assign (.var cFlag) none (.boolLit true)]) none
  ])
  pure (cFlag, [declFlag, evalBlk])

mutual
  private partial def rwFnRefExpr (rc : FnRefRewriteCtx) (e : CppExpr) : FnRefRwM CppExpr := do
    match e with
    | .call [fn] isG args =>
      if let some cls := parseFnRefBindNull? fn then
        if !args.isEmpty then
          throw "internal error: malformed fnref_bind_null sentinel"
        let nullFn : CppExpr := if rc.sym.realFnPtr then .nullptr else .intLit 0 .u true
        return .call [s!"{cls}__ctor__sroa"] true [.nullptr, nullFn]
      if let some (cls, tgt) := parseFnRefBindStatic? fn then
        if !args.isEmpty then
          throw "internal error: malformed fnref_bind_static sentinel"
        if rc.sym.realFnPtr then
          let some thNm := rc.thunkByClsTarget.get? (cls, .staticFn tgt)
            | throw s!"internal error: missing cpp0::function_ref thunk for '{tgt}'"
          return .call [s!"{cls}__ctor__sroa"] true [.nullptr, .unary .addrOf (.var thNm)]
        let some tag := rc.tagByClsTarget.get? (cls, .staticFn tgt)
          | throw s!"internal error: missing cpp0::function_ref tag for '{tgt}'"
        return .call [s!"{cls}__ctor__sroa"] true [.nullptr, .intLit (Int.ofNat tag) .u true]
      if let some (cls, callableCls, opCallMangled, isConst) := parseFnRefBindObj? fn then
        let [objExpr] := args
          | throw "internal error: malformed fnref_bind_obj sentinel"
        let objExpr' ← rwFnRefExpr rc objExpr
        let envE := CppExpr.cast voidPtrQualTy (.unary .addrOf objExpr')
        if rc.sym.realFnPtr then
          let some thNm := rc.thunkByClsTarget.get?
              (cls, .objMethod callableCls opCallMangled isConst)
            | throw s!"internal error: missing cpp0::function_ref thunk for '{callableCls}'"
          return .call [s!"{cls}__ctor__sroa"] true [envE, .unary .addrOf (.var thNm)]
        let some tag := rc.tagByClsTarget.get? (cls, .objMethod callableCls opCallMangled isConst)
          | throw s!"internal error: missing cpp0::function_ref tag for '{callableCls}'"
        return .call [s!"{cls}__ctor__sroa"] true [envE, .intLit (Int.ofNat tag) .u true]
      if let some (cls, callableCls, opCallMangled) := parseFnRefBindTemp? fn then
        let [ctorExpr] := args
          | throw "internal error: malformed fnref_bind_temp sentinel"
        let isC := opCallIsConst rc.sym opCallMangled
        let ctorExpr' ← rwFnRefExpr rc ctorExpr
        let tmpNm ← freshFnRefTmp "fnref_tmp"
        let declS ← MonadExcept.ofExcept (buildTempCallableDecl rc.sym callableCls tmpNm ctorExpr')
        emitFnRefPre declS
        let envE := CppExpr.cast voidPtrQualTy (.unary .addrOf (.var tmpNm))
        if rc.sym.realFnPtr then
          let some thNm := rc.thunkByClsTarget.get? (cls, .objMethod callableCls opCallMangled isC)
            | throw s!"internal error: missing cpp0::function_ref thunk for temp '{callableCls}'"
          return .call [s!"{cls}__ctor__sroa"] true [envE, .unary .addrOf (.var thNm)]
        let some tag := rc.tagByClsTarget.get? (cls, .objMethod callableCls opCallMangled isC)
          | throw s!"internal error: missing cpp0::function_ref tag for temp '{callableCls}'"
        return .call [s!"{cls}__ctor__sroa"] true [envE, .intLit (Int.ofNat tag) .u true]
      if let some cls := parseFnRefCall? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed fnref_call sentinel"
        let callee' ← rwFnRefExpr rc callee
        let callArgs' ← callArgs.mapM (rwFnRefExpr rc)
        let calleeUse ←
          if isPureFnRefCallee callee' then pure callee'
          else
            let frTmp ← freshFnRefTmp "fr_tmp"
            let clsQt := QualType.plain (.structTag [cls] false)
            emitFnRefPre (.decl clsQt frTmp (.expr callee'))
            pure (.var frTmp)
        let envE := CppExpr.field calleeUse "__env"
        if rc.sym.realFnPtr then
          let some indNm := rc.indCalleeByCls.get? cls
            | throw s!"internal error: missing cpp0::function_ref indirect callee for '{cls}'"
          let fpE := CppExpr.field calleeUse "__fn_idx"
          return .call [indNm] true (fpE :: envE :: callArgs')
        let some tblNm := rc.tblByCls.get? cls
          | throw s!"internal error: missing cpp0::function_ref call_table for '{cls}'"
        let idxE := CppExpr.binary .sub (.field calleeUse "__fn_idx") (.intLit 1 .u true)
        return .call [mkCallTableCallee tblNm] true (idxE :: envE :: callArgs')
      pure (.call [fn] isG (← args.mapM (rwFnRefExpr rc)))
    | .binary .logand l r =>
      let l' ← rwFnRefExpr rc l
      let (rPre, r') ← withIsolatedFnRefPre (rwFnRefExpr rc r)
      if rPre.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshFnRefTmp "fr_sc"
        emitFnRefPre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitFnRefPre (.ifStmt l' (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← rwFnRefExpr rc l
      let (rPre, r') ← withIsolatedFnRefPre (rwFnRefExpr rc r)
      if rPre.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshFnRefTmp "fr_sc"
        emitFnRefPre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitFnRefPre
          (.ifStmt (.unary .lognot l') (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .ternary c t f =>
      let c' ← rwFnRefExpr rc c
      let (tPre, t') ← withIsolatedFnRefPre (rwFnRefExpr rc t)
      let (fPre, f') ← withIsolatedFnRefPre (rwFnRefExpr rc f)
      if tPre.isEmpty && fPre.isEmpty then
        pure (.ternary c' t' f')
      else
        match commonFnRefTernaryTy? rc t f with
        | some resTy =>
          if resTy.isRef || resTy.ty == .void || tyHasRaiiOrNonCopy rc.sym resTy then
            throw ("temporary callable or indirect cpp0::function_ref call inside '?:' " ++
              "branch must be bound to a local variable first")
          let tmp ← freshFnRefTmp "fr_tern"
          emitFnRefPre (.decl { resTy with isConst := false } tmp .zeroInit)
          emitFnRefPre (.ifStmt c' (.block (tPre ++ [.assign (.var tmp) none t']))
            (some (.block (fPre ++ [.assign (.var tmp) none f']))))
          pure (.var tmp)
        | none =>
          throw ("temporary callable or indirect cpp0::function_ref call inside '?:' " ++
            "branch must be bound to a local variable first")
    | other => AstMap.mapExprChildrenM (rwFnRefExpr rc) other

  private partial def rwFnRefLVal (rc : FnRefRewriteCtx) (lv : CppLVal) : FnRefRwM CppLVal :=
    AstMap.mapLValExprsM (rwFnRefExpr rc) lv

  private partial def rwFnRefStmtList (rc0 : FnRefRewriteCtx) (ss : List CppStmt) :
      FnRefRwM (List CppStmt × FnRefRewriteCtx) := do
    let mut rc := rc0
    let mut out : List CppStmt := []
    for s in ss do
      let (ss', rc') ← rwFnRefStmt rc s
      rc := rc'
      out := out ++ ss'
    pure (out, rc)

  private partial def rwFnRefSingleAsBlock (rc : FnRefRewriteCtx) (s : CppStmt) :
      FnRefRwM CppStmt := do
    pure (wrapFnRefBlock (← rwFnRefStmt rc s).1)

  private partial def rwFnRefStmt (rc : FnRefRewriteCtx) (s : CppStmt) :
      FnRefRwM (List CppStmt × FnRefRewriteCtx) := do
    match s with
    | .block ss =>
      let (ss', _) ← rwFnRefStmtList rc ss
      pure ([.block ss'], rc)
    | .decl ty nm init =>
      let nextRc := { rc with localTys := rc.localTys.insert nm ty }
      match init with
      | .zeroInit => pure ([.decl ty nm .zeroInit], nextRc)
      | .expr e =>
        let (pre, e') ← withIsolatedFnRefPre (rwFnRefExpr rc e)
        if pre.isEmpty then pure ([.decl ty nm (.expr e')], nextRc)
        else if !ty.isRef && !tyHasRaiiOrNonCopy rc.sym ty then
          if (lookupFnRefSig? rc.sym ty).isSome && preHasUnscopedTempClosure pre then
            throw ("cannot bind reference/object to temporary capturing callable " ++
              s!"in declaration '{nm}' (bind callable to a local variable first)")
          if !ty.isConst then
            pure ([.decl ty nm .zeroInit, .block (pre ++ [.assign (.var nm) none e'])], nextRc)
          else
            let res ← freshFnRefTmp "fr_res"
            let resTy := { ty with isConst := false }
            pure ([
              .decl resTy res .zeroInit,
              .block (pre ++ [.assign (.var res) none e']),
              .decl ty nm (.expr (.var res))
            ], nextRc)
        else if !preMustStayScoped rc.sym pre then
          pure (pre ++ [.decl ty nm (.expr e')], nextRc)
        else if ty.isRef then
          let initIsRef := (inferFnRefExprTy? rc e).map (·.isRef) |>.getD true
          let innerTy := ty.stripRef
          if !initIsRef && innerTy.isConst && !tyHasRaiiOrNonCopy rc.sym innerTy &&
              (lookupFnRefSig? rc.sym innerTy).isNone then
            let res ← freshFnRefTmp "fr_res"
            let resTy := { innerTy with isConst := false }
            pure ([
              .decl resTy res .zeroInit,
              .block (pre ++ [.assign (.var res) none e']),
              .decl ty nm (.expr (.var res))
            ], nextRc)
          else
            throw ("cannot bind reference/object to temporary capturing callable " ++
              s!"in declaration '{nm}' (bind callable to a local variable first)")
        else
          throw ("cannot hoist temporary capturing callable across non-copyable declaration " ++
            s!"'{nm}' (bind callable to a local variable first)")
      | .ctorArgs [.call [ctorFn] isG cargs] =>
        let mut preOut : List CppStmt := []
        let mut cargs' : List CppExpr := []
        for a in cargs do
          let (aPre, a') ← withIsolatedFnRefPre (rwFnRefExpr rc a)
          if aPre.isEmpty then
            cargs' := cargs' ++ [a']
          else
            match inferFnRefExprTy? rc a with
            | some aTy =>
              if !aTy.isRef && !tyHasRaiiOrNonCopy rc.sym aTy &&
                  (lookupFnRefSig? rc.sym aTy).isNone then
                let aTmp ← freshFnRefTmp "fr_arg"
                preOut := preOut ++ [
                  .decl { aTy with isConst := false } aTmp .zeroInit,
                  .block (aPre ++ [.assign (.var aTmp) none a'])
                ]
                cargs' := cargs' ++ [.var aTmp]
              else if !preMustStayScoped rc.sym aPre then
                preOut := preOut ++ aPre
                cargs' := cargs' ++ [a']
              else
                throw ("cannot hoist temporary capturing callable inside constructor argument " ++
                  s!"for '{nm}' (bind callable to a local variable first)")
            | none =>
              if !preMustStayScoped rc.sym aPre then
                preOut := preOut ++ aPre
                cargs' := cargs' ++ [a']
              else
                throw ("cannot hoist temporary capturing callable inside constructor argument " ++
                  s!"for '{nm}' (bind callable to a local variable first)")
        pure (preOut ++ [.decl ty nm (.ctorArgs [.call [ctorFn] isG cargs'])], nextRc)
      | .ctorArgs es =>
        let (pre, es') ← withIsolatedFnRefPre (es.mapM (rwFnRefExpr rc))
        if pre.isEmpty then pure ([.decl ty nm (.ctorArgs es')], nextRc)
        else if !preMustStayScoped rc.sym pre then
          pure (pre ++ [.decl ty nm (.ctorArgs es')], nextRc)
        else
          throw ("cannot hoist temporary capturing callable inside constructor arguments " ++
            s!"for '{nm}' (bind callable to a local variable first)")
    | .ifStmt c t e? =>
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      let t' ← rwFnRefSingleAsBlock rc t
      let e'? ← e?.mapM (rwFnRefSingleAsBlock rc)
      if cPre.isEmpty then pure ([.ifStmt c' t' e'?], rc)
      else
        let (cFlag, gStmts) ← emitHoistedCondGuard cPre c'
        pure ([.block (gStmts ++ [.ifStmt (.var cFlag) t' e'?])], rc)
    | .whileStmt c b =>
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      let b' ← rwFnRefSingleAsBlock rc b
      if cPre.isEmpty then pure ([.whileStmt c' b'], rc)
      else
        let (cFlag, gStmts) ← emitHoistedCondGuard cPre c'
        let guard := CppStmt.ifStmt (.unary .lognot (.var cFlag)) (.block [.breakStmt]) none
        pure ([.whileStmt (.boolLit true) (.block (gStmts ++ [guard] ++ unwrapFnRefBlock b'))], rc)
    | .doWhileStmt b c =>
      let b' ← rwFnRefSingleAsBlock rc b
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      if cPre.isEmpty then pure ([.doWhileStmt b' c'], rc)
      else
        let cFlag ← freshFnRefTmp "fr_dw"
        let condBlk := CppStmt.block (cPre ++ [
          .assign (.var cFlag) none (.boolLit false),
          .ifStmt c' (.block [.assign (.var cFlag) none (.boolLit true)]) none
        ])
        let bWrapped := match b' with | .block _ => .block [b'] | s => s
        let dw ← buildHoistedDoWhileStmt (fun p => freshFnRefTmp s!"fr_{p}")
          bWrapped [condBlk] (.var cFlag)
        pure ([.block [.decl (QualType.plain .bool) cFlag (.expr (.boolLit false)), dw]], rc)
    | .forStmt i? c? st? b =>
      let (iStmts, fRc) ← match i? with
        | none => pure ([], rc)
        | some (.block ss) => rwFnRefStmtList rc ss
        | some i0 => rwFnRefStmt rc i0
      let (cPre, c'?) ← withIsolatedFnRefPre (c?.mapM (rwFnRefExpr fRc))
      let stStmts ← match st? with
        | none => pure []
        | some stS => do pure (← rwFnRefStmt fRc stS).1
      let b' ← rwFnRefSingleAsBlock fRc b
      let needInitHoist :=
        iStmts.length > 1 || (iStmts.any fun | .callStmt _ _ _ _ => true | _ => false)
      if cPre.isEmpty && !needInitHoist then
        let ci? := match iStmts with | [] => none | [x] => some x | xs => some (.block xs)
        let cst? := match stStmts with | [] => none | [x] => some x | xs => some (.block xs)
        pure ([.forStmt ci? c'? cst? b'], rc)
      else
        let guardStmts ← match c'? with
          | some ce =>
            if cPre.isEmpty then
              pure [CppStmt.ifStmt (.unary .lognot ce) (.block [.breakStmt]) none]
            else
              let (cFlag, gStmts) ← emitHoistedCondGuard cPre ce
              let brk := CppStmt.ifStmt (.unary .lognot (.var cFlag)) (.block [.breakStmt]) none
              pure (gStmts ++ [brk])
          | none => pure []
        let stepAll := match stStmts with | [] => none | [x] => some x | xs => some (.block xs)
        let loop := CppStmt.forStmt none none stepAll (.block (guardStmts ++ unwrapFnRefBlock b'))
        if iStmts.isEmpty then pure ([loop], rc)
        else pure ([.block (iStmts ++ [loop])], rc)
    | .switchStmt scrut arms =>
      let (sPre, s') ← withIsolatedFnRefPre (rwFnRefExpr rc scrut)
      let arms' ← arms.mapM fun arm => do
        let (b', _) ← rwFnRefStmtList rc arm.body
        pure { arm with body := b' }
      if sPre.isEmpty then pure ([.switchStmt s' arms'], rc)
      else
        let scrutTy := (inferFnRefExprTy? rc scrut).getD (QualType.plain CppType.i64)
        let vTy := { scrutTy.stripRef with isConst := false }
        let sTmp ← freshFnRefTmp "fr_sw"
        pure ([.block [
          .decl vTy sTmp .zeroInit,
          .block (sPre ++ [.assign (.var sTmp) none s']),
          .switchStmt (.var sTmp) arms'
        ]], rc)
    | .labelStmt lbl inner =>
      let (ss, rc') ← rwFnRefStmt rc inner
      match ss with
      | [] => pure ([.labelStmt lbl .empty], rc')
      | first :: rest => pure (.labelStmt lbl first :: rest, rc')
    | .callStmt tgts [fn] isG args =>
      let (pre, (tgts', fn', isG', args')) ← withIsolatedFnRefPre do
        let t' ← AstMap.mapCallTargetLValsM (rwFnRefLVal rc) tgts
        if let some cls := parseFnRefCall? fn then
          let callee :: callArgs := args
            | throw "internal error: malformed fnref_call callStmt sentinel"
          let callee' ← rwFnRefExpr rc callee
          let callArgs' ← callArgs.mapM (rwFnRefExpr rc)
          let calleeUse ←
            if isPureFnRefCallee callee' then pure callee'
            else
              let frTmp ← freshFnRefTmp "fr_tmp"
              let clsQt := QualType.plain (.structTag [cls] false)
              emitFnRefPre (.decl clsQt frTmp (.expr callee'))
              pure (.var frTmp)
          let envE := CppExpr.field calleeUse "__env"
          if rc.sym.realFnPtr then
            let some indNm := rc.indCalleeByCls.get? cls
              | throw s!"internal error: missing cpp0::function_ref indirect callee for '{cls}'"
            let fpE := CppExpr.field calleeUse "__fn_idx"
            pure (t', [indNm], true, fpE :: envE :: callArgs')
          else
            let some tblNm := rc.tblByCls.get? cls
              | throw s!"internal error: missing cpp0::function_ref call_table for '{cls}'"
            let idxE := CppExpr.binary .sub (.field calleeUse "__fn_idx") (.intLit 1 .u true)
            pure (t', [mkCallTableCallee tblNm], true, idxE :: envE :: callArgs')
        else
          pure (t', [fn], isG, ← args.mapM (rwFnRefExpr rc))
      let nextRc := tgts'.foldl (fun acc t => match t with
        | .decl dty nm => { acc with localTys := acc.localTys.insert nm dty }
        | _ => acc) rc
      let stmt' := CppStmt.callStmt tgts' fn' isG' args'
      if pre.isEmpty then pure ([stmt'], nextRc)
      else if !stmtDeclaresVar stmt' then pure ([.block (pre ++ [stmt'])], nextRc)
      else
        let allSplitOk := tgts'.all fun
          | .decl dty _ => !dty.isRef && !tyHasRaiiOrNonCopy rc.sym dty
          | _ => true
        if allSplitOk then
          let mut preDecls : List CppStmt := []
          let mut innerTgts : List CppCallTarget := []
          let mut postDecls : List CppStmt := []
          for t in tgts' do
            match t with
            | .decl dty nm =>
              if !dty.isConst then
                preDecls := preDecls ++ [.decl dty nm .zeroInit]
                innerTgts := innerTgts ++ [.lval (.var nm)]
              else
                let rTmp ← freshFnRefTmp "fr_res"
                preDecls := preDecls ++ [.decl { dty with isConst := false } rTmp .zeroInit]
                innerTgts := innerTgts ++ [.lval (.var rTmp)]
                postDecls := postDecls ++ [.decl dty nm (.expr (.var rTmp))]
            | other => innerTgts := innerTgts ++ [other]
          let innerCall := CppStmt.callStmt innerTgts fn' isG' args'
          pure (preDecls ++ [.block (pre ++ [innerCall])] ++ postDecls, nextRc)
        else if !preMustStayScoped rc.sym pre then
          pure (pre ++ [stmt'], nextRc)
        else
          throw ("cannot hoist temporary capturing callable across non-copyable multi-return " ++
            "declaration (bind callable to a local variable first)")
    | other =>
      let (pre, other') ← withIsolatedFnRefPre
        (AstMap.mapStmtChildrenM (rwFnRefExpr rc) (rwFnRefLVal rc)
          (fun sub => rwFnRefSingleAsBlock rc sub) other)
      if pre.isEmpty then pure ([other'], rc)
      else if stmtDeclaresVar other' then
        if !preMustStayScoped rc.sym pre then pure (pre ++ [other'], rc)
        else
          throw ("cannot hoist temporary capturing callable across declaration " ++
            "(bind callable to a local variable first)")
      else pure ([.block (pre ++ [other'])], rc)
end

private def rwFnRefStandaloneExpr (rc : FnRefRewriteCtx) (e : CppExpr) :
    Except String CppExpr := do
  let ((pre, e'), _) ← (withIsolatedFnRefPre (rwFnRefExpr rc e)).run {}
  if !pre.isEmpty then
    throw "temporary callable or indirect cpp0::function_ref call outside statement body"
  pure e'

private def rwFnRefBodyStmts (rc : FnRefRewriteCtx) (ss : List CppStmt) :
    Except String (List CppStmt) := do
  let ((ss', _), _) ← (rwFnRefStmtList rc ss).run {}
  pure ss'

private def synthesizeFnRefThunk (sym : SymbolTable) (thNm : String) (isStaticThunk : Bool)
    (retTy : QualType) (namedArgs : List ParamDecl) (tgt : FnRefTargetSpec) :
    FnDecl × FnInfo :=
  let envParam : ParamDecl := { ty := voidPtrQualTy, name := some "__env" }
  let thParams := envParam :: namedArgs
  let argExprs : List CppExpr := namedArgs.zipIdx.map fun (p, k) =>
    .var (p.name.getD s!"__fa_{k}")
  let body : List CppStmt := match tgt with
    | .staticFn tgtMangled =>
      if retTy.ty == .void then [.callStmt [] [tgtMangled] true argExprs]
      else [.retStmt [.call [tgtMangled] true argExprs]]
    | .objMethod callableCls opCallMangled isConst =>
      let mi? := findMethodByMangled sym opCallMangled
      let useVirt := match sym.classes.get? callableCls, mi? with
        | some ci, some (_, mi) =>
          ci.isPolymorphic && mi.isVirtual && !ci.isFinal && !mi.isFinal && mi.vtableName.isSome
        | _, _ => false
      let targetCls :=
        if useVirt then callableCls
        else match mi? with | some (declCls, _) => declCls | none => callableCls
      let effConst := isConst || (mi?.map (·.2.isConst) |>.getD false)
      let ptrTy := QualType.plain (.ptr { ty := .structTag [targetCls] false, isConst := effConst })
      let ptrExpr := CppExpr.cast ptrTy (.var "__env")
      let dispatchMeth :=
        if useVirt then mkVirtDispatchTag callableCls opCallMangled else opCallMangled
      let callE := CppExpr.arrowMethodCall ptrExpr dispatchMeth argExprs
      if retTy.ty == .void then [.exprStmt callE]
      else [.retStmt [callE]]
  let fd : FnDecl := {
    name := thNm, isStatic := isStaticThunk, isInline := false
    retTy, params := thParams, body := some body
  }
  let fi : FnInfo := {
    mangledName := thNm, stem := thNm, rawName := thNm
    retTy, params := thParams, isStatic := isStaticThunk, isInline := false, hasDef := true
  }
  (fd, fi)

private def unitHasFnRefClass (unit : CppUnit) : Bool :=
  unit.decls.any fun
    | .classDecl cd => cd.name.startsWith fnRefClsPrefix
    | _ => false

/-- Cross-TU unified `cpp0::function_ref` dispatch plan built across all TUs before Pass 3.5b when
linking multiple translation units. -/
structure GlobalFnRefPlan : Type where
  thunkNamesByCls : Std.HashMap String (List String) := {}
  tagByClsKey : Std.HashMap (String × Option Nat × FnRefTargetSpec) Nat := {}
  thunkByClsKey : Std.HashMap (String × Option Nat × FnRefTargetSpec) String := {}
  tuPrivStatics : Array (Std.HashSet String) := #[]
  deriving Inhabited

private def fnRefGlobalKey (tuIdx : Nat) (priv : Std.HashSet String) (tgt : FnRefTargetSpec) :
    Option Nat × FnRefTargetSpec :=
  match tgt with
  | .staticFn fn => if priv.contains fn then (some tuIdx, tgt) else (none, tgt)
  | .objMethod _ opCallMangled _ =>
    if priv.contains opCallMangled then (some tuIdx, tgt) else (none, tgt)

private def scanFnRefUnit (sym0 : SymbolTable) (unit0 : CppUnit) : FnRefScan := Id.run do
  let mut scan : FnRefScan := {}
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      for p in fd.params do
        if let some de := p.defaultVal then
          scan := scanFnRefExpr sym0 de scan
      if let some b := fd.body then
        for s in b do
          scan := scanFnRefStmt sym0 s scan
    | .classDecl cd =>
      for (_, de) in cd.fieldDefaults do
        scan := scanFnRefExpr sym0 de scan
      for c in cd.ctors do
        for p in c.params do
          if let some de := p.defaultVal then
            scan := scanFnRefExpr sym0 de scan
        for mi in c.inits do
          for a in mi.args do
            scan := scanFnRefExpr sym0 a scan
        if let some b := c.body then
          for s in b do
            scan := scanFnRefStmt sym0 s scan
      for m in cd.methods do
        for p in m.params do
          if let some de := p.defaultVal then
            scan := scanFnRefExpr sym0 de scan
        if let some b := m.body then
          for s in b do
            scan := scanFnRefStmt sym0 s scan
      if let some dt := cd.dtor then
        if let some b := dt.body then
          for s in b do
            scan := scanFnRefStmt sym0 s scan
    | .constTable td =>
      for ie in td.init do
        scan := scanFnRefExpr sym0 ie scan
    | _ => pure ()
  scan

/-- Build a unified cross-TU `cpp0::function_ref` dispatch plan assigning consistent 1-based tags
and global thunk lists across all TUs (isolating TU-private `static` targets per TU). -/
def buildGlobalFnRefPlan (tus : Array (SymbolTable × CppUnit))
    (tuPrivStatics : Array (Std.HashSet String)) : GlobalFnRefPlan := Id.run do
  let effPriv := augmentPreMultiTuPrivStatics tus tuPrivStatics
  let mut thunkNamesByCls : Std.HashMap String (List String) := {}
  let mut tagByClsKey : Std.HashMap (String × Option Nat × FnRefTargetSpec) Nat := {}
  let mut thunkByClsKey : Std.HashMap (String × Option Nat × FnRefTargetSpec) String := {}
  for i in [:tus.size] do
    let (sym_i, unit_i) := tus[i]!
    let scan := scanFnRefUnit sym_i unit_i
    let priv := effPriv[i]?.getD {}
    for clsNm in scan.clsOrder do
      let sigKey := (clsNm.drop fnRefClsPrefix.length).toString
      for tgt in scan.targetsByCls.getD clsNm [] do
        let (owner?, tgtKey) := fnRefGlobalKey i priv tgt
        let fullKey := (clsNm, owner?, tgtKey)
        if !tagByClsKey.contains fullKey then
          let prev := thunkNamesByCls.getD clsNm []
          let gIdx := prev.length
          let thNm := match owner? with
            | some ti => s!"__cpp0_fnref_th_tu{ti}_{sigKey}_{gIdx}"
            | none => s!"__cpp0_fnref_th_{sigKey}_{gIdx}"
          thunkNamesByCls := thunkNamesByCls.insert clsNm (prev ++ [thNm])
          tagByClsKey := tagByClsKey.insert fullKey (gIdx + 1)
          thunkByClsKey := thunkByClsKey.insert fullKey thNm
  { thunkNamesByCls, tagByClsKey, thunkByClsKey, tuPrivStatics := effPriv }

/-- Pass 3.5b entry point: enforces `function_ref` 6-GPR / 7-ret ABI ceilings, synthesizes
non-inline forwarding thunks and `PendingVTable` dispatch tables, hoists temporary callables into
full-expression RAII blocks, and strips `__fnref_sig` marker methods. When `globalPlan?` is
`some plan` (multi-TU mode), uses globally unified tags and `__cpp0_fnreftbl_{sigKey}` tables. -/
def resolveFnRefTables (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit)
    (globalPlan? : Option GlobalFnRefPlan := none) :
    Except String (CppUnit × SymbolTable × List PendingVTable) := do
  -- 1. Scan unit0 for all function_ref bind & call sentinels
  let scan := scanFnRefUnit sym0 unit0
  if scan.clsOrder.isEmpty && !unitHasFnRefClass unit0 then
    return (unit0, sym0, [])

  -- 2. Validate ABI, build forwarding thunks & PendingVTables
  let mut sym := sym0
  let mut rc : FnRefRewriteCtx := { sym := sym0 }
  let mut fnRefTables : List PendingVTable := []
  let mut thunkDecls : List CppDecl := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__fidx" }
  let envParam : ParamDecl := { ty := voidPtrQualTy, name := some "__env" }
  let tuPriv := match globalPlan? with
    | some gp => gp.tuPrivStatics[tuIdx]?.getD {}
    | none => {}
  for clsNm in scan.clsOrder do
    let clsQt := QualType.plain (.structTag [clsNm] false)
    let some (_, retTy, paramTys) := lookupFnRefSig? sym0 clsQt
      | throw s!"internal error: missing cpp0::function_ref signature for '{clsNm}'"
    checkFnRefTableAbi sym0 retTy paramTys
    let sigKey := (clsNm.drop fnRefClsPrefix.length).toString
    let namedArgs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
      let isOwnedRaii := !pt.isAnyRef && (
        stdTyNeedsRaiiDtor sym0 pt ||
        (classNameOfQualType? sym0 pt).any fun cls =>
          (sym0.classes.get? cls).any (·.needsDtor))
      { ty := pt, name := some (if isOwnedRaii then s!"__fa_{k}__mvin" else s!"__fa_{k}") }
    let targets := scan.targetsByCls.getD clsNm []
    let mut localThunkNames : List String := []
    for j in [:targets.length] do
      let tgt := targets[j]!
      let (tag, thNm, isStat) ← match globalPlan? with
        | some gp =>
          let (owner?, tgtKey) := fnRefGlobalKey tuIdx tuPriv tgt
          let fullKey := (clsNm, owner?, tgtKey)
          let some t := gp.tagByClsKey.get? fullKey
            | throw s!"internal error: missing global cpp0::function_ref tag for '{clsNm}'"
          let some nm := gp.thunkByClsKey.get? fullKey
            | throw s!"internal error: missing global cpp0::function_ref thunk for '{clsNm}'"
          pure (t, nm, false)
        | none =>
          pure (j + 1, s!"__cpp0_fnref_th_tu{tuIdx}_{sigKey}_{j}", true)
      rc := {
        rc with
        tagByClsTarget := rc.tagByClsTarget.insert (clsNm, tgt) tag
        thunkByClsTarget := rc.thunkByClsTarget.insert (clsNm, tgt) thNm
      }
      let (thFd, thFi) := synthesizeFnRefThunk sym0 thNm isStat retTy namedArgs tgt
      sym := { sym with fnByMangled := sym.fnByMangled.insert thFd.name thFi }
      localThunkNames := localThunkNames ++ [thFd.name]
      thunkDecls := thunkDecls ++ [.fnDecl thFd]
    if scan.calledCls.contains clsNm then
      let thParams := envParam :: namedArgs
      if sym0.realFnPtr then
        let calleeNm := match globalPlan? with
          | some _ => mkIndCallCallee s!"fnref_{sigKey}"
          | none => mkIndCallCallee s!"fnref_tu{tuIdx}_{sigKey}"
        rc := { rc with indCalleeByCls := rc.indCalleeByCls.insert clsNm calleeNm }
        let fpParam : ParamDecl :=
          { ty := QualType.plain (.fnPtr retTy (voidPtrQualTy :: paramTys)), name := some "__fp" }
        let indFi : FnInfo := {
          mangledName := calleeNm, stem := calleeNm, rawName := calleeNm
          retTy, params := fpParam :: thParams, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm indFi }
      else
        let (tblNm, tblTargets) := match globalPlan? with
          | some gp =>
            (s!"__cpp0_fnreftbl_{sigKey}", gp.thunkNamesByCls.getD clsNm [])
          | none =>
            (s!"__cpp0_fnreftbl_tu{tuIdx}_{sigKey}", localThunkNames)
        rc := { rc with tblByCls := rc.tblByCls.insert clsNm tblNm }
        let calleeNm := mkCallTableCallee tblNm
        let tblFi : FnInfo := {
          mangledName := calleeNm, stem := calleeNm, rawName := tblNm
          retTy, params := idxParam :: thParams, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm tblFi }
        fnRefTables := fnRefTables ++ [{
          name := tblNm, thisParam? := none, params := thParams, retTy, targets := tblTargets
        }]

  -- 3. Rewrite sentinels, hoist temporary callables, and strip `__fnref_sig` markers
  let rcFinal := { rc with sym }
  let decls' ← unit0.decls.mapM fun d => do
    match d with
    | .fnDecl fd =>
      let fnRc := rcFinal.withParams fd.params
      let params' ← fd.params.mapM fun p => do
        pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
      let body' ← fd.body.mapM (rwFnRefBodyStmts fnRc)
      pure (.fnDecl { fd with params := params', body := body' })
    | .classDecl cd =>
      if cd.isForwardDecl then return d
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← rwFnRefStandaloneExpr rcFinal e)
      let ctors' ← cd.ctors.mapM fun c => do
        let cRc := rcFinal.withParams c.params (some cd.name) false
        let ps' ← c.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
        let ins' ← c.inits.mapM fun mi => do
          pure { mi with args := ← mi.args.mapM (rwFnRefStandaloneExpr cRc) }
        let b' ← c.body.mapM (rwFnRefBodyStmts cRc)
        pure { c with params := ps', inits := ins', body := b' }
      let rawMethods :=
        if cd.name.startsWith fnRefClsPrefix then
          cd.methods.filter (·.name != fnRefSigMethName)
        else cd.methods
      let meths' ← rawMethods.mapM fun m => do
        let mRc := rcFinal.withParams m.params (if m.isStatic then none else some cd.name) m.isConst
        let ps' ← m.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
        let b' ← m.body.mapM (rwFnRefBodyStmts mRc)
        pure { m with params := ps', body := b' }
      let dtor' ← cd.dtor.mapM fun dt => do
        let dRc := rcFinal.withParams [] (some cd.name) false
        pure { dt with body := ← dt.body.mapM (rwFnRefBodyStmts dRc) }
      pure (.classDecl {
        cd with fieldDefaults := fDefs', ctors := ctors', methods := meths', dtor := dtor'
      })
    | .constTable td =>
      pure (.constTable { td with init := ← td.init.mapM (rwFnRefStandaloneExpr rcFinal) })
    | other => pure other
  pure ({ decls := decls' ++ thunkDecls }, sym, fnRefTables)

end LeanQbe.T.Frontend.C0.Cpp
