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

private def ensureFnRefClass (retTy : QualType) (paramTys : List QualType) : FnRefPrepM String := do
  let nRet := normFnPtrRetTy retTy
  let nPs := paramTys.map normFnPtrParamTy
  let sigKey := fnPtrSigKey nRet nPs
  let clsNm := s!"{fnRefClsPrefix}{sigKey}"
  let st ← get
  if st.seenCls.contains clsNm then
    return clsNm
  let u32Ty := QualType.plain CppType.u32
  let namedPs : List ParamDecl := nPs.zipIdx.map fun (pt, k) =>
    { ty := pt, name := some s!"__fp_{k}" }
  let c0Fields : List FieldDecl := [
    { name := some "__env", ty := .ptr .void },
    { name := some "__fn_idx", ty := C0Type.u32 }
  ]
  let lay ← MonadExcept.ofExcept (layoutAggregate {} false c0Fields)
  let cd : ClassDecl := {
    name := clsNm
    isClass := false
    fields := [
      { name := some "__env", ty := voidPtrQualTy },
      { name := some "__fn_idx", ty := u32Ty }
    ]
    ctors := [
      {
        className := clsNm
        params := [
          { ty := voidPtrQualTy, name := some "__e", defaultVal := some .nullptr },
          { ty := u32Ty, name := some "__i", defaultVal := some (.intLit 0 .u true) }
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
      body := some [.retStmt [.binary .ne (.arrow .thisExpr "__fn_idx") (.intLit 0 .u true)]]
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
    kind := .sroa [("__env", voidPtrQualTy), ("__fn_idx", u32Ty)]
    sizeBytes := lay.size
    alignBytes := lay.align
    fieldLocs := lay.fields
    fields := [
      { name := "__env", ty := voidPtrQualTy },
      { name := "__fn_idx", ty := u32Ty }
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

private partial def prepRewriteQual (qt : QualType) : FnRefPrepM QualType := do
  match isFnRefType? qt with
  | some (retTy, paramTys) =>
    let ret' ← prepRewriteQual retTy
    let ps' ← paramTys.mapM prepRewriteQual
    let clsNm ← ensureFnRefClass ret' ps'
    pure { ty := .structTag [clsNm] false, isConst := qt.isConst }
  | none =>
    let ty' ← match qt.ty with
      | .ptr e => pure (.ptr (← prepRewriteQual e))
      | .ref e => pure (.ref (← prepRewriteQual e))
      | .rvalRef e => pure (.rvalRef (← prepRewriteQual e))
      | .array e len? => pure (.array (← prepRewriteQual e) len?)
      | .tuple ts => pure (.tuple (← ts.mapM prepRewriteQual))
      | .optional e => pure (.optional (← prepRewriteQual e))
      | .expected ok err => pure (.expected (← prepRewriteQual ok) (← prepRewriteQual err))
      | .span e => pure (.span (← prepRewriteQual e))
      | .uniquePtr e => pure (.uniquePtr (← prepRewriteQual e))
      | .boringArray e => pure (.boringArray (← prepRewriteQual e))
      | .inplaceVector e cap => pure (.inplaceVector (← prepRewriteQual e) cap)
      | .fnPtr ret ps => pure (.fnPtr (← prepRewriteQual ret) (← ps.mapM prepRewriteQual))
      | .anonAggregate isU fs =>
        let fs' ← fs.mapM fun f => do pure { f with ty := ← prepRewriteQual f.ty }
        pure (.anonAggregate isU fs')
      | .arrayExpr e lenE => pure (.arrayExpr (← prepRewriteQual e) lenE)
      | .inplaceVectorExpr e capE => pure (.inplaceVectorExpr (← prepRewriteQual e) capE)
      | other => pure other
    pure { qt with ty := ty' }

mutual
  private partial def prepRewriteExpr (e : CppExpr) : FnRefPrepM CppExpr := do
    match e with
    | .ctorCall ty args =>
      let args' ← args.mapM prepRewriteExpr
      if let some (retTy, paramTys) := isFnRefType? ty then
        let ret' ← prepRewriteQual retTy
        let ps' ← paramTys.mapM prepRewriteQual
        let clsNm ← ensureFnRefClass ret' ps'
        match args' with
        | [arg] => pure (.call [mkFnRefCtorSentinel clsNm] true [arg])
        | [] => pure (.ctorCall (QualType.plain (.structTag [clsNm] false)) [])
        | _ => pure (.ctorCall { ty := .structTag [clsNm] false, isConst := ty.isConst } args')
      else
        pure (.ctorCall (← prepRewriteQual ty) args')
    | other => AstMap.mapExprTypesAndChildrenM prepRewriteQual prepRewriteExpr other

  private partial def prepRewriteLVal (lv : CppLVal) : FnRefPrepM CppLVal :=
    AstMap.mapLValExprsM prepRewriteExpr lv

  private partial def prepRewriteStmt (s : CppStmt) : FnRefPrepM CppStmt := do
    match s with
    | .ctorDecl ty nm args =>
      let args' ← args.mapM prepRewriteExpr
      if let some (retTy, paramTys) := isFnRefType? ty then
        let ret' ← prepRewriteQual retTy
        let ps' ← paramTys.mapM prepRewriteQual
        let clsNm ← ensureFnRefClass ret' ps'
        let structQt : QualType := { ty := .structTag [clsNm] false, isConst := ty.isConst }
        match args' with
        | [arg] => pure (.decl structQt nm (.expr (.call [mkFnRefCtorSentinel clsNm] true [arg])))
        | [] => pure (.ctorDecl structQt nm [])
        | _ => pure (.ctorDecl structQt nm args')
      else
        pure (.ctorDecl (← prepRewriteQual ty) nm args')
    | .decl ty nm init =>
      let init' ← AstMap.mapInitValExprsM prepRewriteExpr init
      if let some (retTy, paramTys) := isFnRefType? ty then
        let ret' ← prepRewriteQual retTy
        let ps' ← paramTys.mapM prepRewriteQual
        let clsNm ← ensureFnRefClass ret' ps'
        let structQt : QualType := { ty := .structTag [clsNm] false, isConst := ty.isConst }
        match init' with
        | .ctorArgs [arg] =>
          pure (.decl structQt nm (.expr (.call [mkFnRefCtorSentinel clsNm] true [arg])))
        | _ => pure (.decl structQt nm init')
      else
        pure (.decl (← prepRewriteQual ty) nm init')
    | .autoDecl ty nm init =>
      pure (.autoDecl (← prepRewriteQual ty) nm (← prepRewriteExpr init))
    | .rangeFor ty nm r b =>
      pure (.rangeFor (← prepRewriteQual ty) nm (← prepRewriteExpr r) (← prepRewriteStmt b))
    | .tryStmt ty nm e =>
      pure (.tryStmt (← prepRewriteQual ty) nm (← prepRewriteExpr e))
    | .usingStmt (.typeAlias alias tgt) =>
      pure (.usingStmt (.typeAlias alias (← prepRewriteQual tgt)))
    | .callStmt tgts fn isG args =>
      let tgts' ← tgts.mapM fun
        | .decl dty nm => do pure (.decl (← prepRewriteQual dty) nm)
        | .lval lv => do pure (.lval (← prepRewriteLVal lv))
        | .discard => pure .discard
      pure (.callStmt tgts' fn isG (← args.mapM prepRewriteExpr))
    | other =>
      AstMap.mapStmtChildrenM prepRewriteExpr prepRewriteLVal prepRewriteStmt other
end

private def prepRewriteParam (p : ParamDecl) : FnRefPrepM ParamDecl := do
  pure {
    p with
    ty := ← prepRewriteQual p.ty
    defaultVal := ← p.defaultVal.mapM prepRewriteExpr
  }

private def prepRewriteFnDecl (fd : FnDecl) : FnRefPrepM FnDecl := do
  pure {
    fd with
    retTy := ← prepRewriteQual fd.retTy
    params := ← fd.params.mapM prepRewriteParam
    body := ← fd.body.mapM (·.mapM prepRewriteStmt)
  }

private def prepRewriteCtorDecl (c : CtorDecl) : FnRefPrepM CtorDecl := do
  let ps' ← c.params.mapM prepRewriteParam
  let ins' ← c.inits.mapM fun mi => do
    pure { mi with args := ← mi.args.mapM prepRewriteExpr }
  let b' ← c.body.mapM (·.mapM prepRewriteStmt)
  pure { c with params := ps', inits := ins', body := b' }

private def prepRewriteOpDecl (od : OperatorDecl) : FnRefPrepM OperatorDecl := do
  pure {
    od with
    retTy := ← prepRewriteQual od.retTy
    params := ← od.params.mapM prepRewriteParam
    body := ← od.body.mapM (·.mapM prepRewriteStmt)
  }

private def prepRewriteAssignOpDecl (aop : AssignOpDecl) : FnRefPrepM AssignOpDecl := do
  pure {
    aop with
    retTy := ← prepRewriteQual aop.retTy
    param := ← prepRewriteParam aop.param
    body := ← aop.body.mapM (·.mapM prepRewriteStmt)
  }

private partial def prepRewriteDecl (d : CppDecl) : FnRefPrepM CppDecl := do
  match d with
  | .namespaceDecl path inner => pure (.namespaceDecl path (← inner.mapM prepRewriteDecl))
  | .externCDecl inner => pure (.externCDecl (← inner.mapM prepRewriteDecl))
  | .usingDecl (.typeAlias alias tgt) =>
    pure (.usingDecl (.typeAlias alias (← prepRewriteQual tgt)))
  | .typedefDecl nm ty => pure (.typedefDecl nm (← prepRewriteQual ty))
  | .classDecl cd =>
    let fields' ← cd.fields.mapM fun f => do pure { f with ty := ← prepRewriteQual f.ty }
    let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do pure (nm, ← prepRewriteExpr e)
    let ctors' ← cd.ctors.mapM prepRewriteCtorDecl
    let dtor' ← cd.dtor.mapM fun dt => do
      pure { dt with body := ← dt.body.mapM (·.mapM prepRewriteStmt) }
    let methods' ← cd.methods.mapM fun m => do
      pure {
        m with
        retTy := ← prepRewriteQual m.retTy
        params := ← m.params.mapM prepRewriteParam
        body := ← m.body.mapM (·.mapM prepRewriteStmt)
      }
    let aops' ← cd.assignOps.mapM prepRewriteAssignOpDecl
    let ops' ← cd.operators.mapM prepRewriteOpDecl
    let consts' ← cd.consts.mapM fun c => do
      pure { c with ty := ← prepRewriteQual c.ty, init := ← prepRewriteExpr c.init }
    let aliases' ← cd.typeAliases.mapM fun (anm, aty) => do
      pure (anm, ← prepRewriteQual aty)
    let nested' ← cd.nestedDecls.mapM prepRewriteDecl
    let asserts' ← cd.staticAsserts.mapM fun (ce, msg) => do
      pure (← prepRewriteExpr ce, msg)
    pure (.classDecl {
      cd with
      fields := fields', fieldDefaults := fDefs', ctors := ctors', dtor := dtor'
      methods := methods', assignOps := aops', operators := ops', consts := consts'
      typeAliases := aliases', nestedDecls := nested', staticAsserts := asserts'
    })
  | .enumDecl ed =>
    let bt' ← ed.baseTy.mapM prepRewriteQual
    let items' ← ed.items.mapM fun it => do pure { it with val := ← it.val.mapM prepRewriteExpr }
    pure (.enumDecl { ed with baseTy := bt', items := items' })
  | .constexprDecl cd =>
    pure (.constexprDecl {
      cd with ty := ← prepRewriteQual cd.ty, init := ← prepRewriteExpr cd.init
    })
  | .fnDecl fd => pure (.fnDecl (← prepRewriteFnDecl fd))
  | .operatorDecl od => pure (.operatorDecl (← prepRewriteOpDecl od))
  | .outOfLineCtor qc c => pure (.outOfLineCtor qc (← prepRewriteCtorDecl c))
  | .outOfLineDtor qc dt =>
    pure (.outOfLineDtor qc { dt with body := ← dt.body.mapM (·.mapM prepRewriteStmt) })
  | .outOfLineAssignOp qc aop => pure (.outOfLineAssignOp qc (← prepRewriteAssignOpDecl aop))
  | .constTable td =>
    pure (.constTable {
      td with
      elemTy := ← prepRewriteQual td.elemTy
      lenExpr := ← td.lenExpr.mapM prepRewriteExpr
      init := ← td.init.mapM prepRewriteExpr
    })
  | .staticAssert c msg => pure (.staticAssert (← prepRewriteExpr c) msg)
  | other => pure other

private def prepRewriteScopeUsings (u : ScopeUsings) : FnRefPrepM ScopeUsings := do
  let mut aliases' : Std.HashMap String QualType := {}
  for (k, t) in u.typeAliases.toList do
    aliases' := aliases'.insert k (← prepRewriteQual t)
  pure { u with typeAliases := aliases' }

private def prepRewriteFnInfo (fi : FnInfo) : FnRefPrepM FnInfo := do
  pure {
    fi with
    retTy := ← prepRewriteQual fi.retTy
    params := ← fi.params.mapM prepRewriteParam
  }

private def prepRewriteMethodInfo (mi : MethodInfo) : FnRefPrepM MethodInfo := do
  pure {
    mi with
    retTy := ← prepRewriteQual mi.retTy
    params := ← mi.params.mapM prepRewriteParam
  }

private def prepRewriteClassInfo (ci : ClassInfo) : FnRefPrepM ClassInfo := do
  let kind' ← match ci.kind with
    | .sroa fs =>
      let fs' ← fs.mapM fun (nm, t) => do pure (nm, ← prepRewriteQual t)
      pure (.sroa fs')
    | other => pure other
  let fields' ← ci.fields.mapM fun f => do pure { f with ty := ← prepRewriteQual f.ty }
  let ctors' ← ci.ctors.mapM fun c => do
    pure { c with params := ← c.params.mapM prepRewriteParam }
  let mut meths' : Std.HashMap String (List MethodInfo) := {}
  for (mNm, mis) in ci.methods.toList do
    meths' := meths'.insert mNm (← mis.mapM prepRewriteMethodInfo)
  let ops' ← ci.operators.mapM fun (op, mi) => do pure (op, ← prepRewriteMethodInfo mi)
  let mut consts' : Std.HashMap String (QualType × Int) := {}
  for (k, (t, v)) in ci.consts.toList do
    consts' := consts'.insert k (← prepRewriteQual t, v)
  let mut aliases' : Std.HashMap String QualType := {}
  for (k, t) in ci.typeAliases.toList do
    aliases' := aliases'.insert k (← prepRewriteQual t)
  pure {
    ci with
    kind := kind', fields := fields', ctors := ctors'
    methods := meths', operators := ops', consts := consts', typeAliases := aliases'
  }

private def prepRewriteSymbolTable (sym0 : SymbolTable) : FnRefPrepM SymbolTable := do
  let mut typedefs' : Std.HashMap String QualType := {}
  for (k, t) in sym0.typedefs.toList do
    typedefs' := typedefs'.insert k (← prepRewriteQual t)
  let mut nsTypes' : Std.HashMap String (Std.HashMap String QualType) := {}
  for (ns, mp) in sym0.nsTypes.toList do
    let mut mp' : Std.HashMap String QualType := {}
    for (k, t) in mp.toList do
      mp' := mp'.insert k (← prepRewriteQual t)
    nsTypes' := nsTypes'.insert ns mp'
  let mut consts' : Std.HashMap String (QualType × Int) := {}
  for (k, (t, v)) in sym0.consts.toList do
    consts' := consts'.insert k (← prepRewriteQual t, v)
  let mut nsConsts' : Std.HashMap String (Std.HashMap String (QualType × Int)) := {}
  for (ns, mp) in sym0.nsConsts.toList do
    let mut mp' : Std.HashMap String (QualType × Int) := {}
    for (k, (t, v)) in mp.toList do
      mp' := mp'.insert k (← prepRewriteQual t, v)
    nsConsts' := nsConsts'.insert ns mp'
  let mut constTables' : Std.HashMap String (QualType × Nat) := {}
  for (k, (t, n)) in sym0.constTables.toList do
    constTables' := constTables'.insert k (← prepRewriteQual t, n)
  let mut fnOverloads' : Std.HashMap String (List FnInfo) := {}
  for (stem, fis) in sym0.fnOverloads.toList do
    fnOverloads' := fnOverloads'.insert stem (← fis.mapM prepRewriteFnInfo)
  let mut fnByMangled' : Std.HashMap String FnInfo := {}
  for (mNm, fi) in sym0.fnByMangled.toList do
    fnByMangled' := fnByMangled'.insert mNm (← prepRewriteFnInfo fi)
  let freeOps' ← sym0.freeOperators.mapM fun (op, fi) => do
    pure (op, ← prepRewriteFnInfo fi)
  let mut classes' : Std.HashMap String ClassInfo := {}
  for (cNm, ci) in sym0.classes.toList do
    classes' := classes'.insert cNm (← prepRewriteClassInfo ci)
  let mut enums' : Std.HashMap String EnumInfo := {}
  for (eNm, ei) in sym0.enums.toList do
    enums' := enums'.insert eNm { ei with baseTy := ← prepRewriteQual ei.baseTy }
  let mut nsUsings' : Std.HashMap String ScopeUsings := {}
  for (k, u) in sym0.nsUsings.toList do
    nsUsings' := nsUsings'.insert k (← prepRewriteScopeUsings u)
  let mut fnScopeUsings' : Std.HashMap String ScopeUsings := {}
  for (k, u) in sym0.fnScopeUsings.toList do
    fnScopeUsings' := fnScopeUsings'.insert k (← prepRewriteScopeUsings u)
  let defAsserts' ← sym0.deferredStaticAsserts.mapM fun (ns, us, c, msg) => do
    pure (ns, ← prepRewriteScopeUsings us, ← prepRewriteExpr c, msg)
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
    let decls' ← unit0.decls.mapM prepRewriteDecl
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
    let ce ← checkStdOrBaseCompat ctx.sym pt a "argument to cpp0::function_ref call" abi?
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
      let ce ← checkStdOrBaseCompat ctx.sym p.ty a s!"argument to '{fi.mangledName}'" abi?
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
        let ce ← coerceAssignCompat ctx.sym structQt a "cpp0::function_ref constructor"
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
    if lIsFnRef && rNull then
      return some {
        expr := .binary op (.field tl.expr "__fn_idx") (.intLit 0 .u true)
        ty := QualType.plain .bool
      }
    if rIsFnRef && lNull then
      return some {
        expr := .binary op (.field tr.expr "__fn_idx") (.intLit 0 .u true)
        ty := QualType.plain .bool
      }
    throw "cpp0::function_ref can only be compared with 'nullptr' using '==' or '!='"

  resolveUnaryOp := fun ctx op ts => do
    if (lookupFnRefSig? ctx.sym ts.ty).isNone then
      return none
    match op with
    | .lognot =>
      pure (some {
        expr := .binary .eq (.field ts.expr "__fn_idx") (.intLit 0 .u true)
        ty := QualType.plain .bool
      })
    | .neg | .pos | .bitnot =>
      throw (s!"cannot apply unary arithmetic/bitwise operator to cpp0::function_ref " ++
        s!"'{ppQualType ts.ty.stripRef}'")
    | _ => pure none

  resolveCondConv := fun ctx te => do
    if (lookupFnRefSig? ctx.sym te.ty).isSome then
      return some {
        expr := .binary .ne (.field te.expr "__fn_idx") (.intLit 0 .u true)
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

private inductive FnRefTargetSpec : Type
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
    pure ((comps.filter fun c => c.ty != .f64).length)
  else if let some (_, flat) := sroaFieldsOfValueQual? sym qt then
    pure ((flat.filter fun (_, c) => c.ty != .f64).length)
  else if qt.ty == .f64 then
    pure 0
  else
    pure 1

private def countFnRefRetRegs (sym : SymbolTable) (retTy : QualType) : Except String Nat := do
  if retTy.ty == .void then pure 0
  else if isStdSroaQualTy retTy then
    pure (← sroaComponents sym retTy).length
  else if let some (_, flat) := sroaFieldsOfValueQual? sym retTy then
    pure flat.length
  else match retTy.ty with
    | .tuple ts => pure ts.length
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
  tblByCls : Std.HashMap String String := {}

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

private def inferFnRefTernaryBranchTy? (sym : SymbolTable) : CppExpr → Option QualType
  | .call [fn] _ _ =>
    if let some cls := parseFnRefBindNull? fn then some (QualType.plain (.structTag [cls] false))
    else if let some (cls, _) := parseFnRefBindStatic? fn then
      some (QualType.plain (.structTag [cls] false))
    else if let some (cls, _, _, _) := parseFnRefBindObj? fn then
      some (QualType.plain (.structTag [cls] false))
    else if let some (cls, _, _) := parseFnRefBindTemp? fn then
      some (QualType.plain (.structTag [cls] false))
    else if let some cls := parseFnRefCall? fn then
      (lookupFnRefSig? sym (QualType.plain (.structTag [cls] false))).map (·.2.1)
    else none
  | _ => none

private def stmtDeclaresVar : CppStmt → Bool
  | .decl _ _ _ | .autoDecl _ _ _ | .ctorDecl _ _ _ | .structBindDecl _ _ _ _
  | .tryStmt _ _ _ => true
  | .callStmt tgts _ _ _ => tgts.any fun | .decl _ _ => true | _ => false
  | _ => false

mutual
  private partial def rwFnRefExpr (rc : FnRefRewriteCtx) (e : CppExpr) : FnRefRwM CppExpr := do
    match e with
    | .call [fn] isG args =>
      if let some cls := parseFnRefBindNull? fn then
        if !args.isEmpty then
          throw "internal error: malformed fnref_bind_null sentinel"
        return .call [s!"{cls}__ctor__sroa"] true [.nullptr, .intLit 0 .u true]
      if let some (cls, tgt) := parseFnRefBindStatic? fn then
        if !args.isEmpty then
          throw "internal error: malformed fnref_bind_static sentinel"
        let some tag := rc.tagByClsTarget.get? (cls, .staticFn tgt)
          | throw s!"internal error: missing cpp0::function_ref tag for '{tgt}'"
        return .call [s!"{cls}__ctor__sroa"] true [.nullptr, .intLit (Int.ofNat tag) .u true]
      if let some (cls, callableCls, opCallMangled, isConst) := parseFnRefBindObj? fn then
        let [objExpr] := args
          | throw "internal error: malformed fnref_bind_obj sentinel"
        let some tag := rc.tagByClsTarget.get? (cls, .objMethod callableCls opCallMangled isConst)
          | throw s!"internal error: missing cpp0::function_ref tag for '{callableCls}'"
        let objExpr' ← rwFnRefExpr rc objExpr
        let envE := CppExpr.cast voidPtrQualTy (.unary .addrOf objExpr')
        return .call [s!"{cls}__ctor__sroa"] true [envE, .intLit (Int.ofNat tag) .u true]
      if let some (cls, callableCls, opCallMangled) := parseFnRefBindTemp? fn then
        let [ctorExpr] := args
          | throw "internal error: malformed fnref_bind_temp sentinel"
        let isC := opCallIsConst rc.sym opCallMangled
        let some tag := rc.tagByClsTarget.get? (cls, .objMethod callableCls opCallMangled isC)
          | throw s!"internal error: missing cpp0::function_ref tag for temp '{callableCls}'"
        let ctorExpr' ← rwFnRefExpr rc ctorExpr
        let tmpNm ← freshFnRefTmp "fnref_tmp"
        let declS ← MonadExcept.ofExcept (buildTempCallableDecl rc.sym callableCls tmpNm ctorExpr')
        emitFnRefPre declS
        let envE := CppExpr.cast voidPtrQualTy (.unary .addrOf (.var tmpNm))
        return .call [s!"{cls}__ctor__sroa"] true [envE, .intLit (Int.ofNat tag) .u true]
      if let some cls := parseFnRefCall? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed fnref_call sentinel"
        let some tblNm := rc.tblByCls.get? cls
          | throw s!"internal error: missing cpp0::function_ref call_table for '{cls}'"
        let callee' ← rwFnRefExpr rc callee
        let callArgs' ← callArgs.mapM (rwFnRefExpr rc)
        let calleeUse ←
          if isPureFnRefCallee callee' then pure callee'
          else
            let frTmp ← freshFnRefTmp "fr_tmp"
            let clsQt := QualType.plain (.structTag [cls] false)
            emitFnRefPre (.decl clsQt frTmp (.expr callee'))
            pure (.var frTmp)
        let idxE := CppExpr.binary .sub (.field calleeUse "__fn_idx") (.intLit 1 .u true)
        let envE := CppExpr.field calleeUse "__env"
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
        let ty? :=
          (inferFnRefTernaryBranchTy? rc.sym t).orElse fun () =>
            inferFnRefTernaryBranchTy? rc.sym f
        match ty? with
        | some resTy =>
          if resTy.isRef || resTy.ty == .void then
            throw ("temporary callable or indirect cpp0::function_ref call inside '?:' " ++
              "branch must be bound to a local variable first")
          let tmp ← freshFnRefTmp "fr_tern"
          emitFnRefPre (.decl resTy tmp .zeroInit)
          emitFnRefPre (.ifStmt c' (.block (tPre ++ [.assign (.var tmp) none t']))
            (some (.block (fPre ++ [.assign (.var tmp) none f']))))
          pure (.var tmp)
        | none =>
          throw ("temporary callable or indirect cpp0::function_ref call inside '?:' " ++
            "branch must be bound to a local variable first")
    | other => AstMap.mapExprChildrenM (rwFnRefExpr rc) other

  private partial def rwFnRefLVal (rc : FnRefRewriteCtx) (lv : CppLVal) : FnRefRwM CppLVal :=
    AstMap.mapLValExprsM (rwFnRefExpr rc) lv

  private partial def rwFnRefStmtList (rc : FnRefRewriteCtx) (ss : List CppStmt) :
      FnRefRwM (List CppStmt) := do
    let mut out : List CppStmt := []
    for s in ss do
      out := out ++ (← rwFnRefStmt rc s)
    pure out

  private partial def rwFnRefSingleAsBlock (rc : FnRefRewriteCtx) (s : CppStmt) :
      FnRefRwM CppStmt := do
    pure (wrapFnRefBlock (← rwFnRefStmt rc s))

  private partial def rwFnRefStmt (rc : FnRefRewriteCtx) (s : CppStmt) :
      FnRefRwM (List CppStmt) := do
    match s with
    | .block ss =>
      pure [.block (← rwFnRefStmtList rc ss)]
    | .ifStmt c t e? =>
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      let t' ← rwFnRefSingleAsBlock rc t
      let e'? ← e?.mapM (rwFnRefSingleAsBlock rc)
      if cPre.isEmpty then pure [.ifStmt c' t' e'?]
      else pure [.block (cPre ++ [.ifStmt c' t' e'?])]
    | .whileStmt c b =>
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      let b' ← rwFnRefSingleAsBlock rc b
      if cPre.isEmpty then pure [.whileStmt c' b']
      else
        let guard := CppStmt.ifStmt (.unary .lognot c') (.block [.breakStmt]) none
        pure [.whileStmt (.boolLit true) (.block (cPre ++ [guard] ++ unwrapFnRefBlock b'))]
    | .doWhileStmt b c =>
      let b' ← rwFnRefSingleAsBlock rc b
      let (cPre, c') ← withIsolatedFnRefPre (rwFnRefExpr rc c)
      pure [← buildHoistedDoWhileStmt (fun p => freshFnRefTmp s!"fr_{p}") b' cPre c']
    | .forStmt i? c? st? b =>
      let iStmts ← match i? with
        | none => pure []
        | some (.block ss) => rwFnRefStmtList rc ss
        | some i0 => rwFnRefStmt rc i0
      let (cPre, c'?) ← withIsolatedFnRefPre (c?.mapM (rwFnRefExpr rc))
      let stStmts ← match st? with
        | none => pure []
        | some stS => rwFnRefStmt rc stS
      let b' ← rwFnRefSingleAsBlock rc b
      let needInitHoist :=
        iStmts.length > 1 || (iStmts.any fun | .callStmt _ _ _ _ => true | _ => false)
      if cPre.isEmpty && !needInitHoist then
        let ci? := match iStmts with | [] => none | [x] => some x | xs => some (.block xs)
        let cst? := match stStmts with | [] => none | [x] => some x | xs => some (.block xs)
        pure [.forStmt ci? c'? cst? b']
      else
        let guardStmts := match c'? with
          | some ce => cPre ++ [CppStmt.ifStmt (.unary .lognot ce) (.block [.breakStmt]) none]
          | none => []
        let stepAll := match stStmts with | [] => none | [x] => some x | xs => some (.block xs)
        let loop := CppStmt.forStmt none none stepAll (.block (guardStmts ++ unwrapFnRefBlock b'))
        if iStmts.isEmpty then pure [loop]
        else pure [.block (iStmts ++ [loop])]
    | .switchStmt scrut arms =>
      let (sPre, s') ← withIsolatedFnRefPre (rwFnRefExpr rc scrut)
      let arms' ← arms.mapM fun arm => do
        pure { arm with body := ← rwFnRefStmtList rc arm.body }
      if sPre.isEmpty then pure [.switchStmt s' arms']
      else pure [.block (sPre ++ [.switchStmt s' arms'])]
    | .labelStmt lbl inner =>
      let ss ← rwFnRefStmt rc inner
      match ss with
      | [] => pure [.labelStmt lbl .empty]
      | [one] => pure [.labelStmt lbl one]
      | many => pure [.labelStmt lbl (.block many)]
    | .callStmt tgts [fn] isG args =>
      let (pre, (tgts', fn', isG', args')) ← withIsolatedFnRefPre do
        let t' ← AstMap.mapCallTargetLValsM (rwFnRefLVal rc) tgts
        if let some cls := parseFnRefCall? fn then
          let callee :: callArgs := args
            | throw "internal error: malformed fnref_call callStmt sentinel"
          let some tblNm := rc.tblByCls.get? cls
            | throw s!"internal error: missing cpp0::function_ref call_table for '{cls}'"
          let callee' ← rwFnRefExpr rc callee
          let callArgs' ← callArgs.mapM (rwFnRefExpr rc)
          let calleeUse ←
            if isPureFnRefCallee callee' then pure callee'
            else
              let frTmp ← freshFnRefTmp "fr_tmp"
              let clsQt := QualType.plain (.structTag [cls] false)
              emitFnRefPre (.decl clsQt frTmp (.expr callee'))
              pure (.var frTmp)
          let idxE := CppExpr.binary .sub (.field calleeUse "__fn_idx") (.intLit 1 .u true)
          let envE := CppExpr.field calleeUse "__env"
          pure (t', [mkCallTableCallee tblNm], true, idxE :: envE :: callArgs')
        else
          pure (t', [fn], isG, ← args.mapM (rwFnRefExpr rc))
      let stmt' := CppStmt.callStmt tgts' fn' isG' args'
      if pre.isEmpty then pure [stmt']
      else if stmtDeclaresVar stmt' then pure (pre ++ [stmt'])
      else pure [.block (pre ++ [stmt'])]
    | other =>
      let (pre, other') ← withIsolatedFnRefPre
        (AstMap.mapStmtChildrenM (rwFnRefExpr rc) (rwFnRefLVal rc)
          (fun sub => rwFnRefSingleAsBlock rc sub) other)
      if pre.isEmpty then pure [other']
      else if stmtDeclaresVar other' then pure (pre ++ [other'])
      else pure [.block (pre ++ [other'])]
end

private def rwFnRefStandaloneExpr (rc : FnRefRewriteCtx) (e : CppExpr) :
    Except String CppExpr := do
  let ((pre, e'), _) ← (withIsolatedFnRefPre (rwFnRefExpr rc e)).run {}
  if !pre.isEmpty then
    throw "temporary callable or indirect cpp0::function_ref call outside statement body"
  pure e'

private def rwFnRefBodyStmts (rc : FnRefRewriteCtx) (ss : List CppStmt) :
    Except String (List CppStmt) := do
  let (ss', _) ← (rwFnRefStmtList rc ss).run {}
  pure ss'

private def synthesizeFnRefThunk (tuIdx : Nat) (sigKey : String) (j : Nat)
    (retTy : QualType) (namedArgs : List ParamDecl) (tgt : FnRefTargetSpec) :
    FnDecl × FnInfo :=
  let thNm := s!"__cpp0_fnref_th_tu{tuIdx}_{sigKey}_{j}"
  let envParam : ParamDecl := { ty := voidPtrQualTy, name := some "__env" }
  let thParams := envParam :: namedArgs
  let argExprs : List CppExpr := (List.range namedArgs.length).map fun k => .var s!"__fa_{k}"
  let body : List CppStmt := match tgt with
    | .staticFn tgtMangled =>
      if retTy.ty == .void then [.callStmt [] [tgtMangled] true argExprs]
      else [.retStmt [.call [tgtMangled] true argExprs]]
    | .objMethod callableCls opCallMangled isConst =>
      let ptrTy := QualType.plain (.ptr { ty := .structTag [callableCls] false, isConst })
      let ptrExpr := CppExpr.cast ptrTy (.var "__env")
      let callE := CppExpr.arrowMethodCall ptrExpr opCallMangled argExprs
      if retTy.ty == .void then [.exprStmt callE]
      else [.retStmt [callE]]
  let fd : FnDecl := {
    name := thNm, isStatic := true, isInline := false
    retTy, params := thParams, body := some body
  }
  let fi : FnInfo := {
    mangledName := thNm, stem := thNm, rawName := thNm
    retTy, params := thParams, isStatic := true, isInline := false, hasDef := true
  }
  (fd, fi)

private def unitHasFnRefClass (unit : CppUnit) : Bool :=
  unit.decls.any fun
    | .classDecl cd => cd.name.startsWith fnRefClsPrefix
    | _ => false

/-- Pass 3.5b entry point: enforces `function_ref` 6-GPR / 7-ret ABI ceilings, synthesizes
non-inline `static` forwarding thunks and `PendingVTable` dispatch tables, hoists temporary
callables into full-expression RAII blocks, and strips `__fnref_sig` marker methods. -/
def resolveFnRefTables (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable × List PendingVTable) := do
  -- 1. Scan unit0 for all function_ref bind & call sentinels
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
  if scan.clsOrder.isEmpty && !unitHasFnRefClass unit0 then
    return (unit0, sym0, [])

  -- 2. Validate ABI, build forwarding thunks & PendingVTables
  let mut sym := sym0
  let mut rc : FnRefRewriteCtx := { sym := sym0 }
  let mut fnRefTables : List PendingVTable := []
  let mut thunkDecls : List CppDecl := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__fidx" }
  let envParam : ParamDecl := { ty := voidPtrQualTy, name := some "__env" }
  for clsNm in scan.clsOrder do
    let clsQt := QualType.plain (.structTag [clsNm] false)
    let some (_, retTy, paramTys) := lookupFnRefSig? sym0 clsQt
      | throw s!"internal error: missing cpp0::function_ref signature for '{clsNm}'"
    checkFnRefTableAbi sym0 retTy paramTys
    let sigKey := (clsNm.drop fnRefClsPrefix.length).toString
    let namedArgs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
      { ty := pt, name := some s!"__fa_{k}" }
    let targets := scan.targetsByCls.getD clsNm []
    let mut thunkNames : List String := []
    for j in [:targets.length] do
      let tgt := targets[j]!
      rc := { rc with tagByClsTarget := rc.tagByClsTarget.insert (clsNm, tgt) (j + 1) }
      let (thFd, thFi) := synthesizeFnRefThunk tuIdx sigKey j retTy namedArgs tgt
      sym := { sym with fnByMangled := sym.fnByMangled.insert thFd.name thFi }
      thunkNames := thunkNames ++ [thFd.name]
      thunkDecls := thunkDecls ++ [.fnDecl thFd]
    if scan.calledCls.contains clsNm then
      let tblNm := s!"__cpp0_fnreftbl_tu{tuIdx}_{sigKey}"
      rc := { rc with tblByCls := rc.tblByCls.insert clsNm tblNm }
      let thParams := envParam :: namedArgs
      let calleeNm := mkCallTableCallee tblNm
      let tblFi : FnInfo := {
        mangledName := calleeNm, stem := calleeNm, rawName := tblNm
        retTy, params := idxParam :: thParams, hasDef := true
      }
      sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm tblFi }
      fnRefTables := fnRefTables ++ [{
        name := tblNm, thisParam? := none, params := thParams, retTy, targets := thunkNames
      }]

  -- 3. Rewrite sentinels, hoist temporary callables, and strip `__fnref_sig` markers
  let rcFinal := { rc with sym }
  let decls' ← unit0.decls.mapM fun d => do
    match d with
    | .fnDecl fd =>
      let params' ← fd.params.mapM fun p => do
        pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
      let body' ← fd.body.mapM (rwFnRefBodyStmts rcFinal)
      pure (.fnDecl { fd with params := params', body := body' })
    | .classDecl cd =>
      if cd.isForwardDecl then return d
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← rwFnRefStandaloneExpr rcFinal e)
      let ctors' ← cd.ctors.mapM fun c => do
        let ps' ← c.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
        let ins' ← c.inits.mapM fun mi => do
          pure { mi with args := ← mi.args.mapM (rwFnRefStandaloneExpr rcFinal) }
        let b' ← c.body.mapM (rwFnRefBodyStmts rcFinal)
        pure { c with params := ps', inits := ins', body := b' }
      let rawMethods :=
        if cd.name.startsWith fnRefClsPrefix then
          cd.methods.filter (·.name != fnRefSigMethName)
        else cd.methods
      let meths' ← rawMethods.mapM fun m => do
        let ps' ← m.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rwFnRefStandaloneExpr rcFinal) }
        let b' ← m.body.mapM (rwFnRefBodyStmts rcFinal)
        pure { m with params := ps', body := b' }
      let dtor' ← cd.dtor.mapM fun dt => do
        pure { dt with body := ← dt.body.mapM (rwFnRefBodyStmts rcFinal) }
      pure (.classDecl {
        cd with fieldDefaults := fDefs', ctors := ctors', methods := meths', dtor := dtor'
      })
    | .constTable td =>
      pure (.constTable { td with init := ← td.init.mapM (rwFnRefStandaloneExpr rcFinal) })
    | other => pure other
  pure ({ decls := decls' ++ thunkDecls }, sym, fnRefTables)

end LeanQbe.T.Frontend.C0.Cpp
