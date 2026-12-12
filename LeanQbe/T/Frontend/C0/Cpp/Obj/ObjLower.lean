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
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
public import LeanQbe.T.Frontend.C0.Cpp.Obj.VTable
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Polymorphic Casts (`cpp0::dyn_cast`, `cpp0::is_a`), `cpp0::destroy`, & `CallTable` Finalizer

Pure (non-`meta`) Pass 3 hooks and Pass 5/6 bridge for Tier-2 C++0 object support:
* `objHooks : ResolveHooks`:
  - `cpp0::is_a<Sub>(base_ptr)` → $O(1)$ null-safe DFS-preorder unsigned range check
    `(u32)(p->__vtag - Sub::VTAG_LO) < Sub::VTAG_COUNT` (evaluating `base_ptr` once).
  - `cpp0::dyn_cast<Sub>(base_ptr)` → $O(1)$ null-safe `const`-preserving checked downcast
    returning `[const] Sub *` on range match or `nullptr` on mismatch (zero RTTI tables).
  - `cpp0::destroy(ptr)` → explicit polymorphic (or static) destruction on caller-owned storage.
* `expandObjHelperCalls`: lazily synthesizes `static inline` single-evaluation helpers for any
  `cpp0::is_a` / `cpp0::dyn_cast` sites referenced in the translation unit.
* `finalizeCallTablesAndTopoSort`: flattens `PendingVTable` signatures in lockstep with `StdTypes`,
  lowers them to `C0.CallTableDecl`s on `SymbolTable.callTables`, and runs a deterministic
  callees-first post-order DFS over defined functions (so acyclic hierarchies with in-class base
  helpers pass `checkLModuleAcyclic` automatically, while preserving existing order when already
  callees-first).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

private def isAPfx : String := "__cpp0_isa__:"
private def dynCastPfx : String := "__cpp0_dyncast__:"

private def mkIsATag (srcCls subCls : String) : String :=
  s!"{isAPfx}{srcCls}:{subCls}"

private def parseIsATag? (fn : String) : Option (String × String) :=
  if fn.startsWith isAPfx then
    match ((fn.drop isAPfx.length).toString).splitOn ":" with
    | [src, sub] => some (src, sub)
    | _ => none
  else none

private def mkDynCastTag (srcCls subCls : String) (isConstPtr : Bool) : String :=
  s!"{dynCastPfx}{srcCls}:{subCls}:{if isConstPtr then "c" else "m"}"

private def parseDynCastTag? (fn : String) : Option (String × String × Bool) :=
  if fn.startsWith dynCastPfx then
    match ((fn.drop dynCastPfx.length).toString).splitOn ":" with
    | [src, sub, flag] => some (src, sub, flag == "c")
    | _ => none
  else none

private def mkIsAFnName (srcCls subCls : String) : String :=
  s!"cpp0_is_a__{srcCls}__{subCls}"

private def mkDynCastFnName (srcCls subCls : String) (isConstPtr : Bool) : String :=
  s!"cpp0_dyn_cast__{srcCls}__{subCls}{if isConstPtr then "__c" else ""}"

private def checkDtorAccessObj (ctx : CheckCtx) (clsCanon : String) : Except String Unit := do
  if let some ci := ctx.sym.classes.get? clsCanon then
    for anc in clsCanon :: ci.ancestors do
      if let some ancCi := ctx.sym.classes.get? anc then
        if let some [dInfo] := ancCi.methods.get? "~dtor" then
          checkMemberAccess ctx.sym ctx.enclosingClass anc dInfo.access s!"destructor '~{anc}'"

/-- Pass 3 `ResolveHooks` for `cpp0::is_a<Sub>(p)`, `cpp0::dyn_cast<Sub>(p)`, and
`cpp0::destroy(p)`. -/
public def objHooks : ResolveHooks := {
  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .stdCall "cpp0::is_a" tyArgs args =>
      let [rawSubTy] := tyArgs
        | throw "cpp0::is_a<Sub>(ptr) expects exactly 1 type argument '<Sub>'"
      let [rawPtr] := args
        | throw "cpp0::is_a<Sub>(ptr) expects exactly 1 pointer argument"
      let subTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawSubTy
      if subTy.isPtr || subTy.isRef then
        throw "cpp0::is_a<Sub>(ptr) type argument 'Sub' must be a class type, not a pointer/ref"
      let some subCls := classNameOfQualType? ctx.sym subTy
        | throw "cpp0::is_a<Sub>(ptr) target type is not a class"
      let tp ← chk ctx rawPtr
      let .ptr srcInner := tp.ty.stripRef.ty
        | throw "cpp0::is_a<Sub>(ptr) argument must be a pointer to a polymorphic class"
      let some srcCls := classNameOfQualType? ctx.sym srcInner
        | throw "cpp0::is_a<Sub>(ptr) argument must point to a polymorphic class"
      let some srcCi := ctx.sym.classes.get? srcCls | throw s!"unknown class '{srcCls}'"
      let some subCi := ctx.sym.classes.get? subCls | throw s!"unknown class '{subCls}'"
      if !srcCi.isPolymorphic || !subCi.isPolymorphic || !isDerivedFrom ctx.sym subCls srcCls then
        throw (s!"cpp0::is_a<{subCls}>: target '{subCls}' must be derived from polymorphic " ++
          s!"source class '{srcCls}'")
      pure (some {
        expr := .call [mkIsATag srcCls subCls] true [tp.expr]
        ty := QualType.plain .bool
      })
    | .stdCall "cpp0::dyn_cast" tyArgs args =>
      let [rawSubTy] := tyArgs
        | throw "cpp0::dyn_cast<Sub>(ptr) expects exactly 1 type argument '<Sub>'"
      let [rawPtr] := args
        | throw "cpp0::dyn_cast<Sub>(ptr) expects exactly 1 pointer argument"
      let subTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawSubTy
      if subTy.isPtr || subTy.isRef then
        throw "cpp0::dyn_cast<Sub>(ptr) type argument 'Sub' must be a class type, not a pointer/ref"
      let some subCls := classNameOfQualType? ctx.sym subTy
        | throw "cpp0::dyn_cast<Sub>(ptr) target type is not a class"
      let tp ← chk ctx rawPtr
      let .ptr srcInner := tp.ty.stripRef.ty
        | throw "cpp0::dyn_cast<Sub>(ptr) argument must be a pointer to a polymorphic class"
      let some srcCls := classNameOfQualType? ctx.sym srcInner
        | throw "cpp0::dyn_cast<Sub>(ptr) argument must point to a polymorphic class"
      let some srcCi := ctx.sym.classes.get? srcCls | throw s!"unknown class '{srcCls}'"
      let some subCi := ctx.sym.classes.get? subCls | throw s!"unknown class '{subCls}'"
      if !srcCi.isPolymorphic || !subCi.isPolymorphic || !isDerivedFrom ctx.sym subCls srcCls then
        throw (s!"cpp0::dyn_cast<{subCls}>: target '{subCls}' must be derived from polymorphic " ++
          s!"source class '{srcCls}'")
      let outConst := srcInner.isConst || subTy.isConst
      let outPtrTy := QualType.plain (.ptr { ty := .structTag [subCls] false, isConst := outConst })
      checkNoMutableConstTableCast ctx outPtrTy tp
      pure (some {
        expr := .call [mkDynCastTag srcCls subCls outConst] true [tp.expr]
        ty := outPtrTy
      })
    | .stdCall "cpp0::destroy" tyArgs args =>
      if !tyArgs.isEmpty then
        throw "cpp0::destroy(ptr) does not take template type arguments"
      let [rawPtr] := args
        | throw "cpp0::destroy(ptr) expects exactly 1 pointer argument"
      let tp ← chk ctx rawPtr
      let .ptr srcInner := tp.ty.stripRef.ty
        | throw "cpp0::destroy(ptr) argument must be a pointer to a class"
      if srcInner.isConst then
        throw "cpp0::destroy(ptr) cannot destroy through pointer to const"
      let some srcCls := classNameOfQualType? ctx.sym srcInner
        | throw "cpp0::destroy(ptr) argument must point to a class"
      let some srcCi := ctx.sym.classes.get? srcCls | throw s!"unknown class '{srcCls}'"
      checkDtorAccessObj ctx srcCls
      let some dm := srcCi.dtorMangledName
        | throw s!"cpp0::destroy: class '{srcCls}' has no destructor"
      if srcCi.hasVirtualDtor && !srcCi.isFinal then
        pure (some {
          expr := .arrowMethodCall tp.expr (mkVirtDtorDispatchTag srcCls) []
          ty := QualType.plain .void
        })
      else
        pure (some {
          expr := .call [s!"{dm}__mem"] true [tp.expr]
          ty := QualType.plain .void
        })
    | _ => pure none
}

/-! ## Lazy Synthesis of `cpp0::is_a` and `cpp0::dyn_cast` Helpers -/

private inductive ObjHelperSpec : Type
  | isA (srcCls subCls : String)
  | dynCast (srcCls subCls : String) (isConstPtr : Bool)
  deriving BEq, Inhabited

private def ObjHelperSpec.fnName : ObjHelperSpec → String
  | .isA src sub => mkIsAFnName src sub
  | .dynCast src sub isC => mkDynCastFnName src sub isC

private abbrev ObjExpandM := StateM (List ObjHelperSpec × Std.HashSet String)

private def recordObjHelper (spec : ObjHelperSpec) : ObjExpandM String := do
  let nm := spec.fnName
  let (list, seen) ← get
  if !seen.contains nm then
    set (list ++ [spec], seen.insert nm)
  pure nm

private partial def rewriteObjExpr (e : CppExpr) : ObjExpandM CppExpr := do
  match e with
  | .call [fn] isG args =>
    let args' ← args.mapM rewriteObjExpr
    if let some (srcCls, subCls) := parseIsATag? fn then
      let hNm ← recordObjHelper (.isA srcCls subCls)
      pure (.call [hNm] true args')
    else if let some (srcCls, subCls, isC) := parseDynCastTag? fn then
      let hNm ← recordObjHelper (.dynCast srcCls subCls isC)
      pure (.call [hNm] true args')
    else
      pure (.call [fn] isG args')
  | other => AstMap.mapExprChildrenM rewriteObjExpr other

private partial def rewriteObjStmt (s : CppStmt) : ObjExpandM CppStmt := do
  let gl := AstMap.mapLValExprsM rewriteObjExpr
  match s with
  | .callStmt tgts [f0] isG args =>
    let tgts' ← AstMap.mapCallTargetLValsM gl tgts
    let args' ← args.mapM rewriteObjExpr
    if let some (srcCls, subCls) := parseIsATag? f0 then
      let hNm ← recordObjHelper (.isA srcCls subCls)
      pure (.callStmt tgts' [hNm] true args')
    else if let some (srcCls, subCls, isC) := parseDynCastTag? f0 then
      let hNm ← recordObjHelper (.dynCast srcCls subCls isC)
      pure (.callStmt tgts' [hNm] true args')
    else
      pure (.callStmt tgts' [f0] isG args')
  | other => AstMap.mapStmtChildrenM rewriteObjExpr gl rewriteObjStmt other

private def synthesizeObjHelper (sym : SymbolTable) (spec : ObjHelperSpec) :
    Except String (FnDecl × FnInfo) := do
  match spec with
  | .isA srcCls subCls =>
    let some srcCi := sym.classes.get? srcCls | throw s!"unknown class '{srcCls}'"
    let some subCi := sym.classes.get? subCls | throw s!"unknown class '{subCls}'"
    let some polyRoot := srcCi.polyRoot | throw s!"non-polymorphic class '{srcCls}'"
    let depth := (baseChainDepth sym srcCls polyRoot).getD 0
    let pTy := QualType.plain (.ptr { ty := .structTag [srcCls] false, isConst := true })
    let pParam : ParamDecl := { ty := pTy, name := some "__p" }
    let retTy := QualType.plain .bool
    let body : List CppStmt :=
      if subCi.vtagCount == 0 then
        [.retStmt [.boolLit false]]
      else
        let nullChk := CppStmt.ifStmt (.binary .eq (.var "__p") .nullptr)
          (.block [.retStmt [.boolLit false]]) none
        let vtDecl := CppStmt.decl (QualType.plain CppType.u32) "__vt"
          (.expr (projectPtrVtagExpr (.var "__p") depth))
        let diffE : CppExpr :=
          if subCi.vtagLo == 0 then .var "__vt"
          else .binary .sub (.var "__vt") (.intLit (Int.ofNat subCi.vtagLo) .u true)
        let inRange := CppExpr.binary .lt diffE (.intLit (Int.ofNat subCi.vtagCount) .u true)
        [nullChk, vtDecl, .retStmt [inRange]]
    let nm := spec.fnName
    let fd : FnDecl := {
      name := nm, isStatic := true, isInline := true, retTy, params := [pParam], body := some body
    }
    let fi : FnInfo := {
      mangledName := nm, stem := nm, rawName := nm, retTy, params := [pParam]
      isStatic := true, isInline := true, hasDef := true
    }
    pure (fd, fi)
  | .dynCast srcCls subCls isC =>
    let some srcCi := sym.classes.get? srcCls | throw s!"unknown class '{srcCls}'"
    let some subCi := sym.classes.get? subCls | throw s!"unknown class '{subCls}'"
    let some polyRoot := srcCi.polyRoot | throw s!"non-polymorphic class '{srcCls}'"
    let depth := (baseChainDepth sym srcCls polyRoot).getD 0
    let pTy := QualType.plain (.ptr { ty := .structTag [srcCls] false, isConst := isC })
    let outTy := QualType.plain (.ptr { ty := .structTag [subCls] false, isConst := isC })
    let pParam : ParamDecl := { ty := pTy, name := some "__p" }
    let nullOut := CppExpr.cast outTy .nullptr
    let body : List CppStmt :=
      if subCi.vtagCount == 0 then
        [.retStmt [nullOut]]
      else
        let nullChk := CppStmt.ifStmt (.binary .eq (.var "__p") .nullptr)
          (.block [.retStmt [nullOut]]) none
        let vtDecl := CppStmt.decl (QualType.plain CppType.u32) "__vt"
          (.expr (projectPtrVtagExpr (.var "__p") depth))
        let diffE : CppExpr :=
          if subCi.vtagLo == 0 then .var "__vt"
          else .binary .sub (.var "__vt") (.intLit (Int.ofNat subCi.vtagLo) .u true)
        let inRange := CppExpr.binary .lt diffE (.intLit (Int.ofNat subCi.vtagCount) .u true)
        let matchIf := CppStmt.ifStmt inRange
          (.block [.retStmt [.cast outTy (.var "__p")]]) none
        [nullChk, vtDecl, matchIf, .retStmt [nullOut]]
    let nm := spec.fnName
    let fd : FnDecl := {
      name := nm, isStatic := true, isInline := true
      retTy := outTy, params := [pParam], body := some body
    }
    let fi : FnInfo := {
      mangledName := nm, stem := nm, rawName := nm, retTy := outTy, params := [pParam]
      isStatic := true, isInline := true, hasDef := true
    }
    pure (fd, fi)

/-- Rewrite `cpp0::is_a` / `cpp0::dyn_cast` sentinel calls and synthesize their single-evaluation
`static inline` helper functions. -/
public def expandObjHelperCalls (sym0 : SymbolTable) (unit : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let runRewrite : ObjExpandM (List CppDecl) := do
    unit.decls.mapM fun
      | .fnDecl fd => do
        pure (.fnDecl { fd with body := ← fd.body.mapM (·.mapM rewriteObjStmt) })
      | other => pure other
  let (decls1, (specs, _)) := runRewrite.run ([], {})
  if specs.isEmpty then
    return ({ decls := decls1 }, sym0)
  let mut sym := sym0
  let mut helperDecls : List CppDecl := []
  for sp in specs do
    let (fd, fi) ← synthesizeObjHelper sym sp
    sym := { sym with fnByMangled := sym.fnByMangled.insert fd.name fi }
    helperDecls := helperDecls ++ [.fnDecl fd]
  let isClassDecl : CppDecl → Bool
    | .classDecl _ => true
    | _ => false
  let clsPart := decls1.filter isClassDecl
  let restPart := decls1.filter (fun d => !isClassDecl d)
  pure ({ decls := clsPart ++ helperDecls ++ restPart }, sym)

/-! ## `CallTable` Finalization & Callees-First Topological Ordering -/

private partial def collectCalleesExpr (vtMap : Std.HashMap String (List String))
    (acc : List String) (e : CppExpr) : List String :=
  match e with
  | .unary .addrOf (.var nm) => acc ++ [nm]
  | .call [fn] _ args =>
    let acc1 := args.foldl (collectCalleesExpr vtMap) acc
    match parseCallTableCallee? fn with
    | some tbl => acc1 ++ (vtMap.getD tbl [])
    | none => acc1 ++ [fn]
  | other => AstMap.foldExprChildren (collectCalleesExpr vtMap) acc other

private partial def collectCalleesStmt (vtMap : Std.HashMap String (List String))
    (acc : List String) (s : CppStmt) : List String :=
  let ge := collectCalleesExpr vtMap
  let gl := AstMap.foldLValExprs ge
  let acc1 := AstMap.foldStmtChildren ge gl (collectCalleesStmt vtMap) acc s
  match s with
  | .callStmt _ [f0] _ _ =>
    match parseCallTableCallee? f0 with
    | some tbl => acc1 ++ (vtMap.getD tbl [])
    | none => acc1 ++ [f0]
  | _ => acc1

private partial def dfsTopoVisit (edges : Std.HashMap String (List String)) (nm : String)
    (state : Std.HashMap String UInt8) (order : List String) :
    Std.HashMap String UInt8 × List String :=
  if state.getD nm 0 != 0 then (state, order)
  else
    let st1 := state.insert nm 1
    let (st2, ord2) := (edges.getD nm []).foldl (fun (st, acc) c =>
      if st.getD c 0 == 0 then dfsTopoVisit edges c st acc else (st, acc)) (st1, order)
    (st2.insert nm 2, ord2 ++ [nm])

/-- Topologically sort defined `FnDecl`s callee-first (expanding `call_table` callees to their
targets), failing closed on duplicate definitions so a colliding synthesized name (e.g. a vthunk)
can never silently drop a function body. -/
private def topoSortFnDefs (vtables : List PendingVTable) (decls : List CppDecl) :
    Except String (List CppDecl) :=
  if vtables.isEmpty then pure decls
  else do
    let mut vtMap : Std.HashMap String (List String) := {}
    for vt in vtables do
      vtMap := vtMap.insert vt.name vt.targets
    let mut defMap : Std.HashMap String FnDecl := {}
    let mut origOrder : List String := []
    for d in decls do
      if let .fnDecl fd := d then
        if fd.body.isSome then
          if defMap.contains fd.name then
            throw s!"duplicate definition of function '{fd.name}' in C++0 translation unit"
          defMap := defMap.insert fd.name fd
          origOrder := origOrder ++ [fd.name]
    let mut edges : Std.HashMap String (List String) := {}
    for nm in origOrder do
      let fd := defMap.get! nm
      let rawCallees := (fd.body.getD []).foldl (collectCalleesStmt vtMap) []
      let mut uniq : List String := []
      for c in rawCallees do
        if c != nm && defMap.contains c && !uniq.contains c then
          uniq := uniq ++ [c]
      edges := edges.insert nm uniq
    let mut st : Std.HashMap String UInt8 := {}
    let mut postOrder : List String := []
    for nm in origOrder do
      let (st', ord') := dfsTopoVisit edges nm st postOrder
      st := st'
      postOrder := ord'
    let sortedFnDecls := postOrder.map fun nm => CppDecl.fnDecl (defMap.get! nm)
    let mut emittedDefs := false
    let mut out : List CppDecl := []
    for d in decls do
      match d with
      | .fnDecl fd =>
        if fd.body.isNone then
          out := out ++ [d]
        else if !emittedDefs then
          emittedDefs := true
          out := out ++ sortedFnDecls
      | other =>
        out := out ++ [other]
    return out

private partial def flattenAbiParamQuals (sym : SymbolTable) (p : ParamDecl) :
    Except String (List ParamDecl) := do
  if isStdSroaQualTy p.ty then
    let comps ← sroaComponents sym p.ty
    pure (comps.map fun ct => { ty := ct, name := p.name })
  else if let .tuple ts := p.ty.ty then
    let mut out : List ParamDecl := []
    for t in ts do
      out := out ++ (← flattenAbiParamQuals sym { ty := t, name := p.name })
    pure out
  else if let some (_, sFlat) := sroaFieldsOfValueQual? sym p.ty then
    pure (sFlat.map fun (sf, ct) => { ty := ct, name := p.name.map fun nm => s!"{nm}__f_{sf}" })
  else
    pure [p]

private partial def flattenAbiRetQualList (sym : SymbolTable) (retTy : QualType) :
    Except String (List QualType) := do
  if retTy.ty == .void then pure []
  else if isStdSroaQualTy retTy then sroaComponents sym retTy
  else if let .tuple ts := retTy.ty then ts.flatMapM (flattenAbiRetQualList sym)
  else if let some (_, sFlat) := sroaFieldsOfValueQual? sym retTy then pure (sFlat.map (·.2))
  else pure [retTy]

private def flattenAbiRetQual (sym : SymbolTable) (retTy : QualType) :
    Except String QualType := do
  match ← flattenAbiRetQualList sym retTy with
  | [] => pure (QualType.plain .void)
  | [r0] => pure r0
  | rs => pure (QualType.plain (.tuple rs))

/-- Flatten `PendingVTable` signatures after `StdTypes.lowerStdTypesWithSym`, emit
`C0.CallTableDecl`s onto `sym.callTables`, and topologically sort defined `FnDecl`s. -/
public def finalizeCallTablesAndTopoSort (vtables : List PendingVTable) (sym0 : SymbolTable)
    (unit : CppUnit) : Except String (CppUnit × SymbolTable) := do
  let mut sym := sym0
  if sym.realFnPtr then
    let mut byM := sym.fnByMangled
    for (calleeNm, fi) in sym.fnByMangled.toList do
      if (parseIndCallCallee? calleeNm).isSome then
        match fi.params with
        | fpParam :: restPs =>
          let flatPs ← restPs.flatMapM (flattenAbiParamQuals sym)
          let flatRet ← flattenAbiRetQual sym fi.retTy
          byM := byM.insert calleeNm { fi with retTy := flatRet, params := fpParam :: flatPs }
        | [] => pure ()
    sym := { sym with fnByMangled := byM }
  if vtables.isEmpty then
    return (unit, sym)
  let mut c0Tables : List CallTableDecl := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__vidx" }
  for vt in vtables do
    let flatPs ← vt.params.flatMapM (flattenAbiParamQuals sym)
    let flatRet ← flattenAbiRetQual sym vt.retTy
    let allCallParams := match vt.thisParam? with
      | some tp => tp :: flatPs
      | none => flatPs
    let calleeNm := mkCallTableCallee vt.name
    if let some fi := sym.fnByMangled.get? calleeNm then
      let fi' := { fi with retTy := flatRet, params := idxParam :: allCallParams }
      sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm fi' }
    let mut paramC0 : List C0Type := []
    for idx in [:allCallParams.length] do
      let p := allCallParams[idx]!
      let pt ← lowerQualTypeToC0Param sym calleeNm (idx + 1) p.ty
      paramC0 := paramC0 ++ [pt]
    let retC0 ← lowerQualTypeToC0 sym true flatRet
    c0Tables := c0Tables ++ [{
      name := vt.name, paramTys := paramC0, retTy := retC0, targets := vt.targets
    }]
  sym := { sym with callTables := c0Tables }
  let sortedDecls ← topoSortFnDefs vtables unit.decls
  pure ({ decls := sortedDecls }, sym)

end LeanQbe.T.Frontend.C0.Cpp
