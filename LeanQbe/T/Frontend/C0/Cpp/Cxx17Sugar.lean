/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++17 Ergonomics for C++0 (`LeanQbe.T.Frontend.C0.Cpp.Cxx17Sugar`)

Strictly additive C++17 front-end desugaring passes for BoringSSL (`libcrypto` + TLS 1.3):
* Anonymous namespaces `namespace { ... }` mangled to deterministic per-TU internal `static`
  symbols (`anon_tu<idx>_<fnv1a32>`), avoiding cross-TU collisions while remaining visible
  unqualified within the declaring translation unit.
* Compile-time `constexpr` helper function evaluator (supporting multi-statement bodies, loops,
  branches, `switch`, casts, `sizeof`/`offsetof`, and recursion) + `if constexpr (cond)`
  compile-time dead-branch pruning prior to typechecking and lowering.
* Nested type declarations inside classes (`C::Sub`, `C::Enum`, `C::Alias`).
* Single non-virtual public inheritance (`struct Derived : Base`) and inheriting constructors
  (`using Base::Base;` and `: Base(args...)`).
* Compile-time `static_assert(cond, "msg");` verification inside class bodies and function bodies.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Anonymous Namespaces (`namespace { ... }`) -/

private def hexDigit (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

/-- Deterministic 32-bit FNV-1a hex digest (`8` lowercase hex digits) of `src`. -/
def fnv1a32Hex (src : String) : String := Id.run do
  let mut h : UInt32 := 2166136261
  for b in src.toUTF8 do
    h := (h ^^^ b.toUInt32) * 16777619
  let v := h.toNat
  let mut chars : List Char := []
  for i in [:8] do
    let nib := (v >>> (4 * (7 - i))) &&& 0xF
    chars := chars ++ [hexDigit nib]
  return String.ofList chars

/-- Deterministic translation-unit-unique identifier for `namespace { ... }`. -/
def mkAnonNsName (src : String) (tuIdx : Nat := 0) : String :=
  s!"anon_tu{tuIdx}_{fnv1a32Hex src}"

private partial def markAnonStaticDecls (decls : List CppDecl) : List CppDecl :=
  decls.map fun
    | .fnDecl fd =>
      if fd.qualClass.isNone && !fd.isExternC then
        .fnDecl { fd with isStatic := true }
      else .fnDecl fd
    | .namespaceDecl p inner => .namespaceDecl p (markAnonStaticDecls inner)
    | other => other

private partial def expandAnonDecls (anonName : String) (decls : List CppDecl) : List CppDecl :=
  decls.flatMap fun
    | .namespaceDecl ["__anon_ns"] inner =>
      let inner' := markAnonStaticDecls (expandAnonDecls anonName inner)
      [.namespaceDecl [anonName] inner', .usingDecl (.namespaceDirective [anonName] false)]
    | .namespaceDecl p inner =>
      [.namespaceDecl p (expandAnonDecls anonName inner)]
    | .externCDecl inner =>
      [.externCDecl (expandAnonDecls anonName inner)]
    | other => [other]

/-- Rewrite all `namespace { ... }` blocks in `unit` to internal `static` symbols under `anonName`
with an accompanying `using namespace <anonName>;` directive in the enclosing scope. -/
def desugarAnonNamespaces (anonName : String) (unit : CppUnit) : CppUnit :=
  { decls := expandAnonDecls anonName unit.decls }

/-! ## 2. Nested Type Declarations Inside Classes (`C::Sub`, `C::Enum`) -/

private partial def flattenOneClassNested (cd : ClassDecl) : List CppDecl :=
  if cd.isForwardDecl || cd.nestedDecls.isEmpty then
    [.classDecl cd]
  else Id.run do
    let mut flatNested : List CppDecl := []
    let mut subAliases : List (String × QualType) := []
    for nd in cd.nestedDecls do
      match nd with
      | .classDecl subCd =>
        flatNested := flatNested ++ flattenOneClassNested subCd
        let tag :=
          if subCd.isUnion then CppType.unionTag [cd.name, subCd.name] false
          else CppType.structTag [cd.name, subCd.name] false
        if !subAliases.any (·.1 == subCd.name) then
          subAliases := subAliases ++ [(subCd.name, QualType.plain tag)]
      | .enumDecl subEd =>
        flatNested := flatNested ++ [.enumDecl subEd]
        if let some enm := subEd.name then
          if !subAliases.any (·.1 == enm) then
            subAliases := subAliases ++ [(enm, QualType.plain (.enumTag [cd.name, enm] false))]
      | .typedefDecl anm aty =>
        flatNested := flatNested ++ [.typedefDecl anm aty]
        if !subAliases.any (·.1 == anm) then
          subAliases := subAliases ++ [(anm, aty)]
      | other =>
        flatNested := flatNested ++ [other]
    let exportedAliases := cd.typeAliases.map fun (anm, aty) =>
      CppDecl.usingDecl (.typeAlias anm aty)
    let exportedConsts := cd.consts.map CppDecl.constexprDecl
    let fwd : CppDecl := .classDecl {
      name := cd.name, isClass := cd.isClass, isUnion := cd.isUnion, isForwardDecl := true
    }
    let nsBlock : CppDecl :=
      .namespaceDecl [cd.name] (exportedAliases ++ exportedConsts ++ flatNested)
    let mergedAliases := cd.typeAliases ++
      (subAliases.filter fun (k, _) => !cd.typeAliases.any (·.1 == k))
    let cd' : ClassDecl := { cd with nestedDecls := [], typeAliases := mergedAliases }
    return [fwd, nsBlock, .classDecl cd']

private partial def flattenNestedDeclsList (decls : List CppDecl) : List CppDecl :=
  decls.flatMap fun
    | .classDecl cd => flattenOneClassNested cd
    | .namespaceDecl p inner => [.namespaceDecl p (flattenNestedDeclsList inner)]
    | .externCDecl inner => [.externCDecl (flattenNestedDeclsList inner)]
    | other => [other]

/-- Hoist nested `struct`/`class`/`union`/`enum`/`typedef` declarations inside classes into a
matching namespace scope `C::Sub` while preserving unqualified visibility inside `C`. -/
def flattenNestedClassTypes (unit : CppUnit) : CppUnit :=
  { decls := flattenNestedDeclsList unit.decls }

/-! ## 3. Single Public Inheritance & Inheriting Constructors (`using Base::Base;`) -/

private structure InheritEnv where
  classesByCanon : Std.HashMap String (List String × ClassDecl) := {}
  aliasesByCanon : Std.HashMap String (List String × QualType) := {}

private partial def collectInheritEnv (curNs : List String) (decls : List CppDecl)
    (env : InheritEnv) : InheritEnv :=
  decls.foldl (fun acc d =>
    match d with
    | .namespaceDecl p inner => collectInheritEnv (curNs ++ p) inner acc
    | .externCDecl inner => collectInheritEnv curNs inner acc
    | .classDecl cd =>
      if cd.isForwardDecl then acc
      else
        let key := manglePath (curNs ++ [cd.name])
        { acc with classesByCanon := acc.classesByCanon.insert key (curNs, cd) }
    | .usingDecl (.typeAlias alias tgt) | .typedefDecl alias tgt =>
      let key := manglePath (curNs ++ [alias])
      { acc with aliasesByCanon := acc.aliasesByCanon.insert key (curNs, tgt) }
    | _ => acc) env

private partial def lookupBaseClassKey (env : InheritEnv) (curNs : List String)
    (isGlobal : Bool) (basePath : List String) (fuel : Nat := 16) : Option String :=
  if fuel == 0 then none
  else
    let tryDirect (pfx : List String) : Option String :=
      let cand := manglePath (pfx ++ basePath)
      if env.classesByCanon.contains cand then some cand
      else match env.aliasesByCanon.get? cand with
        | some (aliasNs, qt) =>
          match qt.ty with
          | .named p g | .structTag p g => lookupBaseClassKey env aliasNs g p (fuel - 1)
          | _ => none
        | none => none
    if isGlobal then tryDirect []
    else (enclosingNsPrefixes curNs).findSome? tryDirect

private def isBaseCopyOrMoveCtor (baseName : String) (params : List ParamDecl) : Bool :=
  match params with
  | [p] =>
    match p.ty.stripRef.ty with
    | .named pth _ | .structTag pth _ => pth.getLast? == some baseName
    | _ => false
  | _ => false

private partial def substExprVars (sub : Std.HashMap String CppExpr) (e : CppExpr) : CppExpr :=
  if sub.isEmpty then e
  else match e with
  | .var nm => sub.getD nm e
  | .cast t s => .cast t (substExprVars sub s)
  | .staticCast t s => .staticCast t (substExprVars sub s)
  | .reinterpretCast t s => .reinterpretCast t (substExprVars sub s)
  | .sizeofExpr s => .sizeofExpr (substExprVars sub s)
  | .unary op s => .unary op (substExprVars sub s)
  | .binary op l r => .binary op (substExprVars sub l) (substExprVars sub r)
  | .ternary c t f => .ternary (substExprVars sub c) (substExprVars sub t) (substExprVars sub f)
  | .field b fld => .field (substExprVars sub b) fld
  | .arrow p fld => .arrow (substExprVars sub p) fld
  | .index a i => .index (substExprVars sub a) (substExprVars sub i)
  | .call fn isG as => .call fn isG (as.map (substExprVars sub))
  | .callExpr c as => .callExpr (substExprVars sub c) (as.map (substExprVars sub))
  | .methodCall o m as => .methodCall (substExprVars sub o) m (as.map (substExprVars sub))
  | .arrowMethodCall p m as =>
    .arrowMethodCall (substExprVars sub p) m (as.map (substExprVars sub))
  | .ctorCall ty as => .ctorCall ty (as.map (substExprVars sub))
  | .stdMove s => .stdMove (substExprVars sub s)
  | .stdCall fn ts as => .stdCall fn ts (as.map (substExprVars sub))
  | .optSome t v => .optSome t (substExprVars sub v)
  | .expOk t1 t2 v? => .expOk t1 t2 (v?.map (substExprVars sub))
  | .expErr t1 t2 v => .expErr t1 t2 (substExprVars sub v)
  | .spanMake t p l => .spanMake t (substExprVars sub p) (substExprVars sub l)
  | .tupleLit es => .tupleLit (es.map (substExprVars sub))
  | other => other

private def expandBaseInitInCtor (baseCd : ClassDecl) (baseShortName : String)
    (dc : CtorDecl) : Except String CtorDecl := do
  let baseInit? := dc.inits.find? fun mi =>
    mi.fieldName == baseCd.name || mi.fieldName == baseShortName
  let some bmi := baseInit? | return dc
  let remInits := dc.inits.filter fun mi =>
    mi.fieldName != baseCd.name && mi.fieldName != baseShortName
  if baseCd.ctors.isEmpty then
    if !bmi.args.isEmpty then
      throw (s!"base class '{baseCd.name}' has no constructor taking " ++
        s!"{bmi.args.length} argument(s)")
    return { dc with inits := remInits }
  let nArgs := bmi.args.length
  let matching := baseCd.ctors.filter fun bc =>
    !bc.isDeleted &&
    nArgs ≤ bc.params.length &&
    (bc.params.drop nArgs).all (·.defaultVal.isSome)
  let bc ← match matching with
    | [one] => pure one
    | [] =>
      throw (s!"no matching base constructor '{baseCd.name}' for " ++
        s!"{nArgs} argument(s) in '{dc.className}'")
    | _ =>
      throw s!"ambiguous base constructor '{baseCd.name}' in '{dc.className}'"
  let bcBody := bc.body.getD []
  if bcBody.isEmpty then
    let mut directSub : Std.HashMap String CppExpr := {}
    for i in [:bc.params.length] do
      let bp := bc.params[i]!
      let argE ← match bmi.args[i]? with
        | some a => pure a
        | none =>
          match bp.defaultVal with
          | some d => pure (substExprVars directSub d)
          | none => throw "internal error: missing base ctor default argument"
      if let some pnm := bp.name then
        directSub := directSub.insert pnm argE
    let subBaseInits := bc.inits.map fun mi =>
      { mi with args := mi.args.map (substExprVars directSub) }
    pure { dc with inits := subBaseInits ++ remInits }
  else
    let mut bindStmts : List CppStmt := []
    let mut paramSub : Std.HashMap String CppExpr := {}
    for i in [:bc.params.length] do
      let bp := bc.params[i]!
      let argE ← match bmi.args[i]? with
        | some a => pure a
        | none =>
          match bp.defaultVal with
          | some d => pure (substExprVars paramSub d)
          | none => throw "internal error: missing base ctor default argument"
      if let some pnm := bp.name then
        let tmpNm := s!"__cpp_basep_{pnm}_{i}"
        bindStmts := bindStmts ++ [.decl bp.ty tmpNm (.expr argE)]
        paramSub := paramSub.insert pnm (.var tmpNm)
    let initAssigns := bc.inits.filterMap fun mi =>
      (mi.args.head?.map (substExprVars paramSub)).map fun ie =>
        CppStmt.assign (.arrow .thisExpr mi.fieldName) none ie
    let paramRedirects := bc.params.zipIdx.filterMap fun (bp, i) =>
      bp.name.map fun pnm =>
        CppStmt.decl bp.ty pnm (.expr (.var s!"__cpp_basep_{pnm}_{i}"))
    let baseBodyBlock := bindStmts ++ initAssigns ++ [.block (paramRedirects ++ bcBody)]
    let dBody := dc.body.getD []
    pure {
      dc with
      inits := remInits
      body := some (baseBodyBlock ++ dBody)
    }

private partial def resolveExpandedClass (env : InheritEnv)
    (memo : Std.HashMap String ClassDecl) (canonKey : String) (fuel : Nat) :
    Except String (ClassDecl × Std.HashMap String ClassDecl) := do
  if let some done := memo.get? canonKey then
    return (done, memo)
  if fuel == 0 then
    throw s!"cyclic class inheritance involving '{canonKey}'"
  let some (curNs, cd) := env.classesByCanon.get? canonKey
    | throw s!"internal error: missing class '{canonKey}' during inheritance expansion"
  match cd.baseClass with
  | none =>
    if !cd.inheritBaseCtors.isEmpty then
      throw s!"class '{cd.name}' uses 'using Base::Base;' without inheriting from a base class"
    let memo' := memo.insert canonKey cd
    pure (cd, memo')
  | some (isG, basePath) =>
    if cd.inheritBaseCtors.isEmpty then
      let memo' := memo.insert canonKey cd
      return (cd, memo')
    let baseLabel := String.intercalate "::" basePath
    let some baseKey := lookupBaseClassKey env curNs isG basePath
      | throw s!"unknown base class '{baseLabel}' for '{cd.name}'"
    if baseKey == canonKey then
      throw s!"class '{cd.name}' cannot inherit from itself"
    let (baseCd, memo1) ← resolveExpandedClass env memo baseKey (fuel - 1)
    if baseCd.isUnion then
      throw s!"'{cd.name}' cannot inherit from union '{baseCd.name}'"
    for (uIsG, uPath) in cd.inheritBaseCtors do
      let uKey? := lookupBaseClassKey env curNs uIsG uPath
      if uKey? != some baseKey && uPath.getLast? != some baseCd.name then
        throw (s!"'using {String.intercalate "::" uPath}::...' in '{cd.name}' " ++
          s!"does not name direct base class '{baseLabel}'")
    -- Check field collisions
    for df in cd.fields do
      if let some dfNm := df.name then
        if baseCd.fields.any (fun bf => bf.name == some dfNm) then
          throw (s!"field '{dfNm}' in derived class '{cd.name}' " ++
            s!"duplicates field of base '{baseCd.name}'")
    let mergedFields := baseCd.fields ++ cd.fields
    let mergedDefaults :=
      (baseCd.fieldDefaults.filter fun (k, _) => !cd.fieldDefaults.any (·.1 == k)) ++
      cd.fieldDefaults
    let mergedConsts :=
      (baseCd.consts.filter fun bc =>
        bc.access == .public_ && !cd.consts.any (·.name == bc.name)) ++
      cd.consts
    let mergedAliases :=
      (baseCd.typeAliases.filter fun (k, _) => !cd.typeAliases.any (·.1 == k)) ++
      cd.typeAliases
    let mergedMethods :=
      (baseCd.methods.filter fun bm =>
        bm.access == .public_ && !cd.methods.any (·.name == bm.name)) ++
      cd.methods
    let mergedOps :=
      (baseCd.operators.filter fun bo =>
        bo.access == .public_ &&
        !cd.operators.any (fun do_ => do_.op == bo.op && do_.params.length == bo.params.length)) ++
      cd.operators
    let baseShort := basePath.getLastD baseCd.name
    let mut ownCtors ← cd.ctors.mapM (expandBaseInitInCtor baseCd baseShort)
    if !cd.inheritBaseCtors.isEmpty then
      let sameParamSigs (a b : List ParamDecl) : Bool :=
        a.length == b.length && (a.zip b).all fun (pa, pb) => pa.ty == pb.ty
      if baseCd.ctors.isEmpty then
        if !ownCtors.any (fun c => c.params.isEmpty) then
          ownCtors := ownCtors ++ [{
            className := cd.name, params := [], inits := [], body := some [], isInline := true
          }]
      else
        for bc in baseCd.ctors do
          if bc.access == .public_ && !bc.isDeleted &&
             !isBaseCopyOrMoveCtor baseCd.name bc.params &&
             !ownCtors.any (fun oc => sameParamSigs oc.params bc.params) then
            ownCtors := ownCtors ++ [{ bc with className := cd.name }]
    let mergedDtor : Option DtorDecl :=
      match cd.dtor, baseCd.dtor with
      | some dd, some bd =>
        if bd.isDefaulted then some dd
        else
          let dBody := dd.body.getD []
          let bBody := bd.body.getD []
          some { dd with body := some (dBody ++ bBody), isDefaulted := false }
      | none, some bd =>
        if bd.isDefaulted then none
        else some { bd with className := cd.name }
      | other, none => other
    let expanded : ClassDecl := {
      cd with
      bases := []
      baseClass := none
      inheritBaseCtors := []
      fields := mergedFields
      fieldDefaults := mergedDefaults
      consts := mergedConsts
      typeAliases := mergedAliases
      methods := mergedMethods
      operators := mergedOps
      ctors := ownCtors
      dtor := mergedDtor
    }
    pure (expanded, memo1.insert canonKey expanded)

private partial def rewriteInheritedDecls (env : InheritEnv) (curNs : List String)
    (decls : List CppDecl) (memo : Std.HashMap String ClassDecl) :
    Except String (List CppDecl × Std.HashMap String ClassDecl) := do
  let mut curMemo := memo
  let mut out : List CppDecl := []
  for d in decls do
    match d with
    | .namespaceDecl p inner =>
      let (inner', m') ← rewriteInheritedDecls env (curNs ++ p) inner curMemo
      curMemo := m'
      out := out ++ [.namespaceDecl p inner']
    | .externCDecl inner =>
      let (inner', m') ← rewriteInheritedDecls env curNs inner curMemo
      curMemo := m'
      out := out ++ [.externCDecl inner']
    | .classDecl cd =>
      if cd.isForwardDecl then
        out := out ++ [d]
      else
        let key := manglePath (curNs ++ [cd.name])
        let (cd', m') ← resolveExpandedClass env curMemo key (env.classesByCanon.size + 2)
        curMemo := m'
        out := out ++ [.classDecl cd']
    | other =>
      out := out ++ [other]
  pure (out, curMemo)

/-- Expand single non-virtual inheritance (`struct D : Base`), base constructor initializers
(`: Base(args...)`), and inheriting constructors (`using Base::Base;`) into flat `ClassDecl`s. -/
def expandSingleInheritance (unit : CppUnit) : Except String CppUnit := do
  let env := collectInheritEnv [] unit.decls {}
  let (decls', _) ← rewriteInheritedDecls env [] unit.decls {}
  pure { decls := decls' }

/-! ## 4. Compile-Time `constexpr` Function Interpreter & `if constexpr` Dead-Branch Pruning -/

/-- Stored compile-time `constexpr` function entry. -/
structure ConstexprFnEntry : Type where
  name : String
  curNs : List String := []
  retTy : QualType
  params : List ParamDecl
  body : List CppStmt
  deriving Inhabited

/-- Table of `constexpr` functions and `static constexpr` class methods. -/
structure ConstexprFnTable : Type where
  byName : Std.HashMap String ConstexprFnEntry := {}
  deriving Inhabited

private partial def collectConstexprFnsAux (curNs : List String) (decls : List CppDecl)
    (tbl : Std.HashMap String ConstexprFnEntry) : Std.HashMap String ConstexprFnEntry :=
  decls.foldl (fun acc d =>
    match d with
    | .namespaceDecl p inner => collectConstexprFnsAux (curNs ++ p) inner acc
    | .externCDecl inner => collectConstexprFnsAux curNs inner acc
    | .fnDecl fd =>
      if fd.isConstexpr && fd.qualClass.isNone then
        match fd.body with
        | some body =>
          let ent : ConstexprFnEntry := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
          }
          let canon := manglePath (curNs ++ [fd.name])
          let qual := String.intercalate "::" (curNs ++ [fd.name])
          acc.insert fd.name ent |>.insert canon ent |>.insert qual ent
        | none => acc
      else acc
    | .classDecl cd =>
      cd.methods.foldl (fun a2 md =>
        if md.isConstexpr && md.isStatic then
          match md.body with
          | some body =>
            let ent : ConstexprFnEntry := {
              name := md.name, curNs, retTy := md.retTy, params := md.params, body
            }
            let clsCanon := manglePath (curNs ++ [cd.name])
            let mCanon := s!"{clsCanon}__{md.name}"
            let mQual := s!"{cd.name}::{md.name}"
            a2.insert mCanon ent |>.insert mQual ent
          | none => a2
        else a2) acc
    | _ => acc) tbl

/-- Collect all `constexpr` free/namespace functions and `static constexpr` class methods. -/
def collectConstexprFns (unit : CppUnit) : ConstexprFnTable :=
  { byName := collectConstexprFnsAux [] unit.decls {} }

private def lookupConstexprFn? (sym : SymbolTable) (ceFns : ConstexprFnTable)
    (curNs : List String) (usings : ScopeUsings) (fnPath : List String) (isG : Bool) :
    Option ConstexprFnEntry := Id.run do
  let joined := String.intercalate "::" fnPath
  if let some e := ceFns.byName.get? joined then return some e
  let mangled := manglePath fnPath
  if let some e := ceFns.byName.get? mangled then return some e
  if let .ok (some stem) := resolveFnStemInScope sym curNs usings fnPath isG then
    if let some e := ceFns.byName.get? stem then return some e
  if fnPath.length >= 2 then
    let clsPath := fnPath.dropLast
    let mNm := fnPath.getLast!
    if let .ok (some clsCanon) := resolveClassInScope sym curNs usings clsPath isG then
      if let some e := ceFns.byName.get? s!"{clsCanon}__{mNm}" then return some e
  for pfx in enclosingNsPrefixes curNs do
    let cand := manglePath (pfx ++ fnPath)
    if let some e := ceFns.byName.get? cand then return some e
  for uns in usings.usingNamespaces do
    let cand := manglePath (uns ++ fnPath)
    if let some e := ceFns.byName.get? cand then return some e
  return none

inductive CeFlow : Type
  | next
  | brk
  | cont
  | ret (val : Int)
  deriving BEq

private def ceTopDeclNames (ss : List CppStmt) : List String :=
  ss.filterMap fun
    | .decl _ nm _ | .autoDecl _ nm _ | .ctorDecl _ nm _ => some nm
    | _ => none

private def cePopScopedLocals (outer after : Std.HashMap String ConstInt)
    (declared : List String) : Std.HashMap String ConstInt :=
  outer.toList.foldl (fun m (k, v) =>
    m.insert k (if declared.contains k then v else after.getD k v)) {}

mutual
  /-- Evaluate a C++17 compile-time constant integer/boolean expression with exact C++ width &
  signedness (including `constexpr` function calls, `sizeof`, `offsetof`, `Enum::Item`,
  `Cls::CONST`, and local `constexpr` vars). -/
  partial def evalConstexprTyped (sym : SymbolTable) (ceFns : ConstexprFnTable)
      (curNs : List String) (usings : ScopeUsings) (locals : Std.HashMap String ConstInt)
      (fuel : Nat := 2048) (e : CppExpr) : Except String ConstInt := do
    if fuel == 0 then
      throw "constexpr evaluation exceeded step budget"
    match e with
    | .intLit v suf isDec => pure (constIntOfLit v suf isDec)
    | .boolLit b => pure (constIntOfBool b)
    | .var nm =>
      if let some c := locals.get? nm then pure c
      else
        match ← resolveConstInScope sym curNs usings [nm] false with
        | some (cty, v) => pure (constIntOfQualType sym cty v)
        | none => throw s!"'{nm}' is not a compile-time constant"
    | .qualVar path isG =>
      let qk := String.intercalate "::" path
      if !isG then
        if let some c := locals.get? qk then return c
      let fullQk := String.intercalate "::" (if isG then path else curNs ++ path)
      if let some c := locals.get? fullQk then return c
      match ← resolveConstInScope sym curNs usings path isG with
      | some (cty, v) => pure (constIntOfQualType sym cty v)
      | none =>
        throw s!"'{String.intercalate "::" path}' is not a compile-time constant"
    | .cast ty sub | .staticCast ty sub | .reinterpretCast ty sub =>
      let c ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) sub
      let rty := (resolveTypeInScope sym curNs usings ty).toOption.getD ty
      pure (constIntOfQualType sym rty c.val)
    | .sizeofTy ty =>
      let rty ← resolveTypeInScope sym curNs usings ty
      let c0ty ← qualTypeToLayoutC0Type sym rty
      let (sz, _) ← typeSizeAlign (buildCppLayoutEnv sym) c0ty
      pure (constIntOfSignedBits false 64 (Int.ofNat sz))
    | .alignofTy ty =>
      let rty ← resolveTypeInScope sym curNs usings ty
      let c0ty ← qualTypeToLayoutC0Type sym rty
      let (_, al) ← typeSizeAlign (buildCppLayoutEnv sym) c0ty
      pure (constIntOfSignedBits false 64 (Int.ofNat al))
    | .sizeofExpr sub =>
      evalCppConstTyped sym curNs usings {} (.sizeofExpr sub)
    | .offsetof ty fld =>
      let rty ← resolveTypeInScope sym curNs usings ty
      let c0ty ← qualTypeToLayoutC0Type sym rty
      let off ← fieldByteOffset (buildCppLayoutEnv sym) c0ty fld
      pure (constIntOfSignedBits false 64 (Int.ofNat off))
    | .unary op sub =>
      evalConstIntUnary op (← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) sub)
    | .binary .logand a b =>
      let va ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) a
      if va.val == 0 then pure (constIntOfBool false)
      else
        let vb ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) b
        pure (constIntOfBool (vb.val != 0))
    | .binary .logor a b =>
      let va ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) a
      if va.val != 0 then pure (constIntOfBool true)
      else
        let vb ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) b
        pure (constIntOfBool (vb.val != 0))
    | .binary op a b =>
      let ca ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) a
      let cb ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) b
      evalConstIntBinary op ca cb
    | .ternary c t f =>
      let vc ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) c
      let (chosen, other) := if vc.val != 0 then (t, f) else (f, t)
      let res ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) chosen
      match evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) other with
      | .ok otherRes =>
        if res.isBool && otherRes.isBool then pure res
        else
          let pr := res.promote
          let po := otherRes.promote
          let (cs, cw) := usualArithSignedBits pr.signed pr.bits po.signed po.bits
          pure (constIntOfSignedBits cs cw pr.val)
      | .error _ => pure res
    | .call fnPath isG args =>
      let some ent := lookupConstexprFn? sym ceFns curNs usings fnPath isG
        | throw s!"call to non-constexpr function '{String.intercalate "::" fnPath}'"
      if args.length > ent.params.length then
        throw s!"too many arguments to constexpr function '{ent.name}'"
      let argVals ← args.mapM (evalConstexprTyped sym ceFns curNs usings locals (fuel - 1))
      let fnUsings := sym.activeUsings ent.curNs
      let mut callLocs : Std.HashMap String ConstInt := {}
      for i in [:ent.params.length] do
        let p := ent.params[i]!
        let rawC ← match argVals[i]? with
          | some av => pure av
          | none =>
            match p.defaultVal with
            | some defE =>
              evalConstexprTyped sym ceFns ent.curNs fnUsings callLocs (fuel - 1) defE
            | none => throw s!"too few arguments to constexpr function '{ent.name}'"
        let rty := (resolveTypeInScope sym ent.curNs fnUsings p.ty).toOption.getD p.ty
        if let some pnm := p.name then
          callLocs := callLocs.insert pnm (constIntOfQualType sym rty rawC.val)
      let (flow, _) ← evalCeStmtList sym ceFns ent.curNs fnUsings callLocs (fuel - 1) ent.body
      match flow with
      | .ret rv =>
        let rRet := (resolveTypeInScope sym ent.curNs fnUsings ent.retTy).toOption.getD ent.retTy
        pure (constIntOfQualType sym rRet rv)
      | _ => throw s!"constexpr function '{ent.name}' did not return a value"
    | other =>
      throw s!"expression is not a compile-time constant: {repr other}"

  private partial def evalCeStmtList (sym : SymbolTable) (ceFns : ConstexprFnTable)
      (curNs : List String) (usings : ScopeUsings) (locals : Std.HashMap String ConstInt)
      (fuel : Nat) (stmts : List CppStmt) :
      Except String (CeFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let mut cur := locals
    for s in stmts do
      let (fl, next) ← evalCeStmt sym ceFns curNs usings cur (fuel - 1) s
      cur := next
      if fl != .next then return (fl, cur)
    pure (.next, cur)

  private partial def evalCeStmt (sym : SymbolTable) (ceFns : ConstexprFnTable)
      (curNs : List String) (usings : ScopeUsings) (locals : Std.HashMap String ConstInt)
      (fuel : Nat) (s : CppStmt) : Except String (CeFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let recastLocal (nm : String) (v : Int) : ConstInt :=
      match locals.get? nm with
      | some old =>
        if old.isBool then constIntOfBool (v != 0)
        else constIntOfSignedBits old.signed old.bits v
      | none => constIntOfLit v .none true
    match s with
    | .empty | .usingStmt _ => pure (.next, locals)
    | .staticAssertStmt c msg =>
      let vc ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) c
      if vc.val == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.next, locals)
    | .block ss =>
      let (fl, after) ← evalCeStmtList sym ceFns curNs usings locals (fuel - 1) ss
      pure (fl, cePopScopedLocals locals after (ceTopDeclNames ss))
    | .decl ty nm (.expr e) =>
      let c ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) e
      let rty := (resolveTypeInScope sym curNs usings ty).toOption.getD ty
      pure (.next, locals.insert nm (constIntOfQualType sym rty c.val))
    | .decl ty nm .zeroInit =>
      let rty := (resolveTypeInScope sym curNs usings ty).toOption.getD ty
      pure (.next, locals.insert nm (constIntOfQualType sym rty 0))
    | .autoDecl _ nm e =>
      let c ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) e
      pure (.next, locals.insert nm c)
    | .assign (.var nm) op? rhs =>
      let rc ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) rhs
      let nv ← match op? with
        | none => pure rc.val
        | some bop =>
          let prev := locals.getD nm (constIntOfSignedBits true 32 0)
          pure (← evalConstIntBinary bop prev rc).val
      pure (.next, locals.insert nm (recastLocal nm nv))
    | .incDec (.var nm) isInc =>
      let prev := (locals.getD nm (constIntOfSignedBits true 32 0)).val
      pure (.next, locals.insert nm (recastLocal nm (if isInc then prev + 1 else prev - 1)))
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let vc ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) c
      if vc.val != 0 then evalCeStmt sym ceFns curNs usings locals (fuel - 1) t
      else match e? with
        | some e => evalCeStmt sym ceFns curNs usings locals (fuel - 1) e
        | none => pure (.next, locals)
    | .whileStmt c b =>
      let mut cur := locals
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        let vc ← evalConstexprTyped sym ceFns curNs usings cur bud c
        if vc.val == 0 then return (.next, cur)
        let (fl, next) ← evalCeStmt sym ceFns curNs usings cur bud b
        cur := next
        match fl with
        | .next | .cont => pure ()
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
      throw "constexpr while loop exceeded step budget"
    | .doWhileStmt b c =>
      let mut cur := locals
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        let (fl, next) ← evalCeStmt sym ceFns curNs usings cur bud b
        cur := next
        match fl with
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
        | .next | .cont =>
          let vc ← evalConstexprTyped sym ceFns curNs usings cur bud c
          if vc.val == 0 then return (.next, cur)
      throw "constexpr do-while loop exceeded step budget"
    | .forStmt i? c? st? b =>
      let initDecls := match i? with
        | some (.block ss) => ceTopDeclNames ss
        | some initS => ceTopDeclNames [initS]
        | none => []
      let (_, cur0) ← match i? with
        | some initS => evalCeStmt sym ceFns curNs usings locals (fuel - 1) initS
        | none => pure (.next, locals)
      let mut cur := cur0
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        if let some ce := c? then
          let vc ← evalConstexprTyped sym ceFns curNs usings cur bud ce
          if vc.val == 0 then return (.next, cePopScopedLocals locals cur initDecls)
        let (fl, next1) ← evalCeStmt sym ceFns curNs usings cur bud b
        match fl with
        | .brk => return (.next, cePopScopedLocals locals next1 initDecls)
        | .ret rv => return (.ret rv, cePopScopedLocals locals next1 initDecls)
        | .next | .cont =>
          let (_, next2) ← match st? with
            | some stS => evalCeStmt sym ceFns curNs usings next1 bud stS
            | none => pure (.next, next1)
          cur := next2
      throw "constexpr for loop exceeded step budget"
    | .switchStmt scrut arms =>
      let sc ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) scrut
      let sv := sc.val
      let mut hitIdx? : Option Nat := none
      let mut defIdx? : Option Nat := none
      for k in [:arms.length] do
        let arm := arms[k]!
        if arm.hasDefault && defIdx?.isNone then defIdx? := some k
        for ve in arm.vals do
          let av ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) ve
          let avNorm := if sc.isBool then (if av.val != 0 then 1 else 0)
            else normConstSignedBits sc.signed sc.bits av.val
          if avNorm == sv && hitIdx?.isNone then hitIdx? := some k
      let some startIdx := hitIdx?.orElse (fun () => defIdx?) | return (.next, locals)
      let mut cur := locals
      for k in [startIdx:arms.length] do
        let (fl, next) ← evalCeStmtList sym ceFns curNs usings cur (fuel - 1) arms[k]!.body
        cur := next
        match fl with
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
        | .cont => return (.cont, cur)
        | .next => pure ()
      pure (.next, cur)
    | .breakStmt => pure (.brk, locals)
    | .continueStmt => pure (.cont, locals)
    | .retStmt [e] =>
      let c ← evalConstexprTyped sym ceFns curNs usings locals (fuel - 1) e
      pure (.ret c.val, locals)
    | other =>
      throw s!"unsupported statement in constexpr function evaluation: {repr other}"
end

/-- Evaluate a C++17 compile-time constant integer/boolean expression (including `constexpr`
function calls, `sizeof`, `offsetof`, `Enum::Item`, `Cls::CONST`, and local `constexpr` vars). -/
partial def evalConstexprFull (sym : SymbolTable) (ceFns : ConstexprFnTable)
    (curNs : List String) (usings : ScopeUsings) (locals : Std.HashMap String Int)
    (fuel : Nat := 2048) (e : CppExpr) : Except String Int := do
  let typedLocs := locals.toList.foldl (fun m (k, v) =>
    m.insert k (constIntOfLit v .none true)) ({} : Std.HashMap String ConstInt)
  pure (← evalConstexprTyped sym ceFns curNs usings typedLocs fuel e).val

/-- Pre-Mangle constant folding for top-level/class `constexpr` initializers, `enum` items, and
top-level `static_assert`s that invoke `constexpr` helper functions. -/
private partial def foldPreMangleDecls (ceFns : ConstexprFnTable) (curNs : List String)
    (knownConsts : Std.HashMap String ConstInt) (decls : List CppDecl) :
    List CppDecl × Std.HashMap String ConstInt := Id.run do
  let dummySym : SymbolTable := {}
  let mut consts := knownConsts
  let mut out : List CppDecl := []
  for d in decls do
    match d with
    | .namespaceDecl p inner =>
      let (inner', c') := foldPreMangleDecls ceFns (curNs ++ p) consts inner
      -- Keep qualified symbols from `inner` without leaking inner unqualified names outward
      consts := c'.toList.foldl (fun m (k, v) =>
        if k.contains ':' then m.insert k v else m) consts
      out := out ++ [.namespaceDecl p inner']
    | .externCDecl inner =>
      let (inner', c') := foldPreMangleDecls ceFns curNs consts inner
      consts := c'
      out := out ++ [.externCDecl inner']
    | .constexprDecl cd =>
      match evalConstexprTyped dummySym ceFns curNs {} consts 1024 cd.init with
      | .ok cVal =>
        let typedC := constIntOfQualType dummySym cd.ty cVal.val
        let qk := String.intercalate "::" (curNs ++ [cd.name])
        consts := consts.insert cd.name typedC |>.insert qk typedC
        let newInit := match cd.ty.ty with
          | .bool | .int _ _ => mkConstLiteralExpr dummySym cd.ty typedC.val
          | _ => cd.init
        out := out ++ [.constexprDecl { cd with init := newInit }]
      | .error _ =>
        out := out ++ [.constexprDecl cd]
    | .enumDecl ed =>
      let mut nextV : Int := 0
      let mut items' : List EnumItem := []
      let baseQt := ed.baseTy.getD (QualType.plain CppType.i32)
      for it in ed.items do
        match it.val with
        | some ve =>
          match evalConstexprTyped dummySym ceFns curNs {} consts 1024 ve with
          | .ok cRaw =>
            let typedC := constIntOfQualType dummySym baseQt cRaw.val
            let v := typedC.val
            nextV := v + 1
            if !ed.isScoped then consts := consts.insert it.name typedC
            if let some enm := ed.name then
              let qk := String.intercalate "::" (curNs ++ [enm, it.name])
              consts := consts.insert s!"{enm}::{it.name}" typedC |>.insert qk typedC
            items' := items' ++ [{ it with val := some (mkConstLiteralExpr dummySym baseQt v) }]
          | .error _ =>
            items' := items' ++ [it]
        | none =>
          let typedC := constIntOfQualType dummySym baseQt nextV
          let v := typedC.val
          nextV := v + 1
          if !ed.isScoped then consts := consts.insert it.name typedC
          if let some enm := ed.name then
            let qk := String.intercalate "::" (curNs ++ [enm, it.name])
            consts := consts.insert s!"{enm}::{it.name}" typedC |>.insert qk typedC
          items' := items' ++ [it]
      out := out ++ [.enumDecl { ed with items := items' }]
    | .classDecl cd =>
      if cd.isForwardDecl then
        out := out ++ [d]
      else
        let mut clsLocs := consts
        let mut cConsts : List ConstexprDecl := []
        for c in cd.consts do
          match evalConstexprTyped dummySym ceFns curNs {} clsLocs 1024 c.init with
          | .ok cRaw =>
            let typedC := constIntOfQualType dummySym c.ty cRaw.val
            let v := typedC.val
            clsLocs := clsLocs.insert c.name typedC
            let qk := String.intercalate "::" (curNs ++ [cd.name, c.name])
            consts := consts.insert s!"{cd.name}::{c.name}" typedC |>.insert qk typedC
            let newInit := match c.ty.ty with
              | .bool | .int _ _ => mkConstLiteralExpr dummySym c.ty v
              | _ => c.init
            cConsts := cConsts ++ [{ c with init := newInit }]
          | .error _ =>
            cConsts := cConsts ++ [c]
        out := out ++ [.classDecl { cd with consts := cConsts }]
    | .staticAssert c msg =>
      match evalConstexprTyped dummySym ceFns curNs {} consts 1024 c with
      | .ok vc =>
        if vc.val != 0 then out := out ++ [.staticAssert (.intLit 1 .none true) msg]
        else out := out ++ [.staticAssert (.intLit 0 .none true) msg]
      | .error _ =>
        out := out ++ [d]
    | other =>
      out := out ++ [other]
  return (out, consts)

/-- Post-Pass-0.6 C++17 desugaring pipeline (runs after `desugarAnonNamespaces` and
`monomorphizeTemplates`):
1. Nested class/enum/alias flattening (`C::Sub`),
2. Single public inheritance & inheriting constructors (`using Base::Base;`),
3. Early `constexpr` function folding in constant declarations & enumerators. -/
def preprocessCxx17PostMono (unit1 : CppUnit) :
    Except String (CppUnit × ConstexprFnTable) := do
  let u2 := flattenNestedClassTypes unit1
  let u3 ← expandSingleInheritance u2
  let ceFns := collectConstexprFns u3
  let (decls4, _) := foldPreMangleDecls ceFns [] {} u3.decls
  pure ({ decls := decls4 }, ceFns)

/-- Pre-Mangle C++17 desugaring pipeline:
1. Anonymous namespaces `namespace { ... }` -> per-TU internal `static` symbols,
2. Nested class/enum/alias flattening (`C::Sub`),
3. Single public inheritance & inheriting constructors (`using Base::Base;`),
4. Early `constexpr` function folding in constant declarations & enumerators. -/
def preprocessCxx17 (src : String) (tuIdx : Nat := 0) (unit0 : CppUnit) :
    Except String (CppUnit × ConstexprFnTable) := do
  let anonName := mkAnonNsName src tuIdx
  let u1 := desugarAnonNamespaces anonName unit0
  preprocessCxx17PostMono u1

/-! ## 5. Post-Mangle `if constexpr` Dead-Branch Pruning & `static_assert` Checking -/

private def wrapScopedBranch : CppStmt → CppStmt
  | .block ss => .block ss
  | .empty => .empty
  | single => .block [single]

mutual
  private partial def pruneStmtList (sym : SymbolTable) (ceFns : ConstexprFnTable)
      (curNs : List String) (usings : ScopeUsings) (constLocs : Std.HashMap String Int)
      (stmts : List CppStmt) : Except String (List CppStmt × Std.HashMap String Int) := do
    let mut locs := constLocs
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', nextLocs) ← pruneStmt sym ceFns curNs usings locs s
      locs := nextLocs
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, locs)

  private partial def pruneStmt (sym : SymbolTable) (ceFns : ConstexprFnTable)
      (curNs : List String) (usings : ScopeUsings) (constLocs : Std.HashMap String Int)
      (s : CppStmt) : Except String (CppStmt × Std.HashMap String Int) := do
    match s with
    | .empty => pure (.empty, constLocs)
    | .block ss =>
      let (ss', _) ← pruneStmtList sym ceFns curNs usings constLocs ss
      pure (.block ss', constLocs)
    | .ifConstexprStmt cond thn els? =>
      let vc ← match evalConstexprFull sym ceFns curNs usings constLocs 2048 cond with
        | .ok v => pure v
        | .error err =>
          throw s!"'if constexpr' condition must be a compile-time constant expression ({err})"
      if vc != 0 then
        let (thn', _) ← pruneStmt sym ceFns curNs usings constLocs thn
        pure (wrapScopedBranch thn', constLocs)
      else
        match els? with
        | some els =>
          let (els', _) ← pruneStmt sym ceFns curNs usings constLocs els
          pure (wrapScopedBranch els', constLocs)
        | none =>
          pure (.empty, constLocs)
    | .staticAssertStmt cond msg =>
      let vc ← match evalConstexprFull sym ceFns curNs usings constLocs 2048 cond with
        | .ok v => pure v
        | .error err =>
          throw s!"'static_assert' condition must be a compile-time constant expression ({err})"
      if vc == 0 then
        throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, constLocs)
    | .decl ty nm (.expr e) =>
      if ty.isConst then
        let rty := (resolveTypeInScope sym curNs usings ty).toOption.getD ty
        let isFoldableTy := match rty.ty with
          | .bool | .int _ _ | .enumTag _ _ => true
          | .named [eNm] _ => sym.enums.contains eNm
          | _ => false
        if isFoldableTy then
          if let .ok v := evalConstexprFull sym ceFns curNs usings constLocs 2048 e then
            let tv := normalizeIntConstForTy sym rty v
            let litE := mkConstLiteralExpr sym rty tv
            return (.decl ty nm (.expr litE), constLocs.insert nm tv)
      pure (s, constLocs.erase nm)
    | .autoDecl ty nm e =>
      if ty.isConst && ty.ty == .auto && !(e matches .call _ _ _) then
        if let .ok v := evalConstexprFull sym ceFns curNs usings constLocs 2048 e then
          let infTy : QualType := match e with
            | .boolLit _ => QualType.mkConst .bool
            | .var qn =>
              match resolveConstInScope sym curNs usings [qn] false with
              | .ok (some (ct, _)) => ct
              | _ =>
                if v >= -(2^31) && v < 2^31 then QualType.mkConst CppType.i32
                else QualType.mkConst CppType.i64
            | .qualVar qp isG =>
              match resolveConstInScope sym curNs usings qp isG with
              | .ok (some (ct, _)) => ct
              | _ =>
                if v >= -(2^31) && v < 2^31 then QualType.mkConst CppType.i32
                else QualType.mkConst CppType.i64
            | .cast ct _ | .staticCast ct _ | .reinterpretCast ct _ =>
              (resolveTypeInScope sym curNs usings ct).toOption.getD ct
            | .intLit val suf isDec =>
              match intLitType val suf isDec with
              | .int s w => QualType.mkConst (.int s w)
              | _ => QualType.mkConst CppType.i32
            | _ =>
              if v >= -(2^31) && v < 2^31 then QualType.mkConst CppType.i32
              else QualType.mkConst CppType.i64
          let tv := normalizeIntConstForTy sym infTy v
          let litE := mkConstLiteralExpr sym infTy tv
          return (.autoDecl ty nm litE, constLocs.insert nm tv)
      pure (s, constLocs.erase nm)
    | .decl _ nm _ | .ctorDecl _ nm _ =>
      pure (s, constLocs.erase nm)
    | .ifStmt c t e? =>
      let (t', _) ← pruneStmt sym ceFns curNs usings constLocs t
      let e'? ← match e? with
        | some e => let (ep, _) ← pruneStmt sym ceFns curNs usings constLocs e; pure (some ep)
        | none => pure none
      pure (.ifStmt c t' e'?, constLocs)
    | .whileStmt c b =>
      let (b', _) ← pruneStmt sym ceFns curNs usings constLocs b
      pure (.whileStmt c b', constLocs)
    | .doWhileStmt b c =>
      let (b', _) ← pruneStmt sym ceFns curNs usings constLocs b
      pure (.doWhileStmt b' c, constLocs)
    | .forStmt i? c? st? b =>
      let (i'?, forLocs) ← match i? with
        | some (.block ss) =>
          let (ss', l') ← pruneStmtList sym ceFns curNs usings constLocs ss
          pure (some (.block ss'), l')
        | some i =>
          let (ip, l') ← pruneStmt sym ceFns curNs usings constLocs i
          pure (some ip, l')
        | none => pure (none, constLocs)
      let st'? ← match st? with
        | some st => let (stp, _) ← pruneStmt sym ceFns curNs usings forLocs st; pure (some stp)
        | none => pure none
      let (b', _) ← pruneStmt sym ceFns curNs usings forLocs b
      pure (.forStmt i'? c? st'? b', constLocs)
    | .rangeFor ty v r b =>
      let (b', _) ← pruneStmt sym ceFns curNs usings (constLocs.erase v) b
      pure (.rangeFor ty v r b', constLocs)
    | .switchStmt scrut arms =>
      let typedLocs := constLocs.toList.foldl (fun m (k, v) =>
        m.insert k (constIntOfLit v .none true)) ({} : Std.HashMap String ConstInt)
      let arms' ← arms.mapM fun arm => do
        let vals' := arm.vals.map fun ce =>
          match evalConstexprTyped sym ceFns curNs usings typedLocs 2048 ce with
          | .ok cVal =>
            match ce with
            | .qualVar _ _ => ce -- preserve scoped `Enum::Item` for strong enum typechecking!
            | _ => mkConstLiteralExpr sym (qualTypeOfConstInt cVal) cVal.val
          | .error _ => ce
        let (body', _) ← pruneStmtList sym ceFns curNs usings constLocs arm.body
        pure { arm with vals := vals', body := body' }
      pure (.switchStmt scrut arms', constLocs)
    | .labelStmt lbl inner =>
      let (inner', nextLocs) ← pruneStmt sym ceFns curNs usings constLocs inner
      pure (.labelStmt lbl inner', nextLocs)
    | other =>
      pure (other, constLocs)
end

/-- Post-Mangle C++17 pass: verifies all class-body and function-body `static_assert`s and prunes
`if constexpr (cond)` dead branches BEFORE Pass 3 typechecking and lowering. -/
def pruneConstexprAndAsserts (sym : SymbolTable) (ceFns0 : ConstexprFnTable)
    (unit : CppUnit) : Except String CppUnit := do
  -- Augment `ceFns` with post-Mangle canonical function names
  let postFns := collectConstexprFns unit
  let mergedMap := postFns.byName.toList.foldl (fun m (k, v) => m.insert k v) ceFns0.byName
  let ceFns : ConstexprFnTable := { byName := mergedMap }
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      let curNs ←
        if let some [clsCanon] := fd.qualClass then
          pure ((sym.classes.get? clsCanon).map (·.nsPath) |>.getD [])
        else
          pure (sym.fnEnclosingNs.getD fd.name [])
      let usings := sym.fnScopeUsings.getD fd.name (sym.activeUsings curNs)
      let mut initConsts : Std.HashMap String Int := {}
      if let some [clsCanon] := fd.qualClass then
        if let some ci := sym.classes.get? clsCanon then
          for (cnm, (_, cv)) in ci.consts.toList do
            initConsts := initConsts.insert cnm cv
      match fd.body with
      | none => pure d
      | some body =>
        let (body', _) ← pruneStmtList sym ceFns curNs usings initConsts body
        pure (.fnDecl { fd with body := some body' })
    | .operatorDecl od => do
      match od.body with
      | none => pure d
      | some body =>
        let (body', _) ← pruneStmtList sym ceFns [] (sym.activeUsings []) {} body
        pure (.operatorDecl { od with body := some body' })
    | .outOfLineCtor qc ctor => do
      let clsCanon := qc.headD ""
      let ci? := sym.classes.get? clsCanon
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := (sym.activeUsings curNs).merge
        { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      let mut clsConsts : Std.HashMap String Int := {}
      if let some ci := ci? then
        for (cnm, (_, cv)) in ci.consts.toList do
          clsConsts := clsConsts.insert cnm cv
      match ctor.body with
      | none => pure d
      | some body =>
        let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
        pure (.outOfLineCtor qc { ctor with body := some body' })
    | .outOfLineDtor qc dtor => do
      let clsCanon := qc.headD ""
      let ci? := sym.classes.get? clsCanon
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := (sym.activeUsings curNs).merge
        { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      match dtor.body with
      | none => pure d
      | some body =>
        let (body', _) ← pruneStmtList sym ceFns curNs usings {} body
        pure (.outOfLineDtor qc { dtor with body := some body' })
    | .outOfLineAssignOp qc aop => do
      let clsCanon := qc.headD ""
      let ci? := sym.classes.get? clsCanon
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := (sym.activeUsings curNs).merge
        { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      match aop.body with
      | none => pure d
      | some body =>
        let (body', _) ← pruneStmtList sym ceFns curNs usings {} body
        pure (.outOfLineAssignOp qc { aop with body := some body' })
    | .classDecl cd => do
      if cd.isForwardDecl then return d
      let ci? := sym.classes.get? cd.name
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := (sym.activeUsings curNs).merge
        { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      let mut clsConsts : Std.HashMap String Int := {}
      if let some ci := ci? then
        for (cnm, (_, cv)) in ci.consts.toList do
          clsConsts := clsConsts.insert cnm cv
      -- Check all class-body `static_assert` declarations
      for (saCond, saMsg) in cd.staticAsserts do
        let v ← match evalConstexprFull sym ceFns curNs usings clsConsts 2048 saCond with
          | .ok val => pure val
          | .error err =>
            throw s!"class '{cd.name}' static_assert condition is not constant ({err})"
        if v == 0 then
          throw s!"static assertion failed: \"{saMsg}\""
      let methods' ← cd.methods.mapM fun md => do
        match md.body with
        | none => pure md
        | some body =>
          let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
          pure { md with body := some body' }
      let ctors' ← cd.ctors.mapM fun c => do
        match c.body with
        | none => pure c
        | some body =>
          let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
          pure { c with body := some body' }
      let assignOps' ← cd.assignOps.mapM fun aop => do
        match aop.body with
        | none => pure aop
        | some body =>
          let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
          pure { aop with body := some body' }
      let ops' ← cd.operators.mapM fun od => do
        match od.body with
        | none => pure od
        | some body =>
          let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
          pure { od with body := some body' }
      let dtor' ← cd.dtor.mapM fun dt => do
        match dt.body with
        | none => pure dt
        | some body =>
          let (body', _) ← pruneStmtList sym ceFns curNs usings clsConsts body
          pure { dt with body := some body' }
      pure (.classDecl {
        cd with
        staticAsserts := []
        methods := methods', ctors := ctors', assignOps := assignOps'
        operators := ops', dtor := dtor'
      })
    | other => pure other
  pure { decls := decls' }

end LeanQbe.T.Frontend.C0.Cpp
