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
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Closure & Stateless Lambda Desugaring (`Cpp.LambdaDesugar`)

Pure (non-`meta`) Pass 1b.5 desugaring all `CppExpr.lambda` expressions (and `auto` function return
types) into concrete C++0 closure structs `__Lambda_tu<tuIdx>_<seqId>`:
* Stateless lambdas (`[]`) synthesize `operator()` (`__op_call`, `.regHandle 1`) plus a non-inline
  `static __invoke` entry point for zero-allocation function-pointer decay.
* Capturing lambdas (`[x]`, `[=]`, `[&r]`, `[&]`, `[x = init]`, `[&r = init]`, `[this]`, `mutable`)
  synthesize `__cap_*` fields, constructors (supporting move-only RAII init-captures such as
  `[p = MakeUnique<T>(...)]` / `[p = std::move(up)]`), and `const` or mutating `__op_call` methods
  lowering via `ClassRaiiLower` to `.regHandle` / `.sroa` scalar registers with zero heap overhead.
* Rejects stack-local non-memory-backed reference captures (`[&local_scalar]`) fail-closed with an
  actionable diagnostic until `stackalloc` (`SA`) is enabled.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pre-Pass-1d Lexical Type & Class Lookup Environment -/

private structure PreLocal : Type where
  name : String
  ty : QualType
  isMemBacked : Bool := false
  captureExpr? : Option CppExpr := none
  deriving Inhabited

private structure LambdaEnv : Type where
  sym : SymbolTable
  clsDecls : Std.HashMap String ClassDecl := {}
  moveOnlyClasses : Std.HashSet String := {}
  curNs : List String := []
  curUsings : ScopeUsings := {}
  enclosingClass? : Option (String × Bool) := none
  inStaticMethod : Bool := false
  locals : List PreLocal := []
  deriving Inhabited

private def LambdaEnv.lookupLocal (env : LambdaEnv) (nm : String) : Option PreLocal :=
  env.locals.find? (·.name == nm)

private def LambdaEnv.pushLocal (env : LambdaEnv) (loc : PreLocal) : LambdaEnv :=
  { env with locals := loc :: env.locals }

private structure LambdaState : Type where
  tuIdx : Nat
  nextId : Nat := 0
  sym : SymbolTable
  clsDecls : Std.HashMap String ClassDecl
  moveOnlyClasses : Std.HashSet String
  emittedClasses : List ClassDecl := []

private abbrev LambdaM := StateT LambdaState (Except String)

private def resolveBaseCanon? (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (b : BaseSpec) : Option String :=
  match resolveClassInScope sym curNs usings b.basePath b.isGlobal with
  | .ok v => v
  | .error _ => none

private partial def lookupPreField? (env : LambdaEnv) (clsCanon : String) (fld : String)
    (fuel : Nat := 16) : Option QualType := do
  if fuel == 0 then none
  else
    let ci ← env.sym.classes.get? clsCanon
    if let some fi := ci.fields.find? (fun f => f.name == fld && f.name != "__base") then
      some fi.ty
    else
      let cd ← env.clsDecls.get? clsCanon
      cd.bases.findSome? fun b =>
        let cUs := (env.sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
        match resolveBaseCanon? env.sym ci.nsPath cUs b with
        | some baseCanon => lookupPreField? env baseCanon fld (fuel - 1)
        | none => none

private partial def lookupPreMethod? (env : LambdaEnv) (clsCanon : String) (meth : String)
    (fuel : Nat := 16) : Option MethodDecl := do
  if fuel == 0 then none
  else
    let cd ← env.clsDecls.get? clsCanon
    if let some md := cd.methods.find? (·.name == meth) then
      some md
    else
      let ci ← env.sym.classes.get? clsCanon
      cd.bases.findSome? fun b =>
        let cUs := (env.sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
        match resolveBaseCanon? env.sym ci.nsPath cUs b with
        | some baseCanon => lookupPreMethod? env baseCanon meth (fuel - 1)
        | none => none

private partial def isMoveOnlyQualTy (env : LambdaEnv) (qt : QualType) (fuel : Nat := 8) : Bool :=
  if fuel == 0 || qt.isAnyRef then false
  else match qt.ty with
  | .uniquePtr _ | .boringArray _ => true
  | .structTag [nm] _ | .named [nm] _ =>
    if env.moveOnlyClasses.contains nm then true
    else match env.clsDecls.get? nm with
    | some cd =>
      let hasDelCopy := cd.ctors.any fun c => c.isDeleted && isCopyCtorSig nm c.params
      let hasUserDtorNoCopy :=
        (cd.dtor.map (fun d => !d.isDefaulted) |>.getD false) &&
          !cd.ctors.any (fun c => !c.isDeleted && isCopyCtorSig nm c.params)
      hasDelCopy || hasUserDtorNoCopy ||
        cd.fields.any (fun f => isMoveOnlyQualTy env f.ty (fuel - 1))
    | none => false
  | _ => false

private def isLValPreExpr (env : LambdaEnv) : CppExpr → Bool
  | .var nm => (env.lookupLocal nm).isSome
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isLValPreExpr env b
  | .call [fn] _ _ =>
    match env.sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => (env.sym.fnOverloads.getD fn []).any (·.retTy.isRef)
  | _ => false

private partial def isMemBackedPreExpr (env : LambdaEnv) (e : CppExpr) : Bool :=
  if isConstTableExpr env.sym e then false
  else match e with
  | .var nm =>
    match env.lookupLocal nm with
    | some loc => loc.isMemBacked
    | none =>
      match env.enclosingClass? with
      | some (clsCanon, _) => !env.inStaticMethod && (lookupPreField? env clsCanon nm).isSome
      | none => false
  | .unary .deref _ | .arrow _ _ => true
  | .index a _ =>
    -- Subscripting a pointer, memory-backed array, or span yields a memory-backed element
    let _ := a
    true
  | .field b _ => isMemBackedPreExpr env b
  | .call [fn] _ _ =>
    match env.sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => (env.sym.fnOverloads.getD fn []).any (·.retTy.isRef)
  | _ => false

/-! ## Lightweight Pre-Pass-3 Type Inference (Captures, `auto`, & Return Deduction) -/

private def cppTyOfIntLit (v : Int) (suf : IntSuffix) (isDec : Bool) : CppType :=
  match intLitType v suf isDec with
  | .bool => .bool
  | .int s w => .int s w
  | .f64 => .f64
  | _ => CppType.i32

private def promoteIntPre : CppType → CppType
  | .bool => CppType.i32
  | .int s w => if w < 32 then CppType.i32 else .int s w
  | t => t

private def usualArithPre (sym : SymbolTable) (a0 b0 : CppType) : CppType :=
  let unwrap (t : CppType) : CppType :=
    match t with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with
      | some ei => if ei.isScoped then t else ei.baseTy.ty
      | none => t
    | _ => t
  let a := promoteIntPre (unwrap a0)
  let b := promoteIntPre (unwrap b0)
  if a == .f64 || b == .f64 then .f64
  else match a, b with
  | .int s1 n1, .int s2 n2 =>
    if s1 == s2 then .int s1 (Nat.max n1 n2)
    else if !s1 && n1 >= n2 then a
    else if !s2 && n2 >= n1 then b
    else if s1 && n1 > n2 then a
    else b
  | _, _ => a

private def inferPreMethodCall (env : LambdaEnv) (recvTy : QualType) (meth : String) :
    Except String QualType := do
  match recvTy.ty with
  | .optional el =>
    match meth with
    | "has_value" => pure (QualType.plain .bool)
    | "value" | "value_unchecked" | "value_or" => pure { el with isConst := false }
    | _ => throw s!"unknown optional method '{meth}'"
  | .expected okT erT =>
    match meth with
    | "is_ok" | "has_value" | "is_err" => pure (QualType.plain .bool)
    | "value" | "value_unchecked" | "value_or" => pure { okT with isConst := false }
    | "error" | "error_unchecked" => pure { erT with isConst := false }
    | _ => throw s!"unknown expected method '{meth}'"
  | .span el =>
    match meth with
    | "data" => pure (QualType.plain (.ptr el))
    | "size" => pure (QualType.plain CppType.u64)
    | "empty" => pure (QualType.plain .bool)
    | "at" => pure el
    | "subspan" | "first" | "last" => pure (QualType.plain (.span el))
    | _ => throw s!"unknown span method '{meth}'"
  | .uniquePtr el =>
    match meth with
    | "get" | "release" => pure (QualType.plain (.ptr el))
    | "reset" => pure (QualType.plain .void)
    | _ => throw s!"unknown UniquePtr method '{meth}'"
  | .boringArray el =>
    match meth with
    | "data" => pure (QualType.plain (.ptr { el with isConst := recvTy.isConst || el.isConst }))
    | "size" => pure (QualType.plain CppType.u64)
    | "empty" | "init" | "copy_from" => pure (QualType.plain .bool)
    | "MakeSpan" =>
      pure (QualType.plain (.span { el with isConst := recvTy.isConst || el.isConst }))
    | "MakeConstSpan" => pure (QualType.plain (.span { el with isConst := true }))
    | _ => throw s!"unknown Array method '{meth}'"
  | .inplaceVector el _ =>
    match meth with
    | "data" => pure (QualType.plain (.ptr { el with isConst := recvTy.isConst || el.isConst }))
    | "size" | "capacity" => pure (QualType.plain CppType.u64)
    | "empty" | "TryPushBack" | "try_push_back" => pure (QualType.plain .bool)
    | "clear" | "PopBack" | "pop_back" => pure (QualType.plain .void)
    | "MakeSpan" =>
      pure (QualType.plain (.span { el with isConst := recvTy.isConst || el.isConst }))
    | "MakeConstSpan" => pure (QualType.plain (.span { el with isConst := true }))
    | _ => throw s!"unknown InplaceVector method '{meth}'"
  | _ =>
    if let some cls := classNameOfQualType? env.sym recvTy then
      let cCi := env.sym.classes.get? cls
      let cNs := cCi.map (·.nsPath) |>.getD []
      let cUs := (env.sym.activeUsings cNs).merge
        { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
      if let some md := lookupPreMethod? env cls meth then
        return ← resolveTypeInScope env.sym cNs cUs md.retTy
      if let some fty := lookupPreField? env cls meth then
        let rf ← resolveTypeInScope env.sym cNs cUs fty
        match rf.stripRef.ty with
        | .fnPtr rt _ => return rt
        | _ =>
          if let some fCls := classNameOfQualType? env.sym rf.stripRef then
            if let some callMd := lookupPreMethod? env fCls "__op_call" then
              return ← resolveTypeInScope env.sym cNs cUs callMd.retTy
    throw s!"cannot resolve method '{meth}' on '{ppQualType recvTy}'"

private partial def inferPreType (env : LambdaEnv) (e : CppExpr) : Except String QualType := do
  let resTy (qt : QualType) : Except String QualType :=
    resolveTypeInScope env.sym env.curNs env.curUsings qt
  match e with
  | .intLit v suf isDec => pure (QualType.plain (cppTyOfIntLit v suf isDec))
  | .floatLit _ => pure (QualType.plain .f64)
  | .boolLit _ => pure (QualType.plain .bool)
  | .nullptr => pure (QualType.plain .nullptrTy)
  | .thisExpr =>
    match env.enclosingClass? with
    | some (cls, isC) =>
      if env.inStaticMethod then
        throw "'this' is not available inside a static member function"
      pure (QualType.plain (.ptr { ty := .structTag [cls] false, isConst := isC }))
    | none => throw "'this' is only valid inside a non-static member function"
  | .var nm =>
    if let some loc := env.lookupLocal nm then
      return loc.ty
    if let some (cls, isC) := env.enclosingClass? then
      if !env.inStaticMethod then
        if let some fty := lookupPreField? env cls nm then
          let rf ← resTy fty
          return { rf with isConst := isC || rf.isConst }
      if let some ci := env.sym.classes.get? cls then
        if let some (cty, _) := ci.consts.get? nm then
          return cty
    if let some (cty, _) ← resolveConstInScope env.sym env.curNs env.curUsings [nm] false then
      return cty
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings [nm] false then
      if let some (elemTy, len) := env.sym.constTables.get? stem then
        return QualType.mkConst (.array { elemTy with isConst := true } (some len))
      if let [fi] := env.sym.fnOverloads.getD stem [] then
        let ps := fi.params.map fun p =>
          match p.ty.ty with
          | .array el _ => QualType.plain (.ptr el)
          | _ => if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
        let rt := if fi.retTy.isAnyRef then fi.retTy else { fi.retTy with isConst := false }
        return QualType.plain (.fnPtr rt ps)
    throw s!"unbound identifier '{nm}'"
  | .qualVar path isG =>
    if let some (cty, _) ← resolveConstInScope env.sym env.curNs env.curUsings path isG then
      return cty
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings path isG then
      if let some (elemTy, len) := env.sym.constTables.get? stem then
        return QualType.mkConst (.array { elemTy with isConst := true } (some len))
      if let [fi] := env.sym.fnOverloads.getD stem [] then
        let ps := fi.params.map fun p =>
          if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
        let rt := if fi.retTy.isAnyRef then fi.retTy else { fi.retTy with isConst := false }
        return QualType.plain (.fnPtr rt ps)
    if path.length >= 2 then
      if let some clsCanon ←
          resolveClassInScope env.sym env.curNs env.curUsings path.dropLast isG then
        if let some md := lookupPreMethod? env clsCanon path.getLast! then
          if md.isStatic then
            let cCi := env.sym.classes.get? clsCanon
            let cNs := cCi.map (·.nsPath) |>.getD []
            let cUs := (env.sym.activeUsings cNs).merge
              { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
            let rt ← resolveTypeInScope env.sym cNs cUs md.retTy
            let ps ← md.params.mapM fun p => resolveTypeInScope env.sym cNs cUs p.ty
            return QualType.plain (.fnPtr { rt with isConst := false }
              (ps.map fun p => if p.isAnyRef then p else { p with isConst := false }))
    throw s!"unbound qualified identifier '{String.intercalate "::" path}'"
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => resTy ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => pure (QualType.plain CppType.u64)
  | .stdMove sub => do pure (← inferPreType env sub).stripRef
  | .unary op sub =>
    let ts ← inferPreType env sub
    let sv := ts.stripRef
    match op with
    | .deref =>
      match sv.ty with
      | .ptr inner | .uniquePtr inner => pure inner
      | .fnPtr _ _ => pure sv
      | _ => throw s!"cannot dereference non-pointer type '{ppQualType ts}'"
    | .addrOf =>
      if sv.ty matches .fnPtr _ _ then pure sv
      else pure (QualType.plain (.ptr sv))
    | .lognot => pure (QualType.plain .bool)
    | .pos =>
      if let some cls := classNameOfQualType? env.sym sv then
        if let some md := lookupPreMethod? env cls "__invoke" then
          let ps := md.params.map fun p =>
            if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
          return QualType.plain (.fnPtr md.retTy ps)
      pure (QualType.plain (if sv.ty == .f64 then .f64 else promoteIntPre sv.ty))
    | .neg | .bitnot =>
      pure (QualType.plain (if sv.ty == .f64 then .f64 else promoteIntPre sv.ty))
  | .binary op l r =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => pure (QualType.plain .bool)
    | .shl | .shr =>
      let tl ← inferPreType env l
      pure (QualType.plain (promoteIntPre tl.stripRef.ty))
    | .add =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      match tl.stripRef.ty, tr.stripRef.ty with
      | .ptr _, _ => pure tl.stripRef
      | _, .ptr _ => pure tr.stripRef
      | a, b => pure (QualType.plain (usualArithPre env.sym a b))
    | .sub =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      match tl.stripRef.ty, tr.stripRef.ty with
      | .ptr _, .ptr _ => pure (QualType.plain CppType.i64)
      | .ptr _, _ => pure tl.stripRef
      | a, b => pure (QualType.plain (usualArithPre env.sym a b))
    | _ =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      pure (QualType.plain (usualArithPre env.sym tl.stripRef.ty tr.stripRef.ty))
  | .ternary _ t f =>
    let tt ← inferPreType env t
    let tf ← inferPreType env f
    let t1 := tt.stripRef
    let t2 := tf.stripRef
    if t1.ty == .nullptrTy then pure t2
    else if t2.ty == .nullptrTy then pure t1
    else if let (some c1, some c2) :=
        (classNameOfQualType? env.sym t1, classNameOfQualType? env.sym t2) then
      if c1 != c2 then
        if let (some m1, some m2) := (lookupPreMethod? env c1 "__invoke",
            lookupPreMethod? env c2 "__invoke") then
          let _ := m2
          let ps := m1.params.map fun p =>
            if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
          return QualType.plain (.fnPtr m1.retTy ps)
      pure t1
    else pure t1
  | .field b fld =>
    let tb ← inferPreType env b
    let bv := tb.stripRef
    if let some cls := classNameOfQualType? env.sym bv then
      if let some fty := lookupPreField? env cls fld then
        let rf ← resTy fty
        return { rf with isConst := bv.isConst || rf.isConst }
    throw s!"cannot resolve field '.{fld}' on '{ppQualType tb}'"
  | .arrow p fld =>
    let tp ← inferPreType env p
    let inner ← match tp.stripRef.ty with
      | .ptr inn | .uniquePtr inn => pure inn
      | _ => throw s!"'->{fld}' requires pointer type, got '{ppQualType tp}'"
    if let some cls := classNameOfQualType? env.sym inner then
      if let some fty := lookupPreField? env cls fld then
        let rf ← resTy fty
        return { rf with isConst := inner.isConst || rf.isConst }
    throw s!"cannot resolve field '->{fld}' on '{ppQualType tp}'"
  | .index a _ =>
    let ta ← inferPreType env a
    let av := ta.stripRef
    match av.ty with
    | .ptr el | .array el _ | .span el => pure el
    | .boringArray el | .inplaceVector el _ => pure { el with isConst := av.isConst || el.isConst }
    | _ =>
      if let some cls := classNameOfQualType? env.sym av then
        if let some cd := env.clsDecls.get? cls then
          if let some od := cd.operators.find? (·.op == .index) then
            return ← resTy od.retTy
      throw s!"cannot index type '{ppQualType ta}'"
  | .ctorCall ty _ => do
    let rty ← resTy ty
    pure { rty with isConst := false }
  | .optSome (some el) _ | .optNone (some el) => do
    pure (QualType.plain (.optional (← resTy el)))
  | .optSome none v => do
    let tv ← inferPreType env v
    pure (QualType.plain (.optional { tv.stripRef with isConst := false }))
  | .optNone none => pure (QualType.plain .nullptrTy)
  | .expOk (some okT) (some erT) _ | .expErr (some okT) (some erT) _ => do
    pure (QualType.plain (.expected (← resTy okT) (← resTy erT)))
  | .spanMake (some el) _ _ => do
    pure (QualType.plain (.span (← resTy el)))
  | .spanMake none p _ => do
    let tp ← inferPreType env p
    match tp.stripRef.ty with
    | .ptr el | .array el _ => pure (QualType.plain (.span el))
    | _ => throw "cannot infer span element type"
  | .tupleLit es => do
    pure (QualType.plain (.tuple (← es.mapM (inferPreType env))))
  | .stdCall fn tyArgs args =>
    match fn with
    | "bssl_make_unique" =>
      let [el] := tyArgs | throw "MakeUnique expects 1 type argument"
      pure (QualType.plain (.uniquePtr (← resTy el)))
    | "bssl_make_span" | "bssl_make_const_span" =>
      let isC := fn == "bssl_make_const_span"
      match tyArgs with
      | [el] =>
        let rEl ← resTy el
        pure (QualType.plain (.span { rEl with isConst := isC || rEl.isConst }))
      | _ =>
        let a0 ← match args.head? with
          | some a => inferPreType env a
          | none => throw "MakeSpan requires arguments"
        match a0.stripRef.ty with
        | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ =>
          let effC := isC || a0.stripRef.isConst || el.isConst
          pure (QualType.plain (.span { el with isConst := effC }))
        | _ => throw "cannot infer MakeSpan element type"
    | "min" | "max" | "clamp" =>
      match tyArgs with
      | [el] => do pure { (← resTy el) with isConst := false }
      | _ =>
        match args.head? with
        | some a => do pure { (← inferPreType env a).stripRef with isConst := false }
        | none => throw s!"std::{fn} expects arguments"
    | "find" => pure (QualType.plain (.optional (QualType.plain CppType.u64)))
    | "cpp0::is_a" => pure (QualType.plain .bool)
    | "cpp0::dyn_cast" =>
      let [sub] := tyArgs | throw "cpp0::dyn_cast expects 1 type argument"
      let rSub ← resTy sub
      let p0 ← match args.head? with | some a => inferPreType env a | none => pure rSub
      let srcC := match p0.stripRef.ty with | .ptr inn => inn.isConst | _ => false
      pure (QualType.plain (.ptr { rSub with isConst := srcC || rSub.isConst }))
    | "cpp0::destroy" => pure (QualType.plain .void)
    | _ => throw s!"unknown std utility '{fn}'"
  | .methodCall obj meth _ | .arrowMethodCall obj meth _ =>
    let isArr := e matches .arrowMethodCall _ _ _
    let to ← inferPreType env obj
    let recvTy ←
      if isArr then
        match to.stripRef.ty with
        | .ptr inn | .uniquePtr inn => pure inn
        | _ => throw s!"'->{meth}' on non-pointer '{ppQualType to}'"
      else pure to.stripRef
    inferPreMethodCall env recvTy meth
  | .callExpr callee _ =>
    let tc ← inferPreType env callee
    match tc.stripRef.ty with
    | .fnPtr rt _ => pure rt
    | _ =>
      if let some cls := classNameOfQualType? env.sym tc.stripRef then
        if let some md := lookupPreMethod? env cls "__op_call" then
          let cCi := env.sym.classes.get? cls
          let cNs := cCi.map (·.nsPath) |>.getD []
          let cUs := (env.sym.activeUsings cNs).merge
            { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
          return ← resolveTypeInScope env.sym cNs cUs md.retTy
      throw s!"expression of type '{ppQualType tc}' is not callable"
  | .call fnPath isG _ =>
    if !isG && fnPath.length == 1 then
      let nm := fnPath.head!
      if let some loc := env.lookupLocal nm then
        match loc.ty.stripRef.ty with
        | .fnPtr rt _ => return rt
        | _ =>
          if let some cls := classNameOfQualType? env.sym loc.ty.stripRef then
            if let some md := lookupPreMethod? env cls "__op_call" then
              return ← resTy md.retTy
      match nm with
      | "c0_rotl32" | "c0_rotr32" | "c0_clz32" | "c0_ctz32" | "c0_popcnt32" =>
        return QualType.plain CppType.u32
      | "c0_rotl64" | "c0_rotr64" | "c0_clz64" | "c0_ctz64" | "c0_popcnt64"
      | "c0_f64_to_bits" | "c0_f64_to_u64_sat" => return QualType.plain CppType.u64
      | "c0_bits_to_f64" | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
      | "c0_f64_min" | "c0_f64_max" => return QualType.plain .f64
      | "c0_prefetch0" | "c0_prefetch1" => return QualType.plain .void
      | _ => pure ()
    if let some clsCanon ← resolveClassInScope env.sym env.curNs env.curUsings fnPath isG then
      return QualType.plain (.structTag [clsCanon] false)
    if fnPath.length >= 2 then
      if let some clsCanon ←
          resolveClassInScope env.sym env.curNs env.curUsings fnPath.dropLast isG then
        let mNm := fnPath.getLast!
        if mNm == "init" || mNm == "destroy" then
          return QualType.plain .void
        if let some md := lookupPreMethod? env clsCanon mNm then
          let cCi := env.sym.classes.get? clsCanon
          let cNs := cCi.map (·.nsPath) |>.getD []
          let cUs := (env.sym.activeUsings cNs).merge
            { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
          return ← resolveTypeInScope env.sym cNs cUs md.retTy
    if !isG && fnPath.length == 1 then
      if let some (clsCanon, _) := env.enclosingClass? then
        let mNm := fnPath.head!
        if let some md := lookupPreMethod? env clsCanon mNm then
          return ← resTy md.retTy
        if let some fty := lookupPreField? env clsCanon mNm then
          let rf ← resTy fty
          match rf.stripRef.ty with
          | .fnPtr rt _ => return rt
          | _ =>
            if let some fCls := classNameOfQualType? env.sym rf.stripRef then
              if let some callMd := lookupPreMethod? env fCls "__op_call" then
                return ← resTy callMd.retTy
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings fnPath isG then
      if let some fi := (env.sym.fnOverloads.getD stem []).head? then
        return fi.retTy
      if let some fi := env.sym.fnByMangled.get? stem then
        return fi.retTy
    throw s!"cannot resolve return type of call '{String.intercalate "::" fnPath}'"
  | _ =>
    throw "internal error: unexpected unlowered expression during lambda type inference"

private def deduceAutoPre (env : LambdaEnv) (declTy : QualType) (initE : CppExpr) :
    Except String QualType := do
  let ti ← inferPreType env initE
  if ti.ty == .nullptrTy then
    throw "cannot deduce 'auto' from 'nullptr': ambiguous pointer type"
  if ti.ty == .void then
    throw "cannot deduce 'auto' from 'void' expression"
  let iv := ti.stripRef
  match declTy.ty with
  | .auto => pure { ty := iv.ty, isConst := declTy.isConst }
  | .ref inner =>
    if inner.ty == .auto then
      pure (QualType.plain (.ref { ty := iv.ty, isConst := inner.isConst || iv.isConst }))
    else pure declTy
  | .ptr inner =>
    if inner.ty == .auto then
      match iv.ty with
      | .ptr pEl | .array pEl _ =>
        pure { ty := .ptr { pEl with isConst := inner.isConst || pEl.isConst },
               isConst := declTy.isConst }
      | _ => throw s!"cannot deduce 'auto *' from '{ppQualType ti}'"
    else pure declTy
  | _ => pure declTy

/-! ## Implicit Capture Scanning (`[=]` / `[&]`) & Capture Rewriting -/

private structure ImplicitScan : Type where
  vars : List String := []
  seen : Std.HashSet String := {}
  needsThis : Bool := false

private def ImplicitScan.addVar (sc : ImplicitScan) (nm : String) : ImplicitScan :=
  if sc.seen.contains nm then sc
  else { sc with vars := sc.vars ++ [nm], seen := sc.seen.insert nm }

private def checkFreeIdentForImplicit (env : LambdaEnv) (bound : Std.HashSet String)
    (nm : String) (isCallCallee : Bool) (sc : ImplicitScan) : ImplicitScan :=
  if bound.contains nm then sc
  else if (env.lookupLocal nm).isSome then sc.addVar nm
  else match env.enclosingClass? with
    | some (clsCanon, _) =>
      if env.inStaticMethod then sc
      else
        let isClsConst := ((env.sym.classes.get? clsCanon).bind (·.consts.get? nm)).isSome
        if isClsConst then sc
        else if (lookupPreField? env clsCanon nm).isSome then
          { sc with needsThis := true }
        else if isCallCallee then
          match lookupPreMethod? env clsCanon nm with
          | some md => if md.isStatic then sc else { sc with needsThis := true }
          | none => sc
        else sc
    | none => sc

mutual
  private partial def scanImplicitExpr (env : LambdaEnv) (bound : Std.HashSet String)
      (e : CppExpr) (sc : ImplicitScan) : ImplicitScan :=
    match e with
    | .thisExpr => { sc with needsThis := true }
    | .var nm => checkFreeIdentForImplicit env bound nm false sc
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
    | .unary _ s | .field s _ | .arrow s _ | .stdMove s | .optSome _ s
    | .expErr _ _ s => scanImplicitExpr env bound s sc
    | .expOk _ _ (some s) => scanImplicitExpr env bound s sc
    | .binary _ l r | .index l r | .spanMake _ l r =>
      scanImplicitExpr env bound r (scanImplicitExpr env bound l sc)
    | .ternary c t f =>
      scanImplicitExpr env bound f
        (scanImplicitExpr env bound t (scanImplicitExpr env bound c sc))
    | .call [nm] false args =>
      let sc1 := checkFreeIdentForImplicit env bound nm true sc
      args.foldl (fun acc a => scanImplicitExpr env bound a acc) sc1
    | .call _ _ args | .ctorCall _ args | .stdCall _ _ args | .tupleLit args =>
      args.foldl (fun acc a => scanImplicitExpr env bound a acc) sc
    | .callExpr c args | .methodCall c _ args | .arrowMethodCall c _ args =>
      args.foldl (fun acc a => scanImplicitExpr env bound a acc)
        (scanImplicitExpr env bound c sc)
    | .lambda _ innerCaps innerPs _ _ innerBody =>
      let sc1 := innerCaps.foldl (fun acc c => match c with
        | .byVal nm | .byRef nm => checkFreeIdentForImplicit env bound nm false acc
        | .thisCap => { acc with needsThis := true }
        | .initVal _ ie | .initRef _ ie => scanImplicitExpr env bound ie acc) sc
      let innerBnd1 := innerPs.foldl (fun b p => match p.name with
        | some nm => b.insert nm | none => b) bound
      let innerBnd2 := innerCaps.foldl (fun b c => match c with
        | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => b.insert nm
        | .thisCap => b) innerBnd1
      (scanImplicitStmtList env innerBnd2 innerBody sc1).1
    | _ => sc

  private partial def scanImplicitLVal (env : LambdaEnv) (bound : Std.HashSet String)
      (lv : CppLVal) (sc : ImplicitScan) : ImplicitScan :=
    match lv with
    | .var nm => checkFreeIdentForImplicit env bound nm false sc
    | .deref p | .arrow p _ | .exprDot p _ => scanImplicitExpr env bound p sc
    | .index a i => scanImplicitExpr env bound i (scanImplicitExpr env bound a sc)
    | .dot b _ => scanImplicitLVal env bound b sc

  private partial def scanImplicitStmtList (env : LambdaEnv) (bound0 : Std.HashSet String)
      (ss : List CppStmt) (sc0 : ImplicitScan) : ImplicitScan × Std.HashSet String :=
    ss.foldl (fun (sc, bnd) s => scanImplicitStmt env bnd s sc) (sc0, bound0)

  private partial def scanImplicitStmt (env : LambdaEnv) (bound : Std.HashSet String)
      (s : CppStmt) (sc : ImplicitScan) : ImplicitScan × Std.HashSet String :=
    match s with
    | .block ss =>
      let (sc', _) := scanImplicitStmtList env bound ss sc
      (sc', bound)
    | .decl _ nm init =>
      let sc' := match init with
        | .zeroInit => sc
        | .expr e => scanImplicitExpr env bound e sc
        | .ctorArgs es => es.foldl (fun acc a => scanImplicitExpr env bound a acc) sc
      (sc', bound.insert nm)
    | .autoDecl _ nm e =>
      (scanImplicitExpr env bound e sc, bound.insert nm)
    | .structBindDecl _ _ vars e =>
      let sc' := scanImplicitExpr env bound e sc
      let bnd' := vars.foldl (fun b v => if v.isDiscard then b else b.insert v.name) bound
      (sc', bnd')
    | .ctorDecl _ nm args =>
      let sc' := args.foldl (fun acc a => scanImplicitExpr env bound a acc) sc
      (sc', bound.insert nm)
    | .assign lv _ rhs =>
      (scanImplicitExpr env bound rhs (scanImplicitLVal env bound lv sc), bound)
    | .incDec lv _ => (scanImplicitLVal env bound lv sc, bound)
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ | .tryVoidStmt e =>
      (scanImplicitExpr env bound e sc, bound)
    | .tryStmt _ nm e =>
      (scanImplicitExpr env bound e sc, bound.insert nm)
    | .callStmt tgts fn isG args =>
      let sc1 := match fn, isG with
        | [nm], false => checkFreeIdentForImplicit env bound nm true sc
        | _, _ => sc
      let sc2 := args.foldl (fun acc a => scanImplicitExpr env bound a acc) sc1
      let (sc3, bnd3) := tgts.foldl (fun (a, b) t => match t with
        | .decl _ nm => (a, b.insert nm)
        | .lval lv => (scanImplicitLVal env b lv a, b)
        | .discard => (a, b)) (sc2, bound)
      (sc3, bnd3)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let sc1 := scanImplicitExpr env bound c sc
      let (sc2, _) := scanImplicitStmt env bound t sc1
      let sc3 := match e? with
        | some el => (scanImplicitStmt env bound el sc2).1
        | none => sc2
      (sc3, bound)
    | .whileStmt c b | .doWhileStmt b c =>
      let sc1 := scanImplicitExpr env bound c sc
      let (sc2, _) := scanImplicitStmt env bound b sc1
      (sc2, bound)
    | .forStmt i? c? st? b =>
      let (sc1, fBnd) := match i? with
        | some (.block ss) => scanImplicitStmtList env bound ss sc
        | some i => scanImplicitStmt env bound i sc
        | none => (sc, bound)
      let sc2 := match c? with | some c => scanImplicitExpr env fBnd c sc1 | none => sc1
      let sc3 := match st? with | some st => (scanImplicitStmt env fBnd st sc2).1 | none => sc2
      let (sc4, _) := scanImplicitStmt env fBnd b sc3
      (sc4, bound)
    | .rangeFor _ nm r b =>
      let sc1 := scanImplicitExpr env bound r sc
      let (sc2, _) := scanImplicitStmt env (bound.insert nm) b sc1
      (sc2, bound)
    | .switchStmt scrut arms =>
      let sc1 := scanImplicitExpr env bound scrut sc
      let sc2 := arms.foldl (fun acc arm =>
        let a1 := arm.vals.foldl (fun x v => scanImplicitExpr env bound v x) acc
        (scanImplicitStmtList env bound arm.body a1).1) sc1
      (sc2, bound)
    | .retStmt es =>
      (es.foldl (fun acc a => scanImplicitExpr env bound a acc) sc, bound)
    | .labelStmt _ inner => scanImplicitStmt env bound inner sc
    | _ => (sc, bound)
end

private structure BodyRewriteCfg : Type where
  env : LambdaEnv
  valCaps : Std.HashSet String
  refCaps : Std.HashSet String
  hasThisCap : Bool

mutual
  private partial def rewriteCapExpr (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (e : CppExpr) : CppExpr :=
    match e with
    | .thisExpr =>
      if cfg.hasThisCap then .arrow .thisExpr "__cap_this" else .thisExpr
    | .var nm =>
      if bound.contains nm then .var nm
      else if cfg.valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if cfg.refCaps.contains nm then .unary .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if cfg.hasThisCap then
        match cfg.env.enclosingClass? with
        | some (clsCanon, _) =>
          let isC := ((cfg.env.sym.classes.get? clsCanon).bind (·.consts.get? nm)).isSome
          if !isC && (lookupPreField? cfg.env clsCanon nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .cast ty s => .cast ty (rewriteCapExpr cfg bound s)
    | .staticCast ty s => .staticCast ty (rewriteCapExpr cfg bound s)
    | .reinterpretCast ty s => .reinterpretCast ty (rewriteCapExpr cfg bound s)
    | .sizeofExpr s => .sizeofExpr (rewriteCapExpr cfg bound s)
    | .unary op s => .unary op (rewriteCapExpr cfg bound s)
    | .binary op l r =>
      .binary op (rewriteCapExpr cfg bound l) (rewriteCapExpr cfg bound r)
    | .ternary c t f =>
      .ternary (rewriteCapExpr cfg bound c) (rewriteCapExpr cfg bound t)
        (rewriteCapExpr cfg bound f)
    | .field b fld => .field (rewriteCapExpr cfg bound b) fld
    | .arrow p fld => .arrow (rewriteCapExpr cfg bound p) fld
    | .index a i => .index (rewriteCapExpr cfg bound a) (rewriteCapExpr cfg bound i)
    | .call [nm] false args =>
      let args' := args.map (rewriteCapExpr cfg bound)
      if bound.contains nm then .call [nm] false args'
      else if cfg.valCaps.contains nm then
        .callExpr (.arrow .thisExpr s!"__cap_{nm}") args'
      else if cfg.refCaps.contains nm then
        .callExpr (.unary .deref (.arrow .thisExpr s!"__cap_{nm}")) args'
      else if cfg.hasThisCap then
        match cfg.env.enclosingClass? with
        | some (clsCanon, _) =>
          match lookupPreMethod? cfg.env clsCanon nm with
          | some md =>
            if md.isStatic then .call [clsCanon, nm] false args'
            else .arrowMethodCall (.arrow .thisExpr "__cap_this") nm args'
          | none =>
            if (lookupPreField? cfg.env clsCanon nm).isSome then
              .callExpr (.arrow (.arrow .thisExpr "__cap_this") nm) args'
            else .call [nm] false args'
        | none => .call [nm] false args'
      else .call [nm] false args'
    | .call fn isG args => .call fn isG (args.map (rewriteCapExpr cfg bound))
    | .callExpr c args =>
      .callExpr (rewriteCapExpr cfg bound c) (args.map (rewriteCapExpr cfg bound))
    | .methodCall o m args =>
      .methodCall (rewriteCapExpr cfg bound o) m (args.map (rewriteCapExpr cfg bound))
    | .arrowMethodCall p m args =>
      .arrowMethodCall (rewriteCapExpr cfg bound p) m (args.map (rewriteCapExpr cfg bound))
    | .ctorCall ty args => .ctorCall ty (args.map (rewriteCapExpr cfg bound))
    | .stdMove s => .stdMove (rewriteCapExpr cfg bound s)
    | .stdCall fn ts args => .stdCall fn ts (args.map (rewriteCapExpr cfg bound))
    | .optSome t v => .optSome t (rewriteCapExpr cfg bound v)
    | .expOk t1 t2 v? => .expOk t1 t2 (v?.map (rewriteCapExpr cfg bound))
    | .expErr t1 t2 v => .expErr t1 t2 (rewriteCapExpr cfg bound v)
    | .spanMake t p n =>
      .spanMake t (rewriteCapExpr cfg bound p) (rewriteCapExpr cfg bound n)
    | .tupleLit es => .tupleLit (es.map (rewriteCapExpr cfg bound))
    | other => other

  private partial def rewriteCapLVal (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (lv : CppLVal) : CppLVal :=
    match lv with
    | .var nm =>
      if bound.contains nm then .var nm
      else if cfg.valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if cfg.refCaps.contains nm then .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if cfg.hasThisCap then
        match cfg.env.enclosingClass? with
        | some (clsCanon, _) =>
          if (lookupPreField? cfg.env clsCanon nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .deref p => .deref (rewriteCapExpr cfg bound p)
    | .arrow p fld => .arrow (rewriteCapExpr cfg bound p) fld
    | .index a i => .index (rewriteCapExpr cfg bound a) (rewriteCapExpr cfg bound i)
    | .dot b fld => .dot (rewriteCapLVal cfg bound b) fld
    | .exprDot b fld => .exprDot (rewriteCapExpr cfg bound b) fld

  private partial def rewriteCapStmtList (cfg : BodyRewriteCfg) (bound0 : Std.HashSet String)
      (ss : List CppStmt) : List CppStmt × Std.HashSet String :=
    ss.foldl (fun (acc, bnd) s =>
      let (s', bnd') := rewriteCapStmt cfg bnd s
      (acc ++ [s'], bnd')) ([], bound0)

  private partial def rewriteCapStmt (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (s : CppStmt) : CppStmt × Std.HashSet String :=
    match s with
    | .block ss => (.block (rewriteCapStmtList cfg bound ss).1, bound)
    | .decl ty nm init =>
      let init' := match init with
        | .zeroInit => CppInitVal.zeroInit
        | .expr e => .expr (rewriteCapExpr cfg bound e)
        | .ctorArgs es => .ctorArgs (es.map (rewriteCapExpr cfg bound))
      (.decl ty nm init', bound.insert nm)
    | .autoDecl ty nm e =>
      (.autoDecl ty nm (rewriteCapExpr cfg bound e), bound.insert nm)
    | .structBindDecl isC isR vars e =>
      let e' := rewriteCapExpr cfg bound e
      let bnd' := vars.foldl (fun b v => if v.isDiscard then b else b.insert v.name) bound
      (.structBindDecl isC isR vars e', bnd')
    | .ctorDecl ty nm args =>
      (.ctorDecl ty nm (args.map (rewriteCapExpr cfg bound)), bound.insert nm)
    | .assign lv op? rhs =>
      (.assign (rewriteCapLVal cfg bound lv) op? (rewriteCapExpr cfg bound rhs), bound)
    | .incDec lv isInc => (.incDec (rewriteCapLVal cfg bound lv) isInc, bound)
    | .exprStmt e => (.exprStmt (rewriteCapExpr cfg bound e), bound)
    | .callStmt tgts fn isG args =>
      let args' := args.map (rewriteCapExpr cfg bound)
      let (tgts', bnd') := tgts.foldl (fun (ts, b) t => match t with
        | .decl dty nm => (ts ++ [.decl dty nm], b.insert nm)
        | .lval lv => (ts ++ [.lval (rewriteCapLVal cfg b lv)], b)
        | .discard => (ts ++ [.discard], b)) ([], bound)
      (.callStmt tgts' fn isG args', bnd')
    | .ifStmt c t e? =>
      (.ifStmt (rewriteCapExpr cfg bound c) (rewriteCapStmt cfg bound t).1
        (e?.map fun el => (rewriteCapStmt cfg bound el).1), bound)
    | .ifConstexprStmt c t e? =>
      (.ifConstexprStmt (rewriteCapExpr cfg bound c) (rewriteCapStmt cfg bound t).1
        (e?.map fun el => (rewriteCapStmt cfg bound el).1), bound)
    | .whileStmt c b =>
      (.whileStmt (rewriteCapExpr cfg bound c) (rewriteCapStmt cfg bound b).1, bound)
    | .doWhileStmt b c =>
      (.doWhileStmt (rewriteCapStmt cfg bound b).1 (rewriteCapExpr cfg bound c), bound)
    | .forStmt i? c? st? b =>
      let (i'?, fBnd) := match i? with
        | some (.block ss) =>
          let (ss', b') := rewriteCapStmtList cfg bound ss
          (some (.block ss'), b')
        | some i =>
          let (i', b') := rewriteCapStmt cfg bound i
          (some i', b')
        | none => (none, bound)
      let c'? := c?.map (rewriteCapExpr cfg fBnd)
      let st'? := st?.map fun st => (rewriteCapStmt cfg fBnd st).1
      let b' := (rewriteCapStmt cfg fBnd b).1
      (.forStmt i'? c'? st'? b', bound)
    | .rangeFor ty nm r b =>
      let r' := rewriteCapExpr cfg bound r
      let b' := (rewriteCapStmt cfg (bound.insert nm) b).1
      (.rangeFor ty nm r' b', bound)
    | .switchStmt scrut arms =>
      let scrut' := rewriteCapExpr cfg bound scrut
      let arms' := arms.map fun arm => {
        arm with
        vals := arm.vals.map (rewriteCapExpr cfg bound)
        body := (rewriteCapStmtList cfg bound arm.body).1
      }
      (.switchStmt scrut' arms', bound)
    | .retStmt es => (.retStmt (es.map (rewriteCapExpr cfg bound)), bound)
    | .labelStmt l inner =>
      let (inner', bnd') := rewriteCapStmt cfg bound inner
      (.labelStmt l inner', bnd')
    | .assumeStmt c => (.assumeStmt (rewriteCapExpr cfg bound c), bound)
    | .checkStmt c ln => (.checkStmt (rewriteCapExpr cfg bound c) ln, bound)
    | .assertStmt c ln => (.assertStmt (rewriteCapExpr cfg bound c) ln, bound)
    | .staticAssertStmt c m => (.staticAssertStmt (rewriteCapExpr cfg bound c) m, bound)
    | .tryStmt ty nm e => (.tryStmt ty nm (rewriteCapExpr cfg bound e), bound.insert nm)
    | .tryVoidStmt e => (.tryVoidStmt (rewriteCapExpr cfg bound e), bound)
    | other => (other, bound)
end

/-! ## Return-Type Deduction over Concrete / Rewritten Bodies -/

private def applyUsingPre (env : LambdaEnv) (u : UsingDecl) : LambdaEnv :=
  let cu := env.curUsings
  match u with
  | .namespaceDirective path isG =>
    let tgt := if isG then path else env.curNs ++ path
    let nsL := if cu.usingNamespaces.contains tgt then cu.usingNamespaces
      else cu.usingNamespaces ++ [tgt]
    { env with curUsings := { cu with usingNamespaces := nsL } }
  | .symbolImport path isG =>
    match path.getLast? with
    | some short =>
      let full := if isG then path else env.curNs ++ path
      { env with curUsings := { cu with symbolImports := cu.symbolImports.insert short full } }
    | none => env
  | .typeAlias alias target =>
    match resolveTypeInScope env.sym env.curNs cu target with
    | .ok rty =>
      { env with curUsings := { cu with typeAliases := cu.typeAliases.insert alias rty } }
    | .error _ => env

mutual
  private partial def collectReturnTypesStmtList (env0 : LambdaEnv) (ss : List CppStmt) :
      Except String (List (Option QualType) × LambdaEnv) := do
    let mut cur := env0
    let mut rets : List (Option QualType) := []
    for s in ss do
      let (rs, next) ← collectReturnTypesStmt cur s
      cur := next
      rets := rets ++ rs
    pure (rets, cur)

  private partial def collectReturnTypesStmt (env : LambdaEnv) (s : CppStmt) :
      Except String (List (Option QualType) × LambdaEnv) := do
    match s with
    | .usingStmt u => pure ([], applyUsingPre env u)
    | .block ss =>
      let (rs, _) ← collectReturnTypesStmtList env ss
      pure (rs, env)
    | .decl ty nm init =>
      let rty ← resolveTypeInScope env.sym env.curNs env.curUsings ty
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || refAbiOf env.sym true false inner.ty == .memPtr ||
            (match init with | .expr e => isMemBackedPreExpr env e | _ => false))
        | _ => false
      pure ([], env.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .autoDecl declTy nm init =>
      let rty ← deduceAutoPre env declTy init
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || isMemBackedPreExpr env init ||
            refAbiOf env.sym true false inner.ty == .memPtr)
        | _ => false
      pure ([], env.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .structBindDecl isC _ vars init =>
      let ti ← inferPreType env init
      let elemTys : List QualType := match ti.stripRef.ty with
        | .tuple ts => ts
        | _ => []
      let mut next := env
      for (v, ety) in vars.zip elemTys do
        if !v.isDiscard then
          let bty := { ety with isConst := isC || ety.isConst }
          next := next.pushLocal { name := v.name, ty := bty }
      pure ([], next)
    | .ctorDecl ty nm _ =>
      let rty ← resolveTypeInScope env.sym env.curNs env.curUsings ty
      pure ([], env.pushLocal { name := nm, ty := rty })
    | .tryStmt ty nm _ =>
      let rty ←
        if ty.hasAuto then
          pure ty
        else resolveTypeInScope env.sym env.curNs env.curUsings ty
      pure ([], env.pushLocal { name := nm, ty := rty })
    | .callStmt tgts _ _ _ =>
      let mut next := env
      for t in tgts do
        if let .decl dty nm := t then
          let rd ← resolveTypeInScope env.sym env.curNs env.curUsings dty
          next := next.pushLocal { name := nm, ty := rd }
      pure ([], next)
    | .ifStmt _ t e? | .ifConstexprStmt _ t e? =>
      let (r1, _) ← collectReturnTypesStmt env t
      let r2 ← match e? with
        | some el => do pure (← collectReturnTypesStmt env el).1
        | none => pure []
      pure (r1 ++ r2, env)
    | .whileStmt _ b | .doWhileStmt b _ =>
      pure ((← collectReturnTypesStmt env b).1, env)
    | .forStmt i? _ _ b =>
      let (_, fEnv) ← match i? with
        | some (.block ss) => collectReturnTypesStmtList env ss
        | some i => collectReturnTypesStmt env i
        | none => pure ([], env)
      pure ((← collectReturnTypesStmt fEnv b).1, env)
    | .rangeFor ty nm r b =>
      let elemTy ←
        if ty.hasAuto then
          let tr ← inferPreType env r
          match tr.stripRef.ty with
          | .span el | .array el _ | .boringArray el | .inplaceVector el _ =>
            if ty.isRef then pure (QualType.plain (.ref el))
            else pure { el with isConst := ty.isConst }
          | _ => pure ty
        else resolveTypeInScope env.sym env.curNs env.curUsings ty
      let rLoc : PreLocal := { name := nm, ty := elemTy, isMemBacked := elemTy.isRef }
      pure ((← collectReturnTypesStmt (env.pushLocal rLoc) b).1, env)
    | .switchStmt _ arms =>
      let mut all : List (Option QualType) := []
      for arm in arms do
        let (rs, _) ← collectReturnTypesStmtList env arm.body
        all := all ++ rs
      pure (all, env)
    | .labelStmt _ inner => collectReturnTypesStmt env inner
    | .retStmt [] => pure ([none], env)
    | .retStmt [e] =>
      let te ← inferPreType env e
      let valTy := { te.stripRef with isConst := false }
      if valTy.ty == .nullptrTy then
        throw "cannot deduce return type from 'nullptr' (specify explicit '-> T *' return type)"
      if valTy.ty == .void then
        pure ([none], env)
      else
        pure ([some valTy], env)
    | .retStmt es =>
      let ts ← es.mapM fun e => do
        let te ← inferPreType env e
        pure { te.stripRef with isConst := false }
      pure ([some (QualType.plain (.tuple ts))], env)
    | _ => pure ([], env)
end

private def deduceBodyReturnType (ctxLabel : String) (env : LambdaEnv) (body : List CppStmt) :
    Except String QualType := do
  let (rets, _) ← collectReturnTypesStmtList env body
  match rets with
  | [] => pure (QualType.plain .void)
  | r0 :: rest =>
    match r0 with
    | none =>
      if rest.any (·.isSome) then
        throw s!"conflicting deduced return types in {ctxLabel} ('void' vs non-void value)"
      pure (QualType.plain .void)
    | some t0 =>
      for r in rest do
        match r with
        | none =>
          throw s!"conflicting deduced return types in {ctxLabel} (non-void value vs 'void')"
        | some ti =>
          if !canonTypeEq env.sym t0.ty ti.ty then
            throw (s!"conflicting deduced return types in {ctxLabel}: " ++
              s!"'{ppQualType t0}' vs '{ppQualType ti}'")
      pure t0

/-! ## Bottom-Up Closure Class Synthesis -/

private def registerClosureClass (clsNm : String) (curNs : List String) (cd : ClassDecl)
    (hasMoveOnlyField : Bool) : LambdaM Unit := do
  modify fun st => Id.run do
    let mut fieldInfos : List FieldInfo := []
    let mut c0Fields : List FieldDecl := []
    for f in cd.fields do
      if let some fnm := f.name then
        fieldInfos := fieldInfos ++ [{ name := fnm, ty := f.ty, access := f.access }]
      if let .ok c0t := qualTypeToLayoutC0Type st.sym f.ty then
        c0Fields := c0Fields ++ [{ name := f.name, ty := c0t }]
    let lenv := buildCppLayoutEnv st.sym
    let (sz, al, locs) :=
      if c0Fields.isEmpty then (1, 1, [])
      else match layoutAggregate lenv false c0Fields with
        | .ok lay => (lay.size, lay.align, lay.fields)
        | .error _ => (8, 8, [])
    let kind := classifyClassKindDeep st.sym false sz fieldInfos cd.fields
    let ci : ClassInfo := {
      canonName := clsNm, nsPath := curNs, rawName := clsNm
      isClass := false, isUnion := false, kind
      sizeBytes := sz, alignBytes := al, fieldLocs := locs, fields := fieldInfos
      isLambdaClosure := true, friendOfClass := cd.friendOfClass
    }
    let nsKey := manglePath curNs
    let subNs := (st.sym.nsClasses.getD nsKey {}).insert clsNm clsNm
    let sym' := {
      st.sym with
      classes := st.sym.classes.insert clsNm ci
      nsClasses := st.sym.nsClasses.insert nsKey subNs
    }
    let mo' := if hasMoveOnlyField then st.moveOnlyClasses.insert clsNm else st.moveOnlyClasses
    return {
      st with
      sym := sym'
      clsDecls := st.clsDecls.insert clsNm cd
      moveOnlyClasses := mo'
      emittedClasses := st.emittedClasses ++ [cd]
    }

mutual
  private partial def desugarLambdaNode (env0 : LambdaEnv) (defaultCap : LambdaDefaultCap)
      (captures : List LambdaCapture) (rawParams : List ParamDecl) (rawRetTy? : Option QualType)
      (isMutable : Bool) (rawBody : List CppStmt) : LambdaM CppExpr := do
    -- 1. Desugar any inner lambdas in explicit init-capture expressions first (in `env0`!)
    let mut caps : List LambdaCapture := []
    for c in captures do
      match c with
      | .initVal nm ie => caps := caps ++ [.initVal nm (← desugarExpr env0 ie)]
      | .initRef nm ie => caps := caps ++ [.initRef nm (← desugarExpr env0 ie)]
      | other => caps := caps ++ [other]
    let st0 ← get
    let env := { env0 with sym := st0.sym, clsDecls := st0.clsDecls,
                           moveOnlyClasses := st0.moveOnlyClasses }
    -- 2. Resolve parameter types and ensure every parameter has an identifier for C0 emission
    let mut namedParams : List ParamDecl := []
    let mut paramBound : Std.HashSet String := {}
    for idx in [:rawParams.length] do
      let p := rawParams[idx]!
      let rty ← MonadExcept.ofExcept (resolveTypeInScope env.sym env.curNs env.curUsings p.ty)
      let pnm := p.name.getD s!"__lp_{idx}"
      if p.name.isSome && paramBound.contains pnm then
        throw s!"duplicate parameter '{pnm}' in lambda parameter list"
      if p.name.isSome then paramBound := paramBound.insert pnm
      let defE? ← p.defaultVal.mapM (desugarExpr env)
      namedParams := namedParams ++ [{ ty := rty, name := some pnm, defaultVal := defE? }]
    -- 3. Resolve explicit captures & scan implicit captures if `defaultCap != .none`
    let mut explicitBound : Std.HashSet String := paramBound
    let mut hasExplicitThis := false
    for c in caps do
      match c with
      | .thisCap => hasExplicitThis := true
      | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ =>
        if paramBound.contains nm then
          throw s!"lambda parameter '{nm}' shadows explicit capture '{nm}'"
        explicitBound := explicitBound.insert nm
    let (impScan, _) :=
      if defaultCap == .none then ({}, explicitBound)
      else scanImplicitStmtList env explicitBound rawBody {}
    let mut allCaps := caps
    if !hasExplicitThis && impScan.needsThis then
      allCaps := allCaps ++ [.thisCap]
    for vNm in impScan.vars do
      match defaultCap with
      | .byVal => allCaps := allCaps ++ [.byVal vNm]
      | .byRef => allCaps := allCaps ++ [.byRef vNm]
      | .none => pure ()
    -- 4. Build closure fields, constructor parameters/inits/call-args, and body capture environment
    let mut fields : List CppFieldDecl := []
    let mut ctorParams : List ParamDecl := []
    let mut ctorInits : List MemberInit := []
    let mut ctorCallArgs : List CppExpr := []
    let mut valCaps : Std.HashSet String := {}
    let mut refCaps : Std.HashSet String := {}
    let mut outerCapLocals : List PreLocal := []
    let mut hasThisCap := false
    let mut hasMoveOnlyField := false
    for idx in [:allCaps.length] do
      let c := allCaps[idx]!
      let pArgNm := s!"__cp_{idx}"
      match c with
      | .thisCap =>
        let some (encCls, encConst) := env.enclosingClass?
          | throw "'this' cannot be captured outside a non-static class member function"
        if env.inStaticMethod then
          throw "'this' cannot be captured inside a static member function"
        hasThisCap := true
        let thisPtrTy :=
          QualType.plain (.ptr { ty := .structTag [encCls] false, isConst := encConst })
        fields := fields ++ [{ name := some "__cap_this", ty := thisPtrTy }]
        ctorParams := ctorParams ++ [{ ty := thisPtrTy, name := some pArgNm }]
        ctorInits := ctorInits ++ [{ fieldName := "__cap_this", args := [.var pArgNm] }]
        ctorCallArgs := ctorCallArgs ++ [.thisExpr]
      | .byVal nm =>
        let some loc := env.lookupLocal nm
          | throw s!"cannot capture unbound local variable '{nm}' by value"
        let valTy := { loc.ty.stripRef with isConst := false }
        if valTy.ty == .void || valTy.ty == .nullptrTy then
          throw s!"cannot capture variable '{nm}' of type '{ppQualType valTy}' by value"
        let fldNm := s!"__cap_{nm}"
        valCaps := valCaps.insert nm
        if isMoveOnlyQualTy env valTy then hasMoveOnlyField := true
        fields := fields ++ [{ name := some fldNm, ty := valTy }]
        ctorParams := ctorParams ++ [{ ty := valTy, name := some pArgNm }]
        ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
        ctorCallArgs := ctorCallArgs ++ [loc.captureExpr?.getD (.var nm)]
        outerCapLocals := outerCapLocals ++ [{
          name := nm, ty := { valTy with isConst := !isMutable }
          isMemBacked := false, captureExpr? := some (.arrow .thisExpr fldNm)
        }]
      | .initVal nm initE =>
        let infTy ← MonadExcept.ofExcept (inferPreType env initE)
        let valTy := { infTy.stripRef with isConst := false }
        if valTy.ty == .void then
          throw s!"init-capture '{nm}' cannot have 'void' initializer"
        if valTy.ty == .nullptrTy then
          throw s!"cannot deduce init-capture '{nm}' type from 'nullptr' (cast explicitly)"
        let fldNm := s!"__cap_{nm}"
        valCaps := valCaps.insert nm
        let isMo := isMoveOnlyQualTy env valTy
        if isMo then hasMoveOnlyField := true
        let useMoveParam := isMo && !isLValPreExpr env initE
        let pTy := if useMoveParam then QualType.plain (.rvalRef valTy) else valTy
        let initRefArg := if useMoveParam then CppExpr.stdMove (.var pArgNm) else .var pArgNm
        fields := fields ++ [{ name := some fldNm, ty := valTy }]
        ctorParams := ctorParams ++ [{ ty := pTy, name := some pArgNm }]
        ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [initRefArg] }]
        ctorCallArgs := ctorCallArgs ++ [initE]
        outerCapLocals := outerCapLocals ++ [{
          name := nm, ty := { valTy with isConst := !isMutable }
          isMemBacked := false, captureExpr? := some (.arrow .thisExpr fldNm)
        }]
      | .byRef nm =>
        let some loc := env.lookupLocal nm
          | throw s!"cannot capture unbound local variable '{nm}' by reference"
        if !loc.isMemBacked then
          throw (s!"capture-by-reference '[&{nm}]' of non-memory-backed variable '{nm}' is " ++
            "not supported without stackalloc (pass 'T *' or 'T &', or capture by value)")
        let pointee := loc.ty.stripRef
        let ptrTy := QualType.plain (.ptr pointee)
        let fldNm := s!"__cap_{nm}"
        refCaps := refCaps.insert nm
        fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
        ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
        ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
        let addrE := match loc.captureExpr? with
          | some (.unary .deref pE) => pE
          | some ce => .unary .addrOf ce
          | none => .unary .addrOf (.var nm)
        ctorCallArgs := ctorCallArgs ++ [addrE]
        outerCapLocals := outerCapLocals ++ [{
          name := nm, ty := QualType.plain (.ref pointee)
          isMemBacked := true
          captureExpr? := some (.unary .deref (.arrow .thisExpr fldNm))
        }]
      | .initRef nm initE =>
        let infTy ← MonadExcept.ofExcept (inferPreType env initE)
        if !isLValPreExpr env initE then
          throw s!"reference init-capture '[&{nm} = ...]' requires an lvalue initializer"
        if !isMemBackedPreExpr env initE then
          throw (s!"reference init-capture '[&{nm} = ...]' requires memory-backed storage " ++
            "(e.g. '*ptr', 'ptr->field', 'arr[i]', or 'T &' parameter)")
        let pointee := infTy.stripRef
        let ptrTy := QualType.plain (.ptr pointee)
        let fldNm := s!"__cap_{nm}"
        refCaps := refCaps.insert nm
        fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
        ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
        ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
        ctorCallArgs := ctorCallArgs ++ [.unary .addrOf initE]
        outerCapLocals := outerCapLocals ++ [{
          name := nm, ty := QualType.plain (.ref pointee)
          isMemBacked := true
          captureExpr? := some (.unary .deref (.arrow .thisExpr fldNm))
        }]
    -- 5. Allocate deterministic closure class name `__Lambda_tu<tuIdx>_<seqId>`
    let st1 ← get
    let seqId := st1.nextId
    modify fun s => { s with nextId := s.nextId + 1 }
    let rawClsNm := s!"__Lambda_tu{st1.tuIdx}_{seqId}"
    let clsNm := manglePath (env.curNs ++ [rawClsNm])
    -- 6. Rewrite captured variables in `rawBody`, then recursively desugar any nested lambdas!
    let cfg : BodyRewriteCfg := { env, valCaps, refCaps, hasThisCap }
    let (rewrittenBody0, _) := rewriteCapStmtList cfg paramBound rawBody
    let preCallCd : ClassDecl := {
      name := clsNm, isClass := false, fields
      isLambdaClosure := true, friendOfClass := env.enclosingClass?.map (·.1)
    }
    registerClosureClass clsNm env.curNs preCallCd hasMoveOnlyField
    let st2 ← get
    let mut bodyLocals : List PreLocal := []
    for idx in [:namedParams.length] do
      let p := namedParams[idx]!
      let pnm := p.name.getD s!"__lp_{idx}"
      let isMem := match p.ty.ty with
        | .ref inner =>
          !isStdSroaQualTy p.ty &&
          (!inner.isConst || refAbiOf st2.sym true false inner.ty == .memPtr)
        | _ => false
      bodyLocals := { name := pnm, ty := p.ty, isMemBacked := isMem } :: bodyLocals
    let bodyEnv : LambdaEnv := {
      sym := st2.sym
      clsDecls := st2.clsDecls
      moveOnlyClasses := st2.moveOnlyClasses
      curNs := env.curNs
      curUsings := env.curUsings
      enclosingClass? := some (clsNm, !isMutable)
      inStaticMethod := false
      locals := bodyLocals ++ outerCapLocals
    }
    let (rewrittenBody, _) ← desugarStmtList bodyEnv rewrittenBody0
    let st3 ← get
    let finalBodyEnv := { bodyEnv with sym := st3.sym, clsDecls := st3.clsDecls,
                                       moveOnlyClasses := st3.moveOnlyClasses }
    -- 7. Resolve explicit return type or deduce from `return` statements
    let retTy ← match rawRetTy? with
      | some rt => MonadExcept.ofExcept (resolveTypeInScope st3.sym env.curNs env.curUsings rt)
      | none => MonadExcept.ofExcept (deduceBodyReturnType "lambda" finalBodyEnv rewrittenBody)
    -- 8. Emit final `ClassDecl` (`__op_call` + static `__invoke` when 0 captures)
    let ctorDecl : CtorDecl := {
      className := clsNm, params := ctorParams, inits := ctorInits
      body := some [], isInline := true
    }
    let opCallDecl : MethodDecl := {
      name := "__op_call", retTy, params := namedParams
      body := some rewrittenBody, isConst := !isMutable, isStatic := false, isInline := true
    }
    let invokeMethods : List MethodDecl :=
      if allCaps.isEmpty then
        let invokeParams := namedParams.map fun p => { p with defaultVal := none }
        [{
          name := "__invoke", retTy, params := invokeParams
          body := some rewrittenBody, isConst := false, isStatic := true, isInline := false
        }]
      else []
    let finalCd : ClassDecl := {
      preCallCd with
      ctors := [ctorDecl]
      methods := opCallDecl :: invokeMethods
    }
    modify fun s => {
      s with
      clsDecls := s.clsDecls.insert clsNm finalCd
      emittedClasses := s.emittedClasses.map fun c => if c.name == clsNm then finalCd else c
    }
    pure (.ctorCall (QualType.plain (.structTag [clsNm] false)) ctorCallArgs)

  private partial def desugarExpr (env0 : LambdaEnv) (e : CppExpr) : LambdaM CppExpr := do
    let st ← get
    let env := { env0 with sym := st.sym, clsDecls := st.clsDecls,
                           moveOnlyClasses := st.moveOnlyClasses }
    match e with
    | .lambda defCap caps ps rt? isMut body =>
      desugarLambdaNode env defCap caps ps rt? isMut body
    | .cast ty s => pure (.cast ty (← desugarExpr env s))
    | .staticCast ty s => pure (.staticCast ty (← desugarExpr env s))
    | .reinterpretCast ty s => pure (.reinterpretCast ty (← desugarExpr env s))
    | .sizeofExpr s => pure (.sizeofExpr (← desugarExpr env s))
    | .unary op s => pure (.unary op (← desugarExpr env s))
    | .binary op l r => pure (.binary op (← desugarExpr env l) (← desugarExpr env r))
    | .ternary c t f =>
      pure (.ternary (← desugarExpr env c) (← desugarExpr env t) (← desugarExpr env f))
    | .field b fld => pure (.field (← desugarExpr env b) fld)
    | .arrow p fld => pure (.arrow (← desugarExpr env p) fld)
    | .index a i => pure (.index (← desugarExpr env a) (← desugarExpr env i))
    | .call fn isG args => pure (.call fn isG (← args.mapM (desugarExpr env)))
    | .callExpr c args => pure (.callExpr (← desugarExpr env c) (← args.mapM (desugarExpr env)))
    | .methodCall o m args =>
      pure (.methodCall (← desugarExpr env o) m (← args.mapM (desugarExpr env)))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← desugarExpr env p) m (← args.mapM (desugarExpr env)))
    | .ctorCall ty args => pure (.ctorCall ty (← args.mapM (desugarExpr env)))
    | .stdMove s => pure (.stdMove (← desugarExpr env s))
    | .stdCall fn ts args => pure (.stdCall fn ts (← args.mapM (desugarExpr env)))
    | .optSome t v => pure (.optSome t (← desugarExpr env v))
    | .expOk t1 t2 v? => pure (.expOk t1 t2 (← v?.mapM (desugarExpr env)))
    | .expErr t1 t2 v => pure (.expErr t1 t2 (← desugarExpr env v))
    | .spanMake t p n => pure (.spanMake t (← desugarExpr env p) (← desugarExpr env n))
    | .tupleLit es => pure (.tupleLit (← es.mapM (desugarExpr env)))
    | other => pure other

  private partial def desugarLVal (env : LambdaEnv) (lv : CppLVal) : LambdaM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← desugarExpr env p))
    | .arrow p fld => pure (.arrow (← desugarExpr env p) fld)
    | .index a i => pure (.index (← desugarExpr env a) (← desugarExpr env i))
    | .dot b fld => pure (.dot (← desugarLVal env b) fld)
    | .exprDot b fld => pure (.exprDot (← desugarExpr env b) fld)

  private partial def desugarStmtList (env0 : LambdaEnv) (ss : List CppStmt) :
      LambdaM (List CppStmt × LambdaEnv) := do
    let mut cur := env0
    let mut out : List CppStmt := []
    for s in ss do
      let (s', next) ← desugarStmt cur s
      cur := next
      out := out ++ [s']
    pure (out, cur)

  private partial def desugarStmt (env0 : LambdaEnv) (s : CppStmt) :
      LambdaM (CppStmt × LambdaEnv) := do
    let st ← get
    let env := { env0 with sym := st.sym, clsDecls := st.clsDecls,
                           moveOnlyClasses := st.moveOnlyClasses }
    match s with
    | .usingStmt u => pure (s, applyUsingPre env u)
    | .block ss =>
      let (ss', _) ← desugarStmtList env ss
      pure (.block ss', env)
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (.expr (← desugarExpr env e))
        | .ctorArgs es => pure (.ctorArgs (← es.mapM (desugarExpr env)))
      let st' ← get
      let env' := { env with sym := st'.sym, clsDecls := st'.clsDecls,
                             moveOnlyClasses := st'.moveOnlyClasses }
      let rty := (resolveTypeInScope env'.sym env'.curNs env'.curUsings ty).toOption.getD ty
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || refAbiOf env'.sym true false inner.ty == .memPtr ||
            (match init' with | .expr e => isMemBackedPreExpr env' e | _ => false))
        | _ => false
      pure (.decl ty nm init', env'.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .autoDecl declTy nm init =>
      let init' ← desugarExpr env init
      let st' ← get
      let env' := { env with sym := st'.sym, clsDecls := st'.clsDecls,
                             moveOnlyClasses := st'.moveOnlyClasses }
      let rty := (deduceAutoPre env' declTy init').toOption.getD declTy
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || isMemBackedPreExpr env' init' ||
            refAbiOf env'.sym true false inner.ty == .memPtr)
        | _ => false
      pure (.autoDecl declTy nm init',
        env'.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .structBindDecl isC isR vars init =>
      let init' ← desugarExpr env init
      let st' ← get
      let env' := { env with sym := st'.sym, clsDecls := st'.clsDecls,
                             moveOnlyClasses := st'.moveOnlyClasses }
      let elemTys : List QualType :=
        match inferPreType env' init' with
        | .ok qt =>
          match qt.stripRef.ty with
          | .tuple ts => ts
          | _ => []
        | .error _ => []
      let mut next := env'
      for (v, ety) in vars.zip elemTys do
        if !v.isDiscard then
          let bty := { ety with isConst := isC || ety.isConst }
          next := next.pushLocal { name := v.name, ty := bty }
      pure (.structBindDecl isC isR vars init', next)
    | .ctorDecl ty nm args =>
      let args' ← args.mapM (desugarExpr env)
      let st' ← get
      let env' := { env with sym := st'.sym, clsDecls := st'.clsDecls,
                             moveOnlyClasses := st'.moveOnlyClasses }
      let rty := (resolveTypeInScope env'.sym env'.curNs env'.curUsings ty).toOption.getD ty
      pure (.ctorDecl ty nm args', env'.pushLocal { name := nm, ty := rty })
    | .assign lv op? rhs =>
      pure (.assign (← desugarLVal env lv) op? (← desugarExpr env rhs), env)
    | .incDec lv isInc =>
      pure (.incDec (← desugarLVal env lv) isInc, env)
    | .exprStmt e => pure (.exprStmt (← desugarExpr env e), env)
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (desugarExpr env)
      let mut tgts' : List CppCallTarget := []
      let mut next := env
      for t in tgts do
        match t with
        | .decl dty nm =>
          let rd := (resolveTypeInScope next.sym next.curNs next.curUsings dty).toOption.getD dty
          tgts' := tgts' ++ [.decl dty nm]
          next := next.pushLocal { name := nm, ty := rd }
        | .lval lv => tgts' := tgts' ++ [.lval (← desugarLVal next lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      pure (.callStmt tgts' fn isG args', next)
    | .ifStmt c t e? =>
      let c' ← desugarExpr env c
      let (t', _) ← desugarStmt env t
      let e'? ← e?.mapM fun el => do pure (← desugarStmt env el).1
      pure (.ifStmt c' t' e'?, env)
    | .ifConstexprStmt c t e? =>
      let c' ← desugarExpr env c
      let (t', _) ← desugarStmt env t
      let e'? ← e?.mapM fun el => do pure (← desugarStmt env el).1
      pure (.ifConstexprStmt c' t' e'?, env)
    | .whileStmt c b =>
      pure (.whileStmt (← desugarExpr env c) (← desugarStmt env b).1, env)
    | .doWhileStmt b c =>
      let (b', _) ← desugarStmt env b
      pure (.doWhileStmt b' (← desugarExpr env c), env)
    | .forStmt i? c? st? b =>
      let (i'?, fEnv) ← match i? with
        | some (.block ss) =>
          let (ss', e') ← desugarStmtList env ss
          pure (some (.block ss'), e')
        | some i =>
          let (i', e') ← desugarStmt env i
          pure (some i', e')
        | none => pure (none, env)
      let c'? ← c?.mapM (desugarExpr fEnv)
      let st'? ← st?.mapM fun stS => do pure (← desugarStmt fEnv stS).1
      let (b', _) ← desugarStmt fEnv b
      pure (.forStmt i'? c'? st'? b', env)
    | .rangeFor ty nm r b =>
      let r' ← desugarExpr env r
      let st' ← get
      let env' := { env with sym := st'.sym, clsDecls := st'.clsDecls,
                             moveOnlyClasses := st'.moveOnlyClasses }
      let elemTy :=
        if ty.hasAuto then
          match inferPreType env' r' with
          | .ok qt =>
            match qt.stripRef.ty with
            | .span el | .array el _ | .boringArray el | .inplaceVector el _ =>
              if ty.isRef then QualType.plain (.ref el) else { el with isConst := ty.isConst }
            | _ => ty
          | .error _ => ty
        else (resolveTypeInScope env'.sym env'.curNs env'.curUsings ty).toOption.getD ty
      let rLoc : PreLocal := { name := nm, ty := elemTy, isMemBacked := elemTy.isRef }
      let (b', _) ← desugarStmt (env'.pushLocal rLoc) b
      pure (.rangeFor ty nm r' b', env')
    | .switchStmt scrut arms =>
      let scrut' ← desugarExpr env scrut
      let arms' ← arms.mapM fun arm => do
        let vals' ← arm.vals.mapM (desugarExpr env)
        let (body', _) ← desugarStmtList env arm.body
        pure { arm with vals := vals', body := body' }
      pure (.switchStmt scrut' arms', env)
    | .retStmt es => pure (.retStmt (← es.mapM (desugarExpr env)), env)
    | .labelStmt l inner =>
      let (inner', next) ← desugarStmt env inner
      pure (.labelStmt l inner', next)
    | .assumeStmt c => pure (.assumeStmt (← desugarExpr env c), env)
    | .checkStmt c ln => pure (.checkStmt (← desugarExpr env c) ln, env)
    | .assertStmt c ln => pure (.assertStmt (← desugarExpr env c) ln, env)
    | .staticAssertStmt c m => pure (.staticAssertStmt (← desugarExpr env c) m, env)
    | .tryStmt ty nm e =>
      let e' ← desugarExpr env e
      let rty := (resolveTypeInScope env.sym env.curNs env.curUsings ty).toOption.getD ty
      pure (.tryStmt ty nm e', env.pushLocal { name := nm, ty := rty })
    | .tryVoidStmt e => pure (.tryVoidStmt (← desugarExpr env e), env)
    | other => pure (other, env)
end

/-! ## Top-Level Unit Traversal & `auto` Function Return Deduction -/

private def mkParamLocals (sym : SymbolTable) (retTy : QualType) (params : List ParamDecl) :
    List PreLocal :=
  ((List.range params.length).zip params).foldr (fun (idx, p) acc =>
    match p.name with
    | some nm =>
      let isMem := match p.ty.ty with
        | .ref inner =>
          !isStdSroaQualTy p.ty &&
          fnParamRefAbiForSig sym false retTy params idx inner == .memPtr
        | _ => false
      { name := nm, ty := p.ty, isMemBacked := isMem } :: acc
    | none => acc) []

private def updateDeducedFnRetInSym (sym : SymbolTable) (mangledName : String)
    (newRet : QualType) : SymbolTable :=
  match sym.fnByMangled.get? mangledName with
  | none => sym
  | some fi =>
    let fi' := { fi with retTy := newRet }
    let ovs := (sym.fnOverloads.getD fi.stem []).map fun cand =>
      if cand.mangledName == mangledName then { cand with retTy := newRet } else cand
    {
      sym with
      fnByMangled := sym.fnByMangled.insert mangledName fi'
      fnOverloads := sym.fnOverloads.insert fi.stem ovs
    }

/-- Pass 1b.5 entry point: desugar all `CppExpr.lambda` expressions and `auto`-return functions
into concrete Tier-1 `ClassDecl` closure structs and constructor calls. -/
def desugarLambdas (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let mut initClsDecls : Std.HashMap String ClassDecl := {}
  for d in unit0.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        initClsDecls := initClsDecls.insert cd.name cd
  -- Merge out-of-line methods into `initClsDecls` for accurate pre-Pass-1d return lookup
  for d in unit0.decls do
    if let .fnDecl fd := d then
      if let some [clsCanon] := fd.qualClass then
        if let some cd := initClsDecls.get? clsCanon then
          if !cd.methods.any (·.name == fd.name) then
            let md : MethodDecl := {
              name := fd.name, retTy := fd.retTy, params := fd.params, body := fd.body
              isConst := fd.isConstMethod, isStatic := fd.isStatic, isInline := fd.isInline
            }
            initClsDecls := initClsDecls.insert clsCanon { cd with methods := cd.methods ++ [md] }
  let runUnit : LambdaM (List CppDecl) := do
    let mut out : List CppDecl := []
    for (d : CppDecl) in unit0.decls do
      modify fun s => { s with emittedClasses := [] }
      let d' : CppDecl ← match d with
        | .fnDecl fd => do
          let st ← get
          let (curNs, curUsings, encCls?) : List String × ScopeUsings × Option (String × Bool) :=
            match fd.qualClass with
            | some [clsCanon] =>
              let ci? : Option ClassInfo := st.sym.classes.get? clsCanon
              let cNs := ci?.map (·.nsPath) |>.getD []
              let cUs := (st.sym.activeUsings cNs).merge
                { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
              (cNs, cUs, if fd.isStatic then none else some (clsCanon, fd.isConstMethod))
            | _ =>
              let fNs := st.sym.fnEnclosingNs.getD fd.name []
              let fUs := st.sym.fnScopeUsings.getD fd.name (st.sym.activeUsings fNs)
              (fNs, fUs, none)
          let baseEnv : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            curNs, curUsings, enclosingClass? := encCls?, inStaticMethod := fd.isStatic
            locals := mkParamLocals st.sym fd.retTy fd.params
          }
          let params' ← fd.params.mapM fun (p : ParamDecl) => do
            pure { p with defaultVal := ← p.defaultVal.mapM (desugarExpr baseEnv) }
          let body'? ← fd.body.mapM fun b => do pure (← desugarStmtList baseEnv b).1
          let stAfter ← get
          let retTy' : QualType ←
            if fd.retTy.ty == CppType.auto then
              let some b := body'? | throw s!"'auto' return function '{fd.name}' requires a body"
              let dedEnv := {
                baseEnv with
                sym := stAfter.sym, clsDecls := stAfter.clsDecls
                moveOnlyClasses := stAfter.moveOnlyClasses
              }
              let ded ← MonadExcept.ofExcept
                (deduceBodyReturnType s!"function '{fd.name}'" dedEnv b)
              modify fun s => { s with sym := updateDeducedFnRetInSym s.sym fd.name ded }
              pure ded
            else pure fd.retTy
          pure (.fnDecl { fd with retTy := retTy', params := params', body := body'? })
        | .classDecl cd => do
          if cd.isForwardDecl then pure d
          else do
            let st ← get
            let ci? := st.sym.classes.get? cd.name
            let cNs := ci?.map (·.nsPath) |>.getD []
            let cUs := (st.sym.activeUsings cNs).merge
              { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
            let mkEnv (isStatic isConst : Bool) (retTy : QualType) (ps : List ParamDecl) :
                LambdaM LambdaEnv := do
              let sNow ← get
              pure {
                sym := sNow.sym, clsDecls := sNow.clsDecls, moveOnlyClasses := sNow.moveOnlyClasses
                curNs := cNs, curUsings := cUs
                enclosingClass? := some (cd.name, isConst)
                inStaticMethod := isStatic
                locals := mkParamLocals sNow.sym retTy ps
              }
            let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
              let env ← mkEnv false false (QualType.plain .void) []
              pure (nm, ← desugarExpr env e)
            let ctors' ← cd.ctors.mapM fun c => do
              let env ← mkEnv false false (QualType.plain .void) c.params
              let ps' ← c.params.mapM fun p => do
                pure { p with defaultVal := ← p.defaultVal.mapM (desugarExpr env) }
              let ins' ← c.inits.mapM fun mi => do
                pure { mi with args := ← mi.args.mapM (desugarExpr env) }
              let b' ← c.body.mapM fun b => do pure (← desugarStmtList env b).1
              pure { c with params := ps', inits := ins', body := b' }
            let meths' ← cd.methods.mapM fun m => do
              let env ← mkEnv m.isStatic m.isConst m.retTy m.params
              let ps' ← m.params.mapM fun p => do
                pure { p with defaultVal := ← p.defaultVal.mapM (desugarExpr env) }
              let b' ← m.body.mapM fun b => do pure (← desugarStmtList env b).1
              let sNow ← get
              let rt' ←
                if m.retTy.ty == .auto then
                  let some b := b'
                    | throw s!"'auto' return method '{cd.name}::{m.name}' requires a body"
                  let dedEnv := {
                    env with
                    sym := sNow.sym, clsDecls := sNow.clsDecls
                    moveOnlyClasses := sNow.moveOnlyClasses
                  }
                  MonadExcept.ofExcept
                    (deduceBodyReturnType s!"method '{cd.name}::{m.name}'" dedEnv b)
                else pure m.retTy
              pure { m with retTy := rt', params := ps', body := b' }
            let aops' ← cd.assignOps.mapM fun a => do
              let env ← mkEnv false false a.retTy [a.param]
              let b' ← a.body.mapM fun b => do pure (← desugarStmtList env b).1
              pure { a with body := b' }
            let ops' ← cd.operators.mapM fun o => do
              let env ← mkEnv o.isStatic o.isConst o.retTy o.params
              let b' ← o.body.mapM fun b => do pure (← desugarStmtList env b).1
              pure { o with body := b' }
            let dtor' ← cd.dtor.mapM fun dt => do
              let env ← mkEnv false false (QualType.plain .void) []
              let b' ← dt.body.mapM fun b => do pure (← desugarStmtList env b).1
              pure { dt with body := b' }
            let cd' := {
              cd with
              fieldDefaults := fDefs', ctors := ctors', methods := meths'
              assignOps := aops', operators := ops', dtor := dtor'
            }
            modify fun s => { s with clsDecls := s.clsDecls.insert cd.name cd' }
            pure (.classDecl cd')
        | .operatorDecl od => do
          let st ← get
          let env : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            curUsings := st.sym.activeUsings []
            locals := mkParamLocals st.sym od.retTy od.params
          }
          let b' ← od.body.mapM fun b => do pure (← desugarStmtList env b).1
          pure (.operatorDecl { od with body := b' })
        | .outOfLineCtor qc ctor => do
          let st ← get
          let clsCanon := qc.headD ""
          let ci? := st.sym.classes.get? clsCanon
          let cNs := ci?.map (·.nsPath) |>.getD []
          let cUs := (st.sym.activeUsings cNs).merge
            { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
          let env : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            curNs := cNs, curUsings := cUs, enclosingClass? := some (clsCanon, false)
            locals := mkParamLocals st.sym (QualType.plain .void) ctor.params
          }
          let ins' ← ctor.inits.mapM fun mi => do
            pure { mi with args := ← mi.args.mapM (desugarExpr env) }
          let b' ← ctor.body.mapM fun b => do pure (← desugarStmtList env b).1
          pure (.outOfLineCtor qc { ctor with inits := ins', body := b' })
        | .outOfLineDtor qc dtor => do
          let st ← get
          let clsCanon := qc.headD ""
          let ci? := st.sym.classes.get? clsCanon
          let cNs := ci?.map (·.nsPath) |>.getD []
          let cUs := (st.sym.activeUsings cNs).merge
            { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
          let env : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            curNs := cNs, curUsings := cUs, enclosingClass? := some (clsCanon, false)
          }
          let b' ← dtor.body.mapM fun b => do pure (← desugarStmtList env b).1
          pure (.outOfLineDtor qc { dtor with body := b' })
        | .outOfLineAssignOp qc aop => do
          let st ← get
          let clsCanon := qc.headD ""
          let ci? := st.sym.classes.get? clsCanon
          let cNs := ci?.map (·.nsPath) |>.getD []
          let cUs := (st.sym.activeUsings cNs).merge
            { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
          let env : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            curNs := cNs, curUsings := cUs, enclosingClass? := some (clsCanon, false)
            locals := mkParamLocals st.sym aop.retTy [aop.param]
          }
          let b' ← aop.body.mapM fun b => do pure (← desugarStmtList env b).1
          pure (.outOfLineAssignOp qc { aop with body := b' })
        | other => pure other
      let emitted := (← get).emittedClasses.map CppDecl.classDecl
      out := out ++ emitted ++ [d']
    pure out
  let initSt : LambdaState := {
    tuIdx, sym := sym0, clsDecls := initClsDecls, moveOnlyClasses := {}
  }
  let (decls', finalSt) ← runUnit.run initSt
  pure ({ decls := decls' }, finalSt.sym)

end LeanQbe.T.Frontend.C0.Cpp
