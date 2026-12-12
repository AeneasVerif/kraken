/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Static Function & Operator Overloading, Default Args & Std Hooks (`OverloadStd`)

Pure (non-`meta`) implementation of PR-CPP-3 (re-exporting `StdTypes` for `expandSugar`,
`lowerStdTypes`, and `lowerStdTypesWithSym`):

* `collectOperators`: validates function overload sets (trailing-only default args, consistent
  return types, no duplicate definitions, valid std template types) and collects & lowers all
  member (`ClassDecl.operators` + out-of-line `Cls::operator@`) and free (`CppDecl.operatorDecl`)
  value operator overloads into deterministically mangled `FnDecl`s.
* `overloadHooks : ResolveHooks`:
  - Deterministic 2-rank static overload resolution (`Rank 0` exact → `Rank 1` single unambiguous
    C0 conversion → fail-closed ambiguity / no-match error listing candidates) + trailing
    default-argument padding.
  - Value operator overloading (`== != < <= > >= + - * / % & | ^ << >> []`, unary `- ~ ! *`,
    contextual `explicit operator bool() const`), resolving member operators before free operators.
  - Builtin constructors, methods, operators, and `std::find`/`min`/`max`/`clamp`/`swap` typing
    on `optional<T>`, `expected<T, E>`, `expected<void, E>`, and `span<T>`.
* `compileCpp0OverloadStd`, `compileCpp0OverloadStdToC0Str`, `lowerCpp0OverloadStdToLModule`:
  end-to-end pure PR-CPP-3 pipeline drivers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pretty-Printing Types & Candidates for Fail-Closed Diagnostics -/

/-- Human-readable C++0 type description for overload/operator error messages. -/
partial def ppQualType (qt : QualType) : String :=
  let base : String := match qt.ty with
    | .void => "void"
    | .bool => "bool"
    | .int false w => s!"u{w}"
    | .int true w => s!"i{w}"
    | .f64 => "f64"
    | .ptr e => s!"{ppQualType e} *"
    | .ref e => s!"{ppQualType e} &"
    | .rvalRef e => s!"{ppQualType e} &&"
    | .array e (some n) => s!"{ppQualType e}[{n}]"
    | .array e none => s!"{ppQualType e}[]"
    | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ =>
      String.intercalate "::" p
    | .anonAggregate isU _ => if isU then "union {...}" else "struct {...}"
    | .tuple ts => s!"({String.intercalate ", " (ts.map ppQualType)})"
    | .optional e => s!"optional<{ppQualType e}>"
    | .expected ok err => s!"expected<{ppQualType ok}, {ppQualType err}>"
    | .span e => s!"span<{ppQualType e}>"
    | .uniquePtr e => s!"UniquePtr<{ppQualType e}>"
    | .boringArray e => s!"Array<{ppQualType e}>"
    | .inplaceVector e cap => s!"InplaceVector<{ppQualType e}, {cap}>"
    | .templateApp p _ _ _ => s!"{String.intercalate "::" p}<...>"
    | .arrayExpr e _ => s!"{ppQualType e}[...]"
    | .inplaceVectorExpr e _ => s!"InplaceVector<{ppQualType e}, ...>"
    | .fnPtr ret ps =>
      s!"{ppQualType ret} (*)({String.intercalate ", " (ps.map ppQualType)})"
    | .auto => "auto"
    | .nullptrTy => "nullptr_t"
  if qt.isConst && !qt.isAnyRef then s!"const {base}" else base

private def ppFnCandidate (fi : FnInfo) : String :=
  let ps := String.intercalate ", " (fi.params.map fun p =>
    let t := ppQualType p.ty
    if p.defaultVal.isSome then s!"{t} = ..." else t)
  s!"{fi.mangledName}({ps}) -> {ppQualType fi.retTy}"

/-! ## Operator Validation, Rewriting & Collection (`collectOperators`) -/

private def isUnaryOverloadOp : OverloadOp → Bool
  | .unaryNeg | .unaryBitnot | .unaryLognot | .unaryDeref | .convBool | .arrow => true
  | _ => false

private def isClassOrEnumTy (sym : SymbolTable) (qt : QualType) : Bool :=
  let base := qt.stripRef.ty
  match base with
  | .structTag [nm] _ | .unionTag [nm] _ => sym.classes.contains nm
  | .enumTag [nm] _ => sym.enums.contains nm
  | .named [nm] _ => sym.classes.contains nm || sym.enums.contains nm
  | _ => false

private def ownerNsOfParam? (sym : SymbolTable) (qt : QualType) : Option (List String) :=
  match qt.stripRef.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    (sym.classes.get? nm).map (·.nsPath)
  | _ => none

-- Rewrite `this`, `*this`, and `this->...` inside a member operator body to `__cpp_self`.
mutual
  private partial def rewriteSelfExpr : CppExpr → CppExpr
    | .unary .deref .thisExpr => .var "__cpp_self"
    | .thisExpr => .unary .addrOf (.var "__cpp_self")
    | .arrow .thisExpr fld => .field (.var "__cpp_self") fld
    | .arrowMethodCall .thisExpr m args =>
      .methodCall (.var "__cpp_self") m (args.map rewriteSelfExpr)
    | .cast t e => .cast t (rewriteSelfExpr e)
    | .staticCast t e => .staticCast t (rewriteSelfExpr e)
    | .reinterpretCast t e => .reinterpretCast t (rewriteSelfExpr e)
    | .sizeofExpr e => .sizeofExpr (rewriteSelfExpr e)
    | .unary op e => .unary op (rewriteSelfExpr e)
    | .binary op l r => .binary op (rewriteSelfExpr l) (rewriteSelfExpr r)
    | .ternary c t e => .ternary (rewriteSelfExpr c) (rewriteSelfExpr t) (rewriteSelfExpr e)
    | .field b f => .field (rewriteSelfExpr b) f
    | .arrow p f => .arrow (rewriteSelfExpr p) f
    | .index a i => .index (rewriteSelfExpr a) (rewriteSelfExpr i)
    | .call fn isG args => .call fn isG (args.map rewriteSelfExpr)
    | .callExpr c args => .callExpr (rewriteSelfExpr c) (args.map rewriteSelfExpr)
    | .methodCall o m args => .methodCall (rewriteSelfExpr o) m (args.map rewriteSelfExpr)
    | .arrowMethodCall p m args =>
      .arrowMethodCall (rewriteSelfExpr p) m (args.map rewriteSelfExpr)
    | .ctorCall t args => .ctorCall t (args.map rewriteSelfExpr)
    | .stdMove e => .stdMove (rewriteSelfExpr e)
    | .stdCall fn ts args => .stdCall fn ts (args.map rewriteSelfExpr)
    | .optSome t? v => .optSome t? (rewriteSelfExpr v)
    | .expOk o? e? v? => .expOk o? e? (v?.map rewriteSelfExpr)
    | .expErr o? e? e => .expErr o? e? (rewriteSelfExpr e)
    | .spanMake t? p n => .spanMake t? (rewriteSelfExpr p) (rewriteSelfExpr n)
    | .tupleLit es => .tupleLit (es.map rewriteSelfExpr)
    | other => other

  private partial def rewriteSelfLVal : CppLVal → CppLVal
    | .var nm => .var nm
    | .deref .thisExpr => .var "__cpp_self"
    | .deref p => .deref (rewriteSelfExpr p)
    | .arrow .thisExpr fld => .dot (.var "__cpp_self") fld
    | .arrow p fld => .arrow (rewriteSelfExpr p) fld
    | .index a i => .index (rewriteSelfExpr a) (rewriteSelfExpr i)
    | .dot b fld => .dot (rewriteSelfLVal b) fld
    | .exprDot b fld => .exprDot (rewriteSelfExpr b) fld

  private partial def rewriteSelfStmt : CppStmt → CppStmt
    | .block ss => .block (ss.map rewriteSelfStmt)
    | .decl ty nm (.expr e) => .decl ty nm (.expr (rewriteSelfExpr e))
    | .decl ty nm (.ctorArgs as) => .decl ty nm (.ctorArgs (as.map rewriteSelfExpr))
    | .autoDecl ty nm e => .autoDecl ty nm (rewriteSelfExpr e)
    | .structBindDecl c r vs e => .structBindDecl c r vs (rewriteSelfExpr e)
    | .ctorDecl ty nm as => .ctorDecl ty nm (as.map rewriteSelfExpr)
    | .assign lv op? rhs => .assign (rewriteSelfLVal lv) op? (rewriteSelfExpr rhs)
    | .incDec lv isInc => .incDec (rewriteSelfLVal lv) isInc
    | .exprStmt e => .exprStmt (rewriteSelfExpr e)
    | .callStmt tgts fn isG args =>
      let tgts' := tgts.map fun
        | .lval lv => CppCallTarget.lval (rewriteSelfLVal lv)
        | other => other
      .callStmt tgts' fn isG (args.map rewriteSelfExpr)
    | .ifStmt c t e? =>
      .ifStmt (rewriteSelfExpr c) (rewriteSelfStmt t) (e?.map rewriteSelfStmt)
    | .ifConstexprStmt c t e? =>
      .ifConstexprStmt (rewriteSelfExpr c) (rewriteSelfStmt t) (e?.map rewriteSelfStmt)
    | .whileStmt c b => .whileStmt (rewriteSelfExpr c) (rewriteSelfStmt b)
    | .doWhileStmt b c => .doWhileStmt (rewriteSelfStmt b) (rewriteSelfExpr c)
    | .forStmt i? c? st? b =>
      .forStmt (i?.map rewriteSelfStmt) (c?.map rewriteSelfExpr)
        (st?.map rewriteSelfStmt) (rewriteSelfStmt b)
    | .rangeFor ty nm r b => .rangeFor ty nm (rewriteSelfExpr r) (rewriteSelfStmt b)
    | .switchStmt s arms =>
      let arms' := arms.map fun a =>
        { a with vals := a.vals.map rewriteSelfExpr, body := a.body.map rewriteSelfStmt }
      .switchStmt (rewriteSelfExpr s) arms'
    | .retStmt vs => .retStmt (vs.map rewriteSelfExpr)
    | .labelStmt l s => .labelStmt l (rewriteSelfStmt s)
    | .assumeStmt c => .assumeStmt (rewriteSelfExpr c)
    | .checkStmt c ln => .checkStmt (rewriteSelfExpr c) ln
    | .assertStmt c ln => .assertStmt (rewriteSelfExpr c) ln
    | .staticAssertStmt c msg => .staticAssertStmt (rewriteSelfExpr c) msg
    | .tryStmt ty nm e => .tryStmt ty nm (rewriteSelfExpr e)
    | .tryVoidStmt e => .tryVoidStmt (rewriteSelfExpr e)
    | other => other
end

private def validateDefaultArgsTrailing (fnLabel : String) (params : List ParamDecl) :
    Except String Unit := do
  let mut sawDefault := false
  for p in params do
    if p.defaultVal.isSome then
      sawDefault := true
    else if sawDefault then
      let pNm := p.name.getD "<unnamed>"
      throw (s!"non-trailing default argument in '{fnLabel}': parameter '{pNm}' " ++
        "lacks a default value after a defaulted parameter")

private def validateMemberOpArity (clsCanon : String) (od : OperatorDecl) :
    Except String Unit := do
  if od.isStatic then
    throw s!"member operator on '{clsCanon}' cannot be declared 'static'"
  if od.params.any (·.defaultVal.isSome) then
    throw s!"operator overload on '{clsCanon}' cannot have default arguments"
  let expectedArity := if isUnaryOverloadOp od.op then 0 else 1
  if od.params.length != expectedArity then
    throw (s!"member operator '{mangleOpName od.op}' on '{clsCanon}' expects " ++
      s!"{expectedArity} parameter(s), got {od.params.length}")

private def validateFreeOpDecl (sym : SymbolTable) (od : OperatorDecl) :
    Except String Unit := do
  if od.op == .index then
    throw "operator[] must be declared as a non-static member function"
  if od.op == .call then
    throw "operator() must be declared as a non-static member function"
  if od.op == .convBool then
    throw "operator bool() must be declared as a non-static member function"
  if od.op == .arrow then
    throw "operator-> must be declared as a non-static member function"
  if od.params.any (·.defaultVal.isSome) then
    throw "operator overload cannot have default arguments"
  let expectedArity := if isUnaryOverloadOp od.op then 1 else 2
  if od.params.length != expectedArity then
    throw (s!"free operator '{mangleOpName od.op}' expects {expectedArity} parameter(s), " ++
      s!"got {od.params.length}")
  if !od.params.any (isClassOrEnumTy sym ·.ty) then
    throw (s!"operator '{mangleOpName od.op}' overload must have at least one " ++
      "class/struct or enum parameter")

private def lowerOneMemberOperator (sym : SymbolTable) (clsCanon : String)
    (ci : ClassInfo) (od : OperatorDecl) :
    Except String (FnDecl × MethodInfo × FnInfo) := do
  validateMemberOpArity clsCanon od
  let curNs := ci.nsPath
  let mut clsUsings := sym.activeUsings curNs
  for (k, v) in ci.typeAliases.toList do
    clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert k v }
  let retTy ← resolveTypeInScope sym curNs clsUsings od.retTy
  validateStdTypesInQual sym retTy
  let params ← od.params.mapM fun p => do
    let pty ← resolveTypeInScope sym curNs clsUsings p.ty
    validateStdTypesInQual sym pty
    pure { p with ty := pty }
  let selfInner : QualType := { ty := .structTag [clsCanon] false, isConst := od.isConst }
  let selfParam : ParamDecl := {
    ty := QualType.plain (.ref selfInner), name := some "__cpp_self"
  }
  let fullParams := selfParam :: params
  let stem := s!"{clsCanon}__{mangleOpName od.op}"
  let mName := mangleFnName stem (fullParams.map (·.ty)) true false
  let body' := od.body.map (·.map rewriteSelfStmt)
  let c0IsStatic := od.isStatic || od.isInline
  let fd : FnDecl := {
    name := mName, isStatic := c0IsStatic, isInline := od.isInline
    retTy, params := fullParams, body := body'
  }
  let mi : MethodInfo := {
    mangledName := mName, className := clsCanon, methodName := mangleOpName od.op
    retTy, params, access := od.access, isConst := od.isConst, isInline := od.isInline
  }
  let fi : FnInfo := {
    mangledName := mName, stem, nsPath := curNs, rawName := mangleOpName od.op
    retTy, params := fullParams, isStatic := c0IsStatic, isInline := od.isInline
    hasDef := body'.isSome
  }
  pure (fd, mi, fi)

private structure CollectOpState where
  sym : SymbolTable
  seenRetByMangled : Std.HashMap String QualType := {}
  seenDefByMangled : Std.HashSet String := {}

private partial def collectOpDecls (curNs : List String) (decls : List CppDecl) :
    StateT CollectOpState (Except String) (List CppDecl) := do
  let mut outDecls : List CppDecl := []
  for d in decls do
    match d with
    | .namespaceDecl ns body =>
      let body' ← collectOpDecls (curNs ++ ns) body
      outDecls := outDecls ++ [.namespaceDecl ns body']
    | .externCDecl body =>
      let body' ← collectOpDecls curNs body
      outDecls := outDecls ++ [.externCDecl body']
    | .fnDecl fd =>
      let st ← get
      MonadExcept.ofExcept (validateDefaultArgsTrailing fd.name fd.params)
      if fd.qualClass.isNone then
        MonadExcept.ofExcept (validateStdTypesInQual st.sym fd.retTy)
        for p in fd.params do
          MonadExcept.ofExcept (validateStdTypesInQual st.sym p.ty)
        if let some prevRet := st.seenRetByMangled.get? fd.name then
          if !canonTypeEq st.sym prevRet.ty fd.retTy.ty || prevRet.isRef != fd.retTy.isRef then
            throw s!"conflicting return types for function '{fd.name}'"
        let seenRet' := st.seenRetByMangled.insert fd.name fd.retTy
        let seenDef' ←
          if fd.body.isSome then
            if st.seenDefByMangled.contains fd.name then
              throw s!"duplicate definition of function '{fd.name}'"
            pure (st.seenDefByMangled.insert fd.name)
          else pure st.seenDefByMangled
        set { st with seenRetByMangled := seenRet', seenDefByMangled := seenDef' }
      outDecls := outDecls ++ [d]
    | .classDecl cd =>
      let st ← get
      if cd.isForwardDecl || cd.operators.isEmpty then
        for f in cd.fields do
          MonadExcept.ofExcept (validateStdTypesInQual st.sym f.ty)
          if stdValHasRaii st.sym f.ty then
            throw (s!"field '{cd.name}::{f.name.getD "_"}' of type '{ppQualType f.ty}' with " ++
              "RAII payload inside optional/expected is unsupported in C++0")
        outDecls := outDecls ++ [d]
      else
        for f in cd.fields do
          MonadExcept.ofExcept (validateStdTypesInQual st.sym f.ty)
          if stdValHasRaii st.sym f.ty then
            throw (s!"field '{cd.name}::{f.name.getD "_"}' of type '{ppQualType f.ty}' with " ++
              "RAII payload inside optional/expected is unsupported in C++0")
        let clsKey :=
          if st.sym.classes.contains cd.name then cd.name
          else manglePath (curNs ++ [cd.name])
        let some ci0 := st.sym.classes.get? clsKey
          | throw s!"internal error: class '{clsKey}' missing from SymbolTable"
        let mut sym := st.sym
        let mut ci := ci0
        let mut seenDef := st.seenDefByMangled
        let mut opFnDecls : List CppDecl := []
        for od in cd.operators do
          let (fd, mi, fi) ← MonadExcept.ofExcept (lowerOneMemberOperator sym clsKey ci od)
          if seenDef.contains fd.name && fd.body.isSome then
            throw s!"duplicate definition of member operator '{fd.name}'"
          if fd.body.isSome then
            seenDef := seenDef.insert fd.name
          ci := { ci with operators := ci.operators ++ [(od.op, mi)] }
          let clsUsings := sym.activeUsings ci.nsPath
          sym := {
            sym with
            fnByMangled := sym.fnByMangled.insert fd.name fi
            fnEnclosingNs := sym.fnEnclosingNs.insert fd.name ci.nsPath
            fnScopeUsings := sym.fnScopeUsings.insert fd.name clsUsings
          }
          opFnDecls := opFnDecls ++ [.fnDecl fd]
        sym := { sym with classes := sym.classes.insert clsKey ci }
        set { st with sym, seenDefByMangled := seenDef }
        outDecls := outDecls ++ [.classDecl { cd with operators := [] }] ++ opFnDecls
    | .operatorDecl od =>
      let st ← get
      let mut sym := st.sym
      if let some qc := od.qualClass then
        let activeU := sym.activeUsings curNs
        let clsOpt ← MonadExcept.ofExcept (resolveClassInScope sym curNs activeU qc false)
        let clsCanon ← match clsOpt with
          | some c => pure c
          | none =>
            let raw := String.intercalate "__" qc
            if sym.classes.contains raw then pure raw
            else throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line operator"
        let some ci0 := sym.classes.get? clsCanon
          | throw s!"unknown class '{clsCanon}' in out-of-line operator"
        let (fd, mi, fi) ← MonadExcept.ofExcept (lowerOneMemberOperator sym clsCanon ci0 od)
        if st.seenDefByMangled.contains fd.name && fd.body.isSome then
          throw s!"duplicate definition of member operator '{fd.name}'"
        let seenDef' :=
          if fd.body.isSome then st.seenDefByMangled.insert fd.name else st.seenDefByMangled
        let hasPrev := ci0.operators.any fun (op0, m0) =>
          op0 == od.op && m0.mangledName == mi.mangledName
        let ci' :=
          if hasPrev then ci0 else { ci0 with operators := ci0.operators ++ [(od.op, mi)] }
        sym := {
          sym with
          classes := sym.classes.insert clsCanon ci'
          fnByMangled := sym.fnByMangled.insert fd.name fi
          fnEnclosingNs := sym.fnEnclosingNs.insert fd.name ci0.nsPath
          fnScopeUsings := sym.fnScopeUsings.insert fd.name (sym.activeUsings ci0.nsPath)
        }
        set { st with sym, seenDefByMangled := seenDef' }
        outDecls := outDecls ++ [.fnDecl fd]
      else
        let activeU := sym.activeUsings curNs
        let retTy ← MonadExcept.ofExcept (resolveTypeInScope sym curNs activeU od.retTy)
        let params ← od.params.mapM fun p => do
          let pty ← MonadExcept.ofExcept (resolveTypeInScope sym curNs activeU p.ty)
          pure { p with ty := pty }
        let odRes := { od with retTy, params }
        MonadExcept.ofExcept (validateFreeOpDecl sym odRes)
        MonadExcept.ofExcept (validateStdTypesInQual sym retTy)
        for p in params do
          MonadExcept.ofExcept (validateStdTypesInQual sym p.ty)
        let opNs :=
          if !curNs.isEmpty then curNs
          else (params.findSome? fun p => ownerNsOfParam? sym p.ty).getD []
        let stem := manglePath (opNs ++ [mangleOpName od.op])
        let mName := mangleFnName stem (params.map (·.ty)) true false
        if st.seenDefByMangled.contains mName && od.body.isSome then
          throw s!"duplicate definition of operator '{mName}'"
        let seenDef' :=
          if od.body.isSome then st.seenDefByMangled.insert mName else st.seenDefByMangled
        let fi : FnInfo := {
          mangledName := mName, stem, nsPath := opNs, rawName := mangleOpName od.op
          retTy, params, isStatic := od.isStatic, isInline := od.isInline
          hasDef := od.body.isSome
        }
        let fd : FnDecl := {
          name := mName, isStatic := od.isStatic, isInline := od.isInline
          retTy, params, body := od.body
        }
        let hasPrev := sym.freeOperators.any fun (op0, f0) =>
          op0 == od.op && f0.mangledName == mName
        sym := {
          sym with
          freeOperators := if hasPrev then sym.freeOperators else sym.freeOperators ++ [(od.op, fi)]
          fnByMangled := sym.fnByMangled.insert mName fi
          fnEnclosingNs := sym.fnEnclosingNs.insert mName opNs
          fnScopeUsings := sym.fnScopeUsings.insert mName (sym.activeUsings opNs)
        }
        set { st with sym, seenDefByMangled := seenDef' }
        outDecls := outDecls ++ [.fnDecl fd]
    | other =>
      outDecls := outDecls ++ [other]
  pure outDecls

/-- Validate free function overload declarations and collect & lower all member and free
operator declarations into mangled `FnDecl`s registered in `SymbolTable`. -/
def collectOperators (unit : CppUnit) (sym0 : SymbolTable) :
    Except String (CppUnit × SymbolTable) := do
  let (outDecls, finalSt) ← (collectOpDecls [] unit.decls).run { sym := sym0 }
  pure ({ decls := outDecls }, finalSt.sym)

/-! ## 2-Rank Deterministic Static Overload Resolution -/

private def isArithTy (t : CppType) : Bool :=
  match t with
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def isIntOnlyTy (t : CppType) : Bool :=
  match t with
  | .bool | .int _ _ => true
  | _ => false

private def isScopedEnumTy (sym : SymbolTable) (t : CppType) : Bool :=
  match t with
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => ei.isScoped
    | none => false
  | _ => false

private def unwrapUnscopedEnumTy (sym : SymbolTable) (t : CppType) : CppType :=
  match t with
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then t else ei.baseTy.ty
    | none => t
  | _ => t

/-- Coerce `arg` expression when matching `target` (concretizing `std::nullopt` to
`optional<elem>::none()`). -/
private def coerceArgForParam (target : QualType) (arg : TypedExpr) : CppExpr :=
  match target.stripRef.ty with
  | .optional elem =>
    if isNulloptExpr arg.expr || isNulloptTy arg.ty then .optNone (some elem)
    else arg.expr
  | _ => arg.expr

/-- Check std-aware assignment/initialization compatibility (`target := src`). -/
partial def checkStdOrBaseCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none) : Except String CppExpr := do
  validateStdTypesInQual sym target
  let srcVal := src.ty.stripRef
  -- `const StdTmpl &` uses flattened value-tuple SROA ABI
  if let .ref inner := target.ty then
    if isStdTemplateCppTy inner.ty then
      if !inner.isConst then
        throw (s!"{ctxDesc}: mutable reference 'T &' to value template is unsupported " ++
          "(use value or 'const T &')")
      return ← checkStdOrBaseCompat sym { inner with isConst := false } src ctxDesc
  match target.ty with
  | .optional elem =>
    if isNulloptExpr src.expr || isNulloptTy srcVal then
      return .optNone (some elem)
    if canonTypeEq sym target.ty srcVal.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | .expected _ _ =>
    if canonTypeEq sym target.ty srcVal.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | .span _ =>
    if canonTypeEq sym target.ty srcVal.ty || isSpanConstQualification sym srcVal.ty target.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | _ =>
    if isNulloptExpr src.expr || isNulloptTy srcVal then
      throw s!"{ctxDesc}: cannot convert 'std::nullopt' to non-optional '{ppQualType target}'"
    coerceAssignCompat sym target src ctxDesc abiOverride?

/-- Rank how well `arg` matches parameter `paramTy`:
* `some 0` = Exact match (modulo top-level value `const`, `T ↔ const T &` for value-ABI & SROA
  std types, `std::nullopt -> optional<T>`).
* `some 1` = Standard safe C0 conversion (arithmetic width/type conversion, `nullptr -> T*`,
  `T* -> const T*`, `T* -> void*`, `T[N] -> T*`, `span<T> -> span<const T>`, mutable `>8B`
  lvalue `T -> const T &`).
* `none` = Incompatible. -/
private def isStrictUpcastCppTy (sym : SymbolTable) (srcTy tgtTy : CppType) : Bool :=
  let clsOf : CppType → Option String
    | .structTag [nm] _ | .named [nm] _ =>
      match sym.classes.get? nm with
      | some ci => if ci.isUnion then none else some nm
      | none => none
    | _ => none
  match clsOf srcTy, clsOf tgtTy with
  | some sc, some tc => isStrictDerivedOf sym sc tc
  | _, _ => false

private def isIntegralPromotion (src tgt : CppType) : Bool :=
  match src, tgt with
  | .bool, .int true 32 => true
  | .int _ w, .int true 32 => w < 32
  | _, _ => false

private def rankArithConv (src tgt : CppType) : Nat :=
  if isIntegralPromotion src tgt then 2 else 3

/-- ISO C++ standard conversion sequence rank (`0` Exact < `1` Qualification < `2` Integral
Promotion < `3` Standard/Derived-to-Base Conversion < `4` Pointer-to-`void*` / `nullptr`). -/
partial def rankParamArg (sym : SymbolTable) (paramTy : QualType) (arg : TypedExpr)
    (abiOverride? : Option RefAbi := none) : Option Nat :=
  let srcVal := arg.ty.stripRef
  match paramTy.ty with
  | .ref inner =>
    if !inner.isConst then
      if isStdTemplateCppTy inner.ty then none
      else if !arg.isLVal || srcVal.isConst || !arg.isMemBacked then none
      else if canonTypeEq sym inner.ty srcVal.ty then some 0
      else if isStrictUpcastCppTy sym srcVal.ty inner.ty then some 3
      else none
    else if isStdTemplateCppTy inner.ty then
      match inner.ty with
      | .optional _ =>
        if isNulloptExpr arg.expr || isNulloptTy srcVal || canonTypeEq sym inner.ty srcVal.ty then
          some 0
        else none
      | .span _ =>
        if canonTypeEq sym inner.ty srcVal.ty then some 0
        else if isSpanConstQualification sym srcVal.ty inner.ty then some 1
        else none
      | _ =>
        if canonTypeEq sym inner.ty srcVal.ty then some 0 else none
    else
      match abiOverride?.getD (refAbiOf sym true false inner.ty) with
      | .valueReg =>
        if canonTypeEq sym inner.ty srcVal.ty then
          if arg.isLVal && !srcVal.isConst then some 1 else some 0
        else if isStrictUpcastCppTy sym srcVal.ty inner.ty then some 3
        else rankParamArg sym { inner with isConst := false } arg
      | .memPtr =>
        if !arg.isMemBacked then none
        else if canonTypeEq sym inner.ty srcVal.ty then
          if srcVal.isConst then some 0 else some 1
        else if isStrictUpcastCppTy sym srcVal.ty inner.ty then some 3
        else none
  | .rvalRef inner =>
    if arg.isLVal then none
    else if !inner.isConst && srcVal.isConst then none
    else if canonTypeEq sym inner.ty srcVal.ty then some 0
    else if isScopedEnumTy sym inner.ty || isScopedEnumTy sym srcVal.ty then none
    else
      let pU := unwrapUnscopedEnumTy sym inner.ty
      let sU := unwrapUnscopedEnumTy sym srcVal.ty
      if isArithTy pU && isArithTy sU then some (rankArithConv sU pU)
      else none
  | .ptr tgtInner =>
    match srcVal.ty with
    | .nullptrTy => some 4
    | .ptr srcInner =>
      if (checkPtrConstCompat srcInner tgtInner "").isOk then
        if canonTypeEq sym srcInner.ty tgtInner.ty then
          if srcInner.isConst == tgtInner.isConst then some 0 else some 1
        else if isStrictUpcastCppTy sym srcInner.ty tgtInner.ty then
          some 3
        else if tgtInner.ty == .void then
          some 4
        else none
      else none
    | .array elemInner _ =>
      let effElem := qualTypePropagateConst srcVal.isConst elemInner
      if (checkPtrConstCompat effElem tgtInner "").isOk then
        if canonTypeEq sym effElem.ty tgtInner.ty then
          if effElem.isConst == tgtInner.isConst then some 0 else some 1
        else if tgtInner.ty == .void then some 4
        else none
      else none
    | _ => none
  | .optional _ =>
    if isNulloptExpr arg.expr || isNulloptTy srcVal || canonTypeEq sym paramTy.ty srcVal.ty then
      some 0
    else none
  | .span _ =>
    if canonTypeEq sym paramTy.ty srcVal.ty then some 0
    else if isSpanConstQualification sym srcVal.ty paramTy.ty then some 1
    else none
  | .expected _ _ =>
    if canonTypeEq sym paramTy.ty srcVal.ty then some 0 else none
  | .fnPtr ret ps =>
    if srcVal.ty == .nullptrTy then some 4
    else match srcVal.ty with
      | .fnPtr sRet sPs =>
        if fnPtrSigsMatch sym ret ps sRet sPs then some 0 else none
      | _ =>
        if (tryCoerceToFnPtr sym ret ps arg "").isOk then
          match srcVal.ty with
          | .named [tag, _] false => if tag == fnOvSetTag then some 0 else some 3
          | .named [tag, _, _] false => if tag == methodOvSetTag then some 0 else some 3
          | _ => some 3
        else none
  | _ =>
    if isNulloptExpr arg.expr || isNulloptTy srcVal || srcVal.ty == .nullptrTy then
      none
    else if canonTypeEq sym paramTy.ty srcVal.ty then
      some 0
    else if isScopedEnumTy sym paramTy.ty || isScopedEnumTy sym srcVal.ty then
      none
    else
      let pU := unwrapUnscopedEnumTy sym paramTy.ty
      let sU := unwrapUnscopedEnumTy sym srcVal.ty
      if isArithTy pU && isArithTy sU then some (rankArithConv sU pU)
      else none

private def minRequiredParams (params : List ParamDecl) : Nat :=
  (params.filter (·.defaultVal.isNone)).length

private def rankParamAt (sym : SymbolTable) (fi : FnInfo) (idx : Nat) (a : TypedExpr) :
    Option Nat :=
  match fi.params[idx]? with
  | none => none
  | some p =>
    let abi? := match p.ty.ty with
      | .ref inner =>
        some (fnParamRefAbiForSig sym fi.hasMutableReinterpret fi.retTy fi.params idx inner)
      | _ => none
    rankParamArg sym p.ty a abi?

private def rankCandidate (sym : SymbolTable) (fi : FnInfo) (targs : List TypedExpr) :
    Option Nat := do
  let nArgs := targs.length
  if nArgs < minRequiredParams fi.params || nArgs > fi.params.length then
    none
  else
    let mut maxRank : Nat := 0
    for idx in [:nArgs] do
      let a := targs[idx]!
      let r ← rankParamAt sym fi idx a
      if r > maxRank then maxRank := r
    some maxRank

private def baseParamClass? (sym : SymbolTable) (qt : QualType) : Option String :=
  match qt.ty with
  | .ref inner | .ptr inner =>
    match inner.ty with
    | .structTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  | _ => none

/-- Extract the source class of `a` for derived-to-base specificity checks (`none` for `nullptr`
and non-class arguments so `f(nullptr)` never prefers `Derived *` over `Base *`). -/
private def argClassForUpcast? (sym : SymbolTable) (a : TypedExpr) : Option String :=
  let sTy := a.ty.stripRef.ty
  match sTy with
  | .nullptrTy => none
  | .ptr inner =>
    match inner.ty with
    | .structTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  | .structTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

private inductive ParamCmp : Type
  | better | worse | equal
  deriving BEq

private def compareParamAt (sym : SymbolTable) (fiA fiB : FnInfo) (idx : Nat)
    (a : TypedExpr) : ParamCmp :=
  match fiA.params[idx]?, fiB.params[idx]?,
      rankParamAt sym fiA idx a, rankParamAt sym fiB idx a with
  | some pa, some pb, some ra, some rb =>
    if ra < rb then .better
    else if ra > rb then .worse
    else
      -- Same conversion rank: apply ISO C++ `[over.ics.rank]` sub-rules
      if !a.isLVal && pa.ty.isRValRef && pb.ty.isRef && pb.ty.stripRef.isConst then .better
      else if !a.isLVal && pb.ty.isRValRef && pa.ty.isRef && pa.ty.stripRef.isConst then .worse
      else
        let sameCat := (pa.ty.ty matches .ptr _) == (pb.ty.ty matches .ptr _)
        match argClassForUpcast? sym a, baseParamClass? sym pa.ty, baseParamClass? sym pb.ty with
        | some srcCls, some ca, some cb =>
          if sameCat && isDerivedFrom sym srcCls ca && isStrictDerivedOf sym ca cb then .better
          else if sameCat && isDerivedFrom sym srcCls cb && isStrictDerivedOf sym cb ca then .worse
          else if sameCat && ca == cb then
            -- Same target base class: non-const ref/ptr beats const ref/ptr on non-const arg
            let aConst := match a.ty.stripRef.ty with
              | .ptr sIn => sIn.isConst
              | _ => a.ty.stripRef.isConst
            let paConst := match pa.ty.ty with
              | .ptr pIn | .ref pIn => pIn.isConst
              | _ => false
            let pbConst := match pb.ty.ty with
              | .ptr pIn | .ref pIn => pIn.isConst
              | _ => false
            if !aConst && !paConst && pbConst then .better
            else if !aConst && paConst && !pbConst then .worse
            else .equal
          else .equal
        | _, _, _ => .equal
  | _, _, _, _ => .worse

private def candDominates (sym : SymbolTable) (fiA fiB : FnInfo)
    (targs : List TypedExpr) : Bool :=
  let idxs := List.range targs.length
  let cmps := idxs.map fun idx => compareParamAt sym fiA fiB idx targs[idx]!
  cmps.all (· != .worse) && cmps.any (· == .better)

/-- ISO C++ `[over.match.best]` static overload selector (fail-closed on 0 matches or
ambiguities). -/
def pickOverloadWinner (sym : SymbolTable) (callLabel : String) (cands : List FnInfo)
    (targs : List TypedExpr) : Except String FnInfo := do
  let viable := cands.filter fun fi => (rankCandidate sym fi targs).isSome
  if viable.isEmpty then
    if let [fi0] := cands then
      for (p, a) in fi0.params.zip targs do
        if let .fnPtr ret ps := p.ty.stripRef.ty then
          if let some cls := canonTagName? sym a.ty.stripRef.ty then
            if let some ci := sym.classes.get? cls then
              if ci.isLambdaClosure then
                let _ ← tryCoerceToFnPtr sym ret ps a s!"argument to '{callLabel}'"
    let argStr := String.intercalate ", " (targs.map fun a => ppQualType a.ty)
    let cs := String.intercalate "; " (cands.map ppFnCandidate)
    throw (s!"no matching overload for '{callLabel}({argStr})'; " ++
      s!"candidates: [{cs}]")
  let indexed := viable.zipIdx
  let winners := indexed.filter fun (cand, i) =>
    indexed.all fun (other, j) => i == j || candDominates sym cand other targs
  match winners with
  | [(winner, _)] =>
    if winner.isDeleted then
      throw s!"cannot call deleted function '{winner.mangledName}'"
    pure winner
  | _ =>
    let undom := indexed.filterMap fun (cand, i) =>
      if indexed.any (fun (other, j) => i != j && candDominates sym other cand targs) then none
      else some cand
    let shown := if undom.isEmpty then viable else undom
    let cs := String.intercalate "; " (shown.map ppFnCandidate)
    throw s!"ambiguous overload for '{callLabel}': [{cs}]"

/-! ## Operator Lookup & Builtin Method/Utility Resolution Helpers -/

private def binOpToOverloadOp? : BinOp → Option OverloadOp
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le
  | .gt => some .gt | .ge => some .ge
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div => some .div | .mod => some .mod
  | .bitand => some .bitand | .bitor => some .bitor | .bitxor => some .bitxor
  | .shl => some .shl | .shr => some .shr
  | .logand | .logor => none

private def unaryOpToOverloadOp? : UnaryOp → Option OverloadOp
  | .neg => some .unaryNeg
  | .bitnot => some .unaryBitnot
  | .lognot => some .unaryLognot
  | .deref => some .unaryDeref
  | .pos | .addrOf => none

/-- Determine the active class when executing inside a member function or synthesized
member operator (`__cpp_self` parameter). -/
private def activeEnclosingClass? (ctx : CheckCtx) : Option (String × Bool) :=
  match ctx.enclosingClass with
  | some cls => some (cls, ctx.thisIsConst)
  | none =>
    match ctx.lookupLocal "__cpp_self" with
    | some lv =>
      if lv.isParam then
        let inner := lv.ty.stripRef
        match inner.ty with
        | .structTag [cls] _ | .named [cls] _ => some (cls, inner.isConst)
        | _ => none
      else none
    | none => none

private def classNameOfType? (sym : SymbolTable) (qt : QualType) : Option String :=
  match qt.stripRef.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

private def checkMemberOpAccess (ctx : CheckCtx) (mi : MethodInfo) : Except String Unit :=
  checkMemberAccess ctx.sym ((activeEnclosingClass? ctx).map (·.1)) mi.className mi.access
    s!"operator '{mi.className}::{mi.methodName}'"

private def buildResolvedCallExpr (ctx : CheckCtx) (chk : CheckExprFn) (fi : FnInfo)
    (targs : List TypedExpr) : Except String TypedExpr := do
  let mut allArgs : List TypedExpr := targs
  if targs.length < fi.params.length then
    let defNs := ctx.sym.fnEnclosingNs.getD fi.mangledName ctx.curNs
    let defUs := ctx.sym.fnScopeUsings.getD fi.mangledName ctx.curUsings
    let defCtx : CheckCtx := {
      ctx with
      curNs := defNs, curUsings := defUs
      enclosingClass := none, thisIsConst := false, inCtorOrDtor := false
      locals := [], frozenLocals := {}
    }
    for p in fi.params.drop targs.length do
      let some defE := p.defaultVal
        | throw s!"too few arguments in call to '{fi.mangledName}'"
      let td ← chk defCtx defE
      allArgs := allArgs ++ [td]
  let mut finalExprs : List CppExpr := []
  for idx in [:fi.params.length] do
    let p := fi.params[idx]!
    let a := allArgs[idx]!
    let abi? := match p.ty.ty with
      | .ref inner => some (fnParamRefAbiAt ctx.sym fi.mangledName idx inner)
      | _ => none
    let ce ← checkStdOrBaseCompat ctx.sym p.ty a s!"argument to '{fi.mangledName}'" abi?
    if !p.ty.isAnyRef then
      checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{fi.mangledName}'"
    finalExprs := finalExprs ++ [ce]
  pure {
    expr := .call [fi.mangledName] true finalExprs
    ty := fi.retTy
    isLVal := fi.retTy.isRef
    isMemBacked := fi.retTy.isRef
  }

/-- Resolve a user-defined operator `op` on `operands` (1 for unary, 2 for binary/index),
evaluating member and free operator candidates together in overload resolution. -/
private def resolveUserOperator? (ctx : CheckCtx) (op : OverloadOp) (opSym : String)
    (operands : List TypedExpr) : Except String (Option TypedExpr) := do
  if !operands.any (fun te => isClassOrEnumTy ctx.sym te.ty) then
    return none
  let dummyChk : CheckExprFn := fun _ e => throw s!"unexpected default arg in operator {repr e}"
  -- Collect both member operators on operand 0's class (and ancestors) and free operators
  let (memMatches, memClsNm) : List (Nat × String × MethodInfo × FnInfo) × String :=
    match operands.head? with
    | some first =>
      match classNameOfType? ctx.sym first.ty with
      | some clsNm =>
        match ctx.sym.classes.get? clsNm with
        | some ci =>
          let chain := clsNm :: ci.ancestors
          let ms : List (Nat × String × MethodInfo × FnInfo) :=
            (List.range chain.length).flatMap fun depth =>
              let anc := chain[depth]!
              match ctx.sym.classes.get? anc with
              | some aci =>
                aci.operators.filterMap fun (op0, mi) =>
                  if op0 == op then
                    ctx.sym.fnByMangled.get? mi.mangledName |>.map fun fi => (depth, anc, mi, fi)
                  else none
              | none => []
          (ms, clsNm)
        | none => ([], clsNm)
      | none => ([], "")
    | none => ([], "")
  let memFns : List FnInfo := memMatches.map (·.2.2.2)
  let freeFns : List FnInfo := ctx.sym.freeOperators.filterMap fun (op0, fi) =>
    if op0 == op then some fi else none
  let allFns := memFns ++ freeFns
  if !allFns.isEmpty then
    let callLbl :=
      if freeFns.isEmpty && !memClsNm.isEmpty then s!"{memClsNm}::operator{opSym}"
      else s!"operator{opSym}"
    let winner ← pickOverloadWinner ctx.sym callLbl allFns operands
    let callOps ← match memMatches.find?
        (fun (_, _, _, f) => f.mangledName == winner.mangledName) with
      | some (depth, ancCls, mi, _) =>
        checkMemberOpAccess ctx mi
        if depth > 0 then
          match operands with
          | first :: rest =>
            let projE := (List.range depth).foldl (fun acc _ => CppExpr.field acc "__base")
              first.expr
            let baseTy : QualType := {
              ty := .structTag [ancCls] false, isConst := first.ty.stripRef.isConst
            }
            pure ({ first with expr := projE, ty := baseTy } :: rest)
          | [] => pure []
        else pure operands
      | none => pure operands
    return some (← buildResolvedCallExpr ctx dummyChk winner callOps)
  -- If an operand is a struct/class (not an enum using builtin `==`/`<`), fail closed cleanly
  if operands.any (fun te => (classNameOfType? ctx.sym te.ty).isSome) then
    let argStr := String.intercalate ", " (operands.map fun (a : TypedExpr) => ppQualType a.ty)
    throw s!"no operator '{opSym}' overload defined for ({argStr})"
  pure none

mutual
  private partial def resolveOptEqExpr (ctx : CheckCtx) (lhs rhs : TypedExpr) :
      Except String CppExpr := do
    let lBase := lhs.ty.stripRef
    let rBase := rhs.ty.stripRef
    let (.optional e1, .optional e2) := (lBase.ty, rBase.ty)
      | throw "internal error: resolveOptEqExpr on non-optional"
    if !canonTypeEq ctx.sym e1.ty e2.ty then
      throw s!"cannot compare '{ppQualType lhs.ty}' with '{ppQualType rhs.ty}'"
    let plainT := { e1 with isConst := false }
    let pA : TypedExpr := { expr := .var "a", ty := plainT, isLVal := true }
    let pB : TypedExpr := { expr := .var "b", ty := plainT, isLVal := true }
    let eqBody ← resolveComparisonExpr ctx false pA pB
    pure (.stdCall "__cpp_opt_eq" [plainT] [lhs.expr, rhs.expr, eqBody])

  private partial def resolveExpEqExpr (ctx : CheckCtx) (lhs rhs : TypedExpr) :
      Except String CppExpr := do
    let lBase := lhs.ty.stripRef
    let rBase := rhs.ty.stripRef
    let (.expected o1 e1, .expected o2 e2) := (lBase.ty, rBase.ty)
      | throw "internal error: resolveExpEqExpr on non-expected"
    if !canonTypeEq ctx.sym o1.ty o2.ty || !canonTypeEq ctx.sym e1.ty e2.ty then
      throw s!"cannot compare '{ppQualType lhs.ty}' with '{ppQualType rhs.ty}'"
    let plainOk := { o1 with isConst := false }
    let plainErr := { e1 with isConst := false }
    let okEq ←
      if plainOk.ty == .void then pure (.boolLit true)
      else
        let pOkA : TypedExpr := { expr := .var "a_ok", ty := plainOk, isLVal := true }
        let pOkB : TypedExpr := { expr := .var "b_ok", ty := plainOk, isLVal := true }
        resolveComparisonExpr ctx false pOkA pOkB
    let pErrA : TypedExpr := { expr := .var "a_err", ty := plainErr, isLVal := true }
    let pErrB : TypedExpr := { expr := .var "b_err", ty := plainErr, isLVal := true }
    let errEq ← resolveComparisonExpr ctx false pErrA pErrB
    pure (.stdCall "__cpp_exp_eq" [plainOk, plainErr] [lhs.expr, rhs.expr, okEq, errEq])

  /-- Build a comparison expression (`a == b` or `a < b`) on `TypedExpr` probes, using user
  `operator==` / `operator<` if defined and builtin comparison otherwise. -/
  private partial def resolveComparisonExpr (ctx : CheckCtx) (isLt : Bool)
      (lhs rhs : TypedExpr) : Except String CppExpr := do
    if !isLt then
      match lhs.ty.stripRef.ty, rhs.ty.stripRef.ty with
      | .optional _, .optional _ => return ← resolveOptEqExpr ctx lhs rhs
      | .expected _ _, .expected _ _ => return ← resolveExpEqExpr ctx lhs rhs
      | _, _ => pure ()
    let ovOp : OverloadOp := if isLt then .lt else .eq
    let binOp : BinOp := if isLt then .lt else .eq
    let symStr := if isLt then "<" else "=="
    if let some res ← resolveUserOperator? ctx ovOp symStr [lhs, rhs] then
      return res.expr
    let lt := unwrapUnscopedEnumTy ctx.sym lhs.ty.stripRef.ty
    let rt := unwrapUnscopedEnumTy ctx.sym rhs.ty.stripRef.ty
    if isScopedEnumTy ctx.sym lt || isScopedEnumTy ctx.sym rt then
      if !canonTypeEq ctx.sym lt rt then
        throw (s!"incompatible scoped enum types in '{symStr}': " ++
          s!"{ppQualType lhs.ty} vs {ppQualType rhs.ty}")
      return .binary binOp lhs.expr rhs.expr
    if (isArithTy lt && isArithTy rt) ||
       ((lt matches .ptr _) && (rt matches .ptr _) && canonTypeEq ctx.sym lt rt) then
      return .binary binOp lhs.expr rhs.expr
    throw s!"type '{ppQualType lhs.ty}' does not support '{symStr}' comparison"
end

/-! ## Builtin Methods on `optional<T>`, `expected<T, E>`, and `span<T>` -/

private def isMoveOnlyPayloadTy (sym : SymbolTable) (qt : QualType) : Bool :=
  stdTyIsMoveOnlyRaii sym qt ||
  (classNameOfType? sym qt).any fun c =>
    (sym.classes.get? c).any fun ci =>
      let isCopyReg := (ci.kind matches .regHandle _) && ci.needsDtor && ci.hasCopyCtor
      (ci.isMoveOnly && !isCopyReg) || (ci.needsDtor && !ci.hasCopyCtor)

private def checkStdMoveCopyInit (sym : SymbolTable) (dstTy : QualType) (src : TypedExpr)
    (ctxDesc : String) : Except String Unit := do
  checkValueInitMoveCopy sym dstTy src ctxDesc
  if !dstTy.isAnyRef && stdTyIsMoveOnlyRaii sym dstTy then
    if src.expr matches .ternary _ _ _ then
      throw "ternary '?:' on move-only optional/expected is unsupported (use an if/else statement)"
    if src.isLVal then
      throw s!"{ctxDesc}: cannot copy move-only '{ppQualType dstTy}' (use std::move(...))"
    else if src.ty.stripRef.isConst then
      throw s!"{ctxDesc}: cannot move from const '{ppQualType dstTy}'"

private def resolveStdUnwrap (sym : SymbolTable) (isOpt isChecked : Bool)
    (valTy : QualType) (errTy? : Option QualType) (recv : TypedExpr) : Except String CppExpr := do
  let recvIsMove := recv.expr matches .stdMove _
  let isMoveOnlyP := isMoveOnlyPayloadTy sym valTy
  let mkTake : CppExpr :=
    if isOpt then
      .stdCall (if isChecked then "__cpp_opt_take_chk" else "__cpp_opt_take") [valTy] [recv.expr]
    else
      .stdCall (if isChecked then "__cpp_exp_take_chk" else "__cpp_exp_take")
        [valTy, errTy?.getD (QualType.plain .void)] [recv.expr]
  let mkBorrow : CppExpr :=
    if isOpt then
      .stdCall (if isChecked then "__cpp_opt_val" else "__cpp_opt_unchk") [valTy] [recv.expr]
    else
      .stdCall (if isChecked then "__cpp_exp_val" else "__cpp_exp_unchk")
        [valTy, errTy?.getD (QualType.plain .void)] [recv.expr]
  if recvIsMove then
    pure mkTake
  else if isMoveOnlyP then
    if recv.isLVal then
      throw (s!"cannot copy move-only payload '{ppQualType valTy}' out of lvalue " ++
        "optional/expected (use std::move(x).value() or TRY(...))")
    else
      pure mkTake
  else
    pure mkBorrow

private def hasArrowOperatorInHierarchy (sym : SymbolTable) (clsNm : String) : Bool :=
  match sym.classes.get? clsNm with
  | some ci =>
    (clsNm :: ci.ancestors).any fun anc =>
      (sym.classes.get? anc).any fun aci => aci.operators.any (·.1 == .arrow)
  | none => false

private partial def resolveArrowOpChain? (ctx : CheckCtx) (tb : TypedExpr)
    (fuel : Nat := 8) : Except String (Option TypedExpr) := do
  if tb.ty.stripRef.ty matches .ptr _ then
    return none
  let some cls0 := classNameOfType? ctx.sym tb.ty | return none
  if !hasArrowOperatorInHierarchy ctx.sym cls0 then
    return none
  let rec go (cur : TypedExpr) (step rem : Nat) : Except String TypedExpr := do
    if rem == 0 then
      throw "operator-> chaining exceeded maximum depth (8); possible cycle"
    let arg := if step == 0 then cur else { cur with isLVal := true }
    let some res ← resolveUserOperator? ctx .arrow "->" [arg]
      | throw s!"no matching operator-> for '{ppQualType cur.ty}'"
    match res.ty.stripRef.ty with
    | .ptr _ => pure res
    | _ =>
      if let some nextCls := classNameOfType? ctx.sym res.ty then
        if hasArrowOperatorInHierarchy ctx.sym nextCls then
          return ← go res (step + 1) (rem - 1)
      throw (s!"operator-> on '{ppQualType cur.ty}' returned non-pointer type " ++
        s!"'{ppQualType res.ty}'")
  some <$> go tb 0 fuel

private def resolveStdMethodCall? (ctx : CheckCtx) (recv0 : TypedExpr) (meth : String)
    (isArrow : Bool) (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  let recv : TypedExpr ←
    if isArrow then
      match recv0.ty.stripRef.ty with
      | .ptr inner =>
        if isStdTemplateCppTy inner.ty then
          pure {
            expr := .unary .deref recv0.expr, ty := inner
            isLVal := true, isMemBacked := true
          }
        else return none
      | _ => return none
    else
      if isStdSroaQualTy recv0.ty then pure recv0
      else return none
  let some tmplQt := stdTemplateOfQual? recv.ty | return none
  let _ ← sroaComponents ctx.sym tmplQt
  match tmplQt.ty with
  | .optional elem =>
    match meth, targs with
    | "has_value", [] =>
      pure (some { expr := .stdCall "__cpp_sroa_flag" [] [recv.expr], ty := QualType.plain .bool })
    | "value", [] =>
      let e' ← resolveStdUnwrap ctx.sym true true elem none recv
      pure (some { expr := e', ty := { elem with isConst := false } })
    | "value_unchecked", [] =>
      let e' ← resolveStdUnwrap ctx.sym true false elem none recv
      pure (some { expr := e', ty := { elem with isConst := false } })
    | "value_or", [d] =>
      let de ← checkStdOrBaseCompat ctx.sym { elem with isConst := false } d "optional::value_or"
      checkStdMoveCopyInit ctx.sym { elem with isConst := false } d "optional::value_or"
      if isMoveOnlyPayloadTy ctx.sym elem && recv.isLVal && !(recv.expr matches .stdMove _) then
        throw (s!"cannot copy move-only payload '{ppQualType elem}' in optional::value_or " ++
          "on lvalue (use std::move(...))")
      pure (some {
        expr := .stdCall "__cpp_opt_valor" [elem] [recv.expr, de]
        ty := { elem with isConst := false }
      })
    | _, _ =>
      throw s!"unknown or wrong-arity method 'optional<{ppQualType elem}>::{meth}'"
  | .expected okTy errTy =>
    match meth, targs with
    | "is_ok", [] | "has_value", [] =>
      pure (some { expr := .stdCall "__cpp_sroa_flag" [] [recv.expr], ty := QualType.plain .bool })
    | "is_err", [] =>
      pure (some {
        expr := .unary .lognot (.stdCall "__cpp_sroa_flag" [] [recv.expr])
        ty := QualType.plain .bool
      })
    | "value", [] =>
      if okTy.ty == .void then
        pure (some {
          expr := .stdCall "__cpp_exp_val" [okTy, errTy] [recv.expr]
          ty := QualType.plain .void
        })
      else
        let e' ← resolveStdUnwrap ctx.sym false true okTy (some errTy) recv
        pure (some { expr := e', ty := { okTy with isConst := false } })
    | "value_unchecked", [] =>
      if okTy.ty == .void then
        pure (some {
          expr := .stdCall "__cpp_exp_unchk" [okTy, errTy] [recv.expr]
          ty := QualType.plain .void
        })
      else
        let e' ← resolveStdUnwrap ctx.sym false false okTy (some errTy) recv
        pure (some { expr := e', ty := { okTy with isConst := false } })
    | "error", [] =>
      pure (some {
        expr := .stdCall "__cpp_exp_err" [okTy, errTy] [recv.expr]
        ty := { errTy with isConst := false }
      })
    | "error_unchecked", [] =>
      pure (some {
        expr := .stdCall "__cpp_exp_err_unchk" [okTy, errTy] [recv.expr]
        ty := { errTy with isConst := false }
      })
    | "value_or", [d] =>
      if okTy.ty == .void then
        throw "expected<void, E>::value_or is invalid on void expected"
      let de ← checkStdOrBaseCompat ctx.sym { okTy with isConst := false } d "expected::value_or"
      checkStdMoveCopyInit ctx.sym { okTy with isConst := false } d "expected::value_or"
      if isMoveOnlyPayloadTy ctx.sym okTy && recv.isLVal && !(recv.expr matches .stdMove _) then
        throw (s!"cannot copy move-only payload '{ppQualType okTy}' in expected::value_or " ++
          "on lvalue (use std::move(...))")
      pure (some {
        expr := .stdCall "__cpp_exp_valor" [okTy, errTy] [recv.expr, de]
        ty := { okTy with isConst := false }
      })
    | _, _ =>
      throw (s!"unknown or wrong-arity method " ++
        s!"'expected<{ppQualType okTy}, {ppQualType errTy}>::{meth}'")
  | .span elem =>
    match meth, targs with
    | "data", [] =>
      pure (some {
        expr := .stdCall "__cpp_span_data" [elem] [recv.expr]
        ty := QualType.plain (.ptr elem)
      })
    | "size", [] =>
      pure (some {
        expr := .stdCall "__cpp_span_size" [elem] [recv.expr]
        ty := QualType.plain CppType.u64
      })
    | "empty", [] =>
      pure (some {
        expr := .stdCall "__cpp_span_empty" [elem] [recv.expr]
        ty := QualType.plain .bool
      })
    | "at", [idx] =>
      let it := unwrapUnscopedEnumTy ctx.sym idx.ty.stripRef.ty
      if !isIntOnlyTy it then
        throw s!"span::at index must be an integer type, got '{ppQualType idx.ty}'"
      pure (some {
        expr := .stdCall "__cpp_span_at" [elem] [recv.expr, idx.expr]
        ty := elem, isLVal := true, isMemBacked := true
      })
    | "subspan", [off] =>
      let ot := unwrapUnscopedEnumTy ctx.sym off.ty.stripRef.ty
      if !isIntOnlyTy ot then
        throw s!"span::subspan offset must be an integer type, got '{ppQualType off.ty}'"
      let u64t := QualType.plain CppType.u64
      pure (some {
        expr := .stdCall "__cpp_span_sub" [elem] [recv.expr, .cast u64t off.expr]
        ty := QualType.plain (.span elem)
      })
    | "subspan", [off, cnt] =>
      let ot := unwrapUnscopedEnumTy ctx.sym off.ty.stripRef.ty
      let ct := unwrapUnscopedEnumTy ctx.sym cnt.ty.stripRef.ty
      if !isIntOnlyTy ot || !isIntOnlyTy ct then
        throw "span::subspan(offset, count) requires integer arguments"
      let u64t := QualType.plain CppType.u64
      pure (some {
        expr := .stdCall "__cpp_span_sub" [elem]
          [recv.expr, .cast u64t off.expr, .cast u64t cnt.expr]
        ty := QualType.plain (.span elem)
      })
    | _, _ =>
      throw s!"unknown or wrong-arity method 'span<{ppQualType elem}>::{meth}'"
  | _ => pure none

/-! ## `std::` Utilities & Builtin Special Expressions -/

private def resolveStdUtilityExpr (ctx : CheckCtx) (chk : CheckExprFn)
    (fn : String) (tyArgs : List QualType) (args : List CppExpr) :
    Except String TypedExpr := do
  match fn with
  | "min" | "max" =>
    if tyArgs.length > 1 then
      throw s!"std::{fn} accepts at most 1 template type argument"
    let [aRaw, bRaw] := args
      | throw s!"std::{fn} expects exactly 2 arguments, got {args.length}"
    let ta ← chk ctx aRaw
    let tb ← chk ctx bRaw
    let valTy : QualType ← match tyArgs with
      | [explicitTy] =>
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings explicitTy
        pure { rty with isConst := false }
      | [] =>
        let aBase := ta.ty.stripRef
        let bBase := tb.ty.stripRef
        if !canonTypeEq ctx.sym aBase.ty bBase.ty then
          throw (s!"std::{fn} requires matching argument types (got '{ppQualType ta.ty}' " ++
            s!"and '{ppQualType tb.ty}'; pass explicit std::{fn}<T>(...))")
        pure { aBase with isConst := false }
      | _ => unreachable!
    if isStdSroaQualTy valTy then
      throw s!"std::{fn} does not support SROA template value '{ppQualType valTy}'"
    let aE ← checkStdOrBaseCompat ctx.sym valTy ta s!"std::{fn} first argument"
    let bE ← checkStdOrBaseCompat ctx.sym valTy tb s!"std::{fn} second argument"
    let pA : TypedExpr := { expr := .var "a", ty := valTy, isLVal := true }
    let pB : TypedExpr := { expr := .var "b", ty := valTy, isLVal := true }
    let cmpBody ←
      if fn == "min" then resolveComparisonExpr ctx true pB pA
      else resolveComparisonExpr ctx true pA pB
    let tag := if fn == "min" then "__cpp_min" else "__cpp_max"
    pure { expr := .stdCall tag [valTy] [aE, bE, cmpBody], ty := valTy }
  | "clamp" =>
    if tyArgs.length > 1 then
      throw "std::clamp accepts at most 1 template type argument"
    let [vRaw, loRaw, hiRaw] := args
      | throw s!"std::clamp expects exactly 3 arguments, got {args.length}"
    let tv ← chk ctx vRaw
    let tlo ← chk ctx loRaw
    let thi ← chk ctx hiRaw
    let valTy : QualType ← match tyArgs with
      | [explicitTy] =>
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings explicitTy
        pure { rty with isConst := false }
      | [] =>
        let vBase := tv.ty.stripRef
        if !canonTypeEq ctx.sym vBase.ty tlo.ty.stripRef.ty ||
           !canonTypeEq ctx.sym vBase.ty thi.ty.stripRef.ty then
          throw "std::clamp requires all 3 arguments to have matching types"
        pure { vBase with isConst := false }
      | _ => unreachable!
    let vE ← checkStdOrBaseCompat ctx.sym valTy tv "std::clamp value"
    let loE ← checkStdOrBaseCompat ctx.sym valTy tlo "std::clamp lo"
    let hiE ← checkStdOrBaseCompat ctx.sym valTy thi "std::clamp hi"
    let pV : TypedExpr := { expr := .var "v", ty := valTy, isLVal := true }
    let pLo : TypedExpr := { expr := .var "lo", ty := valTy, isLVal := true }
    let pHi : TypedExpr := { expr := .var "hi", ty := valTy, isLVal := true }
    let ltVLo ← resolveComparisonExpr ctx true pV pLo
    let ltHiV ← resolveComparisonExpr ctx true pHi pV
    pure { expr := .stdCall "__cpp_clamp" [valTy] [vE, loE, hiE, ltVLo, ltHiV], ty := valTy }
  | "find" =>
    let [rngRaw, valRaw] := args
      | throw s!"std::find expects exactly 2 arguments (range, value), got {args.length}"
    let trng ← chk ctx rngRaw
    let tval ← chk ctx valRaw
    let (spExpr, elemTy) ← match trng.ty.stripRef.ty with
      | .span elem => pure (trng.expr, elem)
      | .array _ (some n) =>
        if !trng.isMemBacked then
          throw "std::find requires memory-backed array or span<T>"
        let some (effElem, _) := arrayElemQualWithConst trng.ty | unreachable!
        pure (.spanMake (some effElem) trng.expr (.intLit (Int.ofNat n) .ull true), effElem)
      | _ =>
        throw s!"std::find first argument must be span<T> or T[N], got '{ppQualType trng.ty}'"
    let baseElem := { elemTy with isConst := false }
    let constSpanExpr :=
      if elemTy.isConst then spExpr
      else
        .spanMake (some { elemTy with isConst := true })
          (.stdCall "__cpp_span_data" [elemTy] [spExpr])
          (.stdCall "__cpp_span_size" [elemTy] [spExpr])
    let tvalBase := tval.ty.stripRef
    checkCopyableStdValueTy ctx.sym "std::find" tvalBase
    -- Choose parameter ABI for target: value for scalar/<=8B, `const T &` for >8B struct
    let targetIsBigStruct :=
      match classNameOfType? ctx.sym tvalBase with
      | some cls =>
        match ctx.sym.classes.get? cls with
        | some ci =>
          !(ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8)
        | none => false
      | none => false
    let targetParamTy : QualType :=
      if targetIsBigStruct then QualType.plain (.ref { tvalBase with isConst := true })
      else { tvalBase with isConst := false }
    if isStdSroaQualTy targetParamTy then
      throw "std::find target value cannot be an SROA value template"
    let valArg ←
      if targetIsBigStruct then
        checkStdOrBaseCompat ctx.sym targetParamTy tval "std::find target"
      else pure tval.expr
    let lhsProbe : TypedExpr := {
      expr := .index (.var "__d") (.var "__i")
      ty := { baseElem with isConst := true }
      isLVal := true, isMemBacked := true
    }
    let rhsProbe : TypedExpr := {
      expr := .var "__t"
      ty := targetParamTy
      isLVal := true, isMemBacked := targetIsBigStruct
    }
    let eqBody ← resolveComparisonExpr ctx false lhsProbe rhsProbe
    pure {
      expr := .stdCall "__cpp_find" [baseElem, targetParamTy] [constSpanExpr, valArg, eqBody]
      ty := QualType.plain (.optional (QualType.plain CppType.u64))
    }
  | "swap" =>
    throw "std::swap must be used as a standalone statement 'std::swap(a, b);'"
  | "__cpp_try_chk" =>
    let [eRaw] := args | throw "internal error: __cpp_try_chk args"
    let te ← chk ctx eRaw
    match te.ty.stripRef.ty with
    | .expected _ _ => pure te
    | _ =>
      throw (s!"'TRY' operand must have type 'expected<T, E>', " ++
        s!"got '{ppQualType te.ty}'")
  | "__cpp_try_err" | "__cpp_try_err_void" =>
    let [retOk, retErr] := tyArgs | throw "internal error: __cpp_try_err tyArgs"
    let [tmpRaw] := args | throw "internal error: __cpp_try_err args"
    let ttmp ← chk ctx tmpRaw
    let (valTy, exprErr) ← match ttmp.ty.stripRef.ty with
      | .expected oT eT => pure (oT, eT)
      | _ =>
        throw (s!"'TRY' operand must have type 'expected<T, E>', " ++
          s!"got '{ppQualType ttmp.ty}'")
    if fn == "__cpp_try_err" && valTy.ty == .void then
      throw "'TRY(decl, expr)' cannot bind a value from 'expected<void, E>' (use 'TRY_VOID(expr)')"
    let rRetOk ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings retOk
    let rRetErr ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings retErr
    if !canonTypeEq ctx.sym exprErr.ty rRetErr.ty then
      throw (s!"'TRY' error type mismatch: expression has error type " ++
        s!"'{ppQualType exprErr}', but enclosing function returns error type " ++
        s!"'{ppQualType rRetErr}'")
    let _ ← sroaComponents ctx.sym (QualType.plain (.expected rRetOk rRetErr))
    let errVal := CppExpr.stdCall "__cpp_exp_err_unchk" [valTy, exprErr] [ttmp.expr]
    pure {
      expr := .expErr (some rRetOk) (some rRetErr) errVal
      ty := QualType.plain (.expected rRetOk rRetErr)
    }
  | "__cpp_try_take" =>
    let [tmpRaw] := args | throw "internal error: __cpp_try_take args"
    let ttmp ← chk ctx tmpRaw
    let (valTy, exprErr) ← match ttmp.ty.stripRef.ty with
      | .expected oT eT => pure (oT, eT)
      | _ =>
        throw (s!"'TRY' operand must have type 'expected<T, E>', " ++
          s!"got '{ppQualType ttmp.ty}'")
    if valTy.ty == .void then
      throw "'TRY(decl, expr)' cannot bind a value from 'expected<void, E>' (use 'TRY_VOID(expr)')"
    pure {
      expr := .stdCall "__cpp_exp_take" [valTy, exprErr] [ttmp.expr]
      ty := { valTy with isConst := false }
    }
  | "__cpp_to_span" =>
    let [rngRaw] := args | throw "internal error: __cpp_to_span args"
    let trng ← chk ctx rngRaw
    match trng.ty.stripRef.ty with
    | .span elem =>
      let _ ← sroaComponents ctx.sym (QualType.plain (.span elem))
      pure { expr := trng.expr, ty := QualType.plain (.span elem) }
    | .array _ (some n) =>
      let some (effElem, _) := arrayElemQualWithConst trng.ty | unreachable!
      let _ ← sroaComponents ctx.sym (QualType.plain (.span effElem))
      pure {
        expr := .spanMake (some effElem) trng.expr (.intLit (Int.ofNat n) .ull true)
        ty := QualType.plain (.span effElem)
      }
    | _ =>
      throw (s!"range-based 'for' requires 'span<T>' or fixed-size array 'T[N]', " ++
        s!"got '{ppQualType trng.ty}'")
  | "__cpp_swap_lhs" =>
    let [aRaw, bRaw] := args | throw "internal error: __cpp_swap_lhs args"
    let ta ← chk ctx aRaw
    let tb ← chk ctx bRaw
    if !ta.isLVal || !tb.isLVal then
      throw "std::swap arguments must be assignable lvalues"
    let aBase := ta.ty.stripRef
    let bBase := tb.ty.stripRef
    if !canonTypeEq ctx.sym aBase.ty bBase.ty then
      throw (s!"std::swap requires identical operand types, got '{ppQualType ta.ty}' " ++
        s!"and '{ppQualType tb.ty}'")
    if let [explicitTy] := tyArgs then
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings explicitTy
      if !canonTypeEq ctx.sym rty.ty aBase.ty then
        throw s!"std::swap<{ppQualType rty}> does not match operand type '{ppQualType ta.ty}'"
    pure {
      expr := ta.expr, ty := { aBase with isConst := false }
      isLVal := true, isMemBacked := ta.isMemBacked
    }
  | "__cpp_placement_move" =>
    let [elemTyRaw] := tyArgs | throw "internal error: __cpp_placement_move tyArgs"
    let [dstRaw, srcRaw] := args | throw "internal error: __cpp_placement_move args"
    let rElem ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings elemTyRaw
    let tdst ← chk ctx dstRaw
    if !tdst.isLVal then throw "internal error: __cpp_placement_move target must be lvalue"
    let tsrc ← chk ctx srcRaw
    pure {
      expr := .stdCall "__cpp_placement_move" [rElem] [tdst.expr, tsrc.expr]
      ty := QualType.plain .void
    }
  | _ =>
    throw s!"unknown std utility 'std::{fn}'"

private def resolveStdCtorExpr? (ctx : CheckCtx) (chk : CheckExprFn) (rawTy : QualType)
    (args : List CppExpr) : Except String (Option TypedExpr) := do
  let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawTy
  match rty.ty with
  | .optional elem =>
    let _ ← sroaComponents ctx.sym rty
    match args with
    | [] => pure (some { expr := .optNone (some elem), ty := { rty with isConst := false } })
    | [vRaw] =>
      let tv ← chk ctx vRaw
      let ve ← checkStdOrBaseCompat ctx.sym { elem with isConst := false } tv "optional<T>(v)"
      checkStdMoveCopyInit ctx.sym { elem with isConst := false } tv "optional<T>(v)"
      pure (some { expr := .optSome (some elem) ve, ty := { rty with isConst := false } })
    | _ => throw "optional<T>(...) constructor accepts 0 or 1 argument"
  | .span elem =>
    let _ ← sroaComponents ctx.sym rty
    match args with
    | [arrRaw] =>
      let ta ← chk ctx arrRaw
      match ta.ty.stripRef.ty with
      | .span srcElem =>
        let se ← checkStdOrBaseCompat ctx.sym { rty with isConst := false } ta "span<T>(other)"
        let _ := srcElem
        pure (some { expr := se, ty := { rty with isConst := false } })
      | .array _ (some n) =>
        let some (effElem, _) := arrayElemQualWithConst ta.ty | unreachable!
        let taEff :=
          { ta with ty := { ty := .array effElem (some n), isConst := effElem.isConst } }
        let ptrTy := QualType.plain (.ptr elem)
        let _ ← checkStdOrBaseCompat ctx.sym ptrTy taEff "span<T>(array)"
        pure (some {
          expr := .spanMake (some elem) ta.expr (.intLit (Int.ofNat n) .ull true)
          ty := { rty with isConst := false }
        })
      | _ => throw "1-argument span<T>(...) requires fixed-size array T[N] or compatible span"
    | [pRaw, nRaw] =>
      let tp ← chk ctx pRaw
      let tn ← chk ctx nRaw
      let ptrTy := QualType.plain (.ptr elem)
      let pe ← checkStdOrBaseCompat ctx.sym ptrTy tp "span<T> pointer"
      let ne ← checkStdOrBaseCompat ctx.sym (QualType.plain CppType.u64) tn "span<T> size"
      pure (some {
        expr := .spanMake (some elem) pe ne
        ty := { rty with isConst := false }
      })
    | _ => throw "span<T>(...) constructor accepts 1 (array) or 2 (ptr, len) arguments"
  | _ => pure none

/-! ## Statement Hook for Std Value Templates & Indexed Assignment -/

private def resolveStdSpecialStmt? (hooks : ResolveHooks) (ctx : CheckCtx)
    (chk : CheckExprFn) (s : CppStmt) :
    Except String (Option (CppStmt × List LocalVarInfo)) := do
  match s with
  | .ctorDecl ty nm args =>
    if let some te ← resolveStdCtorExpr? ctx chk ty args then
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := false }
      return some (.decl rty nm (.expr te.expr), [lv])
    pure none
  | .autoDecl declTy nm init =>
    let ti ← chk ctx init
    if isNulloptExpr ti.expr || isNulloptTy ti.ty then
      throw "cannot deduce 'auto' from 'std::nullopt': specify explicit 'optional<T>'"
    if isStdSroaQualTy ti.ty then
      let base := ti.ty.stripRef
      let deduced ← match declTy.ty with
        | .auto => pure { ty := base.ty, isConst := declTy.isConst }
        | .ref inner =>
          if inner.ty == .auto then
            let c := inner.isConst || base.isConst
            if !c then
              throw ("cannot bind non-const 'auto &' to SROA value template " ++
                s!"'{ppQualType base}' (use 'auto' or 'const auto &')")
            pure (QualType.plain (.ref { ty := base.ty, isConst := true }))
          else throw s!"unsupported auto reference pattern {ppQualType declTy}"
        | .ptr _ =>
          throw s!"cannot deduce 'auto *' from non-pointer '{ppQualType base}'"
        | _ => pure declTy
      let _ ← sroaComponents ctx.sym deduced
      checkStdMoveCopyInit ctx.sym deduced ti s!"initialization of '{nm}'"
      let lv : LocalVarInfo := { name := nm, ty := deduced, isLVal := true, isMemBacked := false }
      return some (.decl deduced nm (.expr ti.expr), [lv])
    pure none
  | .decl ty nm init =>
    let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
    validateStdTypesInQual ctx.sym rty
    if isStdSroaQualTy rty then
      let _ ← sroaComponents ctx.sym rty
      let initE ← match init with
        | .zeroInit =>
          if rty.isRef then throw s!"reference variable '{nm}' must be initialized"
          match rty.ty with
          | .optional elem => pure (.optNone (some elem))
          | .span elem => pure (.spanMake (some elem) .nullptr (.intLit 0 .ull true))
          | .expected _ _ =>
            throw (s!"expected<T, E> variable '{nm}' requires an explicit " ++
              "ok(...)/err(...) initializer")
          | _ => throw s!"unsupported zero-init for '{nm}'"
        | .expr e =>
          let te ← chk ctx e
          let ce ← checkStdOrBaseCompat ctx.sym rty te s!"initialization of '{nm}'"
          checkStdMoveCopyInit ctx.sym rty te s!"initialization of '{nm}'"
          pure ce
        | .ctorArgs args =>
          match ← resolveStdCtorExpr? ctx chk rty args with
          | some te => pure te.expr
          | none => throw s!"invalid constructor arguments for '{nm}'"
      let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := false }
      return some (.decl rty nm (.expr initE), [lv])
    pure none
  | .assign (.var nm) op? rhs =>
    if let some loc := ctx.lookupLocal nm then
      if isStdSroaQualTy loc.ty then
        ctx.checkNotFrozenVar nm
        if loc.ty.isConst || (loc.ty.isRef && loc.ty.stripRef.isConst) then
          throw s!"cannot modify const variable '{nm}'"
        if op?.isSome then
          throw s!"compound assignment is unsupported on '{ppQualType loc.ty}'"
        let tr ← chk ctx rhs
        let re ← checkStdOrBaseCompat ctx.sym loc.ty tr s!"assignment to '{nm}'"
        checkStdMoveCopyInit ctx.sym loc.ty tr s!"assignment to '{nm}'"
        return some (.assign (.var nm) none re, [])
    pure none
  | .assign (.index arr idx) op? rhs =>
    let ta ← chk ctx arr
    let ti ← chk ctx idx
    -- `sp[i] = rhs` / `sp[i] += rhs` on mutable `span<T>`
    if let .span elem := ta.ty.stripRef.ty then
      if elem.isConst then
        throw s!"cannot write to element of read-only 'span<{ppQualType elem}>'"
      let it := unwrapUnscopedEnumTy ctx.sym ti.ty.stripRef.ty
      if !isIntOnlyTy it then
        throw s!"span subscript index must be an integer type, got '{ppQualType ti.ty}'"
      let tr ← chk ctx rhs
      checkValueAssignMoveCopy ctx.sym elem op? tr "span element assignment"
      let re ← checkStdOrBaseCompat ctx.sym elem tr "span element assignment"
      let dataPtr := CppExpr.stdCall "__cpp_span_data" [elem] [ta.expr]
      return some (.assign (.index dataPtr ti.expr) op? re, [])
    -- `obj[i] = rhs` via reference-returning `Class::operator[]`
    if (classNameOfType? ctx.sym ta.ty).isSome then
      if let some idxCall ← resolveUserOperator? ctx .index "[]" [ta, ti] then
        match idxCall.ty.ty with
        | .ref elem =>
          if elem.isConst then
            throw "cannot write through const reference returned by 'operator[]'"
          let tr ← chk ctx rhs
          checkValueAssignMoveCopy ctx.sym elem op? tr "operator[] assignment"
          let re ← checkStdOrBaseCompat ctx.sym elem tr "operator[] assignment"
          return some (.assign (.deref (.unary .addrOf idxCall.expr)) op? re, [])
        | _ =>
          throw "cannot assign to non-reference value returned by 'operator[]'"
    pure none
  | .incDec (.index arr idx) isInc =>
    let ta ← chk ctx arr
    let ti ← chk ctx idx
    if let .span elem := ta.ty.stripRef.ty then
      if elem.isConst then
        throw s!"cannot modify element of read-only 'span<{ppQualType elem}>'"
      let it := unwrapUnscopedEnumTy ctx.sym ti.ty.stripRef.ty
      if !isIntOnlyTy it then
        throw s!"span subscript index must be an integer type, got '{ppQualType ti.ty}'"
      let dataPtr := CppExpr.stdCall "__cpp_span_data" [elem] [ta.expr]
      return some (.incDec (.index dataPtr ti.expr) isInc, [])
    if (classNameOfType? ctx.sym ta.ty).isSome then
      if let some idxCall ← resolveUserOperator? ctx .index "[]" [ta, ti] then
        match idxCall.ty.ty with
        | .ref elem =>
          if elem.isConst then
            throw "cannot modify const reference returned by 'operator[]'"
          return some (.incDec (.deref (.unary .addrOf idxCall.expr)) isInc, [])
        | _ => throw "cannot increment/decrement non-reference 'operator[]' result"
    pure none
  | .assign (.deref base) op? rhs =>
    let tb ← chk ctx base
    if (classNameOfType? ctx.sym tb.ty).isSome then
      if let some derefCall ← resolveUserOperator? ctx .unaryDeref "*" [tb] then
        match derefCall.ty.ty with
        | .ref elem =>
          if elem.isConst then
            throw "cannot write through const reference returned by 'operator*'"
          let tr ← chk ctx rhs
          checkValueAssignMoveCopy ctx.sym elem op? tr "operator* assignment"
          let re ← checkStdOrBaseCompat ctx.sym elem tr "operator* assignment"
          return some (.assign (.deref (.unary .addrOf derefCall.expr)) op? re, [])
        | _ =>
          throw "cannot assign to non-reference value returned by 'operator*'"
    pure none
  | .incDec (.deref base) isInc =>
    let tb ← chk ctx base
    if (classNameOfType? ctx.sym tb.ty).isSome then
      if let some derefCall ← resolveUserOperator? ctx .unaryDeref "*" [tb] then
        match derefCall.ty.ty with
        | .ref elem =>
          if elem.isConst then
            throw "cannot modify const reference returned by 'operator*'"
          return some (.incDec (.deref (.unary .addrOf derefCall.expr)) isInc, [])
        | _ => throw "cannot increment/decrement non-reference 'operator*' result"
    pure none
  | .assign (.dot baseLV fld) op? rhs =>
    match checkLValMutable hooks ctx (.dot baseLV fld) with
    | .ok (lv', lvTy) =>
      if isStdSroaQualTy lvTy then
        if op?.isSome then
          throw s!"compound assignment is unsupported on '{ppQualType lvTy}'"
        let tr ← chk ctx rhs
        let re ← checkStdOrBaseCompat ctx.sym lvTy tr s!"assignment to '{fld}'"
        return some (.assign lv' none re, [])
      pure none
    | .error _ => pure none
  | .assign (.arrow ptrE fld) op? rhs =>
    match checkLValMutable hooks ctx (.arrow ptrE fld) with
    | .ok (lv', lvTy) =>
      if isStdSroaQualTy lvTy then
        if op?.isSome then
          throw s!"compound assignment is unsupported on '{ppQualType lvTy}'"
        let tr ← chk ctx rhs
        let re ← checkStdOrBaseCompat ctx.sym lvTy tr s!"assignment to '{fld}'"
        return some (.assign lv' none re, [])
      pure none
    | .error _ => pure none
  | .retStmt [v] =>
    if isStdSroaQualTy ctx.retTy then
      let _ ← sroaComponents ctx.sym ctx.retTy
      let tv ← chk ctx v
      let ve ← checkStdOrBaseCompat ctx.sym ctx.retTy tv "return value"
      if stdTyNeedsRaiiDtor ctx.sym ctx.retTy then
        if tv.isLVal then
          if let .var nm := tv.expr then
            if let some loc := ctx.lookupLocal nm then
              if !loc.ty.isRef && !loc.ty.isConst && !loc.ty.stripRef.isConst &&
                 canonTypeEq ctx.sym ctx.retTy.ty loc.ty.stripRef.ty then
                return some (.retStmt [.stdMove (.var nm)], [])
        checkStdMoveCopyInit ctx.sym ctx.retTy tv "return value"
      return some (.retStmt [ve], [])
    pure none
  | _ => pure none

/-! ## Public `overloadHooks : ResolveHooks` -/

/-- Build `overloadHooks`, optionally forwarding recursive default-argument checking through
`extra` hooks (used by PR-CPP-4 when composing with `ClassRaii.classHooks`). -/
partial def mkOverloadHooks (extra : ResolveHooks := {}) : ResolveHooks := {
  resolveUnqualIdent := fun ctx nm => do
    if ctx.enclosingClass.isNone then
      if let some (clsNm, selfIsConst) := activeEnclosingClass? ctx then
        if let some ci := ctx.sym.classes.get? clsNm then
          if let some fi := ci.fields.find? (·.name == nm) then
            let selfLv := (ctx.lookupLocal "__cpp_self").get!
            let fty := if fi.isMutable then fi.ty else qualTypePropagateConst selfIsConst fi.ty
            return some {
              expr := .field (.var "__cpp_self") nm
              ty := fty, isLVal := true, isMemBacked := selfLv.isMemBacked
            }
          if let some (cty, val) := ci.consts.get? nm then
            return some { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
    pure none

  checkFieldAccess := fun ctx tb fld isArrow => do
    if isArrow && !(tb.ty.stripRef.ty matches .ptr _) then
      if let some ptrTe ← resolveArrowOpChain? ctx tb then
        if let .ptr inner := ptrTe.ty.stripRef.ty then
          let encCls := (activeEnclosingClass? ctx).map (·.1)
          let (fi, depth) ← lookupClassFieldChain ctx.sym encCls inner.ty fld
          let fty := if fi.isMutable then fi.ty else qualTypePropagateConst inner.isConst fi.ty
          return some {
            expr := projectBaseExpr ptrTe.expr depth fld true
            ty := fty, isLVal := true, isMemBacked := true
          }
    if ctx.enclosingClass.isNone then
      if let some (activeCls, _) := activeEnclosingClass? ctx then
        let aggQt? : Option (QualType × Bool) :=
          if isArrow then
            match tb.ty.stripRef.ty with
            | .ptr inner => some (inner, true)
            | _ => none
          else
            let bVal := tb.ty.stripRef
            let isMem := tb.isMemBacked ||
              (tb.ty.isRef && refAbiOf ctx.sym bVal.isConst false bVal.ty == .memPtr)
            some (bVal, isMem)
        if let some (aggQt, isMem) := aggQt? then
          if classNameOfType? ctx.sym aggQt == some activeCls then
            if let some ci := ctx.sym.classes.get? activeCls then
              if let some fi := ci.fields.find? (·.name == fld) then
                let fty :=
                  if fi.isMutable then fi.ty else qualTypePropagateConst aggQt.isConst fi.ty
                let e' := if isArrow then CppExpr.arrow tb.expr fld else .field tb.expr fld
                return some {
                  expr := e', ty := fty
                  isLVal := isArrow || tb.isLVal, isMemBacked := isMem
                }
    pure none

  resolveCall := fun ctx fnPath isG targs => do
    if !isG && fnPath.length == 1 && (fnPath.head!.startsWith "c0_") then
      return none
    let some stem ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings fnPath isG
      | return none
    if ctx.sym.constTables.contains stem then
      throw s!"'{String.intercalate "::" fnPath}' is a constant table, not a function"
    let cands :=
      match ctx.sym.fnOverloads.get? stem with
      | some ovs => ovs
      | none =>
        match ctx.sym.fnByMangled.get? stem with
        | some fi => [fi]
        | none => []
    if cands.isEmpty then
      return none
    let callLbl := String.intercalate "::" fnPath
    let winner ← pickOverloadWinner ctx.sym callLbl cands targs
    let chkFn : CheckExprFn := checkExpr (extra.compose (mkOverloadHooks extra))
    some <$> buildResolvedCallExpr ctx chkFn winner targs

  resolveMethodCall := fun ctx recv meth isArrow targs => do
    if let some v ← resolveStdMethodCall? ctx recv meth isArrow targs then
      return some v
    if isArrow && !(recv.ty.stripRef.ty matches .ptr _) then
      if let some ptrTe ← resolveArrowOpChain? ctx recv then
        return ← (extra.compose (mkOverloadHooks extra)).resolveMethodCall ctx ptrTe meth true targs
    pure none

  resolveBinaryOp := fun ctx op tl tr => do
    -- `opt == std::nullopt`, `opt != std::nullopt` (both operand orders)
    let lBase := tl.ty.stripRef
    let rBase := tr.ty.stripRef
    if op == .eq || op == .ne then
      if (lBase.ty matches .optional _) && (isNulloptExpr tr.expr || isNulloptTy rBase) then
        if isNulloptTy lBase then
          return some { expr := .boolLit (op == .eq), ty := QualType.plain .bool }
        let hasV := CppExpr.stdCall "__cpp_sroa_flag" [] [tl.expr]
        let res := if op == .eq then CppExpr.unary .lognot hasV else hasV
        return some { expr := res, ty := QualType.plain .bool }
      if (rBase.ty matches .optional _) && (isNulloptExpr tl.expr || isNulloptTy lBase) then
        let hasV := CppExpr.stdCall "__cpp_sroa_flag" [] [tr.expr]
        let res := if op == .eq then CppExpr.unary .lognot hasV else hasV
        return some { expr := res, ty := QualType.plain .bool }
      -- `optional<T> == optional<T>` / `!=` (including nested `optional`/`expected`)
      if let (.optional _, .optional _) := (lBase.ty, rBase.ty) then
        let eqCall ← resolveOptEqExpr ctx tl tr
        let res := if op == .eq then eqCall else .unary .lognot eqCall
        return some { expr := res, ty := QualType.plain .bool }
      -- `expected<T, E> == expected<T, E>` / `!=`
      if let (.expected _ _, .expected _ _) := (lBase.ty, rBase.ty) then
        let eqCall ← resolveExpEqExpr ctx tl tr
        let res := if op == .eq then eqCall else .unary .lognot eqCall
        return some { expr := res, ty := QualType.plain .bool }
    let some ovOp := binOpToOverloadOp? op | return none
    let opStr : String := match op with
      | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
      | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
      | .bitand => "&" | .bitor => "|" | .bitxor => "^" | .shl => "<<" | .shr => ">>"
      | _ => "?"
    resolveUserOperator? ctx ovOp opStr [tl, tr]

  resolveUnaryOp := fun ctx op ts => do
    let sBase := ts.ty.stripRef
    if op == .deref then
      match sBase.ty with
      | .optional elem =>
        if isNulloptTy sBase then
          throw "cannot dereference 'std::nullopt'"
        let e' ← resolveStdUnwrap ctx.sym true false elem none ts
        return some { expr := e', ty := { elem with isConst := false } }
      | .expected okTy errTy =>
        if okTy.ty == .void then
          throw "cannot dereference 'expected<void, E>'"
        let e' ← resolveStdUnwrap ctx.sym false false okTy (some errTy) ts
        return some { expr := e', ty := { okTy with isConst := false } }
      | _ => pure ()
    let some ovOp := unaryOpToOverloadOp? op | return none
    let opStr := match op with
      | .neg => "-" | .bitnot => "~" | .lognot => "!" | .deref => "*" | _ => "?"
    -- Note: for `!x` on a class without `operator!` (e.g. only `explicit operator bool()`),
    -- return `none` so `ConstRef.lean` falls back to `resolveCondConv`!
    if op == .lognot then
      if let some clsNm := classNameOfType? ctx.sym ts.ty then
        let hasMemNot := (ctx.sym.classes.get? clsNm).any fun ci =>
          (clsNm :: ci.ancestors).any fun anc =>
            (ctx.sym.classes.get? anc).any fun aci => aci.operators.any (·.1 == .unaryLognot)
        let hasFreeNot := ctx.sym.freeOperators.any fun (op0, fi) =>
          op0 == .unaryLognot && (rankCandidate ctx.sym fi [ts]).isSome
        if !hasMemNot && !hasFreeNot then
          return none
    resolveUserOperator? ctx ovOp opStr [ts]

  resolveIndex := fun ctx ta ti => do
    match ta.ty.stripRef.ty with
    | .span elem =>
      let it := unwrapUnscopedEnumTy ctx.sym ti.ty.stripRef.ty
      if !isIntOnlyTy it then
        throw s!"span subscript index must be an integer type, got '{ppQualType ti.ty}'"
      pure (some {
        expr := .stdCall "__cpp_span_idx" [elem] [ta.expr, ti.expr]
        ty := elem, isLVal := true, isMemBacked := true
      })
    | _ =>
      resolveUserOperator? ctx .index "[]" [ta, ti]

  resolveCondConv := fun ctx te => do
    let base := te.ty.stripRef
    match base.ty with
    | .optional _ =>
      if isNulloptTy base then
        pure (some { expr := .boolLit false, ty := QualType.plain .bool })
      else
        pure (some {
          expr := .stdCall "__cpp_sroa_flag" [] [te.expr]
          ty := QualType.plain .bool
        })
    | .expected _ _ =>
      pure (some {
        expr := .stdCall "__cpp_sroa_flag" [] [te.expr]
        ty := QualType.plain .bool
      })
    | _ =>
      if let some clsNm := classNameOfType? ctx.sym te.ty then
        if let some ci := ctx.sym.classes.get? clsNm then
          let hasBoolOp := (clsNm :: ci.ancestors).any fun anc =>
            (ctx.sym.classes.get? anc).any fun aci => aci.operators.any (·.1 == .convBool)
          if hasBoolOp then
            return ← resolveUserOperator? ctx .convBool " bool" [te]
      pure none

  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .optNone none =>
      pure (some { expr := .optNone none, ty := nulloptSentinelTy })
    | .optNone (some rawElem) =>
      let elem ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawElem
      let qt := QualType.plain (.optional elem)
      let _ ← sroaComponents ctx.sym qt
      pure (some { expr := .optNone (some elem), ty := qt })
    | .optSome (some rawElem) valRaw =>
      let elem ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawElem
      let qt := QualType.plain (.optional elem)
      let _ ← sroaComponents ctx.sym qt
      let tv ← chk ctx valRaw
      let ve ← checkStdOrBaseCompat ctx.sym { elem with isConst := false } tv "optional::some"
      checkStdMoveCopyInit ctx.sym { elem with isConst := false } tv "optional::some"
      pure (some { expr := .optSome (some elem) ve, ty := qt })
    | .optSome none valRaw =>
      let tv ← chk ctx valRaw
      let elem := { tv.ty.stripRef with isConst := false }
      let qt := QualType.plain (.optional elem)
      let _ ← sroaComponents ctx.sym qt
      checkStdMoveCopyInit ctx.sym elem tv "optional::some"
      pure (some { expr := .optSome (some elem) tv.expr, ty := qt })
    | .expOk (some rawOk) (some rawErr) valRaw? =>
      let okTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawOk
      let errTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawErr
      let qt := QualType.plain (.expected okTy errTy)
      let _ ← sroaComponents ctx.sym qt
      if okTy.ty == .void then
        if valRaw?.isSome then
          throw "expected<void, E>::ok() takes 0 arguments"
        pure (some { expr := .expOk (some okTy) (some errTy) none, ty := qt })
      else
        let some valRaw := valRaw?
          | throw s!"expected<{ppQualType okTy}, {ppQualType errTy}>::ok(v) requires 1 argument"
        let tv ← chk ctx valRaw
        let ve ← checkStdOrBaseCompat ctx.sym { okTy with isConst := false } tv "expected::ok"
        checkStdMoveCopyInit ctx.sym { okTy with isConst := false } tv "expected::ok"
        pure (some { expr := .expOk (some okTy) (some errTy) (some ve), ty := qt })
    | .expErr (some rawOk) (some rawErr) errRaw =>
      let okTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawOk
      let errTy ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawErr
      let qt := QualType.plain (.expected okTy errTy)
      let _ ← sroaComponents ctx.sym qt
      let te ← chk ctx errRaw
      let ee ← checkStdOrBaseCompat ctx.sym { errTy with isConst := false } te "expected::err"
      pure (some { expr := .expErr (some okTy) (some errTy) ee, ty := qt })
    | .spanMake (some rawElem) ptrRaw lenRaw =>
      let elem ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawElem
      let qt := QualType.plain (.span elem)
      let _ ← sroaComponents ctx.sym qt
      let tp ← chk ctx ptrRaw
      let tn ← chk ctx lenRaw
      let pe ← checkStdOrBaseCompat ctx.sym (QualType.plain (.ptr elem)) tp "span<T> pointer"
      let ne ← checkStdOrBaseCompat ctx.sym (QualType.plain CppType.u64) tn "span<T> length"
      pure (some { expr := .spanMake (some elem) pe ne, ty := qt })
    | .ctorCall rawTy args =>
      resolveStdCtorExpr? ctx chk rawTy args
    | .stdCall fn tyArgs args =>
      if fn.startsWith "cpp0::" then pure none
      else some <$> resolveStdUtilityExpr ctx chk fn tyArgs args
    | _ => pure none

  resolveSpecialStmt := fun ctx chk s =>
    resolveStdSpecialStmt? (extra.compose (mkOverloadHooks extra)) ctx chk s
}

/-- `ResolveHooks` plugging PR-CPP-3 static function overloading, default arguments, value
operator overloading, `optional<T>`, `expected<T, E>`, `span<T>`, and `std::*` utilities cleanly
into `ConstRef.checkAndResolveBodies` (composes with PR-CPP-2 `classHooks` via `.compose`). -/
def overloadHooks : ResolveHooks := mkOverloadHooks {}

/-! ## PR-CPP-3 Pure End-to-End Pipeline Helpers -/

/-- Compile C++0 source with the PR-CPP-3 pipeline (Pass 0 → Pass 1 + `collectOperators` →
Pass 2 `expandSugar` → Pass 3 `checkAndResolveBodies overloadHooks` → Pass 5
`lowerStdTypesWithSym` → Pass 6 `lowerRefsAndEmitC0`). -/
def compileCpp0OverloadStd (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) : Except String TranslationUnit := do
  let unit0 ← parseCpp0 src headers
  let (unit1, sym1) ← resolveNamespacesAndCollect unit0
  let (unit1b, sym1b) ← collectOperators unit1 sym1
  let unit2 ← expandSugar sym1b unit1b
  let sym1b := populateAliasReinterpretInfo sym1b unit2
  let hooks := extraHooks.compose (mkOverloadHooks extraHooks)
  let unit3 ← checkAndResolveBodies hooks sym1b unit2
  let (unit5, sym5) ← lowerStdTypesWithSym sym1b unit3
  lowerRefsAndEmitC0 sym5 unit5

/-- Compile C++0 source with `compileCpp0OverloadStd` and emit readable C0 source code. -/
def compileCpp0OverloadStdToC0Str (src : String) (headers : Std.HashMap String String := {}) :
    Except String String :=
  desugarCpp0With (fun s h => compileCpp0OverloadStd s h) src headers

/-- Compile C++0 source with `compileCpp0OverloadStd` and lower directly to `C0.LModule`. -/
def lowerCpp0OverloadStdToLModule (src : String) (headers : Std.HashMap String String := {})
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) : Except String LModule := do
  let tu ← compileCpp0OverloadStd src headers
  lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

end LeanQbe.T.Frontend.C0.Cpp
