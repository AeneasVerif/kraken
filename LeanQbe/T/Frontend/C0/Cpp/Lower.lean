/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.ToFlat
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.ParseBase
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.Cxx17Sugar
public import LeanQbe.T.Frontend.C0.Cpp.MonoTemplates
public import LeanQbe.T.Frontend.C0.Cpp.BoringContainers
public import LeanQbe.T.Frontend.C0.Cpp.MoveSem
public import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
public import LeanQbe.T.Frontend.C0.Cpp.Obj.VTable
public import LeanQbe.T.Frontend.C0.Cpp.Obj.ObjLower
public import LeanQbe.T.Frontend.C0.Cpp.LambdaDesugar
public import LeanQbe.T.Frontend.C0.Cpp.FnPtrLower
public import LeanQbe.T.Frontend.C0.Cpp.FnEraseLower
public import LeanQbe.T.Frontend.C0.Cpp.InlineAttr
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import LeanQbe.T.Frontend.C0.Cpp.MultiTuMerge
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Full 7-Pass C++0 → C0 Lowering Pipeline (`Cpp.Lower`)

Pure (non-`meta`) composition of all C++0 Tier-1 passes into a single end-to-end compiler:
* **Pass 0 (`Lexer` + `Parser`)**: C99-compatible preprocessor (`#define`/`#if`/`#include`/
  `#pragma`), `::` scope operator, and fail-closed Tier-1 parser.
* **Pass 1 (`Mangle` + `ClassRaii` + `OverloadStd`)**:
  - `resolveNamespacesAndCollect` (namespaces, `using`, aliases, `constexpr`, `enum class`,
    `extern "C"`).
  - `collectClasses` + `resolveAndMergeClasses` (SysV LP64 layout, `.regHandle`/`.sroa`/
    `.memOnly`, out-of-line `Cls::m`/`Cls::Cls`/`Cls::~Cls`, recursive `hasSubobjDtor`).
  - `collectOperators` (overload-set validation, default args, member & free `operator@`).
* **Pass 2 (`StdTypes.expandSugar`)**: expands `TRY`, `TRY_VOID`, range-based `for`, and
  `std::swap` BEFORE Pass 3 & Pass 4 so `TRY` early exits and range-`for` loops receive full
  deterministic lexical RAII destructors!
* **Pass 3 (`ConstRef.checkAndResolveBodies` + `ClassRaii.checkClassBodies` with `fullHooks`)**:
  unites `ClassRaii.classHooks` and `OverloadStd.overloadHooks` (including std-template-aware
  method/constructor parameter resolution for `span<T> → span<const T>`, `std::nullopt`, and
  `const optional<T> &`).
* **Pass 4 (`ClassRaii.insertRaiiDtors`)**: deterministic lexical-scope RAII destructor insertion
  across all 8 control-flow exit paths.
* **Pass 5 (`ClassRaiiLower.lowerClassesAndSroa` + `StdTypes.lowerStdTypesWithSym`)**:
  transparently shields std template expressions across `lowerClassesAndSroa` so class methods,
  constructors, destructors, and SROA class locals lower into top-level `FnDecl`s first, then
  unshields and lowers all `optional`/`expected`/`span` tuples, wrapper structs, and lazy
  short-circuit-safe `static inline` helpers across both free functions and lowered class methods.
* **Pass 6 (`ConstRef.lowerRefsAndEmitC0`)**: exact two-tier reference ABI (`≤8B const T&` →
  1 register; `>8B const T&`, `T&`, and `T&` returns → `T*`) emitting a pure `C0.TranslationUnit`.
* **Multi-TU Linking (`mergeC0TranslationUnits`, `compileCpp0MultiToC0`)**: separately compiles
  multiple C++0 translation units and links them cleanly into one `C0.TranslationUnit` (deduping
  shared header types/inline helpers, dropping superseded forward declarations, rejecting
  conflicting definitions).
* **Pass 7 Bridge (`lowerCpp0ToLModule`, `compileCpp0ToTFlatFns`, `compileCpp0ToFns`)**: lowers
  directly to `C0.LModule`, `C0.TFlatFn`, and verified `Wf` `LeanQbe.T.Fn`s (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## Unified Pass-3 `fullHooks` (Classes + Overloads + Operators + Std Value Templates) -/

/-- Check whether `m`'s parameter list includes any builtin SROA template (`optional`/`expected`/
`span`) so std-aware coercions (`span<T> → span<const T>`, `std::nullopt`, `const T &`) apply. -/
private def methodHasStdParam (ps : List ParamDecl) : Bool :=
  ps.any fun p => isStdSroaQualTy p.ty

private def clsScopeUsingsFull (sym : SymbolTable) (ci : ClassInfo) : ScopeUsings :=
  (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }

/-- Std-aware candidate scoring for class methods with `optional`/`expected`/`span` parameters. -/
private def scoreStdMethodParams (sym : SymbolTable) (ci : ClassInfo) (m : MethodInfo)
    (targs : List TypedExpr) : Option Nat := Id.run do
  let params := m.params
  if targs.length > params.length then return none
  for p in params.drop targs.length do
    if p.defaultVal.isNone then return none
  let fullParams :=
    if m.isStatic then params
    else
      let useMem := methodUsesMemThis sym ci m
      let inner : QualType := { ty := .structTag [ci.canonName] false, isConst := m.isConst }
      let thisP : ParamDecl :=
        if useMem then { ty := QualType.plain (.ptr inner), name := some "c0_this" }
        else { ty := inner, name := some "c0_this" }
      thisP :: params
  let mut maxRank : Nat := 0
  for idx in [:targs.length] do
    let p := params[idx]!
    let a := targs[idx]!
    let fullIdx := if m.isStatic then idx else idx + 1
    let abi? := match p.ty.ty with
      | .ref inner =>
        some (fnParamRefAbiForSig sym m.hasMutableReinterpret m.retTy fullParams fullIdx inner)
      | _ => none
    match checkStdOrBaseCompat sym p.ty a "overload check" abi? with
    | .error _ => return none
    | .ok _ =>
      let sVal := a.ty.stripRef
      let pBase := p.ty.stripRef
      let isExact :=
        if isStdSroaQualTy p.ty then
          !(isNulloptExpr a.expr || isNulloptTy sVal) &&
          !isSpanConstQualification sym sVal.ty pBase.ty &&
          canonTypeEq sym sVal.ty pBase.ty
        else
          canonTypeEq sym sVal.ty pBase.ty &&
            (match p.ty.ty with
             | .ref inner => inner.isConst || !sVal.isConst
             | _ => true)
      let r := if isExact then 0 else 1
      if r > maxRank then maxRank := r
  return some maxRank

/-- Resolve a class method call whose candidates accept builtin `optional`/`expected`/`span`
parameters (handling `span<T> → span<const T>`, `std::nullopt`, and `const optional<T> &`). -/
private def resolveStdArgClassMethod? (chk : CheckExprFn) (ctx : CheckCtx) (recv : TypedExpr)
    (meth : String) (isArrow : Bool) (targs : List TypedExpr) :
    Except String (Option TypedExpr) := do
  let (clsCanon, recvIsConst) ←
    if isArrow then
      match recv.ty.stripRef.ty with
      | .ptr inner =>
        match classNameOfQualType? ctx.sym inner with
        | some c => pure (c, inner.isConst)
        | none => return none
      | _ => return none
    else
      let bVal := recv.ty.stripRef
      match classNameOfQualType? ctx.sym bVal with
      | some c => pure (c, bVal.isConst)
      | none => return none
  let some recvCi := ctx.sym.classes.get? clsCanon | return none
  if meth.startsWith "~" || (meth.splitOn "::").length > 1 then
    return none
  let some (declCls, declCi, cands) := lookupClassMethodsInHierarchy ctx.sym clsCanon meth
    | return none
  if !cands.any (fun m => methodHasStdParam m.params) then
    return none
  let filtered := cands.filter fun m =>
    if recvIsConst then m.isConst || m.isStatic else true
  if filtered.isEmpty then
    throw s!"cannot call non-const method '{declCls}::{meth}' on const object"
  let mut ranked : List (Nat × MethodInfo) := []
  for m in filtered do
    if let some r := scoreStdMethodParams ctx.sym declCi m targs then
      ranked := ranked ++ [(r, m)]
  if ranked.isEmpty then
    return none
  let bestRank := ranked.foldl (fun acc (r, _) => Nat.min acc r) 99
  let winners := ranked.filter (·.1 == bestRank) |>.map (·.2)
  let winner ← match winners with
    | [w] => pure w
    | [w1, w2] =>
      if !recvIsConst && w1.isConst != w2.isConst && w1.params.length == w2.params.length then
        pure (if !w1.isConst then w1 else w2)
      else
        throw s!"ambiguous call to overloaded method '{declCls}::{meth}'"
    | _ => throw s!"ambiguous call to overloaded method '{declCls}::{meth}'"
  checkMemberAccess ctx.sym ctx.enclosingClass declCls winner.access
    s!"method '{declCls}::{meth}'"
  if !isArrow && !winner.isConst && !winner.isStatic then
    if !recv.isLVal then
      throw s!"cannot call mutating method '{declCls}::{meth}' on rvalue"
    ctx.checkNotFrozenExpr recv.expr
  if isArrow && recv.expr == .thisExpr && !winner.isConst && !winner.isStatic then
    ctx.checkNotFrozenVar "this"
  let mut paddedArgs : List TypedExpr := targs
  for p in winner.params.drop targs.length do
    let some defE := p.defaultVal | throw "internal error: missing default method argument"
    let defCtx := {
      ctx with curNs := declCi.nsPath, curUsings := clsScopeUsingsFull ctx.sym declCi
    }
    let td ← chk defCtx defE
    paddedArgs := paddedArgs ++ [td]
  let mut finalExprs : List CppExpr := []
  for idx in [:winner.params.length] do
    let p := winner.params[idx]!
    let a := paddedArgs[idx]!
    let fullIdx := if winner.isStatic then idx else idx + 1
    let abi? := match p.ty.ty with
      | .ref inner => some (fnParamRefAbiAt ctx.sym winner.mangledName fullIdx inner)
      | _ => none
    let ce ← checkStdOrBaseCompat ctx.sym p.ty a s!"argument to '{declCls}::{meth}'" abi?
    if !p.ty.isAnyRef then
      checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{declCls}::{meth}'"
      classHooks.checkCopyable ctx p.ty
    finalExprs := finalExprs ++ [ce]
  if winner.isStatic then
    pure (some {
      expr := .call [winner.mangledName] true finalExprs
      ty := winner.retTy, isLVal := winner.retTy.isRef, isMemBacked := winner.retTy.isRef
    })
  else
    let isThisCtorDtor := isArrow && recv.expr == .thisExpr && ctx.inCtorOrDtor
    let canDevirt :=
      !winner.isVirtual || recvCi.isFinal || winner.isFinal || isThisCtorDtor ||
        (!isArrow && !recv.ty.isRef)
    if canDevirt then
      if winner.isPureVirtual then
        throw (s!"cannot call pure virtual method '{declCls}::{meth}' statically " ++
          "(e.g. inside constructor or destructor)")
      let projRecv : CppExpr :=
        if clsCanon == declCls || recv.expr == .thisExpr then recv.expr
        else
          match baseChainDepth ctx.sym clsCanon declCls with
          | some (d + 1) =>
            if isArrow then
              let b0 := CppExpr.arrow recv.expr "__base"
              let bk := (List.range d).foldl (fun acc _ => .field acc "__base") b0
              .unary .addrOf bk
            else
              (List.range (d + 1)).foldl (fun acc _ => .field acc "__base") recv.expr
          | _ => recv.expr
      let callExpr :=
        if isArrow then CppExpr.arrowMethodCall projRecv winner.mangledName finalExprs
        else CppExpr.methodCall projRecv winner.mangledName finalExprs
      pure (some {
        expr := callExpr, ty := winner.retTy
        isLVal := winner.retTy.isRef, isMemBacked := winner.retTy.isRef
      })
    else
      let vtag := mkVirtDispatchTag clsCanon winner.mangledName
      let callExpr :=
        if isArrow then CppExpr.arrowMethodCall recv.expr vtag finalExprs
        else CppExpr.methodCall recv.expr vtag finalExprs
      pure (some {
        expr := callExpr, ty := winner.retTy
        isLVal := winner.retTy.isRef, isMemBacked := winner.retTy.isRef
      })

/-- Build the unified Pass-3 `ResolveHooks` combining PR-CPP-2 (`classHooks`) and PR-CPP-3
(`overloadHooks`) with exact precedence:
* `resolveUnqualIdent`, `resolveCall`: `classHooks` first (class members / `Cls::m` / `Cls(...)`),
  then `overloadHooks` (`__cpp_self` in member operators / free function overload sets).
* `resolveMethodCall`: `overloadHooks` first (for `optional`/`expected`/`span`), then
  std-template-aware `classHooks` (user classes, supporting overloaded & std-typed methods).
* `resolveSpecialExpr`, `resolveSpecialStmt`: `overloadHooks` first (`optional`/`expected`/
  `span` ctors, `auto` deduction, `span[i] = ...`, `obj[i] = ...`, `std::*`), then `classHooks`
  (user class ctors, RAII uninit checks, non-SROA stack rejection).
* `resolveBinaryOp`, `resolveUnaryOp`, `resolveIndex`, `resolveCondConv`, `checkFieldAccess`:
  `overloadHooks` + `classHooks`.
* `checkCopyable`: runs BOTH hooks. -/
partial def buildFullHooks (extra0 : ResolveHooks := {}) : ResolveHooks :=
  let extra := ResolveHooks.compose objHooks extra0
  let ov := mkOverloadHooks classHooks
  let rec selfHooks : ResolveHooks := {
    resolveUnqualIdent := fun ctx nm => do
      match ← classHooks.resolveUnqualIdent ctx nm with
      | some v => pure (some v)
      | none =>
        match ← ov.resolveUnqualIdent ctx nm with
        | some v => pure (some v)
        | none => extra.resolveUnqualIdent ctx nm

    checkFieldAccess := fun ctx tb fld isArrow => do
      match ← classHooks.checkFieldAccess ctx tb fld isArrow with
      | some v => pure (some v)
      | none =>
        match ← ov.checkFieldAccess ctx tb fld isArrow with
        | some v => pure (some v)
        | none => extra.checkFieldAccess ctx tb fld isArrow

    resolveCall := fun ctx fnPath isG targs => do
      match ← classHooks.resolveCall ctx fnPath isG targs with
      | some v => pure (some v)
      | none =>
        match ← ov.resolveCall ctx fnPath isG targs with
        | some v => pure (some v)
        | none => extra.resolveCall ctx fnPath isG targs

    resolveMethodCall := fun ctx recv meth isArrow targs => do
      match ← ov.resolveMethodCall ctx recv meth isArrow targs with
      | some v => pure (some v)
      | none =>
        match ← resolveStdArgClassMethod? (checkExpr selfHooks) ctx recv meth isArrow targs with
        | some v => pure (some v)
        | none =>
          match ← classHooks.resolveMethodCall ctx recv meth isArrow targs with
          | some v => pure (some v)
          | none => extra.resolveMethodCall ctx recv meth isArrow targs

    resolveBinaryOp := fun ctx op tl tr => do
      match ← ov.resolveBinaryOp ctx op tl tr with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveBinaryOp ctx op tl tr with
        | some v => pure (some v)
        | none => extra.resolveBinaryOp ctx op tl tr

    resolveUnaryOp := fun ctx op ts => do
      match ← ov.resolveUnaryOp ctx op ts with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveUnaryOp ctx op ts with
        | some v => pure (some v)
        | none => extra.resolveUnaryOp ctx op ts

    resolveIndex := fun ctx ta ti => do
      match ← ov.resolveIndex ctx ta ti with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveIndex ctx ta ti with
        | some v => pure (some v)
        | none => extra.resolveIndex ctx ta ti

    resolveCondConv := fun ctx te => do
      match ← ov.resolveCondConv ctx te with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveCondConv ctx te with
        | some v => pure (some v)
        | none => extra.resolveCondConv ctx te

    resolveSpecialExpr := fun ctx chk e => do
      match ← ov.resolveSpecialExpr ctx chk e with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveSpecialExpr ctx chk e with
        | some v => pure (some v)
        | none => extra.resolveSpecialExpr ctx chk e

    checkCopyable := fun ctx qt => do
      classHooks.checkCopyable ctx qt
      ov.checkCopyable ctx qt
      extra.checkCopyable ctx qt

    resolveStructBindTypes := fun ctx te => do
      match ← ov.resolveStructBindTypes ctx te with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveStructBindTypes ctx te with
        | some v => pure (some v)
        | none => extra.resolveStructBindTypes ctx te

    resolveSpecialStmt := fun ctx chk s => do
      match ← ov.resolveSpecialStmt ctx chk s with
      | some v => pure (some v)
      | none =>
        match ← classHooks.resolveSpecialStmt ctx chk s with
        | some v => pure (some v)
        | none => extra.resolveSpecialStmt ctx chk s
  }
  selfHooks

/-- Default unified Pass-3 `ResolveHooks` uniting `classHooks` and `overloadHooks`. -/
def fullHooks : ResolveHooks := buildFullHooks {}

/-! ## Pass 5a/5b Bridge: Shielding Std Template Expressions Across `lowerClassesAndSroa` -/

private inductive ShieldTag : Type
  | stdCall (fn : String) (tyArgs : List QualType)
  | optSome (elemTy? : Option QualType)
  | optNone (elemTy? : Option QualType)
  | expOk (okTy? : Option QualType) (errTy? : Option QualType) (hasVal : Bool)
  | expErr (okTy? : Option QualType) (errTy? : Option QualType)
  | spanMake (elemTy? : Option QualType)
  deriving Inhabited

private def shieldPrefix : String := "__cpp0_sh_"
private def shieldRefPrefix : String := "__cpp0_sh_ref_"

private abbrev ShieldM := StateM (Array ShieldTag)

private def allocShield (tag : ShieldTag) (isRef : Bool := false) : ShieldM String := do
  let arr ← get
  let idx := arr.size
  set (arr.push tag)
  let pfx := if isRef then shieldRefPrefix else shieldPrefix
  pure s!"{pfx}{idx}"

mutual
  private partial def shieldExpr (e : CppExpr) : ShieldM CppExpr := do
    match e with
    | .cast ty s => pure (.cast ty (← shieldExpr s))
    | .staticCast ty s => pure (.staticCast ty (← shieldExpr s))
    | .reinterpretCast ty s => pure (.reinterpretCast ty (← shieldExpr s))
    | .sizeofExpr s => pure (.sizeofExpr (← shieldExpr s))
    | .unary op s => pure (.unary op (← shieldExpr s))
    | .binary op l r => pure (.binary op (← shieldExpr l) (← shieldExpr r))
    | .ternary c t f => pure (.ternary (← shieldExpr c) (← shieldExpr t) (← shieldExpr f))
    | .field b fld => pure (.field (← shieldExpr b) fld)
    | .arrow p fld => pure (.arrow (← shieldExpr p) fld)
    | .index a i => pure (.index (← shieldExpr a) (← shieldExpr i))
    | .call fn isG args => pure (.call fn isG (← args.mapM shieldExpr))
    | .callExpr c args => pure (.callExpr (← shieldExpr c) (← args.mapM shieldExpr))
    | .methodCall o m args => pure (.methodCall (← shieldExpr o) m (← args.mapM shieldExpr))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← shieldExpr p) m (← args.mapM shieldExpr))
    | .ctorCall ty args => pure (.ctorCall ty (← args.mapM shieldExpr))
    | .tupleLit es => pure (.tupleLit (← es.mapM shieldExpr))
    | .stdCall fn tyArgs args =>
      let args' ← args.mapM shieldExpr
      let isRef := fn == "__cpp_span_idx" || fn == "__cpp_span_at"
      let nm ← allocShield (.stdCall fn tyArgs) isRef
      pure (.call [nm] true args')
    | .optSome elemTy? v =>
      let v' ← shieldExpr v
      let nm ← allocShield (.optSome elemTy?)
      pure (.call [nm] true [v'])
    | .optNone elemTy? =>
      let nm ← allocShield (.optNone elemTy?)
      pure (.call [nm] true [])
    | .expOk okTy? errTy? val? =>
      let args' ← match val? with
        | some v => pure [← shieldExpr v]
        | none => pure []
      let nm ← allocShield (.expOk okTy? errTy? val?.isSome)
      pure (.call [nm] true args')
    | .expErr okTy? errTy? errE =>
      let err' ← shieldExpr errE
      let nm ← allocShield (.expErr okTy? errTy?)
      pure (.call [nm] true [err'])
    | .spanMake elemTy? p n =>
      let p' ← shieldExpr p
      let n' ← shieldExpr n
      let nm ← allocShield (.spanMake elemTy?)
      pure (.call [nm] true [p', n'])
    | other => pure other

  private partial def shieldLVal (lv : CppLVal) : ShieldM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← shieldExpr p))
    | .arrow p fld => pure (.arrow (← shieldExpr p) fld)
    | .index a i => pure (.index (← shieldExpr a) (← shieldExpr i))
    | .dot b fld => pure (.dot (← shieldLVal b) fld)
    | .exprDot b fld => pure (.exprDot (← shieldExpr b) fld)

  private partial def shieldStmt (s : CppStmt) : ShieldM CppStmt := do
    match s with
    | .block ss => pure (.block (← ss.mapM shieldStmt))
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← shieldExpr e))
        | .ctorArgs es => pure (CppInitVal.ctorArgs (← es.mapM shieldExpr))
      pure (.decl ty nm init')
    | .assign lv op? rhs => pure (.assign (← shieldLVal lv) op? (← shieldExpr rhs))
    | .incDec lv isInc => pure (.incDec (← shieldLVal lv) isInc)
    | .exprStmt e => pure (.exprStmt (← shieldExpr e))
    | .callStmt tgts fn isG args =>
      let tgts' ← tgts.mapM fun
        | .lval lv => do pure (.lval (← shieldLVal lv))
        | other => pure other
      pure (.callStmt tgts' fn isG (← args.mapM shieldExpr))
    | .ifStmt c t e? =>
      pure (.ifStmt (← shieldExpr c) (← shieldStmt t) (← e?.mapM shieldStmt))
    | .whileStmt c b => pure (.whileStmt (← shieldExpr c) (← shieldStmt b))
    | .doWhileStmt b c => pure (.doWhileStmt (← shieldStmt b) (← shieldExpr c))
    | .forStmt i? c? st? b =>
      pure (.forStmt (← i?.mapM shieldStmt) (← c?.mapM shieldExpr)
        (← st?.mapM shieldStmt) (← shieldStmt b))
    | .switchStmt sc arms =>
      let arms' ← arms.mapM fun a => do
        pure { a with vals := ← a.vals.mapM shieldExpr, body := ← a.body.mapM shieldStmt }
      pure (.switchStmt (← shieldExpr sc) arms')
    | .retStmt es => pure (.retStmt (← es.mapM shieldExpr))
    | .labelStmt l inner => pure (.labelStmt l (← shieldStmt inner))
    | .assumeStmt c => pure (.assumeStmt (← shieldExpr c))
    | .checkStmt c ln => pure (.checkStmt (← shieldExpr c) ln)
    | .assertStmt c ln => pure (.assertStmt (← shieldExpr c) ln)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← shieldExpr c) msg)
    | other => pure other
end

private def shieldStdExprs (unit : CppUnit) : CppUnit × Array ShieldTag :=
  let run : ShieldM CppUnit := do
    let decls' ← unit.decls.mapM fun d =>
      match d with
      | .fnDecl fd => do
        pure (.fnDecl { fd with body := ← fd.body.mapM (·.mapM shieldStmt) })
      | .classDecl cd => do
        if cd.isForwardDecl then return d
        let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do pure (nm, ← shieldExpr e)
        let meths' ← cd.methods.mapM fun m => do
          pure { m with body := ← m.body.mapM (·.mapM shieldStmt) }
        let ctors' ← cd.ctors.mapM fun c => do
          let inits' ← c.inits.mapM fun mi => do
            pure { mi with args := ← mi.args.mapM shieldExpr }
          pure { c with inits := inits', body := ← c.body.mapM (·.mapM shieldStmt) }
        let dtor' ← cd.dtor.mapM fun dt => do
          pure { dt with body := ← dt.body.mapM (·.mapM shieldStmt) }
        pure (.classDecl {
          cd with fieldDefaults := fDefs', methods := meths', ctors := ctors', dtor := dtor'
        })
      | other => pure other
    pure { decls := decls' }
  run.run #[]

mutual
  private partial def unshieldExpr (tbl : Array ShieldTag) (e : CppExpr) :
      Except String CppExpr := do
    match e with
    | .cast ty s => pure (.cast ty (← unshieldExpr tbl s))
    | .staticCast ty s => pure (.staticCast ty (← unshieldExpr tbl s))
    | .reinterpretCast ty s => pure (.reinterpretCast ty (← unshieldExpr tbl s))
    | .sizeofExpr s => pure (.sizeofExpr (← unshieldExpr tbl s))
    | .unary op s => pure (.unary op (← unshieldExpr tbl s))
    | .binary op l r => pure (.binary op (← unshieldExpr tbl l) (← unshieldExpr tbl r))
    | .ternary c t f =>
      pure (.ternary (← unshieldExpr tbl c) (← unshieldExpr tbl t) (← unshieldExpr tbl f))
    | .field b fld => pure (.field (← unshieldExpr tbl b) fld)
    | .arrow p fld => pure (.arrow (← unshieldExpr tbl p) fld)
    | .index a i => pure (.index (← unshieldExpr tbl a) (← unshieldExpr tbl i))
    | .tupleLit es => pure (.tupleLit (← es.mapM (unshieldExpr tbl)))
    | .call [fn] isG args =>
      let args' ← args.mapM (unshieldExpr tbl)
      let idxStr? : Option String :=
        if fn.startsWith shieldRefPrefix then some (fn.drop shieldRefPrefix.length).toString
        else if fn.startsWith shieldPrefix then some (fn.drop shieldPrefix.length).toString
        else none
      if let some idxStr := idxStr? then
        let some idx := idxStr.toNat?
          | throw s!"internal error: invalid shield id '{fn}'"
        let some tag := tbl[idx]?
          | throw s!"internal error: out-of-bounds shield id '{fn}'"
        match tag with
        | .stdCall sfn tyArgs => pure (.stdCall sfn tyArgs args')
        | .optSome elemTy? =>
          let [v] := args' | throw "internal error: shielded optSome arity"
          pure (.optSome elemTy? v)
        | .optNone elemTy? => pure (.optNone elemTy?)
        | .expOk okTy? errTy? hasVal =>
          if hasVal then
            let [v] := args' | throw "internal error: shielded expOk arity"
            pure (.expOk okTy? errTy? (some v))
          else
            pure (.expOk okTy? errTy? none)
        | .expErr okTy? errTy? =>
          let [errE] := args' | throw "internal error: shielded expErr arity"
          pure (.expErr okTy? errTy? errE)
        | .spanMake elemTy? =>
          let [p, n] := args' | throw "internal error: shielded spanMake arity"
          pure (.spanMake elemTy? p n)
      else
        pure (.call [fn] isG args')
    | .call fn isG args => pure (.call fn isG (← args.mapM (unshieldExpr tbl)))
    | .callExpr c args => pure (.callExpr (← unshieldExpr tbl c) (← args.mapM (unshieldExpr tbl)))
    | .methodCall o m args =>
      pure (.methodCall (← unshieldExpr tbl o) m (← args.mapM (unshieldExpr tbl)))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← unshieldExpr tbl p) m (← args.mapM (unshieldExpr tbl)))
    | other => pure other

  private partial def unshieldLVal (tbl : Array ShieldTag) (lv : CppLVal) :
      Except String CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← unshieldExpr tbl p))
    | .arrow p fld => pure (.arrow (← unshieldExpr tbl p) fld)
    | .index a i => pure (.index (← unshieldExpr tbl a) (← unshieldExpr tbl i))
    | .dot b fld => pure (.dot (← unshieldLVal tbl b) fld)
    | .exprDot b fld => pure (.exprDot (← unshieldExpr tbl b) fld)

  private partial def unshieldStmt (tbl : Array ShieldTag) (s : CppStmt) :
      Except String CppStmt := do
    match s with
    | .block ss => pure (.block (← ss.mapM (unshieldStmt tbl)))
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← unshieldExpr tbl e))
        | .ctorArgs es => pure (CppInitVal.ctorArgs (← es.mapM (unshieldExpr tbl)))
      pure (.decl ty nm init')
    | .assign lv op? rhs =>
      pure (.assign (← unshieldLVal tbl lv) op? (← unshieldExpr tbl rhs))
    | .incDec lv isInc => pure (.incDec (← unshieldLVal tbl lv) isInc)
    | .exprStmt e => pure (.exprStmt (← unshieldExpr tbl e))
    | .callStmt tgts fn isG args =>
      if tgts.isEmpty then
        if let [fn0] := fn then
          if fn0.startsWith shieldRefPrefix || fn0.startsWith shieldPrefix then
            return .exprStmt (← unshieldExpr tbl (.call [fn0] isG args))
      let tgts' ← tgts.mapM fun
        | .lval lv => do pure (.lval (← unshieldLVal tbl lv))
        | other => pure other
      pure (.callStmt tgts' fn isG (← args.mapM (unshieldExpr tbl)))
    | .ifStmt c t e? =>
      pure (.ifStmt (← unshieldExpr tbl c) (← unshieldStmt tbl t)
        (← e?.mapM (unshieldStmt tbl)))
    | .whileStmt c b => pure (.whileStmt (← unshieldExpr tbl c) (← unshieldStmt tbl b))
    | .doWhileStmt b c => pure (.doWhileStmt (← unshieldStmt tbl b) (← unshieldExpr tbl c))
    | .forStmt i? c? st? b =>
      pure (.forStmt (← i?.mapM (unshieldStmt tbl)) (← c?.mapM (unshieldExpr tbl))
        (← st?.mapM (unshieldStmt tbl)) (← unshieldStmt tbl b))
    | .switchStmt sc arms =>
      let arms' ← arms.mapM fun a => do
        pure {
          a with
          vals := ← a.vals.mapM (unshieldExpr tbl)
          body := ← a.body.mapM (unshieldStmt tbl)
        }
      pure (.switchStmt (← unshieldExpr tbl sc) arms')
    | .retStmt es => pure (.retStmt (← es.mapM (unshieldExpr tbl)))
    | .labelStmt l inner => pure (.labelStmt l (← unshieldStmt tbl inner))
    | .assumeStmt c => pure (.assumeStmt (← unshieldExpr tbl c))
    | .checkStmt c ln => pure (.checkStmt (← unshieldExpr tbl c) ln)
    | .assertStmt c ln => pure (.assertStmt (← unshieldExpr tbl c) ln)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← unshieldExpr tbl c) msg)
    | other => pure other
end

private def unshieldStdExprs (tbl : Array ShieldTag) (unit : CppUnit) : Except String CppUnit := do
  if tbl.isEmpty then return unit
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      pure (.fnDecl { fd with body := ← fd.body.mapM (·.mapM (unshieldStmt tbl)) })
    | other => pure other
  pure { decls := decls' }

/-! ## Public 7-Pass Compilation Entry Points -/

private def checkStackEscapesInUnit (sym : SymbolTable) (unit : CppUnit) : Except String Unit :=
  checkNoStackPointerEscapeUnit sym unit

private def parseAndPreprocessCpp0 (tuIdx : Nat) (src : String)
    (headers : Std.HashMap String String := {}) (realFnPtr : Bool := false) :
    Except String (CppUnit × ConstexprFnTable) := do
  -- Pass 0: Lex + Parse
  let unit0 ← parseCpp0 src headers (realFnPtr := realFnPtr)
  -- Pass 0.5a: Anonymous namespaces -> per-TU internal static symbols
  let unit0a := desugarAnonNamespaces (mkAnonNsName src tuIdx) unit0
  -- Pass 0.6: User-defined template monomorphization & deferred dimension resolution
  let unit0m ← monomorphizeTemplates unit0a (realFnPtr := realFnPtr)
  -- Pass 0.5b: Nested `C::Sub` flattening, single inheritance & early constexpr folding
  preprocessCxx17PostMono unit0m (realFnPtr := realFnPtr)

private structure PreFnTableTu : Type where
  tuIdx : Nat
  unit3c0 : CppUnit
  sym3b0 : SymbolTable
  hPlan : HierarchyPlan
  vtables : List PendingVTable

private structure CompiledTuInfo : Type where
  tu : TranslationUnit
  attrs : FnInlineAttrs
  staticConstTables : Std.HashSet String
  addrTakenInlineFns : Std.HashSet String

private def compilePreprocessedCpp0StageA (tuIdx : Nat) (unit0b : CppUnit)
    (ceFns : ConstexprFnTable)
    (extraHooks : ResolveHooks := {})
    (forcedOverloadedStems : Std.HashSet String := {})
    (isMultiTu : Bool := false)
    (realFnPtr : Bool := false) : Except String PreFnTableTu := do
  -- Pass 1a: Preliminary namespaces, aliases, constexprs & struct layouts
  let (unit1a, sym1a) ←
    resolveNamespacesAndCollect unit0b forcedOverloadedStems (realFnPtr := realFnPtr)
  -- Pass 1b: Prune `if constexpr` dead branches & check `static_assert`s before lambda lowering
  let unit1b0 ← pruneConstexprAndAsserts sym1a ceFns unit1a
  -- Pass 1b.5: Desugar stateless, capturing, `[&local]`, & generic lambdas + `auto` fn return
  let (unit1L, sym1L) ← desugarLambdas tuIdx sym1a unit1b0
  -- Pass 1b.6: Materialize `cpp0::function_ref<Ret(Args...)>` 2-field `.sroa` handle structs
  let (unit1F, sym1F) ← prepareFnRefTypes sym1L unit1L
  let unit1b ← pruneConstexprAndAsserts sym1F ceFns unit1F
  -- Pass 1c: Unroll local `InplaceVector<T, N>` & monomorphize `UniquePtr<T>` / `Array<T>`
  let (unit1, sym1, boringReg) ← lowerBoringContainers sym1F unit1b
  -- Pass 1d: Hierarchy/VTables + Classes + Move Semantics metadata + Overloads/Operators
  let unit1PreH := if isMultiTu then shieldExternDtorsForHierarchy unit1 else unit1
  let (unit1m0, sym1h, hPlan) ← buildClassHierarchies unit1PreH sym1
  let unit1m := if isMultiTu then unshieldExternDtorsAfterHierarchy unit1m0 else unit1m0
  let sym2 ← collectClassesWithPlan hPlan unit1m sym1h
  let (sym2v, vtables) ← registerVirtualTables hPlan sym2
  let (unit1mv, sym2b, moveTbl) ← collectMoveSemantics unit1m sym2v
  let (unit1c, sym3) ← collectOperators unit1mv sym2b
  -- Pass 2: Sugar expansion (`TRY`, `TRY_VOID`, range-`for`, `std::swap`) BEFORE Pass 3 & 4 RAII
  let unit2 ← expandSugar sym3 unit1c
  let sym3 := populateAliasReinterpretInfo sym3 unit2
  -- Pass 3: Unified bottom-up checking, linear use-after-move verification & move lowering
  let bHooks := buildBoringHooks boringReg
  let hooks :=
    (((bHooks.compose moveHooks).compose fnEraseHooks).compose fnPtrHooks).compose
      (buildFullHooks extraHooks)
  let unit3a ← checkAndResolveBodies hooks sym3 unit2
  let unit3b ← checkClassBodies hooks sym3 unit3a
  let (unit3c0, sym3b0) ← checkAndLowerMoves hooks sym3 moveTbl unit3b
  pure { tuIdx, unit3c0, sym3b0, hPlan, vtables }

private def compilePreprocessedCpp0StageB (st : PreFnTableTu)
    (fnPtrPlan? : Option GlobalFnPtrPlan := none)
    (fnRefPlan? : Option GlobalFnRefPlan := none) : Except String CompiledTuInfo := do
  -- Pass 3.5a: Closed-world function-pointer & stateless-lambda `call_table` synthesis
  let (unit3c1, sym3b1, fnTables, addrTakenInl) ←
    resolveFnPtrTables st.tuIdx st.sym3b0 st.unit3c0 fnPtrPlan?
  -- Pass 3.5b: Type-erased `cpp0::function_ref` thunks, temp hoisting, & `call_table` synthesis
  let (unit3c, sym3b, fnRefTables) ←
    resolveFnRefTables st.tuIdx sym3b1 unit3c1 fnRefPlan?
  -- Pass 3.6: Fail-closed static escape check on stack-derived pointers & local `function_ref`s
  checkStackEscapesInUnit sym3b unit3c
  -- Pass 4: Deterministic lexical-scope RAII destructors + moved-from destructor suppression
  let unit4a ← insertRaiiDtors sym3b unit3c
  let unit4 := pruneMovedDtors sym3b unit4a
  -- Pass 5a: Lower classes, methods, ctors, dtors & SROA class locals (shielding std exprs)
  let (unit4Sh, shieldTbl) := shieldStdExprs unit4
  let stdDtorTys := shieldTbl.toList.filterMap fun
    | .stdCall "__cpp_std_dtor" [ty] => some ty
    | _ => none
  let extraDtorValCls := collectStdDtorLeafClasses sym3b stdDtorTys
  let (unit5aSh, sym4a) ← lowerClassesAndSroaWithSym sym3b unit4Sh extraDtorValCls
  let unit5a0 ← unshieldStdExprs shieldTbl unit5aSh
  let (unit5a1, sym4v) ← emitVThunks st.hPlan sym4a unit5a0
  let (unit5a, sym4) ← expandObjHelperCalls sym4v unit5a1
  -- Pass 5b: Lower optional/expected/span SROA tuples, wrapper structs & lazy std helpers
  let (unit5b0, sym5a) ← lowerStdTypesWithSym sym4 unit5a
  let (unit5b, sym5) ←
    finalizeCallTablesAndTopoSort (st.vtables ++ fnTables ++ fnRefTables) sym5a unit5b0
  let fnAttrs ← collectCppInlineAttrsChecked unit5b
  let staticConstTables : Std.HashSet String :=
    unit5b.decls.foldl (fun acc d =>
      match d with
      | .constTable td => if td.isStatic then acc.insert td.name else acc
      | _ => acc) {}
  -- Pass 6: Lower two-tier T& / const T& references & emit pure C0.TranslationUnit
  let c0Tu ← lowerRefsAndEmitC0 sym5 unit5b
  pure { tu := c0Tu, attrs := fnAttrs, staticConstTables, addrTakenInlineFns := addrTakenInl }

private def insertCppCallIdent (fn : String) (acc : Std.HashSet String) : Std.HashSet String :=
  let acc1 := acc.insert fn
  if fn.startsWith fnRefSentinelPfx then
    match ((fn.drop fnRefSentinelPfx.length).toString).splitOn ":" with
    | [_, tgt] => acc1.insert tgt
    | _ => acc1
  else if fn.startsWith fnRefBindStaticPfx then
    match ((fn.drop fnRefBindStaticPfx.length).toString).splitOn ":" with
    | [_, tgt] => acc1.insert tgt
    | _ => acc1
  else acc1

mutual
  private partial def collectCppIdentsExpr (e : CppExpr) (acc : Std.HashSet String) :
      Std.HashSet String :=
    let acc1 := match e with
      | .var nm => acc.insert nm
      | .call [fn] _ _ => insertCppCallIdent fn acc
      | _ => acc
    AstMap.foldExprChildren (fun a sub => collectCppIdentsExpr sub a) acc1 e

  private partial def collectCppIdentsLVal (lv : CppLVal) (acc : Std.HashSet String) :
      Std.HashSet String :=
    let acc1 := match lv with
      | .var nm => acc.insert nm
      | _ => acc
    AstMap.foldLValExprs (fun a sub => collectCppIdentsExpr sub a) acc1 lv

  private partial def collectCppIdentsStmt (s : CppStmt) (acc : Std.HashSet String) :
      Std.HashSet String :=
    let acc1 := match s with
      | .callStmt _ [fn] _ _ => insertCppCallIdent fn acc
      | _ => acc
    AstMap.foldStmtChildren
      (fun a sub => collectCppIdentsExpr sub a)
      (fun a lv => collectCppIdentsLVal lv a)
      (fun a st => collectCppIdentsStmt st a) acc1 s
end

/-- Pre-Pass-3.5 analysis of TU-private `static` functions (non-inline `static` plus conflicting
`static inline` functions, including those transitively referencing a conflicting TU-private
`static const` table or TU-private `static` helper) so Pass 3.5 global `call_table` planning
agrees 100% with Pass 6 `isolateMultiTuStatics`. -/
private def computePreMultiTuPrivStatics (stageAs : Array PreFnTableTu) :
    Array (Std.HashSet String) × Array (Std.HashSet String) := Id.run do
  let mut constByName : Std.HashMap String (List (Nat × CppConstTableDecl)) := {}
  let mut fnsByName : Std.HashMap String (List (Nat × FnDecl)) := {}
  for h : i in [:stageAs.size] do
    for d in stageAs[i].unit3c0.decls do
      match d with
      | .constTable td =>
        constByName := constByName.insert td.name ((i, td) :: constByName.getD td.name [])
      | .fnDecl fd =>
        if fd.body.isSome then
          fnsByName := fnsByName.insert fd.name ((i, fd) :: fnsByName.getD fd.name [])
      | _ => pure ()
  let mut privOut : Array (Std.HashSet String) := #[]
  let mut conflictInlOut : Array (Std.HashSet String) := #[]
  for h : i in [:stageAs.size] do
    let decls := stageAs[i].unit3c0.decls
    let mut conflictConsts : Std.HashSet String := {}
    let mut priv : Std.HashSet String := {}
    let mut conflictInl : Std.HashSet String := {}
    let mut staticConsts : Array (String × Std.HashSet String) := #[]
    let mut staticInlFns : Array (String × Std.HashSet String) := #[]
    for d in decls do
      match d with
      | .constTable td =>
        if td.isStatic then
          let conflicts := (constByName.getD td.name []).any fun (j, otherTd) =>
            j != i && { otherTd with isStatic := false } != { td with isStatic := false }
          if conflicts then
            conflictConsts := conflictConsts.insert td.name
          else
            let idents := td.init.foldl (fun a e => collectCppIdentsExpr e a) {}
            staticConsts := staticConsts.push (td.name, idents)
      | .fnDecl fd =>
        if let some body := fd.body then
          if fd.isStatic && !fd.isInline then
            priv := priv.insert fd.name
          else if fd.isStatic && fd.isInline then
            let directConflict := (fnsByName.getD fd.name []).any fun (j, otherFd) =>
              j != i &&
                (!otherFd.isInline || otherFd.retTy != fd.retTy ||
                  otherFd.params != fd.params || otherFd.body != fd.body)
            let paramIdents := fd.params.foldl (fun a p =>
              match p.defaultVal with
              | some de => collectCppIdentsExpr de a
              | none => a) {}
            let idents := body.foldl (fun a s => collectCppIdentsStmt s a) paramIdents
            if directConflict then
              conflictInl := conflictInl.insert fd.name
              priv := priv.insert fd.name
            else
              staticInlFns := staticInlFns.push (fd.name, idents)
      | _ => pure ()
    -- Transitive fixpoint: any `static inline` or `static const` table referencing a conflicting
    -- `static const` table or TU-private `static` function must also be isolated consistently
    let mut changed := true
    while changed do
      changed := false
      for (nm, idents) in staticConsts do
        if !conflictConsts.contains nm then
          let tainted := idents.toList.any fun id =>
            conflictConsts.contains id || priv.contains id || conflictInl.contains id
          if tainted then
            conflictConsts := conflictConsts.insert nm
            changed := true
      for (nm, idents) in staticInlFns do
        if !conflictInl.contains nm then
          let tainted := idents.toList.any fun id =>
            conflictConsts.contains id || priv.contains id || conflictInl.contains id
          if tainted then
            conflictInl := conflictInl.insert nm
            priv := priv.insert nm
            changed := true
    privOut := privOut.push priv
    conflictInlOut := conflictInlOut.push conflictInl
  (privOut, conflictInlOut)

private def compileCpp0ToC0WithAttrsAtIdx (tuIdx : Nat) (src : String)
    (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String (TranslationUnit × FnInlineAttrs) := do
  let (unit0b, ceFns) ← parseAndPreprocessCpp0 tuIdx src headers (realFnPtr := realFnPtr)
  let stA ← compilePreprocessedCpp0StageA tuIdx unit0b ceFns extraHooks
    (realFnPtr := realFnPtr)
  let info ← compilePreprocessedCpp0StageB stA
  pure (info.tu, info.attrs)

/-- Compile C++0 source with the full pipeline, returning both the lowered `C0.TranslationUnit`
and its `FnInlineAttrs` extracted from C++0 surface attributes. -/
def compileCpp0ToC0WithAttrs (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String (TranslationUnit × FnInlineAttrs) :=
  compileCpp0ToC0WithAttrsAtIdx 0 src headers extraHooks (realFnPtr := realFnPtr)

/-- Run the complete 7-pass C++0 → `C0.TranslationUnit` compiler pipeline, uniting:
* Pass 0: `Lexer` + `Parser` + `Cxx17Sugar` (`namespace { }`, `constexpr` fns, `if constexpr`,
  nested `C::Sub`, `using Base::Base`, `static_assert`)
* Pass 1: `Mangle.resolveNamespacesAndCollect` + `BoringContainers.lowerBoringContainers` +
  `ClassRaii.collectClasses` + `MoveSem.collectMoveSemantics` + `OverloadStd.collectOperators`
* Pass 2: `StdTypes.expandSugar` (`TRY`, `TRY_VOID`, range-`for`, `std::swap`)
* Pass 3: `ConstRef.checkAndResolveBodies` + `ClassRaii.checkClassBodies` +
  `MoveSem.checkAndLowerMoves` (`checkMoveUseAfterMove` linear ownership checker)
* Pass 4: `ClassRaii.insertRaiiDtors` + `MoveSem.pruneMovedDtors`
* Pass 5: `ClassRaiiLower.lowerClassesAndSroaWithSym` + `StdTypes.lowerStdTypesWithSym`
* Pass 6: `ConstRef.lowerRefsAndEmitC0` (two-tier `T&` / `const T&` ABI) -/
def compileCpp0ToC0 (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String TranslationUnit := do
  pure (← compileCpp0ToC0WithAttrsAtIdx 0 src headers extraHooks (realFnPtr := realFnPtr)).1

/-- Separately compile multiple C++0 translation units `(source, headers)` and merge both their
`C0.TranslationUnit`s and their `FnInlineAttrs`. -/
def compileCpp0MultiToC0WithAttrs (units : List (String × Std.HashMap String String))
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String (TranslationUnit × FnInlineAttrs) := do
  if units.isEmpty then
    throw "compileCpp0MultiToC0: expected at least one C++0 translation unit"
  let prepped ← units.zipIdx.mapM fun ((src, hdrs), idx) => do
    let (u0b, ce) ← parseAndPreprocessCpp0 idx src hdrs (realFnPtr := realFnPtr)
    pure (idx, u0b, ce)
  let isMulti := units.length > 1
  let forcedOv ←
    if isMulti then
      let ovMaps ← prepped.mapM fun (_, u0b, _) => collectPreMangleOverloads u0b
      pure (collectMultiTuOverloadedStems ovMaps)
    else pure {}
  let stageAList ← prepped.mapM fun (idx, u0b, ce) =>
    compilePreprocessedCpp0StageA idx u0b ce extraHooks forcedOv isMulti (realFnPtr := realFnPtr)
  if !isMulti then
    let [st0] := stageAList
      | throw "compileCpp0MultiToC0: internal error: expected single TU"
    let info ← compilePreprocessedCpp0StageB st0
    let mergedTu ← mergeC0TranslationUnits [info.tu] [info.addrTakenInlineFns]
    let mergedAttrs ← mergeFnInlineAttrs [info.attrs]
    return (mergedTu, mergedAttrs)
  let stageAs := stageAList.toArray
  let (tuPrivStatics, preConflictStaticInlines) := computePreMultiTuPrivStatics stageAs
  let tuSymUnits := stageAs.map fun s => (s.sym3b0, s.unit3c0)
  let fnPtrPlan? :=
    if realFnPtr then none else some (buildGlobalFnPtrPlan tuSymUnits tuPrivStatics)
  let fnRefPlan? :=
    if realFnPtr then none else some (buildGlobalFnRefPlan tuSymUnits tuPrivStatics)
  let compiled ← stageAList.mapM fun stA =>
    compilePreprocessedCpp0StageB stA fnPtrPlan? fnRefPlan?
  let origInlineSets := compiled.map (·.addrTakenInlineFns)
  let isolated := isolateMultiTuStatics
    (compiled.map fun c => (c.tu, c.attrs))
    (compiled.map (·.staticConstTables))
    origInlineSets
    preConflictStaticInlines.toList
  let mergedTu ← mergeC0TranslationUnits (isolated.map (·.1)) origInlineSets
  let mergedAttrs ← mergeFnInlineAttrs (isolated.map (·.2))
  pure (mergedTu, mergedAttrs)

/-- Separately compile multiple C++0 translation units `(source, headers)` through the full 7-pass
pipeline and link them into a single `C0.TranslationUnit`. -/
def compileCpp0MultiToC0 (units : List (String × Std.HashMap String String))
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String TranslationUnit := do
  pure (← compileCpp0MultiToC0WithAttrs units extraHooks (realFnPtr := realFnPtr)).1

/-- Compile C++0 source with the full 7-pass pipeline and pretty-print desugared C0 source. -/
def compileCpp0ToC0Str (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) (realFnPtr : Bool := false) : Except String String :=
  desugarCpp0With (fun s h => compileCpp0ToC0 s h extraHooks (realFnPtr := realFnPtr)) src headers

/-- Compile C++0 source with the full 7-pass pipeline and emit C0 structs/enums only
(matching `C0.RecordBytesElab.elabC0RecordBytes`). -/
def compileCpp0StructsOnly (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) (realFnPtr : Bool := false) : Except String String := do
  let tu ← compileCpp0ToC0 src headers extraHooks (realFnPtr := realFnPtr)
  pure (emitC0StructsOnly tu)

/-- Compile C++0 source with the full 7-pass pipeline and lower directly to `C0.LModule`. -/
def lowerCpp0ToLModule (src : String) (headers : Std.HashMap String String := {})
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := false) : Except String LModule := do
  let tu ← compileCpp0ToC0 src headers extraHooks (realFnPtr := realFnPtr)
  lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

/-- Compile C++0 source straight to `C0.TFlatFn`s (with `TFlat.wfCheck` verified and surface
`InlineHint`s applied on every fn). -/
def compileCpp0ToTFlatFns (src : String) (headers : Std.HashMap String String := {})
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := false) :
    Except String (List C0.TFlatFn) := do
  let (tu, fnAttrs) ← compileCpp0ToC0WithAttrs src headers (realFnPtr := realFnPtr)
  let lmod ← lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
  let tfs ← lmod.fns.mapM (C0.lFnToTFlatFn exits)
  pure (tfs.map (applyInlineHintsTFlatFn fnAttrs))

/-- Compile C++0 source straight to well-formed `LeanQbe.T.Fn`s (`C0.tflatFnsToFns_wf`). -/
def compileCpp0ToFns (src : String) (headers : Std.HashMap String String := {})
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := false) :
    Except String (List Fn) :=
  match compileCpp0ToTFlatFns src headers exits (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (realFnPtr := realFnPtr) with
  | .ok tfs => .ok (C0.tflatFnsToFns tfs)
  | .error e => .error e

/-- Compile multiple C++0 translation units straight to `C0.TFlatFn`s. -/
def compileCpp0MultiToTFlatFns (units : List (String × Std.HashMap String String))
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := false) :
    Except String (List C0.TFlatFn) := do
  let (tu, fnAttrs) ← compileCpp0MultiToC0WithAttrs units (realFnPtr := realFnPtr)
  let lmod ← lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
  let tfs ← lmod.fns.mapM (C0.lFnToTFlatFn exits)
  pure (tfs.map (applyInlineHintsTFlatFn fnAttrs))

end LeanQbe.T.Frontend.C0.Cpp
