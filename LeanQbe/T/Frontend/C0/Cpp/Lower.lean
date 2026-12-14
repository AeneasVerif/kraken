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

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## Unified Pass-3 `fullHooks` (Classes + Overloads + Operators + Std Value Templates) -/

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
def buildFullHooks (extra0 : ResolveHooks := {}) : ResolveHooks :=
  let extra := ResolveHooks.compose objHooks extra0
  let ov := mkOverloadHooks classHooks
  {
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

/-- Default unified Pass-3 `ResolveHooks` uniting `classHooks` and `overloadHooks`. -/
public def fullHooks : ResolveHooks := buildFullHooks {}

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

private partial def shieldExpr (e : CppExpr) : ShieldM CppExpr := do
  match e with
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
  | other => AstMap.mapExprChildrenM shieldExpr other

private partial def shieldStmt (s : CppStmt) : ShieldM CppStmt :=
  AstMap.mapStmtChildrenM shieldExpr (AstMap.mapLValExprsM shieldExpr) shieldStmt s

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

private partial def unshieldExpr (tbl : Array ShieldTag) (e : CppExpr) :
    Except String CppExpr := do
  match e with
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
  | other => AstMap.mapExprChildrenM (unshieldExpr tbl) other

private partial def unshieldStmt (tbl : Array ShieldTag) (s : CppStmt) :
    Except String CppStmt := do
  match s with
  | .callStmt [] [fn0] isG args =>
    if fn0.startsWith shieldRefPrefix || fn0.startsWith shieldPrefix then
      return .exprStmt (← unshieldExpr tbl (.call [fn0] isG args))
    AstMap.mapStmtChildrenM (unshieldExpr tbl)
      (AstMap.mapLValExprsM (unshieldExpr tbl)) (unshieldStmt tbl) s
  | other =>
    AstMap.mapStmtChildrenM (unshieldExpr tbl)
      (AstMap.mapLValExprsM (unshieldExpr tbl)) (unshieldStmt tbl) other

private def unshieldStdExprs (tbl : Array ShieldTag) (unit : CppUnit) : Except String CppUnit := do
  if tbl.isEmpty then return unit
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      pure (.fnDecl { fd with body := ← fd.body.mapM (·.mapM (unshieldStmt tbl)) })
    | other => pure other
  pure { decls := decls' }

/-! ## Optional Scoped `contextParam` Threading Pass (`contextParam := ("__lk_rt", "LkRuntime *")`)

**Slot convention (100% deterministic across single-TU & `MultiTuMerge`):**
When `contextParam := some { name := ctxNm, tyStr := ctxTyStr }` is enabled on a translation unit,
every non-`extern "C"`, non-C-ABI-`fnPtr`-target lowered function, method, constructor, destructor,
lambda `operator()`, `CopySem`/`MoveSem`/`StdTypesRaii` helper, and `InplaceVector` helper receives
`(ctxC0Ty, ctxNm)` at **parameter slot 0** (and every `call_table` with context-threaded targets
prepends `ctxC0Ty` at parameter slot 0, placing `ctxNm` immediately after the table index `idx` at
call sites). `extern "C"` functions, external C declarations, and C-ABI `realFnPtr` callbacks keep
their exact C ABI and may explicitly bind `ctxNm` (via parameter or local declaration of matching
type) to call internal C++ functions or own RAII handles. -/

private def validateContextParamName (nm : String) : Except String Unit := do
  let cs := nm.toList
  match cs with
  | [] => throw "contextParam: parameter name cannot be empty"
  | c0 :: rest =>
    let isStart := c0.isAlpha || c0 == '_'
    let isCont (c : Char) := c.isAlphanum || c == '_'
    if !isStart || !rest.all isCont then
      throw s!"contextParam: invalid C/C++ identifier '{nm}'"

private def parseContextParamRaw (cfg : ContextParamCfg) : Except String (String × QualType) := do
  validateContextParamName cfg.name
  let dummySrc := s!"typedef {cfg.tyStr} __cpp0_ctx_ty__;"
  let unit ← match parseCpp0 dummySrc {} with
    | .ok u => pure u
    | .error err => throw s!"contextParam: invalid type '{cfg.tyStr}': {err}"
  match unit.decls with
  | [.typedefDecl "__cpp0_ctx_ty__" qt] => pure (cfg.name, qt)
  | _ => throw s!"contextParam: invalid C++0 type '{cfg.tyStr}'"

private def resolveContextParamInSym (sym : SymbolTable) (raw : String × QualType) :
    Except String (String × QualType) := do
  let (nm, rawQt) := raw
  let qt ← resolveTypeInScope sym [] {} rawQt
  match qt.ty with
  | .void | .ref _ | .rvalRef _ | .array _ _ | .optional _ | .expected _ _ | .span _
  | .tuple _ | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ | .auto | .nullptrTy =>
    throw s!"contextParam '{nm}': unsupported non-scalar/non-pointer type {repr qt}"
  | _ => pure (nm, { qt with isConst := false })

private partial def resolveC0Typedef (tdMap : Std.HashMap String C0Type) (ty : C0Type)
    (fuel : Nat := 32) : C0Type :=
  if fuel == 0 then ty
  else match ty with
  | .typedefRef nm =>
    match tdMap.get? nm with
    | some inner => resolveC0Typedef tdMap inner (fuel - 1)
    | none => ty
  | .ptr inner => .ptr (resolveC0Typedef tdMap inner (fuel - 1))
  | .fnPtr r ps =>
    .fnPtr (resolveC0Typedef tdMap r (fuel - 1))
      (ps.map fun p => resolveC0Typedef tdMap p (fuel - 1))
  | other => other

mutual
  private partial def scanAddrTakenC0Expr (allFns locals : Std.HashSet String)
      (acc : Std.HashSet String) (e : C0.Expr) : Std.HashSet String :=
    match e with
    | .unary .addrOf (.var nm) =>
      if !locals.contains nm && allFns.contains nm then acc.insert nm else acc
    | .cast _ sub | .sizeofExpr sub | .unary _ sub =>
      scanAddrTakenC0Expr allFns locals acc sub
    | .binary _ l r | .index l r =>
      scanAddrTakenC0Expr allFns locals (scanAddrTakenC0Expr allFns locals acc l) r
    | .ternary c t f =>
      let a1 := scanAddrTakenC0Expr allFns locals acc c
      let a2 := scanAddrTakenC0Expr allFns locals a1 t
      scanAddrTakenC0Expr allFns locals a2 f
    | .field sub _ | .arrow sub _ =>
      scanAddrTakenC0Expr allFns locals acc sub
    | .call _ args =>
      args.foldl (scanAddrTakenC0Expr allFns locals) acc
    | .callInd callee args =>
      args.foldl (scanAddrTakenC0Expr allFns locals) (scanAddrTakenC0Expr allFns locals acc callee)
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .null | .var _ | .sizeofTy _ | .offsetof _ _ =>
      acc

  private partial def scanAddrTakenC0LVal (allFns locals : Std.HashSet String)
      (acc : Std.HashSet String) (lv : C0.LVal) : Std.HashSet String :=
    match lv with
    | .var _ => acc
    | .deref p | .arrow p _ => scanAddrTakenC0Expr allFns locals acc p
    | .index a i => scanAddrTakenC0Expr allFns locals (scanAddrTakenC0Expr allFns locals acc a) i
    | .dot b _ => scanAddrTakenC0LVal allFns locals acc b

  private partial def scanAddrTakenC0StmtList (allFns locals0 : Std.HashSet String)
      (acc0 : Std.HashSet String) (ss : List C0.Stmt) : Std.HashSet String × Std.HashSet String :=
    ss.foldl (fun (acc, locs) s => scanAddrTakenC0Stmt allFns locs acc s) (acc0, locals0)

  private partial def scanAddrTakenC0Stmt (allFns locals : Std.HashSet String)
      (acc : Std.HashSet String) (s : C0.Stmt) : Std.HashSet String × Std.HashSet String :=
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ => (acc, locals)
    | .block ss =>
      let (a', _) := scanAddrTakenC0StmtList allFns locals acc ss
      (a', locals)
    | .decl _ nm init =>
      let a' := match init with
        | .expr e => scanAddrTakenC0Expr allFns locals acc e
        | .zeroInit => acc
      (a', locals.insert nm)
    | .assign lv _ rhs =>
      (scanAddrTakenC0Expr allFns locals (scanAddrTakenC0LVal allFns locals acc lv) rhs, locals)
    | .incDec lv _ =>
      (scanAddrTakenC0LVal allFns locals acc lv, locals)
    | .callStmt tgts _ args =>
      let a1 := args.foldl (scanAddrTakenC0Expr allFns locals) acc
      let (a2, locs2) := tgts.foldl (fun (a, ls) t => match t with
        | .decl _ nm => (a, ls.insert nm)
        | .lval lv => (scanAddrTakenC0LVal allFns ls a lv, ls)
        | .discard => (a, ls)) (a1, locals)
      (a2, locs2)
    | .callIndStmt tgts callee args =>
      let a0 := scanAddrTakenC0Expr allFns locals acc callee
      let a1 := args.foldl (scanAddrTakenC0Expr allFns locals) a0
      let (a2, locs2) := tgts.foldl (fun (a, ls) t => match t with
        | .decl _ nm => (a, ls.insert nm)
        | .lval lv => (scanAddrTakenC0LVal allFns ls a lv, ls)
        | .discard => (a, ls)) (a1, locals)
      (a2, locs2)
    | .ifStmt c t e? =>
      let a1 := scanAddrTakenC0Expr allFns locals acc c
      let (a2, _) := scanAddrTakenC0Stmt allFns locals a1 t
      let a3 := match e? with
        | some e => (scanAddrTakenC0Stmt allFns locals a2 e).1
        | none => a2
      (a3, locals)
    | .whileStmt c b =>
      let a1 := scanAddrTakenC0Expr allFns locals acc c
      ((scanAddrTakenC0Stmt allFns locals a1 b).1, locals)
    | .doWhileStmt b c =>
      let (a1, _) := scanAddrTakenC0Stmt allFns locals acc b
      (scanAddrTakenC0Expr allFns locals a1 c, locals)
    | .forStmt i? c? st? b =>
      let (a1, fLocs) := match i? with
        | some i => scanAddrTakenC0Stmt allFns locals acc i
        | none => (acc, locals)
      let a2 := match c? with
        | some c => scanAddrTakenC0Expr allFns fLocs a1 c
        | none => a1
      let a3 := match st? with
        | some st => (scanAddrTakenC0Stmt allFns fLocs a2 st).1
        | none => a2
      ((scanAddrTakenC0Stmt allFns fLocs a3 b).1, locals)
    | .switchStmt scrut arms =>
      let a1 := scanAddrTakenC0Expr allFns locals acc scrut
      let a2 := arms.foldl (fun a arm => (scanAddrTakenC0StmtList allFns locals a arm.body).1) a1
      (a2, locals)
    | .retStmt vals => (vals.foldl (scanAddrTakenC0Expr allFns locals) acc, locals)
    | .labelStmt _ inner => scanAddrTakenC0Stmt allFns locals acc inner
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ | .staticAssertStmt c _ =>
      (scanAddrTakenC0Expr allFns locals acc c, locals)
end

private partial def scanAddrTakenConstInit (allFns : Std.HashSet String)
    (acc : Std.HashSet String) : C0.ConstInitVal → Std.HashSet String
  | .expr e => scanAddrTakenC0Expr allFns {} acc e
  | .strLit _ => acc
  | .brace items => items.foldl (fun a (_, v) => scanAddrTakenConstInit allFns a v) acc

private def collectAddrTakenFnsC0 (tu : TranslationUnit) (allFns extra : Std.HashSet String) :
    Std.HashSet String := Id.run do
  let mut acc : Std.HashSet String := extra.fold (fun a nm =>
    if allFns.contains nm then a.insert nm else a) {}
  for d in tu.decls do
    match d with
    | .fnDef fn =>
      let initLocs := fn.params.foldl (fun s (_, nm) => s.insert nm) ({} : Std.HashSet String)
      acc := (scanAddrTakenC0StmtList allFns initLocs acc fn.body).1
    | .constTable td =>
      if let .exprs es := td.init then
        acc := es.foldl (scanAddrTakenC0Expr allFns {}) acc
    | .constStruct sd =>
      acc := scanAddrTakenConstInit allFns acc sd.init
    | _ => pure ()
  return acc

private structure CtxThreadEnv where
  ctxNm : String
  ctxC0Ty : C0Type
  resolvedCtxTy : C0Type
  tdMap : Std.HashMap String C0Type
  ctxFnSet : Std.HashSet String
  ctxCallTables : Std.HashSet String

mutual
  private partial def threadCtxExpr (te : CtxThreadEnv) (fnName : String) (ctxInScope : Bool)
      (e : C0.Expr) : Except String C0.Expr := do
    match e with
    | .var nm =>
      if nm == te.ctxNm && !ctxInScope then
        throw (s!"contextParam '{te.ctxNm}': function '{fnName}' references '{te.ctxNm}' " ++
          "without binding it in scope")
      pure (.var nm)
    | .cast ty sub => pure (.cast ty (← threadCtxExpr te fnName ctxInScope sub))
    | .sizeofExpr sub => pure (.sizeofExpr (← threadCtxExpr te fnName ctxInScope sub))
    | .unary op sub => pure (.unary op (← threadCtxExpr te fnName ctxInScope sub))
    | .binary op l r =>
      pure (.binary op (← threadCtxExpr te fnName ctxInScope l)
        (← threadCtxExpr te fnName ctxInScope r))
    | .ternary c t f =>
      pure (.ternary (← threadCtxExpr te fnName ctxInScope c)
        (← threadCtxExpr te fnName ctxInScope t) (← threadCtxExpr te fnName ctxInScope f))
    | .field sub fld => pure (.field (← threadCtxExpr te fnName ctxInScope sub) fld)
    | .arrow sub fld => pure (.arrow (← threadCtxExpr te fnName ctxInScope sub) fld)
    | .index a i =>
      pure (.index (← threadCtxExpr te fnName ctxInScope a)
        (← threadCtxExpr te fnName ctxInScope i))
    | .call callee args =>
      let args' ← args.mapM (threadCtxExpr te fnName ctxInScope)
      if let some tblNm := parseCallTableCallee? callee then
        if te.ctxCallTables.contains tblNm then
          if !ctxInScope then
            throw (s!"contextParam '{te.ctxNm}': function '{fnName}' invokes " ++
              s!"context-threaded call_table '{tblNm}' without binding '{te.ctxNm}' in scope")
          match args' with
          | idx :: rest => pure (.call callee (idx :: .var te.ctxNm :: rest))
          | [] => throw s!"internal error: malformed call_table call '{callee}'"
        else pure (.call callee args')
      else if te.ctxFnSet.contains callee then
        if !ctxInScope then
          throw (s!"contextParam '{te.ctxNm}': function '{fnName}' calls " ++
            s!"context-threaded function '{callee}' without binding '{te.ctxNm}' in scope")
        pure (.call callee (.var te.ctxNm :: args'))
      else pure (.call callee args')
    | .callInd callee args =>
      let c' ← threadCtxExpr te fnName ctxInScope callee
      let args' ← args.mapM (threadCtxExpr te fnName ctxInScope)
      pure (.callInd c' args')
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .null | .sizeofTy _ | .offsetof _ _ =>
      pure e

  private partial def threadCtxLVal (te : CtxThreadEnv) (fnName : String) (ctxInScope : Bool)
      (lv : C0.LVal) : Except String C0.LVal := do
    match lv with
    | .var nm =>
      if nm == te.ctxNm && !ctxInScope then
        throw (s!"contextParam '{te.ctxNm}': function '{fnName}' references '{te.ctxNm}' " ++
          "without binding it in scope")
      pure (.var nm)
    | .deref p => pure (.deref (← threadCtxExpr te fnName ctxInScope p))
    | .arrow p fld => pure (.arrow (← threadCtxExpr te fnName ctxInScope p) fld)
    | .index a i =>
      pure (.index (← threadCtxExpr te fnName ctxInScope a)
        (← threadCtxExpr te fnName ctxInScope i))
    | .dot b fld => pure (.dot (← threadCtxLVal te fnName ctxInScope b) fld)

  private partial def threadCtxStmtList (te : CtxThreadEnv) (fnName : String)
      (allowLocalBind : Bool) (ctxInScope0 : Bool) (ss : List C0.Stmt) :
      Except String (List C0.Stmt × Bool) := do
    let mut cur := ctxInScope0
    let mut out : Array C0.Stmt := #[]
    for s in ss do
      let (s', next) ← threadCtxStmt te fnName allowLocalBind cur s
      out := out.push s'
      cur := next
    pure (out.toList, cur)

  private partial def threadCtxStmt (te : CtxThreadEnv) (fnName : String)
      (allowLocalBind : Bool) (ctxInScope : Bool) (s : C0.Stmt) :
      Except String (C0.Stmt × Bool) := do
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ => pure (s, ctxInScope)
    | .block ss =>
      let (ss', _) ← threadCtxStmtList te fnName allowLocalBind ctxInScope ss
      pure (.block ss', ctxInScope)
    | .decl dty dnm init =>
      let init' ← match init with
        | .zeroInit => pure C0.InitVal.zeroInit
        | .expr e => pure (.expr (← threadCtxExpr te fnName ctxInScope e))
      if dnm == te.ctxNm then
        if !allowLocalBind then
          throw (s!"contextParam '{te.ctxNm}': function '{fnName}' cannot shadow implicit " ++
            s!"contextParam '{te.ctxNm}' with a local declaration")
        if resolveC0Typedef te.tdMap dty != te.resolvedCtxTy then
          throw (s!"contextParam '{te.ctxNm}': local binding '{te.ctxNm}' in '{fnName}' has " ++
            s!"incompatible type {repr dty} (expected {repr te.ctxC0Ty})")
        pure (.decl dty dnm init', true)
      else pure (.decl dty dnm init', ctxInScope)
    | .assign lv op? rhs =>
      if !allowLocalBind && lv == .var te.ctxNm then
        throw s!"contextParam '{te.ctxNm}': cannot assign to implicit contextParam '{te.ctxNm}'"
      let lv' ← threadCtxLVal te fnName ctxInScope lv
      let rhs' ← threadCtxExpr te fnName ctxInScope rhs
      pure (.assign lv' op? rhs', ctxInScope)
    | .incDec lv isInc =>
      if !allowLocalBind && lv == .var te.ctxNm then
        throw s!"contextParam '{te.ctxNm}': cannot mutate implicit contextParam '{te.ctxNm}'"
      pure (.incDec (← threadCtxLVal te fnName ctxInScope lv) isInc, ctxInScope)
    | .callStmt tgts callee args =>
      let args' ← args.mapM (threadCtxExpr te fnName ctxInScope)
      let mut nextInScope := ctxInScope
      let mut tgts' : List C0.CallTarget := []
      for t in tgts do
        match t with
        | .decl dty dnm =>
          if dnm == te.ctxNm then
            if !allowLocalBind then
              throw (s!"contextParam '{te.ctxNm}': function '{fnName}' cannot shadow implicit " ++
                s!"contextParam '{te.ctxNm}' in call target")
            if resolveC0Typedef te.tdMap dty != te.resolvedCtxTy then
              throw (s!"contextParam '{te.ctxNm}': call target '{te.ctxNm}' in '{fnName}' has " ++
                s!"incompatible type {repr dty} (expected {repr te.ctxC0Ty})")
            nextInScope := true
          tgts' := tgts' ++ [.decl dty dnm]
        | .lval lv =>
          if !allowLocalBind && lv == .var te.ctxNm then
            throw s!"contextParam '{te.ctxNm}': cannot overwrite implicit contextParam '{te.ctxNm}'"
          tgts' := tgts' ++ [.lval (← threadCtxLVal te fnName ctxInScope lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      let finalArgs ←
        if let some tblNm := parseCallTableCallee? callee then
          if te.ctxCallTables.contains tblNm then
            if !ctxInScope then
              throw (s!"contextParam '{te.ctxNm}': function '{fnName}' invokes " ++
                s!"context-threaded call_table '{tblNm}' without binding '{te.ctxNm}' in scope")
            match args' with
            | idx :: rest => pure (idx :: .var te.ctxNm :: rest)
            | [] => throw s!"internal error: malformed call_table callStmt '{callee}'"
          else pure args'
        else if te.ctxFnSet.contains callee then
          if !ctxInScope then
            throw (s!"contextParam '{te.ctxNm}': function '{fnName}' calls " ++
              s!"context-threaded function '{callee}' without binding '{te.ctxNm}' in scope")
          pure (.var te.ctxNm :: args')
        else pure args'
      pure (.callStmt tgts' callee finalArgs, nextInScope)
    | .callIndStmt tgts callee args =>
      let callee' ← threadCtxExpr te fnName ctxInScope callee
      let args' ← args.mapM (threadCtxExpr te fnName ctxInScope)
      let mut nextInScope := ctxInScope
      let mut tgts' : List C0.CallTarget := []
      for t in tgts do
        match t with
        | .decl dty dnm =>
          if dnm == te.ctxNm then
            if !allowLocalBind then
              throw (s!"contextParam '{te.ctxNm}': function '{fnName}' cannot shadow implicit " ++
                s!"contextParam '{te.ctxNm}' in call target")
            if resolveC0Typedef te.tdMap dty != te.resolvedCtxTy then
              throw (s!"contextParam '{te.ctxNm}': call target '{te.ctxNm}' in '{fnName}' has " ++
                s!"incompatible type {repr dty} (expected {repr te.ctxC0Ty})")
            nextInScope := true
          tgts' := tgts' ++ [.decl dty dnm]
        | .lval lv =>
          if !allowLocalBind && lv == .var te.ctxNm then
            throw s!"contextParam '{te.ctxNm}': cannot overwrite implicit contextParam '{te.ctxNm}'"
          tgts' := tgts' ++ [.lval (← threadCtxLVal te fnName ctxInScope lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      pure (.callIndStmt tgts' callee' args', nextInScope)
    | .ifStmt c t e? =>
      let c' ← threadCtxExpr te fnName ctxInScope c
      let (t', _) ← threadCtxStmt te fnName allowLocalBind ctxInScope t
      let e'? ← e?.mapM fun es => do pure (← threadCtxStmt te fnName allowLocalBind ctxInScope es).1
      pure (.ifStmt c' t' e'?, ctxInScope)
    | .whileStmt c b =>
      let c' ← threadCtxExpr te fnName ctxInScope c
      let (b', _) ← threadCtxStmt te fnName allowLocalBind ctxInScope b
      pure (.whileStmt c' b', ctxInScope)
    | .doWhileStmt b c =>
      let (b', _) ← threadCtxStmt te fnName allowLocalBind ctxInScope b
      let c' ← threadCtxExpr te fnName ctxInScope c
      pure (.doWhileStmt b' c', ctxInScope)
    | .forStmt i? c? st? b =>
      let (i'?, fScope) ← match i? with
        | some (.block ss) =>
          let (ss', s') ← threadCtxStmtList te fnName allowLocalBind ctxInScope ss
          pure (some (.block ss'), s')
        | some i =>
          let (i', s') ← threadCtxStmt te fnName allowLocalBind ctxInScope i
          pure (some i', s')
        | none => pure (none, ctxInScope)
      let c'? ← c?.mapM (threadCtxExpr te fnName fScope)
      let st'? ← st?.mapM fun st => do pure (← threadCtxStmt te fnName allowLocalBind fScope st).1
      let (b', _) ← threadCtxStmt te fnName allowLocalBind fScope b
      pure (.forStmt i'? c'? st'? b', ctxInScope)
    | .switchStmt scrut arms =>
      let scrut' ← threadCtxExpr te fnName ctxInScope scrut
      let arms' ← arms.mapM fun arm => do
        let (b', _) ← threadCtxStmtList te fnName allowLocalBind ctxInScope arm.body
        pure { arm with body := b' }
      pure (.switchStmt scrut' arms', ctxInScope)
    | .retStmt vals =>
      pure (.retStmt (← vals.mapM (threadCtxExpr te fnName ctxInScope)), ctxInScope)
    | .labelStmt lbl inner =>
      let (inner', next) ← threadCtxStmt te fnName allowLocalBind ctxInScope inner
      pure (.labelStmt lbl inner', next)
    | .assumeStmt c => pure (.assumeStmt (← threadCtxExpr te fnName ctxInScope c), ctxInScope)
    | .checkStmt c ln => pure (.checkStmt (← threadCtxExpr te fnName ctxInScope c) ln, ctxInScope)
    | .assertStmt c ln => pure (.assertStmt (← threadCtxExpr te fnName ctxInScope c) ln, ctxInScope)
    | .staticAssertStmt c msg =>
      pure (.staticAssertStmt (← threadCtxExpr te fnName ctxInScope c) msg, ctxInScope)
end

private def threadContextParamC0 (sym5 : SymbolTable) (unit5b : CppUnit)
    (addrTakenInl : Std.HashSet String) (tu : TranslationUnit) : Except String TranslationUnit := do
  let some (ctxNm, ctxQualTy) := sym5.contextParam | return tu
  let ctxC0Ty ← lowerQualTypeToC0 sym5 false ctxQualTy
  let mut tdMap : Std.HashMap String C0Type := {}
  let mut allDeclaredFns : Std.HashSet String := {}
  let mut definedFns : Std.HashSet String := {}
  for d in tu.decls do
    match d with
    | .typedef nm ty => tdMap := tdMap.insert nm ty
    | .fnDecl sig => allDeclaredFns := allDeclaredFns.insert sig.name
    | .fnDef fn =>
      allDeclaredFns := allDeclaredFns.insert fn.name
      definedFns := definedFns.insert fn.name
    | _ => pure ()
  let resolvedCtxTy := resolveC0Typedef tdMap ctxC0Ty
  let layout? := (C0.buildLayoutEnv tu).toOption
  let ctxSlots := match layout? with
    | some lay => match C0.lowerParamTys lay ctxC0Ty with
      | .ok ts => ts.length
      | .error _ => 0
    | none => 1
  if ctxSlots != 1 then
    throw (s!"contextParam '{ctxNm}': type {repr ctxC0Ty} must lower to 1 C0 register slot " ++
      s!"(got {ctxSlots})")
  let countParamSlots (ps : List C0Type) : Nat :=
    match layout? with
    | some lay =>
      ps.foldl (fun acc pt =>
        let w := match C0.lowerParamTys lay pt with
          | .ok ts => ts.length
          | .error _ => 1
        acc + w) 0
    | none => ps.length
  let checkParamCap (desc : String) (ps : List C0Type) : Except String Unit := do
    let slots := max ps.length (countParamSlots ps)
    if slots > 6 then
      throw (s!"contextParam '{ctxNm}': {desc} has {slots} lowered parameters after " ++
        s!"injecting '{ctxNm}', exceeding the 6-parameter C0 ABI limit")
  let mut externCFns : Std.HashSet String := sym5.externCNames
  for (nm, fi) in sym5.fnByMangled.toList do
    if fi.isExternC then externCFns := externCFns.insert nm
  for d in unit5b.decls do
    if let .fnDecl fd := d then
      if fd.isExternC then externCFns := externCFns.insert fd.name
  let addrTakenFns := collectAddrTakenFnsC0 tu allDeclaredFns addrTakenInl
  for nm in addrTakenFns.toList do
    if !externCFns.contains nm && !definedFns.contains nm then
      throw (s!"contextParam '{ctxNm}': address-taken external function '{nm}' must be " ++
        "declared 'extern \"C\"' to be used as a C-ABI function pointer")
  let ctxFnSet : Std.HashSet String := allDeclaredFns.fold (fun acc nm =>
    if !externCFns.contains nm && !addrTakenFns.contains nm then acc.insert nm else acc) {}
  let mut ctxCallTables : Std.HashSet String := {}
  let mut callTablesOut : List CallTableDecl := []
  for td in tu.callTables do
    let anyIn := td.targets.any (ctxFnSet.contains ·)
    let allIn := !td.targets.isEmpty && td.targets.all (ctxFnSet.contains ·)
    if anyIn && !allIn then
      throw (s!"contextParam '{ctxNm}': call_table '{td.name}' mixes context-threaded " ++
        "and non-context-threaded targets")
    if allIn then
      let newPs := ctxC0Ty :: td.paramTys
      checkParamCap s!"call_table '{td.name}'" newPs
      ctxCallTables := ctxCallTables.insert td.name
      callTablesOut := callTablesOut ++ [{ td with paramTys := newPs }]
    else
      callTablesOut := callTablesOut ++ [td]
  let te : CtxThreadEnv := {
    ctxNm, ctxC0Ty, resolvedCtxTy, tdMap, ctxFnSet, ctxCallTables
  }
  let mut declsOut : Array C0.Decl := #[]
  for d in tu.decls do
    match d with
    | .fnDecl sig =>
      if ctxFnSet.contains sig.name then
        if sig.params.any (fun (_, nm?) => nm? == some ctxNm) then
          throw (s!"contextParam '{ctxNm}': non-extern \"C\" declaration '{sig.name}' " ++
            s!"cannot explicitly declare parameter '{ctxNm}'")
        let newParams := (ctxC0Ty, some ctxNm) :: sig.params
        checkParamCap s!"declaration '{sig.name}'" (newParams.map (·.1))
        declsOut := declsOut.push (.fnDecl { sig with params := newParams })
      else
        declsOut := declsOut.push d
    | .fnDef fn =>
      if ctxFnSet.contains fn.name then
        if fn.params.any (fun (_, nm) => nm == ctxNm) then
          throw (s!"contextParam '{ctxNm}': non-extern \"C\" function '{fn.name}' " ++
            s!"cannot explicitly declare parameter '{ctxNm}'")
        let newParams := (ctxC0Ty, ctxNm) :: fn.params
        checkParamCap s!"function '{fn.name}'" (newParams.map (·.1))
        let (body', _) ← threadCtxStmtList te fn.name false true fn.body
        declsOut := declsOut.push (.fnDef { fn with params := newParams, body := body' })
      else
        let mut initInScope := false
        for (pTy, pNm) in fn.params do
          if pNm == ctxNm then
            if resolveC0Typedef tdMap pTy != resolvedCtxTy then
              throw (s!"contextParam '{ctxNm}': parameter '{ctxNm}' of '{fn.name}' has " ++
                s!"incompatible type {repr pTy} (expected {repr ctxC0Ty})")
            initInScope := true
        let (body', _) ← threadCtxStmtList te fn.name true initInScope fn.body
        declsOut := declsOut.push (.fnDef { fn with body := body' })
    | other => declsOut := declsOut.push other
  pure { decls := declsOut.toList, callTables := callTablesOut }

/-! ## Public 7-Pass Compilation Entry Points -/

private def checkStackEscapesInUnit (sym : SymbolTable) (unit : CppUnit) : Except String Unit :=
  checkNoStackPointerEscapeUnit sym unit

private def parseAndPreprocessCpp0 (tuIdx : Nat) (src : String)
    (headers : Std.HashMap String String := {}) (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (CppUnit × ConstexprFnTable) := do
  -- Pass 0: Lex + Parse
  let rawCtx? ← contextParam?.mapM parseContextParamRaw
  let unit0 ← parseCpp0 src headers (realFnPtr := realFnPtr)
  -- Pass 0.5a: Anonymous namespaces -> per-TU internal static symbols
  let unit0a := desugarAnonNamespaces (mkAnonNsName src tuIdx) unit0
  -- Pass 0.6: User-defined template monomorphization & deferred dimension resolution
  let unit0m ← monomorphizeTemplates unit0a (realFnPtr := realFnPtr) (contextParam? := rawCtx?)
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
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String PreFnTableTu := do
  -- Pass 1a: Preliminary namespaces, aliases, constexprs & struct layouts
  let (unit1a, sym1a0) ←
    resolveNamespacesAndCollect unit0b forcedOverloadedStems (realFnPtr := realFnPtr)
  let sym1a ← match contextParam? with
    | none => pure sym1a0
    | some cfg =>
      let rawCtx ← parseContextParamRaw cfg
      let resolvedCtx ← resolveContextParamInSym sym1a0 rawCtx
      pure { sym1a0 with contextParam := some resolvedCtx }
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
  -- Pass 3: Unified bottom-up checking & move lowering
  let bHooks := buildBoringHooks boringReg
  let hooks :=
    (((bHooks.compose moveHooks).compose fnEraseHooks).compose fnPtrHooks).compose
      (buildFullHooks extraHooks)
  let unit3a ← checkAndResolveBodies hooks sym3 unit2
  let unit3b ← checkClassBodies hooks sym3 unit3a
  let (unit3c0, sym3b0) ← checkAndLowerMoves hooks sym3 moveTbl unit3b
  pure { tuIdx, unit3c0, sym3b0, hPlan, vtables }

private def compilePreprocessedCpp0StageB (st : PreFnTableTu)
    (fnRefPlan? : Option GlobalFnRefPlan := none) : Except String CompiledTuInfo := do
  -- Pass 3.5a: Real 8-byte function-pointer indirect lowering & ABI validation
  let (unit3c1, sym3b1, addrTakenInl) ←
    resolveFnPtrTables st.sym3b0 st.unit3c0
  -- Pass 3.5b: Type-erased `cpp0::function_ref` thunks, temp hoisting, & indirect calls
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
    finalizeCallTablesAndTopoSort (st.vtables ++ fnRefTables) sym5a unit5b0
  let fnAttrs ← collectCppInlineAttrsChecked unit5b
  let staticConstTables : Std.HashSet String :=
    unit5b.decls.foldl (fun acc d =>
      match d with
      | .constTable td => if td.isStatic then acc.insert td.name else acc
      | _ => acc) {}
  -- Pass 6: Lower two-tier T& / const T& references & emit pure C0.TranslationUnit
  let c0Tu0 ← lowerRefsAndEmitC0 sym5 unit5b
  -- Pass 6.5: Optional scoped `contextParam` parameter/call threading (slot 0, <= 6 ABI cap)
  let c0Tu ← threadContextParamC0 sym5 unit5b addrTakenInl c0Tu0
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
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (TranslationUnit × FnInlineAttrs) := do
  let (unit0b, ceFns) ← parseAndPreprocessCpp0 tuIdx src headers (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  let stA ← compilePreprocessedCpp0StageA tuIdx unit0b ceFns extraHooks
    (realFnPtr := realFnPtr) (contextParam? := contextParam?)
  let info ← compilePreprocessedCpp0StageB stA
  pure (info.tu, info.attrs)

/-- Compile C++0 source with the full pipeline, returning both the lowered `C0.TranslationUnit`
and its `FnInlineAttrs` extracted from C++0 surface attributes. -/
public def compileCpp0ToC0WithAttrs (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (TranslationUnit × FnInlineAttrs) :=
  compileCpp0ToC0WithAttrsAtIdx 0 src headers extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)

/-- Run the complete 7-pass C++0 → `C0.TranslationUnit` compiler pipeline, uniting:
* Pass 0: `Lexer` + `Parser` + `Cxx17Sugar` (`namespace { }`, `constexpr` fns, `if constexpr`,
  nested `C::Sub`, `using Base::Base`, `static_assert`)
* Pass 1: `Mangle.resolveNamespacesAndCollect` + `BoringContainers.lowerBoringContainers` +
  `ClassRaii.collectClasses` + `MoveSem.collectMoveSemantics` + `OverloadStd.collectOperators`
* Pass 2: `StdTypes.expandSugar` (`TRY`, `TRY_VOID`, range-`for`, `std::swap`)
* Pass 3: `ConstRef.checkAndResolveBodies` + `ClassRaii.checkClassBodies` +
  `MoveSem.checkAndLowerMoves`
* Pass 4: `ClassRaii.insertRaiiDtors` + `MoveSem.pruneMovedDtors`
* Pass 5: `ClassRaiiLower.lowerClassesAndSroaWithSym` + `StdTypes.lowerStdTypesWithSym`
* Pass 6: `ConstRef.lowerRefsAndEmitC0` (two-tier `T&` / `const T&` ABI) -/
public def compileCpp0ToC0 (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String TranslationUnit := do
  pure (← compileCpp0ToC0WithAttrsAtIdx 0 src headers extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)).1

/-- Separately compile multiple C++0 translation units `(source, headers)` and merge both their
`C0.TranslationUnit`s and their `FnInlineAttrs`. -/
public def compileCpp0MultiToC0WithAttrs (units : List (String × Std.HashMap String String))
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (TranslationUnit × FnInlineAttrs) := do
  if !realFnPtr then
    throw "realFnPtr := false (closed-world u32 function pointers) is retired in Phase FN-4"
  if units.isEmpty then
    throw "compileCpp0MultiToC0: expected at least one C++0 translation unit"
  let prepped ← units.zipIdx.mapM fun ((src, hdrs), idx) => do
    let (u0b, ce) ← parseAndPreprocessCpp0 idx src hdrs (realFnPtr := realFnPtr)
      (contextParam? := contextParam?)
    pure (idx, u0b, ce)
  let isMulti := units.length > 1
  let forcedOv ←
    if isMulti then
      let ovMaps ← prepped.mapM fun (_, u0b, _) => collectPreMangleOverloads u0b
      pure (collectMultiTuOverloadedStems ovMaps)
    else pure {}
  let stageAList ← prepped.mapM fun (idx, u0b, ce) =>
    compilePreprocessedCpp0StageA idx u0b ce extraHooks forcedOv isMulti (realFnPtr := realFnPtr)
      (contextParam? := contextParam?)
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
  let fnRefPlan? := some (buildGlobalFnRefPlan tuSymUnits tuPrivStatics)
  let compiled ← stageAList.mapM fun stA =>
    compilePreprocessedCpp0StageB stA fnRefPlan?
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
public def compileCpp0MultiToC0 (units : List (String × Std.HashMap String String))
    (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String TranslationUnit := do
  pure (← compileCpp0MultiToC0WithAttrs units extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)).1

/-- Compile C++0 source with the full 7-pass pipeline and pretty-print desugared C0 source. -/
public def compileCpp0ToC0Str (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String String :=
  desugarCpp0With (fun s h => compileCpp0ToC0 s h extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)) src headers

/-- Compile C++0 source with the full 7-pass pipeline and emit C0 structs/enums only
(matching `C0.RecordBytesElab.elabC0RecordBytes`). -/
def compileCpp0StructsOnly (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String String := do
  let tu ← compileCpp0ToC0 src headers extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  pure (emitC0StructsOnly tu)

/-- Compile C++0 source with the full 7-pass pipeline and lower directly to `C0.LModule`. -/
public def lowerCpp0ToLModule (src : String) (headers : Std.HashMap String String := {})
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (extraHooks : ResolveHooks := {})
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : Except String LModule := do
  let tu ← compileCpp0ToC0 src headers extraHooks (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

/-- Compile C++0 source straight to `C0.TFlatFn`s (with `TFlat.wfCheck` verified and surface
`InlineHint`s applied on every fn). -/
public def compileCpp0ToTFlatFns (src : String) (headers : Std.HashMap String String := {})
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (List C0.TFlatFn) := do
  let (tu, fnAttrs) ← compileCpp0ToC0WithAttrs src headers (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  let lmod ← lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
  let tfs ← lmod.fns.mapM (C0.lFnToTFlatFn exits)
  pure (tfs.map (applyInlineHintsTFlatFn fnAttrs))

/-- Compile C++0 source straight to well-formed `LeanQbe.T.Fn`s (`C0.tflatFnsToFns_wf`). -/
public def compileCpp0ToFns (src : String) (headers : Std.HashMap String String := {})
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (List Fn) :=
  match compileCpp0ToTFlatFns src headers exits (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (realFnPtr := realFnPtr) (contextParam? := contextParam?) with
  | .ok tfs => .ok (C0.tflatFnsToFns tfs)
  | .error e => .error e

/-- Compile multiple C++0 translation units straight to `C0.TFlatFn`s. -/
public def compileCpp0MultiToTFlatFns (units : List (String × Std.HashMap String String))
    (exits : List Sym := []) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) :
    Except String (List C0.TFlatFn) := do
  let (tu, fnAttrs) ← compileCpp0MultiToC0WithAttrs units (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  let lmod ← lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
  let tfs ← lmod.fns.mapM (C0.lFnToTFlatFn exits)
  pure (tfs.map (applyInlineHintsTFlatFn fnAttrs))

end LeanQbe.T.Frontend.C0.Cpp
