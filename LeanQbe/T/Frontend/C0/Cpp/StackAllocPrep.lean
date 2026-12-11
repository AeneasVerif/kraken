/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Stack-Allocation Preparation & Escape Analysis (`Cpp.StackAllocPrep`)

Pure (non-`meta`) helper analyses supporting SA-4 addressable stack objects and `CPP-LAM-3`
`[&local]` / `cpp0::function_ref` stack-slot promotion:
* `collectAddrTakenVarNames`: collects every local identifier whose address is taken via `&x`,
  `&x.f...`, or that is bound to a reference / passed as a `T &` / `cpp0::function_ref` argument.
  Used by `ConstRef`, `ClassRaii`, and `ClassRaiiLower` to promote address-taken `.regHandle` and
  `.sroa` local class/struct objects onto `Expr.stackalloc` (while keeping non-address-taken
  locals in pure SSA registers and keeping bare `&scalar` fail-closed).
* `checkNoStackPointerEscape`: forward taint pass rejecting returning pointers derived from local
  stack storage (`&local`, local arrays, `p + off`, casts, ternaries) or storing them through
  non-local parameter pointers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 0. Shared `cpp0::function_ref` Sentinel & Signature Lookup Helpers -/

def fnRefClsPrefix : String := "__cpp0_fnref_"
def fnRefSigMethName : String := "__fnref_sig"
def fnRefCtorSentinelPfx : String := "__cpp0_fnref_ctor__:"
def fnRefCallSentinelPfx : String := "__cpp0_fnref_call__:"
def fnRefBindNullPfx : String := "__cpp0_fnref_bind_null__:"
def fnRefBindStaticPfx : String := "__cpp0_fnref_bind_static__:"
def fnRefBindObjPfx : String := "__cpp0_fnref_bind_obj__:"
def fnRefBindTempPfx : String := "__cpp0_fnref_bind_temp__:"

def mkFnRefCtorSentinel (cls : String) : String := s!"{fnRefCtorSentinelPfx}{cls}"
def mkFnRefCallSentinel (cls : String) : String := s!"{fnRefCallSentinelPfx}{cls}"
def mkFnRefBindNullSentinel (cls : String) : String := s!"{fnRefBindNullPfx}{cls}"
def mkFnRefBindStaticSentinel (cls tgt : String) : String := s!"{fnRefBindStaticPfx}{cls}:{tgt}"
def mkFnRefBindObjSentinel (cls callableCls opCallMangled : String) (isConst : Bool) : String :=
  s!"{fnRefBindObjPfx}{cls}:{callableCls}:{opCallMangled}:{if isConst then "1" else "0"}"
def mkFnRefBindTempSentinel (cls callableCls opCallMangled : String) : String :=
  s!"{fnRefBindTempPfx}{cls}:{callableCls}:{opCallMangled}"

/-- Recognize a synthesized `struct __cpp0_fnref_<sigKey>` type in `sym`, returning
`(clsName, retTy, paramTys)` from its marker `__fnref_sig` method. -/
def lookupFnRefSig? (sym : SymbolTable) (qt : QualType) :
    Option (String × QualType × List QualType) :=
  match qt.stripRef.ty with
  | .structTag [cls] _ | .named [cls] _ =>
    if cls.startsWith fnRefClsPrefix then
      match sym.classes.get? cls with
      | some ci =>
        match ci.methods.get? fnRefSigMethName with
        | some [mi] => some (cls, mi.retTy, mi.params.map (·.ty))
        | _ => none
      | none => none
    else none
  | _ => none

/-! ## 1. Address-Taken & Reference-Bound Local Scanner -/

/-- Return the root local variable name if `e` is `nm` or a field chain `nm.f1.f2`. -/
partial def rootVarOfFieldChain? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => rootVarOfFieldChain? b
  | _ => none

private partial def exprTakesAddrIn (acc : Std.HashSet String)
    (e : CppExpr) : Std.HashSet String :=
  let acc1 := match e with
    | .unary .addrOf sub =>
      match rootVarOfFieldChain? sub with
      | some nm => acc.insert nm
      | none => acc
    | _ => acc
  AstMap.foldExprChildren exprTakesAddrIn acc1 e

private def lvalTakesAddrIn (acc : Std.HashSet String)
    (lv : CppLVal) : Std.HashSet String :=
  AstMap.foldLValExprs exprTakesAddrIn acc lv

private def classIsValueReg (ci : ClassInfo) : Bool :=
  !ci.isUnion && !ci.isPolymorphic &&
    (ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8)

private def constRefNeedsMemBacking (sym : SymbolTable) : Nat → QualType → Bool
  | 0, _ => true
  | fuel + 1, inner =>
    if !inner.isConst then true
    else
      match inner.ty with
      | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ => false
      | .structTag p _ | .named p _ =>
        let key := manglePath p
        match sym.classes.get? key with
        | some ci => !classIsValueReg ci
        | none =>
          match sym.typedefs.get? key with
          | some target => constRefNeedsMemBacking sym fuel { target with isConst := true }
          | none =>
            if sym.enums.contains key then false
            else
              match p.getLast? with
              | some raw =>
                let matching := sym.classes.toList.filterMap fun (_, ci) =>
                  if ci.rawName == raw then some ci else none
                if !matching.isEmpty && matching.all classIsValueReg then false
                else if sym.enums.toList.any (fun (_, ei) =>
                    ei.canonName == raw || ei.canonName.endsWith s!"__{raw}") then false
                else true
              | none => true
      | _ => true

private partial def collectLocalDeclTysStmt (acc : Std.HashMap String QualType)
    (s : CppStmt) : Std.HashMap String QualType :=
  let acc1 := match s with
    | .decl ty nm _ | .ctorDecl ty nm _ => acc.insert nm ty
    | .autoDecl _ nm (.ctorCall ty _) => acc.insert nm ty
    | _ => acc
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) collectLocalDeclTysStmt acc1 s

private def refDeclNeedsMemBacking (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (inner : QualType) (initE : CppExpr) : Bool :=
  if !inner.isConst then true
  else if inner.ty == .auto then
    match initE with
    | .var nm =>
      match localTys.get? nm with
      | some vty => constRefNeedsMemBacking sym 8 { vty with isConst := true }
      | none => false
    | _ => false
  else constRefNeedsMemBacking sym 8 inner

private partial def stmtTakesAddrIn (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (state : Std.HashSet String × List (String × String))
    (s : CppStmt) : Std.HashSet String × List (String × String) :=
  let (acc0, edges0) := state
  let (acc1, edges1) := match s with
    | .decl ty refNm (.expr initE) | .autoDecl ty refNm initE =>
      match ty.ty with
      | .ref inner =>
        match rootVarOfFieldChain? initE with
        | some nm =>
          if refDeclNeedsMemBacking sym localTys inner initE then (acc0.insert nm, edges0)
          else (acc0, (refNm, nm) :: edges0)
        | none => (acc0, edges0)
      | _ => (acc0, edges0)
    | _ => (acc0, edges0)
  AstMap.foldStmtChildren
    (fun (a, es) e => (exprTakesAddrIn a e, es))
    (fun (a, es) lv => (lvalTakesAddrIn a lv, es))
    (stmtTakesAddrIn sym localTys)
    (acc1, edges1) s

private def propagateValRefEdges (edges : List (String × String))
    (acc0 : Std.HashSet String) : Std.HashSet String :=
  if edges.isEmpty then acc0
  else
    let rec go : Nat → Std.HashSet String → Std.HashSet String
      | 0, acc => acc
      | fuel + 1, acc =>
        let (acc', changed) := edges.foldl (fun (s, ch) (refNm, rootNm) =>
          if s.contains refNm && !s.contains rootNm then (s.insert rootNm, true)
          else (s, ch)) (acc, false)
        if changed then go fuel acc' else acc'
    go edges.length acc0

private def markRefCallArgs (includeFnRef : Bool) (acc0 : Std.HashSet String)
    (params : List ParamDecl) (args : List CppExpr) : Std.HashSet String :=
  (params.zip args).foldl (fun acc (p, a) =>
    let needsMemArg :=
      match p.ty.ty with
      | .ref inner => !inner.isConst || (includeFnRef && (isFnRefType? inner).isSome)
      | _ => includeFnRef && ((isFnRefType? p.ty).isSome ||
        match p.ty.ty with
        | .structTag [cnm] _ | .named [cnm] _ => cnm.startsWith "__cpp0_fnref_"
        | _ => false)
    if needsMemArg then
      match rootVarOfFieldChain? a with
      | some nm => acc.insert nm
      | none => acc
    else acc) acc0

private partial def scanRefCallExpr (sym : SymbolTable) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (e : CppExpr) : Std.HashSet String :=
  let acc1 := match e with
    | .call fn _ args =>
      let stem := manglePath fn
      let cands : List FnInfo :=
        match sym.fnByMangled.get? stem with
        | some fi => [fi]
        | none =>
          let ovs := sym.fnOverloads.getD stem []
          if !ovs.isEmpty then ovs
          else match fn.getLast? with
            | some raw =>
              let byRaw := sym.fnOverloads.getD raw []
              if !byRaw.isEmpty then byRaw
              else sym.fnByMangled.toList.filterMap fun (_, fi) =>
                if fi.rawName == raw then some fi else none
            | none => []
      cands.foldl (fun a fi => markRefCallArgs includeFnRef a fi.params args) acc0
    | .methodCall _ meth args | .arrowMethodCall _ meth args =>
      sym.classes.toList.foldl (fun a (_, ci) =>
        (ci.methods.getD meth []).foldl
          (fun a2 mi => markRefCallArgs includeFnRef a2 mi.params args) a) acc0
    | .ctorCall ty args =>
      match ty.stripRef.ty with
      | .structTag [nm] _ | .named [nm] _ =>
        match sym.classes.get? nm with
        | some ci =>
          ci.ctors.foldl (fun a ctor => markRefCallArgs includeFnRef a ctor.params args) acc0
        | none => acc0
      | _ => acc0
    | _ => acc0
  AstMap.foldExprChildren (scanRefCallExpr sym includeFnRef) acc1 e

private def scanRefCallLVal (sym : SymbolTable) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
  AstMap.foldLValExprs (scanRefCallExpr sym includeFnRef) acc0 lv

private partial def scanRefCallStmt (sym : SymbolTable) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (s : CppStmt) : Std.HashSet String :=
  let acc1 := match s with
    | .ctorDecl ty _ args =>
      match ty.stripRef.ty with
      | .structTag [nm] _ | .named [nm] _ =>
        match sym.classes.get? nm with
        | some ci =>
          ci.ctors.foldl (fun a ctor => markRefCallArgs includeFnRef a ctor.params args) acc0
        | none => acc0
      | _ => acc0
    | .decl ty _ (.expr initE) =>
      let isFnRef := includeFnRef && ((isFnRefType? ty).isSome ||
        match ty.stripRef.ty with
        | .structTag [cnm] _ | .named [cnm] _ => cnm.startsWith "__cpp0_fnref_"
        | _ => false)
      if isFnRef then
        match rootVarOfFieldChain? initE with
        | some nm => acc0.insert nm
        | none => acc0
      else acc0
    | .assign _ none rhs =>
      match rhs with
      | .call [fn] _ args =>
        if includeFnRef && fn.startsWith "__cpp0_fnref_bind" then
          args.foldl (fun a arg =>
            match rootVarOfFieldChain? arg with
            | some nm => a.insert nm
            | none => a) acc0
        else acc0
      | _ => acc0
    | _ => acc0
  AstMap.foldStmtChildren (scanRefCallExpr sym includeFnRef)
    (scanRefCallLVal sym includeFnRef) (scanRefCallStmt sym includeFnRef) acc1 s

/-- Scan statement list `ss` for every variable name whose address is taken (`&x`, `&x.f`) or
that is bound directly to a local reference (`T & r = x;`) or passed to a function/method/ctor
whose parameter expects a memory-backed reference (or, before Pass 3.5b, `cpp0::function_ref`).
Note: only class/struct/union locals (NOT scalars) are promoted by callers, preserving bare
`&scalar` fail-closed diagnostics! -/
def collectAddrTakenInStmts (sym : SymbolTable) (ss : List CppStmt)
    (includeFnRef : Bool := true) : Std.HashSet String :=
  let localTys := ss.foldl collectLocalDeclTysStmt {}
  let (base, valRefEdges) := ss.foldl (stmtTakesAddrIn sym localTys) ({}, [])
  let withCalls := ss.foldl (scanRefCallStmt sym includeFnRef) base
  propagateValRefEdges valRefEdges withCalls

/-! ## 2. Fail-Closed Stack-Pointer Escape Checker (`checkNoStackPointerEscape`) -/

private structure EscapeCtx : Type where
  sym : SymbolTable
  paramPtrs : Std.HashSet String := {}
  localNames : Std.HashSet String := {}
  localArrays : Std.HashSet String := {}
  taintedPtrs : Std.HashSet String := {}
  localRefClosures : Std.HashSet String := {}

private partial def exprIsStackDerived (ctx : EscapeCtx) (e : CppExpr) : Bool :=
  match e with
  | .var nm => ctx.taintedPtrs.contains nm || ctx.localArrays.contains nm
  | .unary .addrOf sub =>
    match rootVarOfFieldChain? sub with
    | some nm => ctx.localNames.contains nm && !ctx.paramPtrs.contains nm
    | none =>
      match sub with
      | .index arr _ => exprIsStackDerived ctx arr
      | _ => false
  | .cast _ sub | .staticCast _ sub | .reinterpretCast _ sub => exprIsStackDerived ctx sub
  | .binary .add l r => exprIsStackDerived ctx l || exprIsStackDerived ctx r
  | .binary .sub l _ => exprIsStackDerived ctx l
  | .ternary _ t f => exprIsStackDerived ctx t || exprIsStackDerived ctx f
  | .call [fn] _ args =>
    (fn.endsWith "__ctor__sroa" && fn.startsWith fnRefClsPrefix &&
      args.any (exprIsStackDerived ctx)) ||
    (fn.startsWith fnRefBindObjPfx && args.any fun a =>
      match rootVarOfFieldChain? a with
      | some nm => ctx.localNames.contains nm && !ctx.paramPtrs.contains nm
      | none => exprIsStackDerived ctx a)
  | _ => false

private def isLocalRefClosureType (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .structTag [nm] _ | .named [nm] _ =>
    nm.startsWith "__cpp0_fnref_" ||
      match sym.classes.get? nm with
      | some _ => false
      | none => false
  | _ => false

private def lvalWritesThroughParamPtr (ctx : EscapeCtx) : CppLVal → Bool
  | .deref p | .arrow p _ =>
    match p with
    | .var nm => ctx.paramPtrs.contains nm
    | .binary .add (.var nm) _ | .binary .sub (.var nm) _ => ctx.paramPtrs.contains nm
    | _ => false
  | .index (.var nm) _ => ctx.paramPtrs.contains nm
  | .dot b _ => lvalWritesThroughParamPtr ctx b
  | _ => false

mutual
  private partial def checkEscapeStmtList (ctx0 : EscapeCtx) (retTy : QualType)
      (retIsPtr : Bool) (ss : List CppStmt) : Except String EscapeCtx := do
    let mut ctx := ctx0
    for s in ss do
      ctx ← checkEscapeStmt ctx retTy retIsPtr s
    pure ctx

  private partial def checkEscapeStmt (ctx : EscapeCtx) (retTy : QualType) (retIsPtr : Bool)
      (s : CppStmt) : Except String EscapeCtx := do
    match s with
    | .block ss =>
      let _ ← checkEscapeStmtList ctx retTy retIsPtr ss
      pure ctx
    | .decl ty nm init =>
      let isArr := !ty.isRef && (ty.ty matches .array _ _)
      let isLocalRef := ty.isRef && match init with
        | .expr e =>
          match rootVarOfFieldChain? e with
          | some root => ctx.localNames.contains root
          | none => exprIsStackDerived ctx e
        | _ => false
      let tainted := match init with
        | .expr e => exprIsStackDerived ctx e
        | _ => false
      let locRefCls := match init with
        | .expr (.var src) => ctx.localRefClosures.contains src
        | .expr e =>
          (ty.stripRef.ty matches .structTag [_] _) && isLocalRefClosureType ctx.sym ty &&
            exprIsStackDerived ctx e
        | _ => false
      let next : EscapeCtx := {
        ctx with
        paramPtrs := ctx.paramPtrs.erase nm
        localNames := if isLocalRef || !ty.isRef then ctx.localNames.insert nm else ctx.localNames
        localArrays := if isArr then ctx.localArrays.insert nm else ctx.localArrays.erase nm
        taintedPtrs := if tainted then ctx.taintedPtrs.insert nm else ctx.taintedPtrs.erase nm
        localRefClosures :=
          if locRefCls then ctx.localRefClosures.insert nm else ctx.localRefClosures.erase nm
      }
      pure next
    | .assign lv none rhs =>
      if lvalWritesThroughParamPtr ctx lv && exprIsStackDerived ctx rhs then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      match lv with
      | .var nm =>
        let tainted := exprIsStackDerived ctx rhs
        let nextT := if tainted then ctx.taintedPtrs.insert nm else ctx.taintedPtrs.erase nm
        pure { ctx with taintedPtrs := nextT }
      | _ => pure ctx
    | .ifStmt _ t e? =>
      let _ ← checkEscapeStmt ctx retTy retIsPtr t
      if let some el := e? then
        let _ ← checkEscapeStmt ctx retTy retIsPtr el
      pure ctx
    | .whileStmt _ b | .doWhileStmt b _ =>
      let _ ← checkEscapeStmt ctx retTy retIsPtr b
      pure ctx
    | .forStmt i? _ _ b =>
      let fCtx ← match i? with
        | some (.block ss) => checkEscapeStmtList ctx retTy retIsPtr ss
        | some i => checkEscapeStmt ctx retTy retIsPtr i
        | none => pure ctx
      let _ ← checkEscapeStmt fCtx retTy retIsPtr b
      pure ctx
    | .switchStmt _ arms =>
      for arm in arms do
        let _ ← checkEscapeStmtList ctx retTy retIsPtr arm.body
      pure ctx
    | .labelStmt _ inner => checkEscapeStmt ctx retTy retIsPtr inner
    | .retStmt vals =>
      for v in vals do
        if exprIsStackDerived ctx v then
          if retIsPtr then
            throw "cannot return pointer to local stack storage (dangling stack pointer)"
          else if (lookupFnRefSig? ctx.sym retTy).isSome then
            throw ("cannot return cpp0::function_ref referencing local callable " ++
              "(dangling stack reference)")
      pure ctx
    | _ => pure ctx
end

/-- Verify that a function body does not return pointers to local stack storage (`&local` or local
arrays) or store stack-derived pointers directly through pointer parameters. -/
def checkNoStackPointerEscape (sym : SymbolTable) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) : Except String Unit := do
  let mut pPtrs : Std.HashSet String := {}
  for p in params do
    if let some nm := p.name then
      if p.ty.isPtr || p.ty.isRef then
        pPtrs := pPtrs.insert nm
  let retIsPtr := retTy.isPtr || retTy.isRef
  let ctx0 : EscapeCtx := { sym, paramPtrs := pPtrs }
  let _ ← checkEscapeStmtList ctx0 retTy retIsPtr body
  pure ()

end LeanQbe.T.Frontend.C0.Cpp
