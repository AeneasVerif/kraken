/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.Abi16B
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrepInfer
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# C++0 Stack-Allocation Preparation (`Cpp.StackAllocPrep`)

Pure (non-`meta`) helper analyses supporting SA-4 addressable stack objects and `CPP-LAM-3`
`[&local]` / `cpp0::function_ref` stack-slot promotion:
* Shared `cpp0::function_ref` sentinel, hierarchy lookup, and alias-scan helpers.
* `collectAddrTakenInStmts`: collects every local identifier whose address is taken via `&x`,
  `&x.f...`, or that is bound to a memory-backed reference / passed as a `T &` / memory-backed
  `const T &` / `cpp0::function_ref` argument (skipping unevaluated `sizeof(...)` operands).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 0. Shared Field-Chain & Strict-Aliasing Helpers -/

/-- Return the root local variable name if `e` is `nm` or a field chain `nm.f1.f2`. -/
public partial def rootVarOfFieldChain? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => rootVarOfFieldChain? b
  | _ => none

/-- Return all root local variable names across field chains and ternary `c ? a : b` branches. -/
public partial def rootVarsOfFieldChain : CppExpr → List String
  | .var nm => [nm]
  | .field b _ => rootVarsOfFieldChain b
  | .ternary _ t f => rootVarsOfFieldChain t ++ rootVarsOfFieldChain f
  | _ => []

private def unwrapScalarAlias (sym : SymbolTable) : Nat → CppType → CppType
  | 0, t => t
  | d + 1, t =>
    match t with
    | .enumTag p _ | .named p _ =>
      let nm := manglePath p
      match sym.enums.get? nm with
      | some ei => unwrapScalarAlias sym d ei.baseTy.ty
      | none =>
        match sym.typedefs.get? nm with
        | some tgt => unwrapScalarAlias sym d tgt.ty
        | none => t
    | _ => t

private def isCharOrVoidAlias (sym : SymbolTable) (t : CppType) : Bool :=
  match unwrapScalarAlias sym 8 t with
  | .void | .int false 8 | .int true 8 => true
  | _ => false

private def sameScalarAlias (sym : SymbolTable) (a b : CppType) : Bool :=
  let a := unwrapScalarAlias sym 8 a
  let b := unwrapScalarAlias sym 8 b
  if a == b then true
  else match a, b with
    | .int _ w1, .int _ w2 => w1 == w2
    | .ptr _, .ptr _ => true
    | _, _ => false

/-- Symmetric strict-aliasing and aggregate-subobject containment check: returns `true`
if writing to an lvalue of type `writeTy` may alias an object of type `readTy`. -/
public def typesMayAlias (sym : SymbolTable) (readTy writeTy : CppType) : Bool :=
  if isCharOrVoidAlias sym readTy || isCharOrVoidAlias sym writeTy then true
  else
    let rec contain (depth : Nat) (haystack needle : CppType) : Bool :=
      match depth with
      | 0 => true
      | d + 1 =>
        if sameScalarAlias sym haystack needle then true
        else match haystack with
          | .array elem _ | .span elem | .optional elem
          | .boringArray elem | .inplaceVector elem _ =>
            contain d elem.ty needle
          | .tuple ts => ts.any (fun t => contain d t.ty needle)
          | .anonAggregate _ flds => flds.any (fun fi => contain d fi.ty.ty needle)
          | .expected ok err => contain d ok.ty needle || contain d err.ty needle
          | .structTag p _ | .unionTag p _ | .named p _ =>
            let nm := manglePath p
            match sym.classes.get? nm with
            | some ci =>
              ci.fields.any (fun fi => contain d fi.ty.ty needle) ||
              (ci.isPolymorphic && sym.classes.toList.any fun (_, subCi) =>
                subCi.ancestors.contains nm &&
                subCi.fields.any (fun fi => contain d fi.ty.ty needle))
            | none =>
              match sym.typedefs.get? nm with
              | some tgt => contain d tgt.ty needle
              | none => false
          | _ => false
    contain 12 readTy writeTy || contain 12 writeTy readTy

/-- Collect all types writable through pointers/references reachable from parameter type `qt`
(treating `mutable` fields as writable even through `const` aggregates). -/
public def writableCapsOfQual (sym : SymbolTable) (qt : QualType) : List CppType :=
  let rec go (depth : Nat) (seen : List String) (t : QualType) : List CppType :=
    match depth with
    | 0 => [CppType.void]
    | d + 1 =>
      match t.ty with
      | .ptr inner | .ref inner | .rvalRef inner =>
        (if !inner.isConst then [inner.ty] else []) ++ go d seen inner
      | .span elem | .uniquePtr elem =>
        (if !elem.isConst then [elem.ty] else []) ++ go d seen elem
      | .boringArray elem =>
        let eff := { elem with isConst := t.isConst || elem.isConst }
        (if !eff.isConst then [elem.ty] else []) ++ go d seen eff
      | .array elem _ | .optional elem | .inplaceVector elem _ =>
        go d seen { elem with isConst := t.isConst || elem.isConst }
      | .expected ok err =>
        go d seen { ok with isConst := t.isConst || ok.isConst } ++
        go d seen { err with isConst := t.isConst || err.isConst }
      | .tuple ts =>
        ts.foldl (fun acc x => acc ++ go d seen { x with isConst := t.isConst || x.isConst }) []
      | .anonAggregate _ flds =>
        flds.foldl (fun acc fi =>
          let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
          let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
          acc ++ mutCap ++ go d seen { fi.ty with isConst := effConst }) []
      | .structTag p _ | .unionTag p _ | .named p _ =>
        let nm := manglePath p
        if seen.contains nm then []
        else match sym.classes.get? nm with
          | some ci =>
            let isBoringHeapCls :=
              nm.startsWith "bssl_UniquePtr_" || nm.startsWith "bssl_Array_"
            let ownCaps := ci.fields.foldl (fun acc fi =>
              if isBoringHeapCls && fi.name == "m_heap" then acc
              else
                let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
                let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
                acc ++ mutCap ++ go d (nm :: seen) { fi.ty with isConst := effConst }) []
            let polyCaps :=
              if !ci.isPolymorphic then []
              else sym.classes.toList.foldl (fun acc (subNm, subCi) =>
                if subCi.ancestors.contains nm && !seen.contains subNm then
                  let subSelf := if !t.isConst then [CppType.structTag [subNm] false] else []
                  let subFlds := subCi.fields.foldl (fun a fi =>
                    let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
                    let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
                    a ++ mutCap ++
                      go d (subNm :: nm :: seen) { fi.ty with isConst := effConst }) []
                  acc ++ subSelf ++ subFlds
                else acc) []
            ownCaps ++ polyCaps
          | none =>
            match sym.typedefs.get? nm with
            | some tgt =>
              go d (nm :: seen) { tgt with isConst := t.isConst || tgt.isConst }
            | none => []
      | _ => []
  go 10 [] qt

/-! ## 1. Address-Taken & Reference-Bound Local Scanner -/

private partial def exprTakesAddrIn (acc : Std.HashSet String)
    (e : CppExpr) : Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc
  | _ =>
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
  !ci.isUnion && !ci.isPolymorphic && (ci.kind matches .regHandle _)

private def lookupClassOfQualInScope? (sym : SymbolTable) (sc : PrepScope)
    (qt : QualType) : Option ClassInfo :=
  (resolveTypeInPrepScope? sym sc qt).bind (lookupClassOfCanonicalQual? sym)

private def constRefNeedsMemBacking (sym : SymbolTable) (sc : PrepScope) :
    Nat → QualType → Bool
  | 0, _ => true
  | fuel + 1, inner =>
    if !inner.isConst then true
    else
      match resolveTypeInPrepScope? sym sc inner with
      | none => true
      | some rty =>
        match rty.ty with
        | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ => false
        | .structTag [key] _ | .unionTag [key] _ | .named [key] _ =>
          match sym.classes.get? key with
          | some ci => !classIsValueReg ci
          | none =>
            match sym.typedefs.get? key with
            | some target =>
              constRefNeedsMemBacking sym sc fuel { target with isConst := true }
            | none => !sym.enums.contains key
        | _ => true

private partial def inferSimpleLValTy? (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (lv : CppLVal) : Option QualType :=
  match lv with
  | .var nm => localTys.get? nm
  | .dot b fld =>
    (inferSimpleLValTy? sym sc localTys b).bind fun bt =>
      (lookupClassOfQualInScope? sym sc bt).bind fun ci => lookupFieldTyInClass? sym ci fld
  | .arrow p fld =>
    (inferSimpleExprTyInScope? sym sc localTys p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn =>
        (lookupClassOfQualInScope? sym sc inn).bind fun ci => lookupFieldTyInClass? sym ci fld
      | _ => none
  | .deref p =>
    (inferSimpleExprTyInScope? sym sc localTys p).bind fun pt =>
      match pt.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (inferSimpleExprTyInScope? sym sc localTys a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .exprDot b fld =>
    (inferSimpleExprTyInScope? sym sc localTys b).bind fun bt =>
      (lookupClassOfQualInScope? sym sc bt).bind fun ci => lookupFieldTyInClass? sym ci fld

private def refDeclNeedsMemBacking (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (inner : QualType) (initE : CppExpr) : Bool :=
  if !inner.isConst then true
  else if inner.ty == .auto then
    match inferSimpleExprTyInScope? sym sc localTys initE with
    | some vty => constRefNeedsMemBacking sym sc 8 { vty with isConst := true }
    | none => true
  else constRefNeedsMemBacking sym sc 8 inner

private partial def exprHasMemBranch : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => exprHasMemBranch b
  | .ternary _ t f => exprHasMemBranch t || exprHasMemBranch f
  | _ => false

private def updateLocalTysAndScopeForStmt (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (s : CppStmt) :
    Std.HashMap String QualType × PrepScope :=
  let resolveOrErase (nm : String) (ty : QualType) : Std.HashMap String QualType :=
    match resolveTypeInPrepScope? sym sc ty with
    | some rty => localTys.insert nm rty
    | none => localTys.erase nm
  match s with
  | .usingStmt u => (localTys, applyPrepUsing sym sc u)
  | .decl ty nm _ | .ctorDecl ty nm _ => (resolveOrErase nm ty, sc)
  | .autoDecl declTy nm initE =>
    let lt' := match deduceSimpleAutoTyInScope? sym sc localTys declTy initE with
      | some dt => localTys.insert nm dt
      | none => localTys.erase nm
    (lt', sc)
  | .structBindDecl _ _ vars initE =>
    (bindStructBindLocalTysInScope sym sc localTys vars initE, sc)
  | .callStmt tgts _ _ _ =>
    let lt' := tgts.foldl (fun a t => match t with
      | .decl dty nm =>
        match resolveTypeInPrepScope? sym sc dty with
        | some rty => a.insert nm rty
        | none => a.erase nm
      | _ => a) localTys
    (lt', sc)
  | .tryStmt ty nm _ =>
    let lt' := if !ty.hasAuto then resolveOrErase nm ty else localTys.erase nm
    (lt', sc)
  | _ => (localTys, sc)

mutual
  private partial def stmtTakesAddrScopedList (sym : SymbolTable) (sc0 : PrepScope)
      (localTys0 : Std.HashMap String QualType)
      (state0 : Std.HashSet String × List (String × String)) (ss : List CppStmt) :
      (Std.HashSet String × List (String × String)) × Std.HashMap String QualType × PrepScope :=
    ss.foldl (fun (st, lt, sc) s => stmtTakesAddrScoped sym sc lt st s) (state0, localTys0, sc0)

  private partial def stmtTakesAddrScoped (sym : SymbolTable) (sc : PrepScope)
      (localTys : Std.HashMap String QualType)
      (state : Std.HashSet String × List (String × String)) (s : CppStmt) :
      (Std.HashSet String × List (String × String)) × Std.HashMap String QualType × PrepScope :=
    let (acc0, edges0) := state
    let (acc1, edges1) := match s with
      | .decl ty refNm (.expr initE) | .autoDecl ty refNm initE =>
        match ty.ty with
        | .ref inner =>
          let roots := rootVarsOfFieldChain initE
          let forceMemTernary := (initE matches .ternary _ _ _) && exprHasMemBranch initE
          if forceMemTernary || refDeclNeedsMemBacking sym sc localTys inner initE then
            (roots.foldl Std.HashSet.insert acc0, edges0)
          else
            (acc0, roots.foldl (fun es nm => (refNm, nm) :: es) edges0)
        | _ => (acc0, edges0)
      | _ => (acc0, edges0)
    match s with
    | .block ss =>
      let (st', _, _) := stmtTakesAddrScopedList sym sc localTys (acc1, edges1) ss
      (st', localTys, sc)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let st1 := (exprTakesAddrIn acc1 c, edges1)
      let (st2, _, _) := stmtTakesAddrScoped sym sc localTys st1 t
      let st3 := match e? with
        | some el => (stmtTakesAddrScoped sym sc localTys st2 el).1
        | none => st2
      (st3, localTys, sc)
    | .whileStmt c b =>
      let st1 := (exprTakesAddrIn acc1 c, edges1)
      let (st2, _, _) := stmtTakesAddrScoped sym sc localTys st1 b
      (st2, localTys, sc)
    | .doWhileStmt b c =>
      let (st1, _, _) := stmtTakesAddrScoped sym sc localTys (acc1, edges1) b
      ((exprTakesAddrIn st1.1 c, st1.2), localTys, sc)
    | .forStmt i? c? st? b =>
      let (st1, forTys, forSc) := match i? with
        | some (.block ss) => stmtTakesAddrScopedList sym sc localTys (acc1, edges1) ss
        | some i => stmtTakesAddrScoped sym sc localTys (acc1, edges1) i
        | none => ((acc1, edges1), localTys, sc)
      let st2 := match c? with | some c => (exprTakesAddrIn st1.1 c, st1.2) | none => st1
      let st3 := match st? with
        | some stepS => (stmtTakesAddrScoped sym forSc forTys st2 stepS).1
        | none => st2
      let (st4, _, _) := stmtTakesAddrScoped sym forSc forTys st3 b
      (st4, localTys, sc)
    | .rangeFor ty nm rangeE b =>
      let st1 := (exprTakesAddrIn acc1 rangeE, edges1)
      let forTys := if !ty.hasAuto then
          match resolveTypeInPrepScope? sym sc ty with
          | some rty => localTys.insert nm rty
          | none => localTys.erase nm
        else localTys.erase nm
      let (st2, _, _) := stmtTakesAddrScoped sym sc forTys st1 b
      (st2, localTys, sc)
    | .switchStmt scE arms =>
      let st0 := (exprTakesAddrIn acc1 scE, edges1)
      let stEnd := arms.foldl (fun st arm =>
        let stV := arm.vals.foldl (fun (a, es) v => (exprTakesAddrIn a v, es)) st
        (stmtTakesAddrScopedList sym sc localTys stV arm.body).1) st0
      (stEnd, localTys, sc)
    | .labelStmt _ inner =>
      stmtTakesAddrScoped sym sc localTys (acc1, edges1) inner
    | _ =>
      let st' := AstMap.foldStmtChildren
        (fun (a, es) e => (exprTakesAddrIn a e, es))
        (fun (a, es) lv => (lvalTakesAddrIn a lv, es))
        (fun st _ => st) (acc1, edges1) s
      let (lt', sc') := updateLocalTysAndScopeForStmt sym sc localTys s
      (st', lt', sc')
end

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

/-- True iff a non-reference local variable of type `qt` can be stackalloc-promoted when its
address is taken (`&x`) or bound to a memory-backed reference (`T &` / aliased `const T &`). -/
public def isPromotableLocalQualTy (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .bool | .int _ _ | .f64 | .ptr _ | .fnPtr _ _ | .enumTag _ _ => true
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    sym.classes.contains nm || sym.enums.contains nm
  | _ => false

private def constRefMayBePromotedBySiblings (sym : SymbolTable) (retTy : QualType)
    (params : List ParamDecl) (idx : Nat) (inner : QualType) : Bool :=
  (retTy.isRef && typesMayAlias sym inner.ty retTy.stripRef.ty) ||
  ((List.range params.length).zip params).any fun (j, pj) =>
    j != idx && (writableCapsOfQual sym pj.ty).any (typesMayAlias sym inner.ty)

private def markRefCallArgs (sym : SymbolTable) (sc : PrepScope) (includeFnRef : Bool)
    (retTy : QualType) (acc0 : Std.HashSet String)
    (params : List ParamDecl) (args : List CppExpr) : Std.HashSet String :=
  ((List.range params.length).zip (params.zip args)).foldl (fun acc (idx, (p, a)) =>
    let needsMemArg :=
      match p.ty.ty with
      | .ref inner =>
        !inner.isConst || constRefNeedsMemBacking sym sc 8 inner ||
          constRefMayBePromotedBySiblings sym retTy params idx inner ||
          (includeFnRef && ((isFnRefType? inner).isSome || isFnRefStructQual inner))
      | _ => includeFnRef && ((isFnRefType? p.ty).isSome || isFnRefStructQual p.ty)
    if needsMemArg then
      match rootVarOfFieldChain? a with
      | some nm => acc.insert nm
      | none => acc
    else acc) acc0

private def markCallArgsForCallableTy (sym : SymbolTable) (sc : PrepScope)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (calleeTy : QualType)
    (args : List CppExpr) : Std.HashSet String :=
  let mkPs (pts : List QualType) : List ParamDecl := pts.map fun ty => { ty }
  if let some (_, rt, pts) := lookupFnRefSig? sym calleeTy then
    markRefCallArgs sym sc includeFnRef rt acc0 (mkPs pts) args
  else if let some (rt, pts) := isFnRefType? calleeTy.stripRef then
    markRefCallArgs sym sc includeFnRef rt acc0 (mkPs pts) args
  else match calleeTy.stripRef.ty with
  | .fnPtr rt pts =>
    markRefCallArgs sym sc includeFnRef rt acc0 (mkPs pts) args
  | _ =>
    match lookupClassOfQualInScope? sym sc calleeTy with
    | some ci =>
      match lookupMethodsInHierarchyPrep sym ci.canonName "__op_call" with
      | some (_, _, mis) =>
        mis.foldl (fun a mi =>
          if mi.isStatic then
            markRefCallArgs sym sc includeFnRef mi.retTy a mi.params args
          else
            let thisInner : QualType :=
              { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
            let thisP : ParamDecl :=
              { ty := QualType.plain (.ptr thisInner), name := some "c0_this" }
            markRefCallArgs sym sc includeFnRef mi.retTy a
              (thisP :: mi.params) (.nullptr :: args)) acc0
      | none => acc0
    | none => acc0

private def markCtorRefCallArgs (sym : SymbolTable) (sc : PrepScope) (includeFnRef : Bool)
    (ci : ClassInfo) (forceMemThis : Bool) (acc0 : Std.HashSet String) (args : List CppExpr) :
    Std.HashSet String :=
  let useMem := ci.kind == .memOnly || forceMemThis
  let thisP : ParamDecl :=
    { ty := QualType.plain (.ptr (QualType.plain (.structTag [ci.canonName] false)))
      name := some "c0_this" }
  ci.ctors.foldl (fun a ctor =>
    let a1 := markRefCallArgs sym sc includeFnRef (QualType.plain .void) a ctor.params args
    if useMem then
      markRefCallArgs sym sc includeFnRef (QualType.plain .void) a1
        (thisP :: ctor.params) (.thisExpr :: args)
    else a1) acc0

private def scanRefCallCallee (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (fn : List String) (args : List CppExpr) :
    Std.HashSet String :=
  let accSent := match fn with
    | [s] =>
      if includeFnRef && (s.startsWith fnRefCtorSentinelPfx || s.startsWith fnRefBindObjPfx) then
        args.foldl (fun a arg =>
          match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
      else if s.startsWith fnRefCallSentinelPfx then
        let cls := (s.drop fnRefCallSentinelPfx.length).toString
        match lookupFnRefSig? sym (QualType.plain (.structTag [cls] false)) with
        | some (_, rt, pts) =>
          let ps := pts.map fun ty => { ty : ParamDecl }
          markRefCallArgs sym sc includeFnRef rt acc0 ps args.tail
        | none => acc0
      else acc0
    | _ => acc0
  let accLoc := match fn with
    | [nm] =>
      match localTys.get? nm with
      | some lty => markCallArgsForCallableTy sym sc includeFnRef accSent lty args
      | none => accSent
    | _ => accSent
  let markMethodMi (a : Std.HashSet String) (cls : String) (recv? : Option CppExpr)
      (mi : MethodInfo) : Std.HashSet String :=
    match recv?, mi.isStatic with
    | some recv, false =>
      let thisInner : QualType := { ty := .structTag [cls] false, isConst := mi.isConst }
      let thisP : ParamDecl :=
        { ty := QualType.plain (.ptr thisInner), name := some "c0_this" }
      markRefCallArgs sym sc includeFnRef mi.retTy a (thisP :: mi.params) (recv :: args)
    | _, _ =>
      markRefCallArgs sym sc includeFnRef mi.retTy a mi.params args
  let stem := manglePath fn
  let directCands : List FnInfo := match sym.fnByMangled.get? stem with
    | some fi => [fi]
    | none => []
  let accFns :=
    if !directCands.isEmpty then
      directCands.foldl (fun a fi =>
        markRefCallArgs sym sc includeFnRef fi.retTy a fi.params args) accLoc
    else
      match resolveFnStemInScope sym sc.curNs sc.curUsings fn false with
      | .ok (some s) =>
        let ovs := sym.fnOverloads.getD s []
        let cands := if !ovs.isEmpty then ovs
          else match sym.fnByMangled.get? s with | some fi => [fi] | none => []
        cands.foldl (fun a fi =>
          markRefCallArgs sym sc includeFnRef fi.retTy a fi.params args) accLoc
      | _ =>
        let ovs := sym.fnOverloads.getD stem []
        if !ovs.isEmpty then
          ovs.foldl (fun a fi =>
            markRefCallArgs sym sc includeFnRef fi.retTy a fi.params args) accLoc
        else match fn with
          | [raw] =>
            match sc.enclosingCls?.bind (lookupMethodsInHierarchyPrep sym · raw) with
            | some (_, dCi, mis) =>
              mis.foldl (fun a m => markMethodMi a dCi.canonName none m) accLoc
            | none => accLoc
          | _ => accLoc
  let accClsQual :=
    if fn.length >= 2 then
      match lookupClassInfoInScope? sym sc fn.dropLast with
      | some ci =>
        match lookupMethodsInHierarchyPrep sym ci.canonName fn.getLast! with
        | some (_, dCi, mis) =>
          mis.foldl (fun a m => markMethodMi a dCi.canonName none m) accFns
        | none => accFns
      | none => accFns
    else accFns
  match lookupClassInfoInScope? sym sc fn with
  | some ci => markCtorRefCallArgs sym sc includeFnRef ci false accClsQual args
  | none => accClsQual

private def classHasNonConstArrowOp (sym : SymbolTable) (ci : ClassInfo) : Bool :=
  (ci.canonName :: ci.ancestors).any fun anc =>
    (sym.classes.get? anc).any fun aci =>
      aci.operators.any fun (op, mi) => op == .arrow && !mi.isConst

private def markNonConstArrowRecv (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (acc : Std.HashSet String) (obj : CppExpr) :
    Std.HashSet String :=
  match inferSimpleExprTyInScope? sym sc localTys obj with
  | some ot =>
    if ot.stripRef.isConst || (ot.stripRef.ty matches .ptr _) then acc
    else match lookupClassOfQualInScope? sym sc ot.stripRef with
      | some ci =>
        if classHasNonConstArrowOp sym ci then
          match rootVarOfFieldChain? obj with
          | some nm => acc.insert nm
          | none => acc
        else acc
      | none => acc
  | none => acc

private partial def scanRefCallExpr (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (e : CppExpr) : Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc0
  | _ =>
    let acc1 := match e with
      | .call fn _ args => scanRefCallCallee sym sc localTys includeFnRef acc0 fn args
      | .callExpr callee args =>
        match inferSimpleExprTyInScope? sym sc localTys callee with
        | some cty => markCallArgsForCallableTy sym sc includeFnRef acc0 cty args
        | none => acc0
      | .arrow obj _ => markNonConstArrowRecv sym sc localTys acc0 obj
      | .methodCall obj meth args | .arrowMethodCall obj meth args =>
        let isArr := e matches .arrowMethodCall _ _ _
        let accBase := if isArr then markNonConstArrowRecv sym sc localTys acc0 obj else acc0
        let recvTy? := inferSimpleExprTyInScope? sym sc localTys obj
        let recvCls? := recvTy?.bind fun ot =>
          let inner := if isArr then
              match ot.stripRef.ty with | .ptr inn | .uniquePtr inn => inn | _ => ot.stripRef
            else ot.stripRef
          lookupClassOfQualInScope? sym sc inner
        let markWithCi (a : Std.HashSet String) (ci : ClassInfo) (mi : MethodInfo) :
            Std.HashSet String :=
          if mi.isStatic then
            markRefCallArgs sym sc includeFnRef mi.retTy a mi.params args
          else
            let thisInner : QualType :=
              { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
            let thisP : ParamDecl :=
              { ty := QualType.plain (.ptr thisInner), name := some "c0_this" }
            markRefCallArgs sym sc includeFnRef mi.retTy a (thisP :: mi.params) (obj :: args)
        let aM := match recvCls? with
          | some rci =>
            match lookupMethodsInHierarchyPrep sym rci.canonName meth with
            | some (dCls, dCi, mis) =>
              let dCiEff := if dCls == rci.canonName then rci else dCi
              mis.foldl (fun a mi => markWithCi a dCiEff mi) accBase
            | none => accBase
          | none =>
            sym.classes.toList.foldl (fun a (_, ci) =>
              (ci.methods.getD meth []).foldl (fun a2 mi => markWithCi a2 ci mi) a) accBase
        match recvCls? with
        | some ci =>
          match lookupFieldTyInClass? sym ci meth with
          | some fty => markCallArgsForCallableTy sym sc includeFnRef aM fty args
          | none => aM
        | none => aM
      | .ctorCall ty args =>
        let accF :=
          if includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty) then
            args.foldl (fun a arg =>
              match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
          else acc0
        match lookupClassOfQualInScope? sym sc ty with
        | some ci => markCtorRefCallArgs sym sc includeFnRef ci false accF args
        | none => accF
      | _ => acc0
    AstMap.foldExprChildren (scanRefCallExpr sym sc localTys includeFnRef) acc1 e

private partial def scanRefCallLVal (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
  match lv with
  | .dot b _ => scanRefCallLVal sym sc localTys includeFnRef acc0 b
  | .arrow obj _ =>
    let acc1 := markNonConstArrowRecv sym sc localTys acc0 obj
    scanRefCallExpr sym sc localTys includeFnRef acc1 obj
  | _ => AstMap.foldLValExprs (scanRefCallExpr sym sc localTys includeFnRef) acc0 lv

mutual
  private partial def scanRefCallScopedList (sym : SymbolTable) (sc0 : PrepScope)
      (localTys0 : Std.HashMap String QualType) (includeFnRef : Bool)
      (acc0 : Std.HashSet String) (ss : List CppStmt) :
      Std.HashSet String × Std.HashMap String QualType × PrepScope :=
    ss.foldl (fun (acc, lt, sc) s => scanRefCallScoped sym sc lt includeFnRef acc s)
      (acc0, localTys0, sc0)

  private partial def scanRefCallScoped (sym : SymbolTable) (sc : PrepScope)
      (localTys : Std.HashMap String QualType) (includeFnRef : Bool)
      (acc0 : Std.HashSet String) (s : CppStmt) :
      Std.HashSet String × Std.HashMap String QualType × PrepScope :=
    let acc1 := match s with
      | .callStmt _ fn _ args => scanRefCallCallee sym sc localTys includeFnRef acc0 fn args
      | .ctorDecl ty nm args | .decl ty nm (.ctorArgs args) =>
        let accF :=
          if includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty) then
            args.foldl (fun a arg =>
              match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
          else acc0
        match lookupClassOfQualInScope? sym sc ty with
        | some ci => markCtorRefCallArgs sym sc includeFnRef ci (acc0.contains nm) accF args
        | none => accF
      | .decl ty _ (.expr initE) =>
        let isFnRef := includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty)
        if isFnRef then
          match rootVarOfFieldChain? initE with
          | some nm => acc0.insert nm
          | none => acc0
        else acc0
      | .assign lv none rhs =>
        let accR := match rhs with
          | .call [fn] _ args =>
            if includeFnRef && fn.startsWith "__cpp0_fnref_bind" then
              args.foldl (fun a arg =>
                match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
            else acc0
          | _ => acc0
        let lvIsFnRef := includeFnRef && match inferSimpleLValTy? sym sc localTys lv with
          | some lty => (isFnRefType? lty).isSome || isFnRefStructQual lty
          | none => false
        if lvIsFnRef then
          match rootVarOfFieldChain? rhs with
          | some nm => accR.insert nm
          | none => accR
        else accR
      | _ => acc0
    match s with
    | .block ss =>
      let (a', _, _) := scanRefCallScopedList sym sc localTys includeFnRef acc1 ss
      (a', localTys, sc)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let a1 := scanRefCallExpr sym sc localTys includeFnRef acc1 c
      let (a2, _, _) := scanRefCallScoped sym sc localTys includeFnRef a1 t
      let a3 := match e? with
        | some el => (scanRefCallScoped sym sc localTys includeFnRef a2 el).1
        | none => a2
      (a3, localTys, sc)
    | .whileStmt c b =>
      let a1 := scanRefCallExpr sym sc localTys includeFnRef acc1 c
      let (a2, _, _) := scanRefCallScoped sym sc localTys includeFnRef a1 b
      (a2, localTys, sc)
    | .doWhileStmt b c =>
      let (a1, _, _) := scanRefCallScoped sym sc localTys includeFnRef acc1 b
      (scanRefCallExpr sym sc localTys includeFnRef a1 c, localTys, sc)
    | .forStmt i? c? st? b =>
      let (a1, forTys, forSc) := match i? with
        | some (.block ss) => scanRefCallScopedList sym sc localTys includeFnRef acc1 ss
        | some i => scanRefCallScoped sym sc localTys includeFnRef acc1 i
        | none => (acc1, localTys, sc)
      let a2 := match c? with
        | some c => scanRefCallExpr sym forSc forTys includeFnRef a1 c
        | none => a1
      let a3 := match st? with
        | some stepS => (scanRefCallScoped sym forSc forTys includeFnRef a2 stepS).1
        | none => a2
      let (a4, _, _) := scanRefCallScoped sym forSc forTys includeFnRef a3 b
      (a4, localTys, sc)
    | .rangeFor ty nm rangeE b =>
      let a1 := scanRefCallExpr sym sc localTys includeFnRef acc1 rangeE
      let forTys := if !ty.hasAuto then
          match resolveTypeInPrepScope? sym sc ty with
          | some rty => localTys.insert nm rty
          | none => localTys.erase nm
        else localTys.erase nm
      let (a2, _, _) := scanRefCallScoped sym sc forTys includeFnRef a1 b
      (a2, localTys, sc)
    | .switchStmt scE arms =>
      let a0 := scanRefCallExpr sym sc localTys includeFnRef acc1 scE
      let aEnd := arms.foldl (fun a arm =>
        let aV := arm.vals.foldl (scanRefCallExpr sym sc localTys includeFnRef) a
        (scanRefCallScopedList sym sc localTys includeFnRef aV arm.body).1) a0
      (aEnd, localTys, sc)
    | .labelStmt _ inner =>
      scanRefCallScoped sym sc localTys includeFnRef acc1 inner
    | _ =>
      let a' := AstMap.foldStmtChildren (scanRefCallExpr sym sc localTys includeFnRef)
        (scanRefCallLVal sym sc localTys includeFnRef) (fun a _ => a) acc1 s
      let (lt', sc') := updateLocalTysAndScopeForStmt sym sc localTys s
      (a', lt', sc')
end

/-- Build initial parameter-type map for `collectAddrTakenInStmts` from parameter declarations. -/
public def prepParamTysMap (ps : List ParamDecl) : Std.HashMap String QualType :=
  ps.foldl (fun acc p => match p.name with | some nm => acc.insert nm p.ty | none => acc) {}

/-- Scan statement list `ss` for every variable name whose address is taken (`&x`, `&x.f`) or
that is bound directly to a memory-backed local reference or passed to a function/method/ctor
whose parameter expects a memory-backed reference (or, before Pass 3.5b, `cpp0::function_ref`).
Note: only class/struct/union locals (NOT scalars) are promoted by callers, preserving bare
`&scalar` fail-closed diagnostics! -/
public def collectAddrTakenInStmts (sym : SymbolTable) (ss : List CppStmt)
    (includeFnRef : Bool := true) (scope : PrepScope := {})
    (initLocalTys : Std.HashMap String QualType := {}) : Std.HashSet String :=
  let resolvedInit := initLocalTys.toList.foldl (fun acc (nm, ty) =>
    match resolveTypeInPrepScope? sym scope ty with
    | some rty => acc.insert nm rty
    | none => acc.insert nm ty) ({} : Std.HashMap String QualType)
  let ((base, valRefEdges), _, _) := stmtTakesAddrScopedList sym scope resolvedInit ({}, []) ss
  let (withCalls, _, _) := scanRefCallScopedList sym scope resolvedInit includeFnRef base ss
  propagateValRefEdges valRefEdges withCalls

end LeanQbe.T.Frontend.C0.Cpp
