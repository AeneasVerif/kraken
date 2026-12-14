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
import LeanQbe.T.Frontend.C0.Cpp.AstMap
import LeanQbe.T.Frontend.C0.Cpp.LambdaGeneric
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Closure, Generic & Stack-Capture Lambda Desugaring (`Cpp.LambdaDesugar`)

Pure (non-`meta`) Pass 1b.5 desugaring all `CppExpr.lambda` expressions (and `auto` function return
types) into concrete C++0 closure structs `__Lambda_tu<tuIdx>_<seqId>`:
* Stateless lambdas (`[]`) synthesize `operator()` (`__op_call`, `.regHandle 1`) plus a non-inline
  `static __invoke` entry point for zero-allocation function-pointer decay.
* Capturing lambdas (`[x]`, `[=]`, `[&r]`, `[&]`, `[x = init]`, `[&r = init]`, `[this]`, `mutable`)
  synthesize `__cap_*` fields, constructors (supporting move-only RAII init-captures and `.memOnly`
  direct local construction), and `const` or mutating `__op_call` methods.
* Generic `auto` lambda parameters (`CPP-LAM-2`) instantiate deduplicated concrete `__op_call`
  (and `static __invoke` when stateless) overloads on demand at call sites and expected
  `fnPtr` / `cpp0::function_ref` contexts.
* Local by-reference captures (`CPP-LAM-3`, `[&local]`, `[&]`, `[&alias = local]`) promote
  scalar/pointer/enum/`fnPtr` locals and parameters onto 1-element `Expr.stackalloc` slots (and
  mark local class objects for address-taken stack promotion) while fail-closed rejecting escaping
  closures or dangling local references.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Non-Recursive Call-Site & Statement Finalizers -/

private structure DesugarOps : Type where
  onExpected : LambdaEnv → QualType → CppExpr → LambdaM Unit
  onCallArgs : LambdaEnv → List (List QualType) → List CppExpr → LambdaM Unit
  onGenericCall : LambdaEnv → String → List QualType → LambdaM Unit

private def lookupGenericCls? (st : LambdaState) (sym : SymbolTable) (qt : QualType) :
    Option String :=
  (classNameOfQualType? sym qt.stripRef).bind fun c =>
    if st.genericLambdas.contains c then some c else none

private def afterDesugarCall (ops : DesugarOps) (env : LambdaEnv) (fnPath : List String)
    (isG : Bool) (args' : List CppExpr) : LambdaM Unit := do
  let st' ← get
  let env' := env.sync st'
  let mut didGenericDirect := false
  if !isG && fnPath.length == 1 && !st'.genericLambdas.isEmpty then
    let nm := fnPath.head!
    let directCls? : Option String :=
      match env'.lookupLocal nm with
      | some loc => lookupGenericCls? st' env'.sym loc.ty
      | none =>
        [env'.enclosingClass?, env'.origEnclosingClass?].findSome? fun enc? =>
          enc?.bind fun (clsCanon, _) =>
            (lookupPreField? env' clsCanon nm).bind fun fty =>
              match resolveClsRetTy env' clsCanon fty with
              | .ok rf => lookupGenericCls? st' env'.sym rf
              | .error _ => none
    if let some cls := directCls? then
      didGenericDirect := true
      if let .ok argTys := args'.mapM (inferPreType env') then
        ops.onGenericCall env' cls argTys
  if !didGenericDirect then
    ops.onCallArgs env' (resolveFnCallParamLists env' fnPath isG) args'

private def afterDesugarMethod (ops : DesugarOps) (env : LambdaEnv) (isArr : Bool)
    (obj' : CppExpr) (meth : String) (args' : List CppExpr) : LambdaM Unit := do
  let st' ← get
  if st'.genericLambdas.isEmpty then return ()
  let env' := env.sync st'
  if let .ok to := inferPreType env' obj' then
    let recvTy? :=
      if isArr then
        match to.stripRef.ty with
        | .ptr inn | .uniquePtr inn => some inn
        | _ => none
      else some to.stripRef
    if let some recvTy := recvTy? then
      match recvTy.ty with
      | .inplaceVector el _ =>
        if meth == "TryPushBack" || meth == "try_push_back" then
          if let [a'] := args' then ops.onExpected env' el a'
      | _ =>
        if let some clsCanon := classNameOfQualType? env'.sym recvTy then
          let mPs := resolveMethodCallParamLists env' clsCanon meth
          if !mPs.isEmpty then
            ops.onCallArgs env' mPs args'
          else if let some fty := lookupPreField? env' clsCanon meth then
            if let .ok rf := resolveClsRetTy env' clsCanon fty then
              if let some fCls := lookupGenericCls? st' env'.sym rf then
                if let .ok argTys := args'.mapM (inferPreType env') then
                  ops.onGenericCall env' fCls argTys
              else if let some fPs := expectedCallableParamTys? rf then
                ops.onCallArgs env' [fPs] args'

private def afterDesugarCtorCall (ops : DesugarOps) (env : LambdaEnv) (ty : QualType)
    (args' : List CppExpr) : LambdaM Unit := do
  let env' := env.sync (← get)
  if let .ok rty := resolveTypeInScope env'.sym env'.curNs env'.curUsings ty then
    if (expectedCallableParamTys? rty).isSome then
      if let [a'] := args' then ops.onExpected env' rty a'
    else match rty.ty with
      | .optional el =>
        if let [a'] := args' then ops.onExpected env' el a'
      | _ =>
        if let some clsCanon := classNameOfQualType? env'.sym rty.stripRef then
          ops.onCallArgs env' (resolveCtorParamLists env' clsCanon) args'

private def finishDeclStmt (ops : DesugarOps) (env : LambdaEnv) (byRefCaps : Std.HashSet String)
    (ty : QualType) (nm : String) (init' : CppInitVal) : LambdaM (List CppStmt × LambdaEnv) := do
  let env' := env.sync (← get)
  let rty := (resolveTypeInScope env'.sym env'.curNs env'.curUsings ty).toOption.getD ty
  match init' with
  | .expr e' => ops.onExpected env' rty e'
  | .ctorArgs [a'] => ops.onExpected env' rty a'
  | _ => pure ()
  let st'' ← get
  let env'' := env.sync st''
  if byRefCaps.contains nm && isScalarSlotPromotableTy env'' rty then
    let initE? := match init' with
      | .expr e' => some e'
      | .ctorArgs [e'] => some e'
      | _ => none
    let (slotStmts, loc) ← emitScalarSlotPromotion nm rty initE?
    let holdsStack := match initE? with
      | some e =>
        exprContainsLocalStackAddr env'' e ||
          exprIsLocalRefClosure env'' st''.localRefClosureClasses e
      | none => false
    return (slotStmts, env''.pushLocal { loc with holdsLocalStackAddr := holdsStack })
  let isPromCls := byRefCaps.contains nm && isClassLikePreTy env'' rty
  let isMemOnly := isMemOnlyPreQualTy env'' rty
  let isMem := match rty.ty with
    | .ref inner =>
      !isStdSroaQualTy rty &&
      (!inner.isConst || refAbiOf env''.sym true false inner.ty == .memPtr ||
        (match init' with | .expr e => isMemBackedPreExpr env'' e | _ => false))
    | _ => isMemOnly || isPromCls
  let isLocSlot := match rty.ty with
    | .ref _ => match init' with | .expr e => exprRootsAtLocalStackSlot env'' e | _ => false
    | _ => isMemOnly || isPromCls
  let isPromRef := match rty.ty with
    | .ref _ =>
      match init' with | .expr e => (exprRootsAtPromotedRef? env'' e).isSome | _ => false
    | _ => false
  let holdsStack := match init' with
    | .expr e =>
      exprContainsLocalStackAddr env'' e ||
        exprIsLocalRefClosure env'' st''.localRefClosureClasses e
    | .ctorArgs es =>
      es.any fun e =>
        exprContainsLocalStackAddr env'' e ||
          exprIsLocalRefClosure env'' st''.localRefClosureClasses e
    | .zeroInit => false
  let isNonLoc := match init' with
    | .expr (.var src) =>
      (env''.lookupLocal src).map (fun l => l.isParam || l.isNonLocalPtr) |>.getD false
    | _ => false
  pure ([.decl ty nm init'], env''.pushLocal {
    name := nm, ty := rty, isMemBacked := isMem
    isLocalStackSlot := isLocSlot, isPromotedRef := isPromRef
    holdsLocalStackAddr := holdsStack, isNonLocalPtr := isNonLoc
  })

private def finishAutoDeclStmt (env : LambdaEnv) (byRefCaps : Std.HashSet String)
    (isLamInit : Bool) (declTy : QualType) (nm : String) (init' : CppExpr) :
    LambdaM (List CppStmt × LambdaEnv) := do
  let st' ← get
  let env' := env.sync st'
  let rty := (deduceAutoPre env' declTy init').toOption.getD declTy
  let holdsStack :=
    exprContainsLocalStackAddr env' init' ||
      exprIsLocalRefClosure env' st'.localRefClosureClasses init'
  if byRefCaps.contains nm && isScalarSlotPromotableTy env' rty then
    let (slotStmts, loc) ← emitScalarSlotPromotion nm rty (some init')
    return (slotStmts, env'.pushLocal { loc with holdsLocalStackAddr := holdsStack })
  let isPromCls := byRefCaps.contains nm && isClassLikePreTy env' rty
  let isMemOnly := isMemOnlyPreQualTy env' rty
  let isMem := match rty.ty with
    | .ref inner =>
      !isStdSroaQualTy rty &&
      (!inner.isConst || isMemBackedPreExpr env' init' ||
        refAbiOf env'.sym true false inner.ty == .memPtr)
    | _ => isMemOnly || isPromCls
  let isLocSlot := match rty.ty with
    | .ref _ => exprRootsAtLocalStackSlot env' init'
    | _ => isMemOnly || isPromCls
  let isPromRef := match rty.ty with
    | .ref _ => (exprRootsAtPromotedRef? env' init').isSome
    | _ => false
  let isNonLoc := match init' with
    | .var src =>
      (env'.lookupLocal src).map (fun l => l.isParam || l.isNonLocalPtr) |>.getD false
    | _ => false
  let outStmt : CppStmt :=
    if !declTy.isRef && !declTy.isPtr && isLamInit then
      match init' with
      | .ctorCall clsQt capArgs =>
        .ctorDecl { clsQt with isConst := declTy.isConst } nm capArgs
      | _ => .autoDecl declTy nm init'
    else .autoDecl declTy nm init'
  pure ([outStmt], env'.pushLocal {
    name := nm, ty := rty, isMemBacked := isMem
    isLocalStackSlot := isLocSlot, isPromotedRef := isPromRef
    holdsLocalStackAddr := holdsStack, isNonLocalPtr := isNonLoc
  })

private def finishStructBindStmt (env : LambdaEnv) (byRefCaps : Std.HashSet String)
    (isC isR : Bool) (vars : List StructBindVar) (init' : CppExpr) :
    LambdaM (List CppStmt × LambdaEnv) := do
  let env' := env.sync (← get)
  let elemTys : List QualType := match inferPreType env' init' with
    | .ok qt => match qt.stripRef.ty with | .tuple ts => ts | _ => []
    | .error _ => []
  let mut vars' : List StructBindVar := []
  let mut postStmts : List CppStmt := []
  let mut next := env'
  for idx in [:vars.length] do
    let v := vars[idx]!
    match elemTys[idx]? with
    | some ety =>
      if v.isDiscard then
        vars' := vars' ++ [v]
      else
        let bty := { ety with isConst := isC || ety.isConst }
        if !isR && byRefCaps.contains v.name && isScalarSlotPromotableTy next bty then
          let tmpNm := s!"__cap_sb_{v.name}"
          vars' := vars' ++ [{ v with name := tmpNm }]
          let (slotStmts, loc) ← emitScalarSlotPromotion v.name bty (some (.var tmpNm))
          postStmts := postStmts ++ slotStmts
          next := next.pushLocal loc
        else
          let isPromCls := !isR && byRefCaps.contains v.name && isClassLikePreTy next bty
          let isMemOnly := isMemOnlyPreQualTy next bty
          vars' := vars' ++ [v]
          next := next.pushLocal {
            name := v.name, ty := bty
            isMemBacked := isMemOnly || isPromCls
            isLocalStackSlot := isMemOnly || isPromCls
          }
    | none =>
      vars' := vars' ++ [v]
  pure (.structBindDecl isC isR vars' init' :: postStmts, next)

private def finishCtorDeclStmt (ops : DesugarOps) (env : LambdaEnv)
    (byRefCaps : Std.HashSet String) (ty : QualType) (nm : String) (args' : List CppExpr) :
    LambdaM (List CppStmt × LambdaEnv) := do
  afterDesugarCtorCall ops env ty args'
  let st'' ← get
  let env'' := env.sync st''
  let rty := (resolveTypeInScope env''.sym env''.curNs env''.curUsings ty).toOption.getD ty
  let holdsStack := args'.any fun e =>
    exprContainsLocalStackAddr env'' e || exprIsLocalRefClosure env'' st''.localRefClosureClasses e
  if byRefCaps.contains nm && isScalarSlotPromotableTy env'' rty then
    if let [a'] := args' then
      let (slotStmts, loc) ← emitScalarSlotPromotion nm rty (some a')
      return (slotStmts, env''.pushLocal { loc with holdsLocalStackAddr := holdsStack })
  let isPromCls := byRefCaps.contains nm && isClassLikePreTy env'' rty
  let isMemOnly := isMemOnlyPreQualTy env'' rty
  pure ([.ctorDecl ty nm args'], env''.pushLocal {
    name := nm, ty := rty
    isMemBacked := isMemOnly || isPromCls
    isLocalStackSlot := isMemOnly || isPromCls
    holdsLocalStackAddr := holdsStack
  })

private def finishAssignStmt (ops : DesugarOps) (env : LambdaEnv) (lv' : CppLVal)
    (op? : Option BinOp) (rhs' : CppExpr) : LambdaM (List CppStmt × LambdaEnv) := do
  let env' := env.sync (← get)
  if op?.isNone then
    if let some lvTy := inferPreLValType? env' lv' then
      ops.onExpected env' lvTy rhs'
  let st'' ← get
  let env'' := env.sync st''
  if op?.isNone && exprIsLocalRefClosure env'' st''.localRefClosureClasses rhs' &&
      lvalWritesThroughParam env'' lv' then
    throw ("cannot store lambda capturing local variable by reference into non-local " ++
      "storage (dangling stack capture)")
  let nextEnv :=
    if op?.isNone then
      match lv' with
      | .var nm =>
        let holdsStack :=
          exprContainsLocalStackAddr env'' rhs' ||
            exprIsLocalRefClosure env'' st''.localRefClosureClasses rhs'
        let isNonLoc := match rhs' with
          | .var src =>
            (env''.lookupLocal src).map (fun l => l.isParam || l.isNonLocalPtr) |>.getD false
          | _ => false
        env''.updateLocalStackAddr nm holdsStack isNonLoc
      | _ => env''
    else env''
  pure ([.assign lv' op? rhs'], nextEnv)

private def finishRetStmt (ops : DesugarOps) (env : LambdaEnv) (vals' : List CppExpr) :
    LambdaM (List CppStmt × LambdaEnv) := do
  let env' := env.sync (← get)
  if let some retTy := env'.enclosingRetTy? then
    match vals', retTy.ty with
    | [v'], _ => ops.onExpected env' retTy v'
    | vs', .tuple ts =>
      for (t, v') in ts.zip vs' do
        ops.onExpected env' t v'
    | _, _ => pure ()
  let st'' ← get
  let env'' := env.sync st''
  for v' in vals' do
    if exprIsLocalRefClosure env'' st''.localRefClosureClasses v' then
      throw ("cannot return lambda capturing local variable by reference " ++
        "(dangling stack capture)")
    if env''.enclosingRetIsRef then
      if let some promNm := exprRootsAtPromotedRef? env'' v' then
        throw (s!"returning reference to local variable '{promNm}' would create " ++
          "a dangling reference")
  pure ([.retStmt vals'], env'')

private def finishCallStmt (ops : DesugarOps)
    (desugarLValFn : LambdaEnv → CppLVal → LambdaM CppLVal)
    (env : LambdaEnv) (byRefCaps : Std.HashSet String) (tgts : List CppCallTarget)
    (fn : List String) (isG : Bool) (args' : List CppExpr) :
    LambdaM (List CppStmt × LambdaEnv) := do
  afterDesugarCall ops env fn isG args'
  let mut tgts' : List CppCallTarget := []
  let mut postStmts : List CppStmt := []
  let mut next := env.sync (← get)
  for t in tgts do
    match t with
    | .decl dty nm =>
      let rd := (resolveTypeInScope next.sym next.curNs next.curUsings dty).toOption.getD dty
      if byRefCaps.contains nm && isScalarSlotPromotableTy next rd then
        let tmpNm := s!"__cap_cs_{nm}"
        tgts' := tgts' ++ [.decl dty tmpNm]
        let (slotStmts, loc) ← emitScalarSlotPromotion nm rd (some (.var tmpNm))
        postStmts := postStmts ++ slotStmts
        next := next.pushLocal loc
      else
        let isPromCls := byRefCaps.contains nm && isClassLikePreTy next rd
        let isMemOnly := isMemOnlyPreQualTy next rd
        tgts' := tgts' ++ [.decl dty nm]
        next := next.pushLocal {
          name := nm, ty := rd
          isMemBacked := isMemOnly || isPromCls
          isLocalStackSlot := isMemOnly || isPromCls
        }
    | .lval lv => tgts' := tgts' ++ [.lval (← desugarLValFn next lv)]
    | .discard => tgts' := tgts' ++ [.discard]
  pure (.callStmt tgts' fn isG args' :: postStmts, next)

/-! ## Bottom-Up Lambda & Statement Desugaring Loop -/

mutual
  private partial def desugarAndAttachLambdaCall (clsNm : String) (isStateless isMutable : Bool)
      (curNs : List String) (curUsings : ScopeUsings) (origEnc? : Option (String × Bool))
      (thisExpr? : Option CppExpr) (inStatic : Bool) (outerCapLocals : List PreLocal)
      (rawRetTy? : Option QualType) (concreteParams : List ParamDecl)
      (rewrittenBody0 : List CppStmt) : LambdaM QualType := do
    let st2 ← get
    let resolvedRetHint? : Option QualType :=
      rawRetTy?.bind fun rt => (resolveTypeInScope st2.sym curNs curUsings rt).toOption
    let baseBodyEnv : LambdaEnv := {
      sym := st2.sym, clsDecls := st2.clsDecls, moveOnlyClasses := st2.moveOnlyClasses
      genericLambdas := st2.genericLambdas
      curNs, curUsings
      enclosingClass? := some (clsNm, !isMutable)
      origEnclosingClass? := origEnc?
      thisExpr?, inStaticMethod := inStatic
      enclosingRetTy? := resolvedRetHint?
      locals := outerCapLocals
    }
    let retHint := resolvedRetHint?.getD (QualType.plain .void)
    let (finalParams, prependStmts, paramLocals, _) ←
      promoteByRefParams baseBodyEnv retHint concreteParams rewrittenBody0
    let bodyEnv := { baseBodyEnv with locals := paramLocals ++ outerCapLocals }
    let (rewrittenBody, _) ← desugarStmtList bodyEnv rewrittenBody0
    let fullBody := prependStmts ++ rewrittenBody
    let st3 ← get
    let finalBodyEnv := bodyEnv.sync st3
    let retTy ← match rawRetTy? with
      | some rt => MonadExcept.ofExcept (resolveTypeInScope st3.sym curNs curUsings rt)
      | none => MonadExcept.ofExcept (deduceBodyReturnType "lambda" finalBodyEnv rewrittenBody)
    let opCallDecl : MethodDecl := {
      name := "__op_call", retTy, params := finalParams
      body := some fullBody, isConst := !isMutable, isStatic := false, isInline := true
    }
    let invokeMethods : List MethodDecl :=
      if isStateless then
        let invokeParams := finalParams.map fun p => { p with defaultVal := none }
        [{
          name := "__invoke", retTy, params := invokeParams
          body := some fullBody, isConst := false, isStatic := true, isInline := false
        }]
      else []
    modify fun s =>
      let cd' := match s.clsDecls.get? clsNm with
        | some cd => { cd with methods := cd.methods ++ (opCallDecl :: invokeMethods) }
        | none => { name := clsNm, isClass := false, methods := opCallDecl :: invokeMethods,
                    isLambdaClosure := true }
      {
        s with
        clsDecls := s.clsDecls.insert clsNm cd'
        emittedClasses := s.emittedClasses.map fun c => if c.name == clsNm then cd' else c
      }
    pure retTy

  private partial def instantiateGenericLambda (callerEnv : LambdaEnv) (clsNm : String)
      (argTys : List QualType) (allowDefaults : Bool := true) : LambdaM QualType := do
    let st0 ← get
    let some info := st0.genericLambdas.get? clsNm
      | throw s!"internal error: unknown generic lambda '{clsNm}'"
    let env0 := callerEnv.sync st0
    let concreteParams ← MonadExcept.ofExcept
      (unifyGenericLambdaParamsWith inferPreType env0 info argTys allowDefaults)
    let paramKey := genericParamSigKey concreteParams
    if let some cachedRet := info.instantiatedSigs.get? paramKey then
      return cachedRet
    if st0.inProgressGeneric.contains (clsNm, paramKey) then
      match info.rawRetTy? with
      | some rawRt =>
        return ← MonadExcept.ofExcept
          (resolveTypeInScope st0.sym info.curNs info.curUsings rawRt)
      | none =>
        throw "recursive generic lambda requires an explicit '-> Ret' return type"
    modify fun s => { s with inProgressGeneric := s.inProgressGeneric.insert (clsNm, paramKey) }
    let retTy ← desugarAndAttachLambdaCall clsNm info.isStateless info.isMutable
      info.curNs info.curUsings info.origEnclosingClass? info.thisExpr? info.inStaticMethod
      info.outerCapLocals info.rawRetTy? concreteParams info.rewrittenBody0
    modify fun s =>
      let s1 := { s with inProgressGeneric := s.inProgressGeneric.erase (clsNm, paramKey) }
      match s1.genericLambdas.get? clsNm with
      | some curInfo =>
        let curInfo' := {
          curInfo with
          instantiatedSigs := curInfo.instantiatedSigs.insert paramKey retTy
        }
        { s1 with genericLambdas := s1.genericLambdas.insert clsNm curInfo' }
      | none => s1
    pure retTy

  private partial def instantiateForExpectedType (env0 : LambdaEnv) (targetTy : QualType)
      (e : CppExpr) : LambdaM Unit := do
    let some targetPs := expectedCallableParamTys? targetTy | return ()
    let st ← get
    if st.genericLambdas.isEmpty then return ()
    let env := env0.sync st
    match e with
    | .ternary _ t f =>
      instantiateForExpectedType env targetTy t
      instantiateForExpectedType env targetTy f
    | .stdMove sub | .unary .pos sub =>
      instantiateForExpectedType env targetTy sub
    | _ =>
      match inferPreType env e with
      | .ok qt =>
        if let some cls := lookupGenericCls? st env.sym qt then
          let _ ← instantiateGenericLambda env cls targetPs (allowDefaults := false)
          pure ()
      | .error _ => pure ()

  private partial def instantiateForCallArgs (env0 : LambdaEnv)
      (paramLists : List (List QualType)) (args : List CppExpr) : LambdaM Unit := do
    let st ← get
    if st.genericLambdas.isEmpty || paramLists.isEmpty then return ()
    let isMulti := paramLists.length > 1
    for ps in paramLists do
      if args.length <= ps.length then
        for (pt, argE) in ps.zip args do
          if (expectedCallableParamTys? pt).isSome then
            let envNow := env0.sync (← get)
            if isMulti then
              trySpeculative (instantiateForExpectedType envNow pt argE)
            else
              instantiateForExpectedType envNow pt argE

  private partial def desugarLambdaNode (env0 : LambdaEnv) (defaultCap : LambdaDefaultCap)
      (captures : List LambdaCapture) (rawParams : List ParamDecl) (rawRetTy? : Option QualType)
      (isMutable : Bool) (rawBody : List CppStmt) : LambdaM CppExpr := do
    let mut caps : List LambdaCapture := []
    for c in captures do
      match c with
      | .initVal nm ie => caps := caps ++ [.initVal nm (← desugarExpr env0 ie)]
      | .initRef nm ie => caps := caps ++ [.initRef nm (← desugarExpr env0 ie)]
      | other => caps := caps ++ [other]
    let env := env0.sync (← get)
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
    let mut explicitBound : Std.HashSet String := paramBound
    if let some (ctxNm, _) := env.sym.contextParam then
      explicitBound := explicitBound.insert ctxNm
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
      else scanImplicitStmts env explicitBound rawBody {}
    let mut allCaps := caps
    if !hasExplicitThis && impScan.needsThis then
      allCaps := allCaps ++ [.thisCap]
    for vNm in impScan.vars do
      match defaultCap with
      | .byVal => allCaps := allCaps ++ [.byVal vNm]
      | .byRef => allCaps := allCaps ++ [.byRef vNm]
      | .none => pure ()
    let stCap ← get
    let capPlan ← MonadExcept.ofExcept
      (buildClosureCaptures (env.sync stCap) stCap.localRefClosureClasses allCaps isMutable)
    let st1 ← get
    let seqId := st1.nextId
    modify fun s => { s with nextId := s.nextId + 1 }
    let clsNm := manglePath (env.curNs ++ [s!"__Lambda_tu{st1.tuIdx}_{seqId}"])
    let cfg : BodyRewriteCfg := {
      env := env.sync st1
      valCaps := capPlan.valCaps, refCaps := capPlan.refCaps
      hasThisCap := capPlan.hasThisCap
    }
    let (rewrittenBody0, _) := rewriteCapStmts cfg paramBound rawBody
    let ctorDecl : CtorDecl := {
      className := clsNm, params := capPlan.ctorParams, inits := capPlan.ctorInits
      body := some [], isInline := true
    }
    let preCallCd : ClassDecl := {
      name := clsNm, isClass := false, fields := capPlan.fields, ctors := [ctorDecl]
      isLambdaClosure := true, hasLocalRefCapture := capPlan.hasLocRefCap
      friendOfClass := env.origEnclosingClass?.map (·.1)
    }
    registerClosureClass clsNm env.curNs preCallCd capPlan.hasMoveOnlyField capPlan.hasLocRefCap
    let nextThisExpr? := if capPlan.hasThisCap then some (.arrow .thisExpr "__cap_this") else none
    let nextInStatic := env.inStaticMethod && !capPlan.hasThisCap
    if namedParams.any (fun p => p.ty.hasAuto) then
      let info : GenericLambdaInfo := {
        clsNm, isStateless := allCaps.isEmpty, isMutable
        rawParams := namedParams, rawRetTy?, rewrittenBody0
        outerCapLocals := capPlan.outerCapLocals
        curNs := env.curNs, curUsings := env.curUsings
        origEnclosingClass? := env.origEnclosingClass?
        thisExpr? := nextThisExpr?, inStaticMethod := nextInStatic
        hasLocalRefCapture := capPlan.hasLocRefCap
      }
      modify fun s => { s with genericLambdas := s.genericLambdas.insert clsNm info }
    else
      let _ ← desugarAndAttachLambdaCall clsNm allCaps.isEmpty isMutable
        env.curNs env.curUsings env.origEnclosingClass? nextThisExpr? nextInStatic
        capPlan.outerCapLocals rawRetTy? namedParams rewrittenBody0
      pure ()
    pure (.ctorCall (QualType.plain (.structTag [clsNm] false)) capPlan.ctorCallArgs)

  private partial def desugarExpr (env0 : LambdaEnv) (e : CppExpr) : LambdaM CppExpr := do
    let env := env0.sync (← get)
    let ops : DesugarOps := {
      onExpected := instantiateForExpectedType
      onCallArgs := instantiateForCallArgs
      onGenericCall := fun e c ts => do let _ ← instantiateGenericLambda e c ts; pure ()
    }
    match e with
    | .lambda defCap caps ps rt? isMut body =>
      desugarLambdaNode env defCap caps ps rt? isMut body
    | .cast ty sub =>
      let sub' ← desugarExpr env sub
      let env' := env.sync (← get)
      if let .ok rty := resolveTypeInScope env'.sym env'.curNs env'.curUsings ty then
        instantiateForExpectedType env' rty sub'
      pure (.cast ty sub')
    | .staticCast ty sub =>
      let sub' ← desugarExpr env sub
      let env' := env.sync (← get)
      if let .ok rty := resolveTypeInScope env'.sym env'.curNs env'.curUsings ty then
        instantiateForExpectedType env' rty sub'
      pure (.staticCast ty sub')
    | .ctorCall ty args =>
      let args' ← args.mapM (desugarExpr env)
      afterDesugarCtorCall ops env ty args'
      pure (.ctorCall ty args')
    | .optSome (some el) v =>
      let v' ← desugarExpr env v
      let env' := env.sync (← get)
      if let .ok rEl := resolveTypeInScope env'.sym env'.curNs env'.curUsings el then
        instantiateForExpectedType env' rEl v'
      pure (.optSome (some el) v')
    | .expOk (some okT) errT? (some v) =>
      let v' ← desugarExpr env v
      let env' := env.sync (← get)
      if let .ok rOk := resolveTypeInScope env'.sym env'.curNs env'.curUsings okT then
        instantiateForExpectedType env' rOk v'
      pure (.expOk (some okT) errT? (some v'))
    | .expErr okT? (some erT) v =>
      let v' ← desugarExpr env v
      let env' := env.sync (← get)
      if let .ok rEr := resolveTypeInScope env'.sym env'.curNs env'.curUsings erT then
        instantiateForExpectedType env' rEr v'
      pure (.expErr okT? (some erT) v')
    | .ternary c t f =>
      let c' ← desugarExpr env c
      let t' ← desugarExpr env t
      let f' ← desugarExpr env f
      let env' := env.sync (← get)
      if let .ok tt := inferPreType env' t' then
        if (expectedCallableParamTys? tt).isSome then instantiateForExpectedType env' tt f'
      if let .ok tf := inferPreType env' f' then
        if (expectedCallableParamTys? tf).isSome then instantiateForExpectedType env' tf t'
      pure (.ternary c' t' f')
    | .callExpr callee args =>
      let callee' ← desugarExpr env callee
      let args' ← args.mapM (desugarExpr env)
      let st' ← get
      let env' := env.sync st'
      if let .ok tc := inferPreType env' callee' then
        if let some cls := lookupGenericCls? st' env'.sym tc then
          if let .ok argTys := args'.mapM (inferPreType env') then
            let _ ← instantiateGenericLambda env' cls argTys
            pure ()
        else if let some ps := expectedCallableParamTys? tc then
          instantiateForCallArgs env' [ps] args'
      pure (.callExpr callee' args')
    | .call fnPath isG args =>
      let args' ← args.mapM (desugarExpr env)
      afterDesugarCall ops env fnPath isG args'
      pure (.call fnPath isG args')
    | .methodCall obj meth args | .arrowMethodCall obj meth args =>
      let isArr := e matches .arrowMethodCall _ _ _
      let obj' ← desugarExpr env obj
      let args' ← args.mapM (desugarExpr env)
      afterDesugarMethod ops env isArr obj' meth args'
      pure (if isArr then .arrowMethodCall obj' meth args' else .methodCall obj' meth args')
    | other => AstMap.mapExprChildrenM (desugarExpr env) other

  private partial def desugarLVal (env : LambdaEnv) (lv : CppLVal) : LambdaM CppLVal :=
    AstMap.mapLValExprsM (desugarExpr env) lv

  private partial def desugarStmtListWithCaps (env0 : LambdaEnv) (byRefCaps : Std.HashSet String)
      (ss : List CppStmt) : LambdaM (List CppStmt × LambdaEnv) := do
    let mut cur := env0
    let mut out : List CppStmt := []
    for s in ss do
      let (ss', next) ← desugarStmt cur byRefCaps s
      cur := next
      out := out ++ ss'
    pure (out, cur)

  private partial def desugarStmtList (env0 : LambdaEnv) (ss : List CppStmt) :
      LambdaM (List CppStmt × LambdaEnv) :=
    let caps0 := scanByRefCapturedLocals ss
    let caps := match env0.sym.contextParam with
      | some (ctxNm, _) => caps0.erase ctxNm
      | none => caps0
    desugarStmtListWithCaps env0 caps ss

  private partial def desugarStmt (env0 : LambdaEnv) (byRefCaps : Std.HashSet String)
      (s : CppStmt) : LambdaM (List CppStmt × LambdaEnv) := do
    let env := env0.sync (← get)
    let ops : DesugarOps := {
      onExpected := instantiateForExpectedType
      onCallArgs := instantiateForCallArgs
      onGenericCall := fun e c ts => do let _ ← instantiateGenericLambda e c ts; pure ()
    }
    match s with
    | .usingStmt u => pure ([s], applyUsingPre env u)
    | .block ss =>
      let (ss', _) ← desugarStmtList env ss
      pure ([.block ss'], env)
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (.expr (← desugarExpr env e))
        | .ctorArgs es => pure (.ctorArgs (← es.mapM (desugarExpr env)))
      finishDeclStmt ops env byRefCaps ty nm init'
    | .autoDecl declTy nm init =>
      let isLamInit := init matches .lambda _ _ _ _ _ _
      let init' ← desugarExpr env init
      finishAutoDeclStmt env byRefCaps isLamInit declTy nm init'
    | .structBindDecl isC isR vars init =>
      let init' ← desugarExpr env init
      finishStructBindStmt env byRefCaps isC isR vars init'
    | .ctorDecl ty nm args =>
      let args' ← args.mapM (desugarExpr env)
      finishCtorDeclStmt ops env byRefCaps ty nm args'
    | .assign lv op? rhs =>
      let lv' ← desugarLVal env lv
      let rhs' ← desugarExpr env rhs
      finishAssignStmt ops env lv' op? rhs'
    | .retStmt vals =>
      let vals' ← vals.mapM (desugarExpr env)
      finishRetStmt ops env vals'
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (desugarExpr env)
      finishCallStmt ops desugarLVal env byRefCaps tgts fn isG args'
    | .forStmt i? c? st? b =>
      let forCaps0 := scanByRefCapturedForScope i? c? st? b
      let forCaps := match env.sym.contextParam with
        | some (ctxNm, _) => forCaps0.erase ctxNm
        | none => forCaps0
      let (i'?, fEnv) ← match i? with
        | some (.block ss) =>
          let (ss', e') ← desugarStmtListWithCaps env forCaps ss
          pure (some (.block ss'), e')
        | some i =>
          let (is', e') ← desugarStmt env forCaps i
          pure (some (toSingleStmt is'), e')
        | none => pure (none, env)
      let c'? ← c?.mapM (desugarExpr fEnv)
      let st'? ← st?.mapM fun stS => do pure (toSingleStmt (← desugarStmt fEnv {} stS).1)
      let (b', _) ← desugarStmt fEnv {} b
      pure ([.forStmt i'? c'? st'? (toSingleStmt b')], env)
    | .rangeFor ty nm r b =>
      let r' ← desugarExpr env r
      let env' := env.sync (← get)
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
      let bCaps0 := scanByRefCapturedLocals [b]
      let bCaps := match env'.sym.contextParam with
        | some (ctxNm, _) => bCaps0.erase ctxNm
        | none => bCaps0
      if bCaps.contains nm && isScalarSlotPromotableTy env' elemTy then
        let rfNm := s!"__cap_rf_{nm}"
        let (slotStmts, rLoc) ← emitScalarSlotPromotion nm elemTy (some (.var rfNm))
        let (b', _) ← desugarStmt (env'.pushLocal rLoc) {} b
        let bBody := match b' with
          | [.block xs] => .block (slotStmts ++ xs)
          | xs => .block (slotStmts ++ xs)
        return ([.rangeFor ty rfNm r' bBody], env')
      let isPromCls := bCaps.contains nm && isClassLikePreTy env' elemTy
      let rangeIsLocalStack :=
        exprRootsAtLocalStackSlot env' r' || exprContainsLocalStackAddr env' r'
      let rLoc : PreLocal := {
        name := nm, ty := elemTy
        isMemBacked := elemTy.isRef || isMemOnlyPreQualTy env' elemTy || isPromCls
        isLocalStackSlot :=
          if elemTy.isRef then rangeIsLocalStack
          else (isMemOnlyPreQualTy env' elemTy || isPromCls)
      }
      let (b', _) ← desugarStmt (env'.pushLocal rLoc) {} b
      pure ([.rangeFor ty nm r' (toSingleStmt b')], env')
    | .switchStmt scrut arms =>
      let scrut' ← desugarExpr env scrut
      let arms' ← arms.mapM fun arm => do
        let vals' ← arm.vals.mapM (desugarExpr env)
        let (body', _) ← desugarStmtList env arm.body
        pure { arm with vals := vals', body := body' }
      pure ([.switchStmt scrut' arms'], env)
    | .labelStmt l inner =>
      let (inners', next) ← desugarStmt env byRefCaps inner
      match inners' with
      | [] => pure ([.labelStmt l .empty], next)
      | first :: rest => pure (.labelStmt l first :: rest, next)
    | .tryStmt ty nm e =>
      let e' ← desugarExpr env e
      let env' := env.sync (← get)
      let rty := (resolveTypeInScope env'.sym env'.curNs env'.curUsings ty).toOption.getD ty
      pure ([.tryStmt ty nm e'], env'.pushLocal { name := nm, ty := rty })
    | other =>
      let s' ← AstMap.mapStmtChildrenM (desugarExpr env) (desugarLVal env)
        (fun st => do pure (toSingleStmt (← desugarStmt env {} st).1)) other
      pure ([s'], env)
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
      {
        name := nm, ty := p.ty, isMemBacked := isMem, isParam := true
        isNonLocalPtr := p.ty.isPtr || p.ty.isRef
      } :: acc
    | none => acc) []

private def resolveEnclosingRetTy? (sym : SymbolTable) (curNs : List String)
    (curUsings : ScopeUsings) (retTy : QualType) : Option QualType :=
  if retTy.ty == .auto then none
  else (resolveTypeInScope sym curNs curUsings retTy).toOption

private def desugarParamDefaultsAndBody (baseEnv : LambdaEnv) (retTy : QualType)
    (params : List ParamDecl) (body? : Option (List CppStmt)) :
    LambdaM (List ParamDecl × Option (List CppStmt) × Option (List CppStmt) × List PreLocal ×
      Std.HashMap String String) := do
  let paramsDef ← params.mapM fun (p : ParamDecl) => do
    pure { p with defaultVal := ← p.defaultVal.mapM (desugarExpr baseEnv) }
  match body? with
  | none => pure (paramsDef, none, none, baseEnv.locals, {})
  | some b =>
    let envNow := baseEnv.sync (← get)
    let (params', prependStmts, paramLocals, renamed) ←
      promoteByRefParams envNow retTy paramsDef b
    let bodyEnv := { envNow with locals := paramLocals }
    let (b', _) ← desugarStmtList bodyEnv b
    pure (params', some (prependStmts ++ b'), some b', paramLocals, renamed)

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
public def desugarLambdas (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit) :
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
    let mkOutOfLineEnv (qc : List String) (retTy : QualType) (ps : List ParamDecl) :
        LambdaM LambdaEnv := do
      let st ← get
      let clsCanon := qc.headD ""
      let ci? := st.sym.classes.get? clsCanon
      let cNs := ci?.map (·.nsPath) |>.getD []
      let cUs := (st.sym.activeUsings cNs).merge
        { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      pure {
        sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
        genericLambdas := st.genericLambdas
        curNs := cNs, curUsings := cUs
        enclosingClass? := some (clsCanon, false)
        origEnclosingClass? := some (clsCanon, false)
        thisExpr? := some .thisExpr
        enclosingRetTy? := resolveEnclosingRetTy? st.sym cNs cUs retTy
        locals := mkParamLocals st.sym retTy ps
      }
    let mut out : List CppDecl := []
    for (d : CppDecl) in unit0.decls do
      modify fun s => { s with emittedClasses := [] }
      let d' : CppDecl ← match d with
        | .fnDecl fd => do
          let st ← get
          let (curNs, curUsings, encCls?, origEnc?, thisE?) :
              List String × ScopeUsings × Option (String × Bool) ×
                Option (String × Bool) × Option CppExpr :=
            match fd.qualClass with
            | some [clsCanon] =>
              let ci? : Option ClassInfo := st.sym.classes.get? clsCanon
              let cNs := ci?.map (·.nsPath) |>.getD []
              let cUs := (st.sym.activeUsings cNs).merge
                { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
              let enc? := if fd.isStatic then none else some (clsCanon, fd.isConstMethod)
              let orig? := some (clsCanon, fd.isConstMethod)
              let tE? := if fd.isStatic then none else some CppExpr.thisExpr
              (cNs, cUs, enc?, orig?, tE?)
            | _ =>
              let fNs := st.sym.fnEnclosingNs.getD fd.name []
              let fUs := st.sym.fnScopeUsings.getD fd.name (st.sym.activeUsings fNs)
              (fNs, fUs, none, none, none)
          let baseEnv : LambdaEnv := {
            sym := st.sym, clsDecls := st.clsDecls, moveOnlyClasses := st.moveOnlyClasses
            genericLambdas := st.genericLambdas
            curNs, curUsings, enclosingClass? := encCls?, origEnclosingClass? := origEnc?
            thisExpr? := thisE?, inStaticMethod := fd.isStatic && fd.qualClass.isSome
            enclosingRetTy? := resolveEnclosingRetTy? st.sym curNs curUsings fd.retTy
            locals := mkParamLocals st.sym fd.retTy fd.params
          }
          let (params', body'?, dedBody'?, paramLocals, _) ←
            desugarParamDefaultsAndBody baseEnv fd.retTy fd.params fd.body
          let stAfter ← get
          let retTy' : QualType ←
            if fd.retTy.ty == CppType.auto then
              let some b := dedBody'? | throw s!"'auto' return function '{fd.name}' requires a body"
              let dedEnv := { baseEnv.sync stAfter with locals := paramLocals }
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
                genericLambdas := sNow.genericLambdas
                curNs := cNs, curUsings := cUs
                enclosingClass? := some (cd.name, isConst)
                origEnclosingClass? := some (cd.name, isConst)
                thisExpr? := if isStatic then none else some .thisExpr
                inStaticMethod := isStatic
                enclosingRetTy? := resolveEnclosingRetTy? sNow.sym cNs cUs retTy
                locals := mkParamLocals sNow.sym retTy ps
              }
            let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
              let env ← mkEnv false false (QualType.plain .void) []
              let e' ← desugarExpr env e
              let env' := env.sync (← get)
              if let some fty := lookupPreField? env' cd.name nm then
                if let .ok rfty := resolveClsRetTy env' cd.name fty then
                  instantiateForExpectedType env' rfty e'
              pure (nm, e')
            let ctors' ← cd.ctors.mapM fun c => do
              let env ← mkEnv false false (QualType.plain .void) c.params
              let (ps', b'?, _, _, renamed) ←
                desugarParamDefaultsAndBody env (QualType.plain .void) c.params c.body
              let sNow ← get
              let initEnv := {
                env.sync sNow with
                locals := mkParamLocals sNow.sym (QualType.plain .void) ps'
              }
              let ins' ← c.inits.mapM fun mi => do
                let rawArgs := mi.args.map (renameVarsInExpr renamed {})
                let args' ← rawArgs.mapM (desugarExpr initEnv)
                let envNow := initEnv.sync (← get)
                if let some fty := lookupPreField? envNow cd.name mi.fieldName then
                  if let .ok rfty := resolveClsRetTy envNow cd.name fty then
                    if let [a'] := args' then instantiateForExpectedType envNow rfty a'
                pure { mi with args := args' }
              pure { c with params := ps', inits := ins', body := b'? }
            let meths' ← cd.methods.mapM fun m => do
              let env ← mkEnv m.isStatic m.isConst m.retTy m.params
              let (ps', b'?, dedB'?, paramLocals, _) ←
                desugarParamDefaultsAndBody env m.retTy m.params m.body
              let sNow ← get
              let rt' ←
                if m.retTy.ty == .auto then
                  let some b := dedB'?
                    | throw s!"'auto' return method '{cd.name}::{m.name}' requires a body"
                  let dedEnv := { env.sync sNow with locals := paramLocals }
                  MonadExcept.ofExcept
                    (deduceBodyReturnType s!"method '{cd.name}::{m.name}'" dedEnv b)
                else pure m.retTy
              pure { m with retTy := rt', params := ps', body := b'? }
            let aops' ← cd.assignOps.mapM fun a => do
              let env ← mkEnv false false a.retTy [a.param]
              let (ps', b'?, _, _, _) ← desugarParamDefaultsAndBody env a.retTy [a.param] a.body
              pure { a with param := ps'.headD a.param, body := b'? }
            let ops' ← cd.operators.mapM fun o => do
              let env ← mkEnv o.isStatic o.isConst o.retTy o.params
              let (ps', b'?, _, _, _) ← desugarParamDefaultsAndBody env o.retTy o.params o.body
              pure { o with params := ps', body := b'? }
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
            genericLambdas := st.genericLambdas
            curUsings := st.sym.activeUsings []
            enclosingRetTy? := resolveEnclosingRetTy? st.sym [] (st.sym.activeUsings []) od.retTy
            locals := mkParamLocals st.sym od.retTy od.params
          }
          let (ps', b'?, _, _, _) ← desugarParamDefaultsAndBody env od.retTy od.params od.body
          pure (.operatorDecl { od with params := ps', body := b'? })
        | .outOfLineCtor qc ctor => do
          let env ← mkOutOfLineEnv qc (QualType.plain .void) ctor.params
          let (ps', b'?, _, _, renamed) ←
            desugarParamDefaultsAndBody env (QualType.plain .void) ctor.params ctor.body
          let sNow ← get
          let initEnv := {
            env.sync sNow with
            locals := mkParamLocals sNow.sym (QualType.plain .void) ps'
          }
          let clsCanon := qc.headD ""
          let ins' ← ctor.inits.mapM fun mi => do
            let rawArgs := mi.args.map (renameVarsInExpr renamed {})
            let args' ← rawArgs.mapM (desugarExpr initEnv)
            let envNow := initEnv.sync (← get)
            if let some fty := lookupPreField? envNow clsCanon mi.fieldName then
              if let .ok rfty := resolveClsRetTy envNow clsCanon fty then
                if let [a'] := args' then instantiateForExpectedType envNow rfty a'
            pure { mi with args := args' }
          pure (.outOfLineCtor qc { ctor with params := ps', inits := ins', body := b'? })
        | .outOfLineDtor qc dtor => do
          let env ← mkOutOfLineEnv qc (QualType.plain .void) []
          let b' ← dtor.body.mapM fun b => do pure (← desugarStmtList env b).1
          pure (.outOfLineDtor qc { dtor with body := b' })
        | .outOfLineAssignOp qc aop => do
          let env ← mkOutOfLineEnv qc aop.retTy [aop.param]
          let (ps', b'?, _, _, _) ← desugarParamDefaultsAndBody env aop.retTy [aop.param] aop.body
          pure (.outOfLineAssignOp qc { aop with param := ps'.headD aop.param, body := b'? })
        | other => pure other
      let emitted := (← get).emittedClasses.map CppDecl.classDecl
      out := out ++ emitted ++ [d']
    pure out
  let initSt : LambdaState := {
    tuIdx, sym := sym0, clsDecls := initClsDecls, moveOnlyClasses := {}
  }
  let (decls0, finalSt) ← runUnit.run initSt
  let decls' := decls0.map fun
    | .classDecl cd =>
      if cd.isLambdaClosure then .classDecl (finalSt.clsDecls.getD cd.name cd)
      else .classDecl cd
    | other => other
  pure ({ decls := decls' }, finalSt.sym)

end LeanQbe.T.Frontend.C0.Cpp
