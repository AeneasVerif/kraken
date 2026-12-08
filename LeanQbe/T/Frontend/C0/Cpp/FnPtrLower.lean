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
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Function-Pointer & Stateless-Lambda Closed-World Dispatch Lowering (`Cpp.FnPtrLower`)

Pure (non-`meta`) Pass 3 `ResolveHooks`, Pass 3.5 closed-world tag synthesizer, and Pass 5c
closed-world dispatch function synthesizer for C++0 function pointers (`Ret (*)(Args...)`) and
decaying stateless lambdas (`[] (Args...) { ... }`):
* **1-based tag encoding:** `0u` represents `nullptr`; concrete targets in a signature's
  closed-world dispatch table receive tags `1u .. Ku` and dispatch via
  `__cpp0_fntbl_tu<tuIdx>_<sigKey>(cb - 1u, args...)`, so invoking a null function pointer
  (`0u - 1u = 0xFFFFFFFFu >= K`) hits `c0_assume(false)` (`.hlt` / `.ub`) and fails closed across
  `Func.wp`, `FlatInterp`, `FastInterp`, and `PrintC` C99 sanitizers with zero extra externs.
* **ABI enforcement:** validates the 6-GPR argument ceiling and 7-register return ceiling on every
  called function-pointer signature, preserves `static inline` targets when `prune_inline` is
  enabled, and topologically orders defined functions callees-first for `Module.checkAcyclic`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Unlowered closed-world function-pointer dispatch specification emitted by `resolveFnPtrTables`
and finalized after `ClassRaiiLower` + `StdTypes` signature flattening. -/
structure PendingFnTable : Type where
  name : String
  params : List ParamDecl
  retTy : QualType
  targets : List String
  deriving Inhabited

/-! ## Sentinel Parsers -/

private def parseFnRefSentinel? (fn : String) : Option (String × String) :=
  if fn.startsWith fnRefSentinelPfx then
    let rest := (fn.drop fnRefSentinelPfx.length).toString
    match rest.splitOn ":" with
    | [sigKey, tgt] => some (sigKey, tgt)
    | _ => none
  else none

private def parseFnCallSentinel? (fn : String) : Option String :=
  if fn.startsWith fnCallSentinelPfx then
    some (fn.drop fnCallSentinelPfx.length).toString
  else none

/-! ## Pass 3 `fnPtrHooks : ResolveHooks` -/

private def resolveStdFnPtrCall (ctx : CheckCtx) (calleeExpr : CppExpr)
    (retTy : QualType) (paramTys : List QualType) (targs : List TypedExpr) :
    Except String TypedExpr := do
  if targs.length != paramTys.length then
    throw (s!"function-pointer call arity mismatch: " ++
      s!"expected {paramTys.length}, got {targs.length}")
  let sigPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
    { ty := normFnPtrParamTy pt, name := some s!"__fp_{k}" }
  let mut finalExprs : List CppExpr := []
  for idx in [:paramTys.length] do
    let pt := sigPs[idx]!.ty
    let a := targs[idx]!
    let abi? := match pt.ty with
      | .ref inner => some (fnParamRefAbiForSig ctx.sym false retTy sigPs idx inner)
      | _ => none
    let ce ← checkStdOrBaseCompat ctx.sym pt a "argument to function-pointer call" abi?
    if !pt.isAnyRef then
      checkValueInitMoveCopy ctx.sym pt a "argument to function-pointer call"
      classHooks.checkCopyable ctx pt
    finalExprs := finalExprs ++ [ce]
  pure {
    expr := mkFnCallExpr (fnPtrSigKey retTy paramTys) calleeExpr finalExprs
    ty := retTy
    isLVal := retTy.isRef
    isMemBacked := retTy.isRef
  }

/-- Pass 3 hooks for unary `+` stateless-lambda decay, `&fn`/`*cb`/`!cb`, `fnPtr` `==`/`!=` and
boolean context conversion, and std-aware indirect function-pointer calls. -/
def fnPtrHooks : ResolveHooks := {
  resolveUnqualIdent := fun ctx nm => do
    -- Inside a class, allow referencing an unqualified static method as a function pointer
    let some clsCanon := ctx.enclosingClass | return none
    let some ci := ctx.sym.classes.get? clsCanon | return none
    if (ci.consts.get? nm).isSome then return none
    if ci.fields.any (fun f => f.name == nm) then return none
    let cands := ci.methods.getD nm []
    if !cands.isEmpty then
      let statics := cands.filter (·.isStatic)
      match statics with
      | [mi] =>
        checkMemberAccess ctx.sym ctx.enclosingClass clsCanon mi.access
          s!"static method '{clsCanon}::{nm}'"
        let ps := mi.params.map fun p => normFnPtrParamTy p.ty
        let rt := normFnPtrRetTy mi.retTy
        validateFnTargetForSig ctx.sym mi.mangledName rt ps s!"static method '{clsCanon}::{nm}'"
        return some {
          expr := mkFnRefExpr (fnPtrSigKey rt ps) mi.mangledName
          ty := QualType.plain (.fnPtr rt ps)
        }
      | _ :: _ :: _ =>
        return some {
          expr := .qualVar [clsCanon, nm] false
          ty := QualType.plain (.named [methodOvSetTag, clsCanon, nm] false)
        }
      | [] =>
        throw (s!"cannot form function pointer to non-static member function " ++
          s!"'{clsCanon}::{nm}'")
    pure none

  resolveCall := fun ctx fnPath isG targs => do
    if !isG && fnPath.length == 1 then
      let nm := fnPath.head!
      if let some lv := ctx.lookupLocal nm then
        if let .fnPtr retTy paramTys := lv.ty.stripRef.ty then
          return some (← resolveStdFnPtrCall ctx (.var nm) retTy paramTys targs)
    pure none

  resolveUnaryOp := fun ctx op ts => do
    let sVal := ts.ty.stripRef
    match op with
    | .pos =>
      if sVal.ty matches .fnPtr _ _ then
        return some { expr := ts.expr, ty := sVal }
      if let some clsCanon := classNameOfQualType? ctx.sym sVal then
        if let some ci := ctx.sym.classes.get? clsCanon then
          if let some [invMi] := ci.methods.get? "__invoke" then
            let rt := normFnPtrRetTy invMi.retTy
            let ps := invMi.params.map fun p => normFnPtrParamTy p.ty
            validateFnTargetForSig ctx.sym invMi.mangledName rt ps "unary '+' lambda decay"
            return some {
              expr := mkFnRefExpr (fnPtrSigKey rt ps) invMi.mangledName
              ty := QualType.plain (.fnPtr rt ps)
            }
          if ci.isLambdaClosure then
            throw "unary '+' cannot convert capturing lambda to a function pointer"
      pure none
    | .addrOf =>
      if !ts.isLVal && (sVal.ty matches .fnPtr _ _) then
        return some ts
      match sVal.ty with
      | .named [tag, _] false =>
        if tag == fnOvSetTag then return some ts
      | .named [tag, _, _] false =>
        if tag == methodOvSetTag then return some ts
      | _ => pure ()
      pure none
    | .deref =>
      if sVal.ty matches .fnPtr _ _ then
        return some { expr := ts.expr, ty := sVal }
      pure none
    | .lognot =>
      if sVal.ty matches .fnPtr _ _ then
        return some { expr := .binary .eq ts.expr mkFnNullExpr, ty := QualType.plain .bool }
      pure none
    | .neg | .bitnot =>
      if sVal.ty matches .fnPtr _ _ then
        throw (s!"cannot apply unary arithmetic/bitwise operator to function pointer " ++
          s!"'{ppQualType sVal}'")
      pure none

  resolveBinaryOp := fun ctx op tl tr => do
    if op == .logand || op == .logor then
      return none
    let lt := tl.ty.stripRef.ty
    let rt := tr.ty.stripRef.ty
    if !(lt matches .fnPtr _ _) && !(rt matches .fnPtr _ _) then
      return none
    if op != .eq && op != .ne then
      throw "only '==' and '!=' comparisons are supported on function pointers"
    match lt, rt with
    | .fnPtr r1 ps1, _ =>
      let e2 ← tryCoerceToFnPtr ctx.sym r1 ps1 tr "function-pointer comparison"
      pure (some { expr := .binary op tl.expr e2, ty := QualType.plain .bool })
    | _, .fnPtr r2 ps2 =>
      let e1 ← tryCoerceToFnPtr ctx.sym r2 ps2 tl "function-pointer comparison"
      pure (some { expr := .binary op e1 tr.expr, ty := QualType.plain .bool })
    | _, _ => pure none

  resolveCondConv := fun _ te => do
    if te.ty.stripRef.ty matches .fnPtr _ _ then
      return some { expr := .binary .ne te.expr mkFnNullExpr, ty := QualType.plain .bool }
    pure none

  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .callExpr callee rawArgs =>
      let tc ← chk ctx callee
      if let .fnPtr retTy paramTys := tc.ty.stripRef.ty then
        let targs ← rawArgs.mapM (chk ctx)
        return some (← resolveStdFnPtrCall ctx tc.expr retTy paramTys targs)
      pure none
    | _ => pure none
}

/-! ## Pass 3.5: Closed-World Per-Signature Tag & Dispatch Synthesis (`resolveFnPtrTables`) -/

private partial def recordFnPtrSigsInQual (acc : Std.HashMap String (QualType × List QualType))
    (qt : QualType) : Std.HashMap String (QualType × List QualType) :=
  match qt.ty with
  | .fnPtr ret ps =>
    let nRet := normFnPtrRetTy ret
    let nPs := ps.map normFnPtrParamTy
    let acc1 := acc.insert (fnPtrSigKey nRet nPs) (nRet, nPs)
    nPs.foldl recordFnPtrSigsInQual (recordFnPtrSigsInQual acc1 nRet)
  | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
  | .uniquePtr e | .boringArray e | .inplaceVector e _ =>
    recordFnPtrSigsInQual acc e
  | .expected ok er => recordFnPtrSigsInQual (recordFnPtrSigsInQual acc ok) er
  | .tuple ts => ts.foldl recordFnPtrSigsInQual acc
  | .anonAggregate _ fs => fs.foldl (fun a f => recordFnPtrSigsInQual a f.ty) acc
  | _ => acc

mutual
  private partial def recordFnPtrSigsInExpr (acc : Std.HashMap String (QualType × List QualType))
      (e : CppExpr) : Std.HashMap String (QualType × List QualType) :=
    match e with
    | .cast ty s | .staticCast ty s | .reinterpretCast ty s =>
      recordFnPtrSigsInExpr (recordFnPtrSigsInQual acc ty) s
    | .sizeofTy ty | .alignofTy ty | .offsetof ty _ => recordFnPtrSigsInQual acc ty
    | .sizeofExpr s | .unary _ s | .stdMove s | .field s _ | .arrow s _ =>
      recordFnPtrSigsInExpr acc s
    | .binary _ l r | .index l r =>
      recordFnPtrSigsInExpr (recordFnPtrSigsInExpr acc l) r
    | .ternary c t f =>
      recordFnPtrSigsInExpr (recordFnPtrSigsInExpr (recordFnPtrSigsInExpr acc c) t) f
    | .call _ _ as | .ctorCall _ as | .tupleLit as =>
      as.foldl recordFnPtrSigsInExpr acc
    | .callExpr c as | .methodCall c _ as | .arrowMethodCall c _ as =>
      as.foldl recordFnPtrSigsInExpr (recordFnPtrSigsInExpr acc c)
    | .stdCall _ ts as =>
      as.foldl recordFnPtrSigsInExpr (ts.foldl recordFnPtrSigsInQual acc)
    | .optSome t? v =>
      recordFnPtrSigsInExpr (match t? with | some t => recordFnPtrSigsInQual acc t | none => acc) v
    | .optNone t? => match t? with | some t => recordFnPtrSigsInQual acc t | none => acc
    | .expOk o? e? v? =>
      let a1 := match o? with | some t => recordFnPtrSigsInQual acc t | none => acc
      let a2 := match e? with | some t => recordFnPtrSigsInQual a1 t | none => a1
      match v? with | some v => recordFnPtrSigsInExpr a2 v | none => a2
    | .expErr o? e? v =>
      let a1 := match o? with | some t => recordFnPtrSigsInQual acc t | none => acc
      let a2 := match e? with | some t => recordFnPtrSigsInQual a1 t | none => a1
      recordFnPtrSigsInExpr a2 v
    | .spanMake t? p n =>
      let a1 := match t? with | some t => recordFnPtrSigsInQual acc t | none => acc
      recordFnPtrSigsInExpr (recordFnPtrSigsInExpr a1 p) n
    | _ => acc

  private partial def recordFnPtrSigsInStmt (acc : Std.HashMap String (QualType × List QualType))
      (s : CppStmt) : Std.HashMap String (QualType × List QualType) :=
    match s with
    | .block ss => ss.foldl recordFnPtrSigsInStmt acc
    | .decl ty _ init =>
      let a1 := recordFnPtrSigsInQual acc ty
      match init with
      | .zeroInit => a1
      | .expr e => recordFnPtrSigsInExpr a1 e
      | .ctorArgs es => es.foldl recordFnPtrSigsInExpr a1
    | .autoDecl ty _ e => recordFnPtrSigsInExpr (recordFnPtrSigsInQual acc ty) e
    | .ctorDecl ty _ es => es.foldl recordFnPtrSigsInExpr (recordFnPtrSigsInQual acc ty)
    | .assign _ _ e | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ | .tryVoidStmt e => recordFnPtrSigsInExpr acc e
    | .tryStmt ty _ e => recordFnPtrSigsInExpr (recordFnPtrSigsInQual acc ty) e
    | .callStmt tgts _ _ as =>
      let a1 := tgts.foldl (fun a t => match t with
        | .decl dty _ => recordFnPtrSigsInQual a dty
        | _ => a) acc
      as.foldl recordFnPtrSigsInExpr a1
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let a1 := recordFnPtrSigsInStmt (recordFnPtrSigsInExpr acc c) t
      match e? with | some el => recordFnPtrSigsInStmt a1 el | none => a1
    | .whileStmt c b | .doWhileStmt b c =>
      recordFnPtrSigsInStmt (recordFnPtrSigsInExpr acc c) b
    | .forStmt i? c? st? b =>
      let a1 := match i? with | some i => recordFnPtrSigsInStmt acc i | none => acc
      let a2 := match c? with | some c => recordFnPtrSigsInExpr a1 c | none => a1
      let a3 := match st? with | some st => recordFnPtrSigsInStmt a2 st | none => a2
      recordFnPtrSigsInStmt a3 b
    | .switchStmt sc arms =>
      arms.foldl (fun a arm => arm.body.foldl recordFnPtrSigsInStmt a)
        (recordFnPtrSigsInExpr acc sc)
    | .retStmt es => es.foldl recordFnPtrSigsInExpr acc
    | .labelStmt _ inner => recordFnPtrSigsInStmt acc inner
    | _ => acc
end

private structure FnPtrScan : Type where
  sigOrder : List String := []
  seenSigs : Std.HashSet String := {}
  targetsBySig : Std.HashMap String (List String) := {}
  calledSigs : Std.HashSet String := {}
  allTargets : Std.HashSet String := {}

private def FnPtrScan.touchSig (sc : FnPtrScan) (sigKey : String) : FnPtrScan :=
  if sc.seenSigs.contains sigKey then sc
  else { sc with sigOrder := sc.sigOrder ++ [sigKey], seenSigs := sc.seenSigs.insert sigKey }

private def FnPtrScan.addTarget (sc0 : FnPtrScan) (sigKey tgt : String) : FnPtrScan :=
  let sc := sc0.touchSig sigKey
  let prev := sc.targetsBySig.getD sigKey []
  let next := if prev.contains tgt then prev else prev ++ [tgt]
  {
    sc with
    targetsBySig := sc.targetsBySig.insert sigKey next
    allTargets := sc.allTargets.insert tgt
  }

private def FnPtrScan.markCalled (sc0 : FnPtrScan) (sigKey : String) : FnPtrScan :=
  let sc := sc0.touchSig sigKey
  { sc with calledSigs := sc.calledSigs.insert sigKey }

mutual
  private partial def scanSentinelsExpr (e : CppExpr) (sc : FnPtrScan) : FnPtrScan :=
    match e with
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
    | .unary _ s | .stdMove s | .field s _ | .arrow s _ | .optSome _ s
    | .expErr _ _ s => scanSentinelsExpr s sc
    | .expOk _ _ (some s) => scanSentinelsExpr s sc
    | .binary _ l r | .index l r | .spanMake _ l r =>
      scanSentinelsExpr r (scanSentinelsExpr l sc)
    | .ternary c t f =>
      scanSentinelsExpr f (scanSentinelsExpr t (scanSentinelsExpr c sc))
    | .call [fn] _ args =>
      let sc1 :=
        if let some (sigKey, tgt) := parseFnRefSentinel? fn then
          sc.addTarget sigKey tgt
        else if let some sigKey := parseFnCallSentinel? fn then
          sc.markCalled sigKey
        else sc
      args.foldl (fun acc a => scanSentinelsExpr a acc) sc1
    | .call _ _ args | .ctorCall _ args | .stdCall _ _ args | .tupleLit args =>
      args.foldl (fun acc a => scanSentinelsExpr a acc) sc
    | .callExpr c args | .methodCall c _ args | .arrowMethodCall c _ args =>
      args.foldl (fun acc a => scanSentinelsExpr a acc) (scanSentinelsExpr c sc)
    | _ => sc

  private partial def scanSentinelsLVal (lv : CppLVal) (sc : FnPtrScan) : FnPtrScan :=
    match lv with
    | .var _ => sc
    | .deref p | .arrow p _ | .exprDot p _ => scanSentinelsExpr p sc
    | .index a i => scanSentinelsExpr i (scanSentinelsExpr a sc)
    | .dot b _ => scanSentinelsLVal b sc

  private partial def scanSentinelsStmt (s : CppStmt) (sc : FnPtrScan) : FnPtrScan :=
    match s with
    | .block ss => ss.foldl (fun a x => scanSentinelsStmt x a) sc
    | .decl _ _ (.expr e) | .autoDecl _ _ e => scanSentinelsExpr e sc
    | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es =>
      es.foldl (fun a x => scanSentinelsExpr x a) sc
    | .assign lv _ r => scanSentinelsExpr r (scanSentinelsLVal lv sc)
    | .incDec lv _ => scanSentinelsLVal lv sc
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ | .tryStmt _ _ e | .tryVoidStmt e => scanSentinelsExpr e sc
    | .callStmt tgts fn _ args =>
      let sc1 := match fn with
        | [f0] =>
          if let some sigKey := parseFnCallSentinel? f0 then sc.markCalled sigKey else sc
        | _ => sc
      let sc2 := tgts.foldl (fun a t => match t with
        | .lval lv => scanSentinelsLVal lv a
        | _ => a) sc1
      args.foldl (fun a x => scanSentinelsExpr x a) sc2
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let sc1 := scanSentinelsStmt t (scanSentinelsExpr c sc)
      match e? with | some el => scanSentinelsStmt el sc1 | none => sc1
    | .whileStmt c b | .doWhileStmt b c =>
      scanSentinelsStmt b (scanSentinelsExpr c sc)
    | .forStmt i? c? st? b =>
      let sc1 := match i? with | some i => scanSentinelsStmt i sc | none => sc
      let sc2 := match c? with | some c => scanSentinelsExpr c sc1 | none => sc1
      let sc3 := match st? with | some st => scanSentinelsStmt st sc2 | none => sc2
      scanSentinelsStmt b sc3
    | .switchStmt scrut arms =>
      arms.foldl (fun a arm => arm.body.foldl (fun x y => scanSentinelsStmt y x) a)
        (scanSentinelsExpr scrut sc)
    | .labelStmt _ inner => scanSentinelsStmt inner sc
    | _ => sc
end

private def countFnPtrArgGprs (sym : SymbolTable) (qt : QualType) : Except String Nat := do
  if isStdSroaQualTy qt then
    let comps ← sroaComponents sym qt
    pure ((comps.filter fun c => c.ty != .f64).length)
  else if let some (_, flat) := sroaFieldsOfValueQual? sym qt then
    pure ((flat.filter fun (_, c) => c.ty != .f64).length)
  else if qt.ty == .f64 then
    pure 0
  else
    pure 1

private def countFnPtrRetRegs (sym : SymbolTable) (retTy : QualType) : Except String Nat := do
  if retTy.ty == .void then pure 0
  else if isStdSroaQualTy retTy then
    pure (← sroaComponents sym retTy).length
  else if let some (_, flat) := sroaFieldsOfValueQual? sym retTy then
    pure flat.length
  else match retTy.ty with
    | .tuple ts => pure ts.length
    | _ => pure 1

private def checkFnPtrTableAbi (sym : SymbolTable) (retTy : QualType)
    (paramTys : List QualType) : Except String Unit := do
  let mut gprTotal : Nat := 0
  for pt in paramTys do
    gprTotal := gprTotal + (← countFnPtrArgGprs sym pt)
  if gprTotal > 6 then
    let sigStr := ppQualType (QualType.plain (.fnPtr retTy paramTys))
    throw (s!"function pointer '{sigStr}' requires {gprTotal} GPR arguments, exceeding " ++
      "the x86-64 6-register call_table ABI ceiling; pack excess arguments into a struct pointer")
  let retRegs ← countFnPtrRetRegs sym retTy
  if retRegs > 7 then
    let sigStr := ppQualType (QualType.plain (.fnPtr retTy paramTys))
    throw (s!"function pointer '{sigStr}' requires {retRegs} return registers, exceeding " ++
      "the 7-register ABI ceiling")

private structure FnPtrRewriteMap : Type where
  tagBySigTarget : Std.HashMap (String × String) Nat := {}
  tblBySig : Std.HashMap String String := {}

mutual
  private partial def rewriteFnPtrExpr (rm : FnPtrRewriteMap) (e : CppExpr) :
      Except String CppExpr := do
    match e with
    | .cast ty s => pure (.cast ty (← rewriteFnPtrExpr rm s))
    | .staticCast ty s => pure (.staticCast ty (← rewriteFnPtrExpr rm s))
    | .reinterpretCast ty s => pure (.reinterpretCast ty (← rewriteFnPtrExpr rm s))
    | .sizeofExpr s => pure (.sizeofExpr (← rewriteFnPtrExpr rm s))
    | .unary op s => pure (.unary op (← rewriteFnPtrExpr rm s))
    | .binary op l r => pure (.binary op (← rewriteFnPtrExpr rm l) (← rewriteFnPtrExpr rm r))
    | .ternary c t f =>
      pure (.ternary (← rewriteFnPtrExpr rm c) (← rewriteFnPtrExpr rm t) (← rewriteFnPtrExpr rm f))
    | .field b fld => pure (.field (← rewriteFnPtrExpr rm b) fld)
    | .arrow p fld => pure (.arrow (← rewriteFnPtrExpr rm p) fld)
    | .index a i => pure (.index (← rewriteFnPtrExpr rm a) (← rewriteFnPtrExpr rm i))
    | .call [fn] isG args =>
      if fn == fnNullSentinelName then
        return .intLit 0 .u true
      if let some (sigKey, tgt) := parseFnRefSentinel? fn then
        let some tag := rm.tagBySigTarget.get? (sigKey, tgt)
          | throw s!"internal error: missing function-pointer tag for '{tgt}'"
        return .intLit (Int.ofNat tag) .u true
      if let some sigKey := parseFnCallSentinel? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed function-pointer call sentinel"
        let some tblNm := rm.tblBySig.get? sigKey
          | throw s!"internal error: missing function-pointer dispatch table for '{sigKey}'"
        let callee' ← rewriteFnPtrExpr rm callee
        let callArgs' ← callArgs.mapM (rewriteFnPtrExpr rm)
        let idxE := CppExpr.binary .sub callee' (.intLit 1 .u true)
        return .call [tblNm] true (idxE :: callArgs')
      pure (.call [fn] isG (← args.mapM (rewriteFnPtrExpr rm)))
    | .call fn isG args => pure (.call fn isG (← args.mapM (rewriteFnPtrExpr rm)))
    | .callExpr c args =>
      pure (.callExpr (← rewriteFnPtrExpr rm c) (← args.mapM (rewriteFnPtrExpr rm)))
    | .methodCall o m args =>
      pure (.methodCall (← rewriteFnPtrExpr rm o) m (← args.mapM (rewriteFnPtrExpr rm)))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← rewriteFnPtrExpr rm p) m (← args.mapM (rewriteFnPtrExpr rm)))
    | .ctorCall ty args => pure (.ctorCall ty (← args.mapM (rewriteFnPtrExpr rm)))
    | .stdMove s => pure (.stdMove (← rewriteFnPtrExpr rm s))
    | .stdCall fn ts args => pure (.stdCall fn ts (← args.mapM (rewriteFnPtrExpr rm)))
    | .optSome t v => pure (.optSome t (← rewriteFnPtrExpr rm v))
    | .expOk t1 t2 v? => pure (.expOk t1 t2 (← v?.mapM (rewriteFnPtrExpr rm)))
    | .expErr t1 t2 v => pure (.expErr t1 t2 (← rewriteFnPtrExpr rm v))
    | .spanMake t p n =>
      pure (.spanMake t (← rewriteFnPtrExpr rm p) (← rewriteFnPtrExpr rm n))
    | .tupleLit es => pure (.tupleLit (← es.mapM (rewriteFnPtrExpr rm)))
    | other => pure other

  private partial def rewriteFnPtrLVal (rm : FnPtrRewriteMap) (lv : CppLVal) :
      Except String CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← rewriteFnPtrExpr rm p))
    | .arrow p fld => pure (.arrow (← rewriteFnPtrExpr rm p) fld)
    | .index a i => pure (.index (← rewriteFnPtrExpr rm a) (← rewriteFnPtrExpr rm i))
    | .dot b fld => pure (.dot (← rewriteFnPtrLVal rm b) fld)
    | .exprDot b fld => pure (.exprDot (← rewriteFnPtrExpr rm b) fld)

  private partial def rewriteFnPtrStmt (rm : FnPtrRewriteMap) (s : CppStmt) :
      Except String CppStmt := do
    match s with
    | .block ss => pure (.block (← ss.mapM (rewriteFnPtrStmt rm)))
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (.expr (← rewriteFnPtrExpr rm e))
        | .ctorArgs es => pure (.ctorArgs (← es.mapM (rewriteFnPtrExpr rm)))
      pure (.decl ty nm init')
    | .assign lv op? rhs =>
      pure (.assign (← rewriteFnPtrLVal rm lv) op? (← rewriteFnPtrExpr rm rhs))
    | .incDec lv isInc => pure (.incDec (← rewriteFnPtrLVal rm lv) isInc)
    | .exprStmt e => pure (.exprStmt (← rewriteFnPtrExpr rm e))
    | .callStmt tgts [fn] isG args =>
      let tgts' ← tgts.mapM fun
        | .lval lv => do pure (.lval (← rewriteFnPtrLVal rm lv))
        | other => pure other
      if let some sigKey := parseFnCallSentinel? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed function-pointer callStmt sentinel"
        let some tblNm := rm.tblBySig.get? sigKey
          | throw s!"internal error: missing function-pointer dispatch table for '{sigKey}'"
        let callee' ← rewriteFnPtrExpr rm callee
        let callArgs' ← callArgs.mapM (rewriteFnPtrExpr rm)
        let idxE := CppExpr.binary .sub callee' (.intLit 1 .u true)
        return .callStmt tgts' [tblNm] true (idxE :: callArgs')
      pure (.callStmt tgts' [fn] isG (← args.mapM (rewriteFnPtrExpr rm)))
    | .callStmt tgts fn isG args =>
      let tgts' ← tgts.mapM fun
        | .lval lv => do pure (.lval (← rewriteFnPtrLVal rm lv))
        | other => pure other
      pure (.callStmt tgts' fn isG (← args.mapM (rewriteFnPtrExpr rm)))
    | .ifStmt c t e? =>
      pure (.ifStmt (← rewriteFnPtrExpr rm c) (← rewriteFnPtrStmt rm t)
        (← e?.mapM (rewriteFnPtrStmt rm)))
    | .whileStmt c b => pure (.whileStmt (← rewriteFnPtrExpr rm c) (← rewriteFnPtrStmt rm b))
    | .doWhileStmt b c => pure (.doWhileStmt (← rewriteFnPtrStmt rm b) (← rewriteFnPtrExpr rm c))
    | .forStmt i? c? st? b =>
      pure (.forStmt (← i?.mapM (rewriteFnPtrStmt rm)) (← c?.mapM (rewriteFnPtrExpr rm))
        (← st?.mapM (rewriteFnPtrStmt rm)) (← rewriteFnPtrStmt rm b))
    | .switchStmt scrut arms =>
      let arms' ← arms.mapM fun arm => do
        pure {
          arm with
          vals := ← arm.vals.mapM (rewriteFnPtrExpr rm)
          body := ← arm.body.mapM (rewriteFnPtrStmt rm)
        }
      pure (.switchStmt (← rewriteFnPtrExpr rm scrut) arms')
    | .retStmt es => pure (.retStmt (← es.mapM (rewriteFnPtrExpr rm)))
    | .labelStmt l inner => pure (.labelStmt l (← rewriteFnPtrStmt rm inner))
    | .assumeStmt c => pure (.assumeStmt (← rewriteFnPtrExpr rm c))
    | .checkStmt c ln => pure (.checkStmt (← rewriteFnPtrExpr rm c) ln)
    | .assertStmt c ln => pure (.assertStmt (← rewriteFnPtrExpr rm c) ln)
    | .staticAssertStmt c m => pure (.staticAssertStmt (← rewriteFnPtrExpr rm c) m)
    | other => pure other
end

/-- Pass 3.5 entry point: lowers function-pointer references, `nullptr` function pointers, and
indirect function-pointer calls into 1-based `u32` tags + `PendingFnTable` specifications. -/
def resolveFnPtrTables (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable × List PendingFnTable) := do
  -- 1. Scan all function-pointer sentinels and collect `(retTy, paramTys)` per `sigKey`
  let mut scan : FnPtrScan := {}
  let mut sigMap : Std.HashMap String (QualType × List QualType) := {}
  for (_, t) in sym0.typedefs.toList do
    sigMap := recordFnPtrSigsInQual sigMap t
  for (_, fi) in sym0.fnByMangled.toList do
    sigMap := recordFnPtrSigsInQual sigMap fi.retTy
    for p in fi.params do
      sigMap := recordFnPtrSigsInQual sigMap p.ty
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      sigMap := recordFnPtrSigsInQual sigMap fd.retTy
      for p in fd.params do
        sigMap := recordFnPtrSigsInQual sigMap p.ty
        if let some de := p.defaultVal then
          sigMap := recordFnPtrSigsInExpr sigMap de
          scan := scanSentinelsExpr de scan
      if let some b := fd.body then
        for s in b do
          sigMap := recordFnPtrSigsInStmt sigMap s
          scan := scanSentinelsStmt s scan
    | .classDecl cd =>
      for f in cd.fields do
        sigMap := recordFnPtrSigsInQual sigMap f.ty
      for (_, de) in cd.fieldDefaults do
        sigMap := recordFnPtrSigsInExpr sigMap de
        scan := scanSentinelsExpr de scan
      for c in cd.ctors do
        for p in c.params do
          sigMap := recordFnPtrSigsInQual sigMap p.ty
          if let some de := p.defaultVal then
            sigMap := recordFnPtrSigsInExpr sigMap de
            scan := scanSentinelsExpr de scan
        for mi in c.inits do
          for a in mi.args do
            sigMap := recordFnPtrSigsInExpr sigMap a
            scan := scanSentinelsExpr a scan
        if let some b := c.body then
          for s in b do
            sigMap := recordFnPtrSigsInStmt sigMap s
            scan := scanSentinelsStmt s scan
      for m in cd.methods do
        sigMap := recordFnPtrSigsInQual sigMap m.retTy
        for p in m.params do
          sigMap := recordFnPtrSigsInQual sigMap p.ty
          if let some de := p.defaultVal then
            sigMap := recordFnPtrSigsInExpr sigMap de
            scan := scanSentinelsExpr de scan
        if let some b := m.body then
          for s in b do
            sigMap := recordFnPtrSigsInStmt sigMap s
            scan := scanSentinelsStmt s scan
      if let some dt := cd.dtor then
        if let some b := dt.body then
          for s in b do
            sigMap := recordFnPtrSigsInStmt sigMap s
            scan := scanSentinelsStmt s scan
    | .constTable td =>
      sigMap := recordFnPtrSigsInQual sigMap td.elemTy
      for ie in td.init do
        sigMap := recordFnPtrSigsInExpr sigMap ie
        scan := scanSentinelsExpr ie scan
    | _ => pure ()
  -- Also populate `sigMap` from any referenced target's `FnInfo`
  for sigKey in scan.sigOrder do
    if !sigMap.contains sigKey then
      if let some firstTgt := (scan.targetsBySig.getD sigKey []).head? then
        if let some fi := sym0.fnByMangled.get? firstTgt then
          let nRet := normFnPtrRetTy fi.retTy
          let nPs := fi.params.map fun p => normFnPtrParamTy p.ty
          sigMap := sigMap.insert sigKey (nRet, nPs)
  -- Fast path: still rewrite any standalone `__cpp0_fnnull__` even if `sigOrder` is empty
  let mut sym := sym0
  let mut rm : FnPtrRewriteMap := {}
  let mut fnTables : List PendingFnTable := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__fidx" }
  for sigKey in scan.sigOrder do
    let some (retTy, paramTys) := sigMap.get? sigKey
      | throw s!"internal error: unknown function-pointer signature key '{sigKey}'"
    checkFnPtrTableAbi sym retTy paramTys
    let targets := scan.targetsBySig.getD sigKey []
    for j in [:targets.length] do
      rm := { rm with tagBySigTarget := rm.tagBySigTarget.insert (sigKey, targets[j]!) (j + 1) }
    if scan.calledSigs.contains sigKey then
      let tblNm := s!"__cpp0_fntbl_tu{tuIdx}_{sigKey}"
      rm := { rm with tblBySig := rm.tblBySig.insert sigKey tblNm }
      let namedPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
        { ty := pt, name := some s!"__fp_{k}" }
      let fi : FnInfo := {
        mangledName := tblNm, stem := tblNm, rawName := tblNm
        retTy, params := idxParam :: namedPs, isStatic := true, isInline := false, hasDef := true
      }
      sym := { sym with fnByMangled := sym.fnByMangled.insert tblNm fi }
      fnTables := fnTables ++ [{ name := tblNm, params := namedPs, retTy, targets }]
  -- Clear `isInline` on any function or static class method whose address enters a dispatch table,
  -- so `prune_inline := true` retains all indirect call targets!
  if !scan.allTargets.isEmpty then
    let mut byM := sym.fnByMangled
    for tgt in scan.allTargets.toList do
      if let some fi := byM.get? tgt then
        if fi.isInline then
          byM := byM.insert tgt { fi with isInline := false }
    sym := { sym with fnByMangled := byM }
  let decls' ← unit0.decls.mapM fun d => do
    match d with
    | .fnDecl fd =>
      let keepNonInline := scan.allTargets.contains fd.name
      let body' ← fd.body.mapM (·.mapM (rewriteFnPtrStmt rm))
      let params' ← fd.params.mapM fun p => do
        pure { p with defaultVal := ← p.defaultVal.mapM (rewriteFnPtrExpr rm) }
      pure (.fnDecl {
        fd with
        isInline := if keepNonInline then false else fd.isInline
        params := params', body := body'
      })
    | .classDecl cd =>
      if cd.isForwardDecl then return d
      let ci? := sym.classes.get? cd.name
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← rewriteFnPtrExpr rm e)
      let ctors' ← cd.ctors.mapM fun c => do
        let ps' ← c.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rewriteFnPtrExpr rm) }
        let ins' ← c.inits.mapM fun mi => do
          pure { mi with args := ← mi.args.mapM (rewriteFnPtrExpr rm) }
        let b' ← c.body.mapM (·.mapM (rewriteFnPtrStmt rm))
        pure { c with params := ps', inits := ins', body := b' }
      let meths' ← cd.methods.mapM fun m => do
        let ps' ← m.params.mapM fun p => do
          pure { p with defaultVal := ← p.defaultVal.mapM (rewriteFnPtrExpr rm) }
        let b' ← m.body.mapM (·.mapM (rewriteFnPtrStmt rm))
        let isAddrTaken :=
          if !m.isStatic then false
          else match ci?.bind (·.methods.get? m.name) with
            | some mis => mis.any fun mi => scan.allTargets.contains mi.mangledName
            | none => false
        pure {
          m with
          isInline := if isAddrTaken then false else m.isInline
          params := ps', body := b'
        }
      let dtor' ← cd.dtor.mapM fun dt => do
        pure { dt with body := ← dt.body.mapM (·.mapM (rewriteFnPtrStmt rm)) }
      pure (.classDecl {
        cd with fieldDefaults := fDefs', ctors := ctors', methods := meths', dtor := dtor'
      })
    | .constTable td =>
      pure (.constTable { td with init := ← td.init.mapM (rewriteFnPtrExpr rm) })
    | other => pure other
  pure ({ decls := decls' }, sym, fnTables)

/-! ## Pass 5c: Post-SROA Closed-World Dispatch Function Synthesis & Topological Sort -/

mutual
  private partial def collectFnCalleesExpr (acc : List String) (e : CppExpr) : List String :=
    match e with
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
    | .unary _ s | .stdMove s | .field s _ | .arrow s _ | .optSome _ s
    | .expErr _ _ s => collectFnCalleesExpr acc s
    | .expOk _ _ (some s) => collectFnCalleesExpr acc s
    | .binary _ l r | .index l r | .spanMake _ l r =>
      collectFnCalleesExpr (collectFnCalleesExpr acc l) r
    | .ternary c t f =>
      collectFnCalleesExpr (collectFnCalleesExpr (collectFnCalleesExpr acc c) t) f
    | .call [fn] _ args => args.foldl collectFnCalleesExpr (acc ++ [fn])
    | .call _ _ args | .ctorCall _ args | .stdCall _ _ args | .tupleLit args =>
      args.foldl collectFnCalleesExpr acc
    | .callExpr c args | .methodCall c _ args | .arrowMethodCall c _ args =>
      args.foldl collectFnCalleesExpr (collectFnCalleesExpr acc c)
    | _ => acc

  private partial def collectFnCalleesLVal (acc : List String) (lv : CppLVal) : List String :=
    match lv with
    | .var _ => acc
    | .deref p | .arrow p _ | .exprDot p _ => collectFnCalleesExpr acc p
    | .index a i => collectFnCalleesExpr (collectFnCalleesExpr acc a) i
    | .dot b _ => collectFnCalleesLVal acc b

  private partial def collectFnCalleesStmt (acc : List String) (s : CppStmt) : List String :=
    match s with
    | .block ss => ss.foldl collectFnCalleesStmt acc
    | .decl _ _ (.expr e) | .autoDecl _ _ e => collectFnCalleesExpr acc e
    | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es =>
      es.foldl collectFnCalleesExpr acc
    | .assign lv _ r => collectFnCalleesExpr (collectFnCalleesLVal acc lv) r
    | .incDec lv _ => collectFnCalleesLVal acc lv
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ | .tryStmt _ _ e | .tryVoidStmt e => collectFnCalleesExpr acc e
    | .callStmt tgts fn _ args =>
      let a1 := match fn with | [f0] => acc ++ [f0] | _ => acc
      let a2 := tgts.foldl (fun x t => match t with
        | .lval lv => collectFnCalleesLVal x lv
        | _ => x) a1
      args.foldl collectFnCalleesExpr a2
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let a1 := collectFnCalleesStmt (collectFnCalleesExpr acc c) t
      match e? with | some el => collectFnCalleesStmt a1 el | none => a1
    | .whileStmt c b | .doWhileStmt b c =>
      collectFnCalleesStmt (collectFnCalleesExpr acc c) b
    | .forStmt i? c? st? b =>
      let a1 := match i? with | some i => collectFnCalleesStmt acc i | none => acc
      let a2 := match c? with | some c => collectFnCalleesExpr a1 c | none => a1
      let a3 := match st? with | some st => collectFnCalleesStmt a2 st | none => a2
      collectFnCalleesStmt a3 b
    | .switchStmt scrut arms =>
      arms.foldl (fun x arm => arm.body.foldl collectFnCalleesStmt x)
        (collectFnCalleesExpr acc scrut)
    | .labelStmt _ inner => collectFnCalleesStmt acc inner
    | _ => acc
end

private partial def dfsFnTopoVisit (edges : Std.HashMap String (List String)) (nm : String)
    (state : Std.HashMap String UInt8) (order : List String) :
    Std.HashMap String UInt8 × List String :=
  if state.getD nm 0 != 0 then (state, order)
  else
    let st1 := state.insert nm 1
    let (st2, ord2) := (edges.getD nm []).foldl (fun (st, acc) c =>
      if st.getD c 0 == 0 then dfsFnTopoVisit edges c st acc else (st, acc)) (st1, order)
    (st2.insert nm 2, ord2 ++ [nm])

private def topoSortFnDefsPostSroa (decls : List CppDecl) : List CppDecl := Id.run do
  let mut defMap : Std.HashMap String FnDecl := {}
  let mut origOrder : List String := []
  for d in decls do
    if let .fnDecl fd := d then
      if fd.body.isSome && !defMap.contains fd.name then
        defMap := defMap.insert fd.name fd
        origOrder := origOrder ++ [fd.name]
  let mut edges : Std.HashMap String (List String) := {}
  for nm in origOrder do
    let fd := defMap.get! nm
    let rawCallees := (fd.body.getD []).foldl collectFnCalleesStmt []
    let mut uniq : List String := []
    for c in rawCallees do
      if c != nm && defMap.contains c && !uniq.contains c then
        uniq := uniq ++ [c]
    edges := edges.insert nm uniq
  let mut st : Std.HashMap String UInt8 := {}
  let mut postOrder : List String := []
  for nm in origOrder do
    let (st', ord') := dfsFnTopoVisit edges nm st postOrder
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

private def mkUnreachableRetTail (sym : SymbolTable) (flatRet : QualType) : List CppStmt :=
  match flatRet.ty with
  | .void => []
  | .ref inner =>
    [.retStmt [.unary .deref (.cast (QualType.plain (.ptr inner)) .nullptr)]]
  | .tuple ts => Id.run do
    let mut pre : List CppStmt := []
    let mut vals : List CppExpr := []
    for idx in [:ts.length] do
      let t := ts[idx]!
      if (classNameOfQualType? sym t).isSome then
        let tmp := s!"__fu_{idx}"
        pre := pre ++ [.decl t tmp .zeroInit]
        vals := vals ++ [.var tmp]
      else
        vals := vals ++ [zeroExprForQualType sym t]
    return pre ++ [.retStmt vals]
  | _ =>
    if (classNameOfQualType? sym flatRet).isSome then
      [.decl flatRet "__fu_0" .zeroInit, .retStmt [.var "__fu_0"]]
    else
      [.retStmt [zeroExprForQualType sym flatRet]]

/-- Finalize `PendingFnTable`s after `ClassRaiiLower` + `StdTypes`, synthesizing closed-world
dispatch functions with `c0_assume(false)` (`.hlt` / `.ub`) out-of-bounds guards and topologically
ordering defined functions callees-first. -/
def finalizeFnPtrTables (fnTables : List PendingFnTable) (sym0 : SymbolTable)
    (unit : CppUnit) : Except String (CppUnit × SymbolTable) := do
  if fnTables.isEmpty then
    return (unit, sym0)
  let mut sym := sym0
  let mut synthDecls : List CppDecl := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__fidx" }
  for ft in fnTables do
    let mut flatPs : List ParamDecl := []
    for idx in [:ft.params.length] do
      let p := ft.params[idx]!
      let baseNm := p.name.getD s!"__fp_{idx}"
      if isStdSroaQualTy p.ty then
        let comps ← sroaComponents sym p.ty
        flatPs := flatPs ++ comps.zipIdx.map fun (ct, k) =>
          { ty := ct, name := some s!"{baseNm}__s_{k}" }
      else if let some (_, sFlat) := sroaFieldsOfValueQual? sym p.ty then
        flatPs := flatPs ++ sFlat.map fun (sf, ct) =>
          { ty := ct, name := some s!"{baseNm}__f_{sf}" }
      else
        flatPs := flatPs ++ [{ p with name := some baseNm }]
    let flatRet : QualType ←
      if isStdSroaQualTy ft.retTy then
        let comps ← sroaComponents sym ft.retTy
        match comps with
        | [c0] => pure c0
        | _ => pure (QualType.plain (.tuple comps))
      else if let some (_, sFlat) := sroaFieldsOfValueQual? sym ft.retTy then
        match sFlat with
        | [(_, c0)] => pure c0
        | _ => pure (QualType.plain (.tuple (sFlat.map (·.2))))
      else
        pure ft.retTy
    if let some fi := sym.fnByMangled.get? ft.name then
      let fi' := { fi with retTy := flatRet, params := idxParam :: flatPs }
      sym := { sym with fnByMangled := sym.fnByMangled.insert ft.name fi' }
    let argVars : List CppExpr := flatPs.map fun p => .var (p.name.getD "__fp")
    let mut bodyStmts : List CppStmt := []
    for j in [:ft.targets.length] do
      let tgt := ft.targets[j]!
      let cond := CppExpr.binary .eq (.var "__fidx") (.intLit (Int.ofNat j) .u true)
      let armBody : List CppStmt :=
        match flatRet.ty with
        | .void =>
          [.callStmt [] [tgt] true argVars, .retStmt []]
        | .tuple ts =>
          let rTgts := ts.zipIdx.map fun (t, k) => CppCallTarget.decl t s!"__fr_{k}"
          let rVars := (List.range ts.length).map fun k => CppExpr.var s!"__fr_{k}"
          [.callStmt rTgts [tgt] true argVars, .retStmt rVars]
        | _ =>
          [.retStmt [.call [tgt] true argVars]]
      bodyStmts := bodyStmts ++ [.ifStmt cond (.block armBody) none]
    bodyStmts := bodyStmts ++ (.assumeStmt (.boolLit false) :: mkUnreachableRetTail sym flatRet)
    synthDecls := synthDecls ++ [.fnDecl {
      name := ft.name, isStatic := true, isInline := false
      retTy := flatRet, params := idxParam :: flatPs, body := some bodyStmts
    }]
  let sortedDecls := topoSortFnDefsPostSroa (unit.decls ++ synthDecls)
  pure ({ decls := sortedDecls }, sym)

end LeanQbe.T.Frontend.C0.Cpp
