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
public import LeanQbe.T.Frontend.C0.Cpp.Obj.VTable
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Function-Pointer & Stateless-Lambda `CallTable` Lowering (`Cpp.FnPtrLower`)

Pure (non-`meta`) Pass 3 `ResolveHooks` and Pass 3.5 closed-world `call_table` synthesizer for C++0
function pointers (`Ret (*)(Args...)`) and decaying stateless lambdas (`[] (Args...) { ... }`):
* **1-based tag encoding:** `0u` represents `nullptr`; concrete targets in a signature's
  closed-world table receive tags `1u .. Ku` and dispatch via `tbl[cb - 1u](args...)`
  (`Expr.callTable`), so invoking a null function pointer (`0u - 1u = 0xFFFFFFFFu >= K`) fails
  closed across `Func.wp`, `FlatInterp`, `FastInterp` (opcode `131`), and `PrintC` UBSan with zero
  extra externs.
* **ABI enforcement:** validates the 6-GPR argument ceiling and 7-register return ceiling on every
  called function-pointer signature, and preserves `static inline` targets when `prune_inline` is
  enabled.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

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
    Except String TypedExpr :=
  checkIndirectFnPtrCallWith (fun sym pt a desc abi? => checkStdOrBaseCompat sym pt a desc abi?)
    { checkCopyable := classHooks.checkCopyable } ctx calleeExpr retTy paramTys targs

/-- Pass 3 hooks for unary `+` stateless-lambda decay, `&fn`/`*cb`/`!cb`, `fnPtr` `==`/`!=` and
boolean context conversion, and std-aware indirect function-pointer calls. -/
def fnPtrHooks : ResolveHooks := {
  resolveUnqualIdent := fun ctx nm => do
    -- Inside a class, allow referencing an unqualified static method as a function pointer
    let some clsCanon := ctx.enclosingClass | return none
    let some ci := ctx.sym.classes.get? clsCanon | return none
    if (ci.consts.get? nm).isSome then return none
    for anc in clsCanon :: ci.ancestors do
      if let some ancCi := ctx.sym.classes.get? anc then
        if ancCi.fields.any (fun f => f.name == nm && f.name != "__base") then
          return none
    if let some (declCls, _, cands) := lookupClassMethodsInHierarchy ctx.sym clsCanon nm then
      let statics := cands.filter (·.isStatic)
      match statics with
      | [mi] =>
        checkMemberAccess ctx.sym ctx.enclosingClass declCls mi.access
          s!"static method '{declCls}::{nm}'"
        let ps := mi.params.map fun p => normFnPtrParamTy p.ty
        let rt := normFnPtrRetTy mi.retTy
        validateFnTargetForSig ctx.sym mi.mangledName rt ps s!"static method '{declCls}::{nm}'"
        return some {
          expr := mkFnRefExpr (fnPtrSigKey rt ps) mi.mangledName
          ty := QualType.plain (.fnPtr rt ps)
        }
      | _ :: _ :: _ =>
        return some {
          expr := .qualVar [declCls, nm] false
          ty := QualType.plain (.named [methodOvSetTag, declCls, nm] false)
        }
      | [] =>
        throw (s!"cannot form function pointer to non-static member function " ++
          s!"'{declCls}::{nm}'")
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
          if let some invMis := ci.methods.get? "__invoke" then
            match invMis with
            | [invMi] =>
              let rt := normFnPtrRetTy invMi.retTy
              let ps := invMi.params.map fun p => normFnPtrParamTy p.ty
              validateFnTargetForSig ctx.sym invMi.mangledName rt ps "unary '+' lambda decay"
              return some {
                expr := mkFnRefExpr (fnPtrSigKey rt ps) invMi.mangledName
                ty := QualType.plain (.fnPtr rt ps)
              }
            | _ =>
              if invMis.length > 1 then
                throw ("unary '+' is ambiguous on generic stateless lambda " ++
                  "(convert to a concrete function pointer type)")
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

private partial def stripRValRefInFnPtr (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner => { stripRValRefInFnPtr inner with isConst := false }
  | .ptr inner => { qt with ty := .ptr (stripRValRefInFnPtr inner) }
  | .ref inner => { qt with ty := .ref (stripRValRefInFnPtr inner) }
  | .tuple ts => { qt with ty := .tuple (ts.map stripRValRefInFnPtr) }
  | .fnPtr ret ps =>
    { qt with ty := .fnPtr (stripRValRefInFnPtr ret) (ps.map stripRValRefInFnPtr) }
  | _ => qt

private partial def recordFnPtrSigsInQual (acc : Std.HashMap String (QualType × List QualType))
    (qt : QualType) : Std.HashMap String (QualType × List QualType) :=
  if (isFnRefType? qt).isSome then acc
  else match qt.ty with
  | .fnPtr ret ps =>
    let nRet := normFnPtrRetTy (stripRValRefInFnPtr ret)
    let nPs := ps.map fun p => normFnPtrParamTy (stripRValRefInFnPtr p)
    let acc1 := acc.insert (fnPtrSigKey nRet nPs) (nRet, nPs)
    let rawRet := normFnPtrRetTy ret
    let rawPs := ps.map normFnPtrParamTy
    let acc2 := acc1.insert (fnPtrSigKey rawRet rawPs) (nRet, nPs)
    nPs.foldl recordFnPtrSigsInQual (recordFnPtrSigsInQual acc2 nRet)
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
    AstMap.foldExprTypes recordFnPtrSigsInQual recordFnPtrSigsInExpr acc e

  private partial def recordFnPtrSigsInStmt (acc : Std.HashMap String (QualType × List QualType))
      (s : CppStmt) : Std.HashMap String (QualType × List QualType) :=
    AstMap.foldStmtTypes recordFnPtrSigsInQual recordFnPtrSigsInExpr recordFnPtrSigsInStmt acc s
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
    let sc1 := match e with
      | .call [fn] _ _ =>
        if let some (sigKey, tgt) := parseFnRefSentinel? fn then sc.addTarget sigKey tgt
        else if let some sigKey := parseFnCallSentinel? fn then sc.markCalled sigKey
        else sc
      | _ => sc
    AstMap.foldExprChildren (fun acc a => scanSentinelsExpr a acc) sc1 e

  private partial def scanSentinelsLVal (lv : CppLVal) (sc : FnPtrScan) : FnPtrScan :=
    AstMap.foldLValExprs (fun acc a => scanSentinelsExpr a acc) sc lv

  private partial def scanSentinelsStmt (s : CppStmt) (sc : FnPtrScan) : FnPtrScan :=
    let sc1 := match s with
      | .callStmt _ [f0] _ _ =>
        if let some sigKey := parseFnCallSentinel? f0 then sc.markCalled sigKey else sc
      | _ => sc
    AstMap.foldStmtChildren
      (fun acc a => scanSentinelsExpr a acc)
      (fun acc lv => scanSentinelsLVal lv acc)
      (fun acc st => scanSentinelsStmt st acc) sc1 s
end

private def countFnPtrArgGprs (sym : SymbolTable) (qt : QualType) : Except String Nat := do
  if isStdSroaQualTy qt then
    let comps ← sroaComponents sym qt
    pure (comps.foldl (fun acc c => acc + abi16BParamGprCount sym c) 0)
  else
    pure (abi16BParamGprCount sym qt)

private def countFnPtrRetRegs (sym : SymbolTable) (retTy : QualType) : Except String Nat := do
  if retTy.ty == .void then pure 0
  else if isStdSroaQualTy retTy then
    let comps ← sroaComponents sym retTy
    pure (comps.foldl (fun acc c => acc + if isAbi16BValueQual sym c then 2 else 1) 0)
  else if isAbi16BValueQual sym retTy then
    pure 2
  else if let some (_, flat) := sroaFieldsOfValueQual? sym retTy then
    pure flat.length
  else match retTy.ty with
    | .tuple ts =>
      pure (ts.foldl (fun acc t => acc + if isAbi16BValueQual sym t then 2 else 1) 0)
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
  realFnPtr : Bool := false
  tagBySigTarget : Std.HashMap (String × String) Nat := {}
  tblBySig : Std.HashMap String String := {}
  indCalleeBySig : Std.HashMap String String := {}

mutual
  private partial def rewriteFnPtrExpr (rm : FnPtrRewriteMap) (e : CppExpr) :
      Except String CppExpr := do
    match e with
    | .call [fn] isG args =>
      if fn == fnNullSentinelName then
        return if rm.realFnPtr then .nullptr else .intLit 0 .u true
      if let some (sigKey, tgt) := parseFnRefSentinel? fn then
        if rm.realFnPtr then
          return .unary .addrOf (.var tgt)
        let some tag := rm.tagBySigTarget.get? (sigKey, tgt)
          | throw s!"internal error: missing function-pointer tag for '{tgt}'"
        return .intLit (Int.ofNat tag) .u true
      if let some sigKey := parseFnCallSentinel? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed function-pointer call sentinel"
        let callee' ← rewriteFnPtrExpr rm callee
        let callArgs' ← callArgs.mapM (rewriteFnPtrExpr rm)
        if rm.realFnPtr then
          let some indNm := rm.indCalleeBySig.get? sigKey
            | throw s!"internal error: missing indirect callee for '{sigKey}'"
          return .call [indNm] true (callee' :: callArgs')
        let some tblNm := rm.tblBySig.get? sigKey
          | throw s!"internal error: missing function-pointer call_table for '{sigKey}'"
        let idxE := CppExpr.binary .sub callee' (.intLit 1 .u true)
        return .call [mkCallTableCallee tblNm] true (idxE :: callArgs')
      pure (.call [fn] isG (← args.mapM (rewriteFnPtrExpr rm)))
    | other => AstMap.mapExprChildrenM (rewriteFnPtrExpr rm) other

  private partial def rewriteFnPtrLVal (rm : FnPtrRewriteMap) (lv : CppLVal) :
      Except String CppLVal :=
    AstMap.mapLValExprsM (rewriteFnPtrExpr rm) lv

  private partial def rewriteFnPtrStmt (rm : FnPtrRewriteMap) (s : CppStmt) :
      Except String CppStmt := do
    match s with
    | .callStmt tgts [fn] isG args =>
      let tgts' ← AstMap.mapCallTargetLValsM (rewriteFnPtrLVal rm) tgts
      if let some sigKey := parseFnCallSentinel? fn then
        let callee :: callArgs := args
          | throw "internal error: malformed function-pointer callStmt sentinel"
        let callee' ← rewriteFnPtrExpr rm callee
        let callArgs' ← callArgs.mapM (rewriteFnPtrExpr rm)
        if rm.realFnPtr then
          let some indNm := rm.indCalleeBySig.get? sigKey
            | throw s!"internal error: missing indirect callee for '{sigKey}'"
          return .callStmt tgts' [indNm] true (callee' :: callArgs')
        let some tblNm := rm.tblBySig.get? sigKey
          | throw s!"internal error: missing function-pointer call_table for '{sigKey}'"
        let idxE := CppExpr.binary .sub callee' (.intLit 1 .u true)
        return .callStmt tgts' [mkCallTableCallee tblNm] true (idxE :: callArgs')
      pure (.callStmt tgts' [fn] isG (← args.mapM (rewriteFnPtrExpr rm)))
    | other =>
      AstMap.mapStmtChildrenM (rewriteFnPtrExpr rm) (rewriteFnPtrLVal rm)
        (rewriteFnPtrStmt rm) other
end

/-- Cross-TU unified function-pointer dispatch plan built across all TUs before Pass 3.5a when
linking multiple translation units. -/
structure GlobalFnPtrPlan : Type where
  targetsBySig : Std.HashMap String (List String) := {}
  tagBySigGlobalTarget : Std.HashMap (String × String) Nat := {}
  tuPrivStatics : Array (Std.HashSet String) := #[]
  deriving Inhabited

private def scanFnPtrUnit (sym0 : SymbolTable) (unit0 : CppUnit) :
    FnPtrScan × Std.HashMap String (QualType × List QualType) := Id.run do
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
  for sigKey in scan.sigOrder do
    if !sigMap.contains sigKey then
      if let some firstTgt := (scan.targetsBySig.getD sigKey []).head? then
        if let some fi := sym0.fnByMangled.get? firstTgt then
          let nRet := normFnPtrRetTy (stripRValRefInFnPtr fi.retTy)
          let nPs := fi.params.map fun p => normFnPtrParamTy (stripRValRefInFnPtr p.ty)
          sigMap := sigMap.insert sigKey (nRet, nPs)
  (scan, sigMap)

/-- Build a unified cross-TU function-pointer dispatch plan assigning consistent 1-based tags and
global target lists across all TUs (prefixing TU-private `static` targets with `__tu{i}__`). -/
def buildGlobalFnPtrPlan (tus : Array (SymbolTable × CppUnit))
    (tuPrivStatics : Array (Std.HashSet String)) : GlobalFnPtrPlan := Id.run do
  let effPriv := augmentPreMultiTuPrivStatics tus tuPrivStatics
  let mut targetsBySig : Std.HashMap String (List String) := {}
  let mut tagMap : Std.HashMap (String × String) Nat := {}
  for i in [:tus.size] do
    let (sym_i, unit_i) := tus[i]!
    let (scan, _) := scanFnPtrUnit sym_i unit_i
    let priv := effPriv[i]?.getD {}
    for sigKey in scan.sigOrder do
      for tgt in scan.targetsBySig.getD sigKey [] do
        let gTgt := if priv.contains tgt then s!"__tu{i}__{tgt}" else tgt
        let prev := targetsBySig.getD sigKey []
        if !prev.contains gTgt then
          let nextIdx := prev.length + 1
          targetsBySig := targetsBySig.insert sigKey (prev ++ [gTgt])
          tagMap := tagMap.insert (sigKey, gTgt) nextIdx
  { targetsBySig, tagBySigGlobalTarget := tagMap, tuPrivStatics := effPriv }

/-- Pass 3.5 entry point: lowers function-pointer references, `nullptr` function pointers, and
indirect function-pointer calls into 1-based `u32` tags + `PendingVTable` `call_table`s.
Returns `(unit', sym', fnTables, addrTakenInlineFns)`. When `globalPlan?` is `some plan` (multi-TU
mode), uses globally unified tags and `__cpp0_fntbl_{sigKey}` tables; when `none` (single-TU mode),
preserves `__cpp0_fntbl_tu{tuIdx}_{sigKey}` naming. -/
def resolveFnPtrTables (tuIdx : Nat) (sym0 : SymbolTable) (unit0 : CppUnit)
    (globalPlan? : Option GlobalFnPtrPlan := none) :
    Except String (CppUnit × SymbolTable × List PendingVTable × Std.HashSet String) := do
  -- 1. Scan all function-pointer sentinels and collect `(retTy, paramTys)` per `sigKey`
  let (scan, sigMap) := scanFnPtrUnit sym0 unit0
  -- Fast path: still rewrite any standalone `__cpp0_fnnull__` even if `sigOrder` is empty
  let mut sym := sym0
  let mut rm : FnPtrRewriteMap := { realFnPtr := sym0.realFnPtr }
  let mut fnTables : List PendingVTable := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__fidx" }
  let tuPriv := match globalPlan? with
    | some gp => gp.tuPrivStatics[tuIdx]?.getD {}
    | none => {}
  for sigKey in scan.sigOrder do
    let some (retTy, paramTys) := sigMap.get? sigKey
      | throw s!"internal error: unknown function-pointer signature key '{sigKey}'"
    checkFnPtrTableAbi sym retTy paramTys
    if sym0.realFnPtr then
      if scan.calledSigs.contains sigKey then
        let indNm := mkIndCallCallee s!"fn_{sigKey}"
        rm := { rm with indCalleeBySig := rm.indCalleeBySig.insert sigKey indNm }
        let fpParam : ParamDecl :=
          { ty := QualType.plain (.fnPtr retTy paramTys), name := some "__fp" }
        let namedPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
          { ty := pt, name := some s!"__fp_{k}" }
        let fi : FnInfo := {
          mangledName := indNm, stem := indNm, rawName := indNm
          retTy, params := fpParam :: namedPs, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert indNm fi }
    else
      let localTargets := scan.targetsBySig.getD sigKey []
      let tableTargets : List String ← match globalPlan? with
        | some gp =>
          for tgt in localTargets do
            let gTgt := if tuPriv.contains tgt then s!"__tu{tuIdx}__{tgt}" else tgt
            let some tag := gp.tagBySigGlobalTarget.get? (sigKey, gTgt)
              | throw s!"internal error: missing global function-pointer tag for '{gTgt}'"
            rm := { rm with tagBySigTarget := rm.tagBySigTarget.insert (sigKey, tgt) tag }
          pure (gp.targetsBySig.getD sigKey [])
        | none =>
          for j in [:localTargets.length] do
            rm := {
              rm with
              tagBySigTarget := rm.tagBySigTarget.insert (sigKey, localTargets[j]!) (j + 1)
            }
          pure localTargets
      if scan.calledSigs.contains sigKey then
        let tblNm := match globalPlan? with
          | some _ => s!"__cpp0_fntbl_{sigKey}"
          | none => s!"__cpp0_fntbl_tu{tuIdx}_{sigKey}"
        rm := { rm with tblBySig := rm.tblBySig.insert sigKey tblNm }
        let namedPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
          { ty := pt, name := some s!"__fp_{k}" }
        let calleeNm := mkCallTableCallee tblNm
        let fi : FnInfo := {
          mangledName := calleeNm, stem := calleeNm, rawName := tblNm
          retTy, params := idxParam :: namedPs, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm fi }
        fnTables := fnTables ++ [{
          name := tblNm, thisParam? := none, params := namedPs, retTy, targets := tableTargets
        }]
  -- Clear `isInline` on any `static inline` function or static class method whose address enters a
  -- dispatch table so `prune_inline := true` retains all indirect call targets, while recording
  -- originally-inline targets in `addrTakenInlineFns` so multi-TU linking can still deduplicate!
  let mut addrTakenInlineFns : Std.HashSet String := {}
  if !scan.allTargets.isEmpty then
    let mut byM := sym.fnByMangled
    for tgt in scan.allTargets.toList do
      if let some fi := byM.get? tgt then
        if fi.isInline && fi.isStatic then
          byM := byM.insert tgt { fi with isInline := false }
          addrTakenInlineFns := addrTakenInlineFns.insert tgt
    sym := { sym with fnByMangled := byM }
  let mut declsOut : Array CppDecl := #[]
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      let keepNonInline := scan.allTargets.contains fd.name && fd.isStatic
      if keepNonInline && fd.isInline then
        addrTakenInlineFns := addrTakenInlineFns.insert fd.name
      let body' ← fd.body.mapM (·.mapM (rewriteFnPtrStmt rm))
      let params' ← fd.params.mapM fun p => do
        pure { p with defaultVal := ← p.defaultVal.mapM (rewriteFnPtrExpr rm) }
      declsOut := declsOut.push (.fnDecl {
        fd with
        isInline := if keepNonInline then false else fd.isInline
        params := params', body := body'
      })
    | .classDecl cd =>
      if cd.isForwardDecl then
        declsOut := declsOut.push d
      else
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
        let mut methsOut : Array MethodDecl := #[]
        for m in cd.methods do
          let ps' ← m.params.mapM fun p => do
            pure { p with defaultVal := ← p.defaultVal.mapM (rewriteFnPtrExpr rm) }
          let b' ← m.body.mapM (·.mapM (rewriteFnPtrStmt rm))
          let matchedTargets : List String :=
            if !m.isStatic then []
            else match ci?.bind (·.methods.get? m.name) with
              | some mis =>
                mis.filterMap fun mi =>
                  if mi.isStatic && mi.isConst == m.isConst &&
                      paramTypesEqCore true mi.params m.params &&
                      scan.allTargets.contains mi.mangledName then
                    some mi.mangledName
                  else none
              | none => []
          let isAddrTaken := !matchedTargets.isEmpty
          if isAddrTaken && m.isInline then
            for mt in matchedTargets do
              addrTakenInlineFns := addrTakenInlineFns.insert mt
          methsOut := methsOut.push {
            m with
            isInline := if isAddrTaken then false else m.isInline
            params := ps', body := b'
          }
        let dtor' ← cd.dtor.mapM fun dt => do
          pure { dt with body := ← dt.body.mapM (·.mapM (rewriteFnPtrStmt rm)) }
        declsOut := declsOut.push (.classDecl {
          cd with
          fieldDefaults := fDefs', ctors := ctors', methods := methsOut.toList, dtor := dtor'
        })
    | .constTable td =>
      declsOut := declsOut.push
        (.constTable { td with init := ← td.init.mapM (rewriteFnPtrExpr rm) })
    | other =>
      declsOut := declsOut.push other
  pure ({ decls := declsOut.toList }, sym, fnTables, addrTakenInlineFns)

end LeanQbe.T.Frontend.C0.Cpp
