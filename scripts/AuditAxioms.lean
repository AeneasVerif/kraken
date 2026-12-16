module
import Lean
import LeanQbe.T.Native.Std3GuardElab
/-!
Single-session compiled `.olean` axiom/purity/IR/binder auditor (`audit_axioms`).
Enforces Tier-0 (`--strict-std3`), Tier-1 (`--allow-attest-obs`), iterative purity DFS,
kernel replay, `_unsafe_rec` + IR/LCNF verification, `--fingerprints`, and `--check-binders`.
-/
set_option autoImplicit false
open Lean
open LeanQbe.T.Native.Std3Guard (allowedStd3Axioms classifySpecialImpl isImpureInitDecl
  isPanicLeaf isPartialPanicSiteName isPureInitStubModule isTrustedMetaName isTrustedOpaqueName)
private def parseName (s : String) : Name := (s.splitOn ".").foldl Name.str Name.anonymous
private def isOrigStub : Option ConstantKind → Bool
  | some .defn | some .thm | some .opaque | some .induct | some .ctor | some .recursor | some .quot
  | none => true | some _ => false
private partial def collectAxiomsGo (qEnv : Environment) (kEnv : Kernel.Environment)
    (axClean : Std.HashSet Name) (stk : Array Name) (seen : Std.HashSet Name)
    (nonStd3 unresolved : Array Name) : Std.HashSet Name × Array Name × Array Name :=
  match stk.back? with
  | none => (seen, nonStd3, unresolved)
  | some c =>
    let stk := stk.pop
    if axClean.contains c || seen.contains c then
      collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
    else
      let seen := seen.insert c
      let pushE (s : Array Name) (e : Expr) := e.foldConsts s fun d a =>
        if axClean.contains d || seen.contains d then a else a.push d
      match kEnv.find? c with
      | none => collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
      | some ci =>
        let (ns, ur) := if !ci.isAxiom || allowedStd3Axioms.contains c then (nonStd3, unresolved)
          else if (qEnv.getModuleIdxFor? c).isSome && isOrigStub (Lean.getOriginalConstKind? qEnv c)
          then (nonStd3, unresolved.push c) else (nonStd3.push c, unresolved)
        let stk := match ci with
          | .quotInfo _ => stk
          | .inductInfo v => v.ctors.foldl (init := pushE stk v.type) fun s d =>
              if axClean.contains d || seen.contains d then s else s.push d
          | _ => let s1 := pushE stk ci.type; (ci.value? (allowOpaque := true)).elim s1 (pushE s1)
        collectAxiomsGo qEnv kEnv axClean stk seen ns ur
@[noinline] private def collectAxiomsCached (env : Environment) (axClean : Std.HashSet Name)
    (c : Name) := let qE := env.setExporting false
  let (sn, ns, ur) := collectAxiomsGo qE qE.checked.get axClean #[c] {} #[] #[]
  (if ns.isEmpty && ur.isEmpty then sn.fold Std.HashSet.insert axClean else axClean,
    ns.qsort Name.lt, ur.qsort Name.lt)
private def hexChar (n : Nat) : Char :=
  Char.ofNat ((if n < 10 then '0' else 'a').toNat + (if n < 10 then n else n - 10))
private def u64HexGo : Nat → Nat → String → String
  | 0, _, a => a | k + 1, x, a => u64HexGo k (x / 16) (String.singleton (hexChar (x % 16)) ++ a)
private def u64Hex (v : UInt64) : String := u64HexGo 16 v.toNat ""
private def allIdx (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f
private def countForallBinders : Expr → Nat | .forallE _ _ b _ => 1 + countForallBinders b | _ => 0
private def sigFingerprintLine (env : Environment) (modNm resolvedNm : Name) : String :=
  (env.find? resolvedNm).elim s!"SIG {modNm} {resolvedNm} missing 0" fun ci =>
    s!"SIG {modNm} {resolvedNm} {u64Hex ci.type.hash} {countForallBinders ci.type}"
private def getModuleName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)
private abbrev ModConstMap := Std.HashMap Name ConstantInfo
private abbrev KEnvPair := Std.HashSet Name × Kernel.Environment
private initialize sysLibRef : IO.Ref (Option (System.FilePath × String)) ← IO.mkRef none
private initialize checkedKEnvRef : IO.Ref (Option KEnvPair) ← IO.mkRef none
private initialize sealedKEnvRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize replayedDeclsRef : IO.Ref ModConstMap ← IO.mkRef {}
private initialize modPubCacheRef : IO.Ref (Std.HashMap Name ModConstMap) ← IO.mkRef {}
private initialize kernelVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize irVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize cleanCompileEnvRef : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none
private def clearGlobalAuditCaches : IO Unit := do
  checkedKEnvRef.set none; sealedKEnvRef.set {}; replayedDeclsRef.set {}; modPubCacheRef.set {}
  kernelVerifiedRef.set {}; irVerifiedRef.set {}; cleanCompileEnvRef.set none
private def isStrModName : Name → Bool
  | .str p s => !s.isEmpty && s != "." && s != ".." && !s.contains '/' && !s.contains '\\' &&
    isStrModName p | .anonymous => true | .num _ _ => false
private def getSysLibInfo : IO (System.FilePath × String) := do
  if let some info ← sysLibRef.get then return info
  let sysLib ← IO.FS.realPath (← Lean.getLibDir (← Lean.findSysroot))
  let (sep, s) := (System.FilePath.pathSeparator.toString, sysLib.toString)
  let i := (sysLib, if s.endsWith sep then s else s ++ sep); sysLibRef.set (some i); return i
private def buildModIdxMap (ms : Array Name) : Std.HashMap Name Nat :=
  ms.size.fold (init := {}) fun i h m => m.insert ms[i] i
private partial def checkStdClosureMod (cand : Std.HashSet Name) (idxMap : Std.HashMap Name Nat)
    (modData : Array ModuleData) (m : Name) (memo : Std.HashMap Name Bool)
    (vis : Std.HashSet Name) : Bool × Std.HashMap Name Bool :=
  if let some ok := memo[m]? then (ok, memo)
  else if !cand.contains m then (false, memo.insert m false)
  else if vis.contains m then (true, memo)
  else match idxMap[m]?.bind (modData[·]?) with
    | some md =>
      let vis' := vis.insert m
      let (allOk, memo') := md.imports.foldl (init := (true, memo)) fun (ok, mm) d =>
        if !ok then (false, mm) else checkStdClosureMod cand idxMap modData d.module mm vis'
      (allOk, memo'.insert m allOk)
    | none => (false, memo.insert m false)
@[noinline] private def collectTrustedStdlibMods (env : Environment) : IO (Std.HashSet Name) := do
  let (sysLib, sysLibPfx) ← getSysLibInfo
  let (sp, modNames) := (← Lean.searchPathRef.get, env.header.moduleNames)
  let cand ← modNames.foldlM (init := ({} : Std.HashSet Name)) fun acc m => do
    if #[`Init, `Std, `Lean].contains m.getRoot && isStrModName m then
      if ← (Lean.modToFilePath sysLib m "olean").pathExists then
        if let some found ← sp.findWithExt "olean" m then if ← found.pathExists then
          let ok ← try pure ((← IO.FS.realPath found).toString.startsWith sysLibPfx)
            catch _ => pure false
          return if ok then acc.insert m else acc
    return acc
  let (idxMap, modData) := (buildModIdxMap modNames, env.header.moduleData)
  let (_, memo) := cand.fold (init := (true, ({} : Std.HashMap Name Bool))) fun (_, mm) m =>
    checkStdClosureMod cand idxMap modData m mm {}
  return cand.fold (init := {}) fun acc m => if memo[m]? == some true then acc.insert m else acc
private partial def collectModClosure (idxMap : Std.HashMap Name Nat)
    (modData : Array ModuleData) (trustedStd : Std.HashSet Name) (stk : Array Name)
    (mods : Std.HashSet Name) : Std.HashSet Name := match stk.back? with
  | none => mods
  | some m =>
    let stk := stk.pop
    if mods.contains m || !trustedStd.contains m then
      collectModClosure idxMap modData trustedStd stk mods
    else
      let mods := mods.insert m
      let stk := (idxMap[m]?.bind (modData[·]?)).elim stk fun md =>
        md.imports.foldl (init := stk) fun a d =>
          if mods.contains d.module || !trustedStd.contains d.module then a else a.push d.module
      collectModClosure idxMap modData trustedStd stk mods
private def collectInitModules (env : Environment) (trustedStd : Std.HashSet Name) :
    Std.HashSet Name := if !trustedStd.contains `Init then {} else collectModClosure
  (buildModIdxMap env.header.moduleNames) env.header.moduleData trustedStd #[`Init] {}
private def isInitModule (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (getModuleName? env c).any initMods.contains
private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque
private def isTrustedOpaque (initMods : Std.HashSet Name) (env : Environment) (alsoWF : Bool)
    (c : Name) (ci : ConstantInfo) : Bool := !ci.isUnsafe &&
  (Lean.Compiler.getImplementedBy? env c).isNone && isTrustedOpaqueName initMods.contains
    (getModuleName? env) alsoWF (env.contains (c ++ `_unsafe_rec)) (Lean.isExtern env c) c
private def isAllowedNonCtorImpl (initMods : Std.HashSet Name) (env : Environment)
    (isPriv : Bool) (c imp : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match classifySpecialImpl initMods.contains (getModuleName? env) c imp with
    | 1 => true | 2 => (env.find? imp).elim (!isPriv) (isTrustedOpaque initMods env true imp)
    | 3 => (env.find? imp).any fun
        | .defnInfo v => v.levelParams == ci.levelParams && v.type == ci.type | _ => false
    | _ => false
private def isTrustedInitDef (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool := !ci.isUnsafe && !isImpureInitDecl c &&
  isInitModule initMods env c && (!isOpaqueDecl env c ci || isTrustedOpaque initMods env false c ci)
private def isTrustedInitImplLoop (iM : Std.HashSet Name) (env : Environment) :
    Nat → Std.HashSet Name → Name → Bool
  | 0, _, _ => false
  | fuel + 1, seen, cur => !seen.contains cur && isInitModule iM env cur && !isImpureInitDecl cur &&
    (env.find? cur).any fun ci => (!isOpaqueDecl env cur ci || isTrustedOpaque iM env false cur ci)
      && (Lean.Compiler.getImplementedBy? env cur).elim true
        (isTrustedInitImplLoop iM env fuel (seen.insert cur))
private def isTrustedInitImplementedBy (initMods : Std.HashSet Name) (env : Environment)
    (c impName : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !isImpureInitDecl c && isInitModule initMods env c &&
    isTrustedInitImplLoop initMods env 32 (({} : Std.HashSet Name).insert c) impName
private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none
@[noinline] private def isGenuineCtorIdxImpl (env : Environment) (c impName : Name)
    (ci : ConstantInfo) : Bool := match c with
  | .str indName "ctorIdx" => match env.find? indName, ci with
    | some (.inductInfo iv), .defnInfo cv =>
      let mIdx := env.getModuleIdxFor? indName
      if impName != Name.str c "_impl" || iv.isUnsafe || iv.numCtors == 1 || cv.safety != .safe ||
          Lean.isExtern env c || !Lean.isProtected env c || !Lean.isProtected env impName ||
          env.getModuleIdxFor? c != mIdx || env.getModuleIdxFor? impName != mIdx ||
          cv.levelParams != iv.levelParams then false
      else let arity := iv.numParams + iv.numIndices + 1
        (match peelNLams arity cv.value, env.find? impName with
        | some cBody, some (.defnInfo impVal) =>
          let (fn, args, altsStart) := (cBody.getAppFn, cBody.getAppArgs, arity + 1)
          let headOk := fn == Expr.const (mkCasesOnName indName) (Level.one :: iv.levelParams.map
            Level.param) && args.size == altsStart + iv.numCtors && args[arity]! == Expr.bvar 0
          let argsOk := headOk && allIdx iv.numParams (fun j => args[j]! == Expr.bvar (iv.numIndices
            + iv.numParams - j)) && allIdx iv.numIndices (fun k => args[iv.numParams + 1 + k]! ==
              Expr.bvar (iv.numIndices - k)) && allIdx iv.numCtors fun i =>
            match iv.ctors[i]?.bind env.find? with
            | some (.ctorInfo cv') =>
              peelNLams cv'.numFields args[altsStart + i]! == some (.lit (.natVal i)) | _ => false
          argsOk && !Lean.isExtern env impName &&
            (Lean.Compiler.getImplementedBy? env impName).isNone &&
            impVal.levelParams == iv.levelParams && impVal.type == cv.type &&
            impVal.safety == .unsafe && impVal.hints == .opaque &&
            match peelNLams arity impVal.value with
            | some (.app (.app (.const tagFn [_]) indTy) (.bvar 0)) =>
              tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName | _ => false
        | _, _ => false)
    | _, _ => false
  | _ => false
private def isGenuineCtorIdxImplTarget (env : Environment) (imp : Name) : Bool := match imp with
  | .str c "_impl" => Lean.Compiler.getImplementedBy? env c == some imp &&
      (env.find? c).any (isGenuineCtorIdxImpl env c imp) | _ => false
private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)
private def isTrustedMeta (env : Environment) (isRoot : Bool) (c : Name) (ci : ConstantInfo) :=
  isTrustedMetaName (getModuleName? env) isRoot ci.isUnsafe (ci.type == .const ``Lean.Syntax []) c
private def isPartialPanicSite (tS iM : Std.HashSet Name) (env : Environment) (c : Name) :=
  isPartialPanicSiteName iM.contains (getModuleName? env) c tS.contains
private abbrev AuditCSimpMap := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)
private def pushCSimpEntry (out : AuditCSimpMap) (e : Lean.Compiler.CSimp.Entry) : AuditCSimpMap :=
  let arr := out[e.fromDeclName]?.getD #[]
  if arr.any (·.thmName == e.thmName) then out else out.insert e.fromDeclName (arr.push e)
private def collectAllCSimp (env : Environment) : AuditCSimpMap :=
  let (n, csExt) := (env.header.moduleNames.size, Lean.Compiler.CSimp.ext.ext.getState env)
  let out := (List.range n).foldl (init := ({} : AuditCSimpMap)) fun acc i =>
    (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).foldl (init := acc) fun m ent =>
      pushCSimpEntry m (match ent with | .global x | .scoped _ x => x)
  let out := csExt.newEntries.foldl (init := out) fun m ent =>
    pushCSimpEntry m (match ent with | .global x | .scoped _ x => x)
  let out := csExt.stateStack.foldl (init := out) fun acc fr =>
    fr.state.map.map₂.toList.foldl (init := acc) fun m (_, e) => pushCSimpEntry m e
  (Lean.Compiler.CSimp.ext.getState env).map.toList.foldl (init := out) fun acc (_, e) =>
    pushCSimpEntry acc e
private def pushUnvisitedList (vis : Std.HashSet Name) (stk : Array Name) : List Name → Array Name
  | [] => stk | d :: ds => pushUnvisitedList vis (if vis.contains d then stk else stk.push d) ds
private def pushUsedConsts (vis : Std.HashSet Name) (stk : Array Name) (e : Expr)
    (skipPanic : Bool := false) : Array Name := e.foldConsts stk fun d s =>
  if (skipPanic && isPanicLeaf d) || vis.contains d then s else s.push d
private def isTrustedStdlibMod (trustedStd : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool := (getModuleName? env c).any trustedStd.contains
private def isRecompilableDef (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (c : Name) : Option DefinitionVal :=
  if isTrustedStdlibMod trustedStd env c || Lean.isExtern env c ||
      (Lean.Compiler.getImplementedBy? env c).isSome ||
      !(IR.findEnvDecl env c matches some (.fdecl ..)) then none
  else match env.find? c with
    | some (.defnInfo dv) =>
      if dv.safety == .safe || isGenuineCtorIdxImplTarget env c then some dv else none
    | some (.opaqueInfo ov) => if isTrustedOpaque initMods env false c (.opaqueInfo ov) then
        some { ov with hints := .opaque, safety := .safe } else none | _ => none
private def findEqDefName? (env : Environment) (c : Name) : Option Name :=
  let pub := c ++ `eq_def
  if env.contains pub then some pub else (getModuleName? env c).bind fun m =>
    let priv := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
    if env.contains priv then some priv else none
private def isValidUnsafeRecPair (env : Environment) (c ur : Name) (ci uci : ConstantInfo) : Bool :=
  match ci, uci with
  | .defnInfo dv, .defnInfo uv =>
    dv.safety == .safe && uv.safety == .partial && uv.hints == .opaque &&
    env.getModuleIdxFor? ur == env.getModuleIdxFor? c && uv.levelParams == dv.levelParams &&
    uv.type == dv.type && uv.all == dv.all.map (· ++ `_unsafe_rec) && !Lean.isExtern env ur &&
    (Lean.Compiler.getImplementedBy? env ur).isNone && !Lean.isMarkedMeta env ur &&
    !uv.value.hasFVar && !uv.value.hasMVar && !uv.value.hasLevelMVar &&
    !hasUnboundLevelParam uv.levelParams uv.value &&
    ((Lean.Elab.Structural.eqnInfoExt.find? env c).isSome ||
      (Lean.Elab.WF.eqnInfoExt.find? env c).isSome)
  | _, _ => false
private def hasForgedLcnfExt (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (c : Name) : Bool := (isRecompilableDef env trustedStd initMods c).isNone &&
  ((Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.baseExt c).isSome ||
    (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt c).isSome ||
    (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt c).isSome)
private structure PurityStepAcc where
  (stk irRoots : Array Name) (errs : Array String) (needsPriv : Bool)
  (nonStdDecls : Std.HashMap Name ConstantInfo)
  (axClean : Std.HashSet Name := {}) (hasCsimpErr : Bool := false)
private def checkPurityNode (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (kernelVerified : Std.HashSet Name) (csimpMap : AuditCSimpMap) (isPriv : Bool)
    (root c : Name) (vis : Std.HashSet Name) (acc : PurityStepAcc) : PurityStepAcc :=
  match env.find? c with
  | none =>
    let errs := if Lean.isMarkedMeta env c then acc.errs.push s!"meta decl {c} (from {root})"
      else acc.errs
    if !isPriv then { acc with errs, needsPriv := true }
    else { acc with errs := errs.push s!"unknown / missing decl {c} (from {root})" }
  | some ci =>
    let nonStdDecls := if !isTrustedStdlibMod trustedStd env c && !kernelVerified.contains c then
        acc.nonStdDecls.insert c ci else acc.nonStdDecls
    let irRoots := if (ci matches .defnInfo _ | .opaqueInfo _) && !isInitModule initMods env c then
        acc.irRoots.push c else acc.irRoots
    let errs := if Lean.isMarkedMeta env c && !isTrustedMeta env (c == root) c ci then
        acc.errs.push s!"meta decl {c} (from {root})" else acc.errs
    let errs := if ci.isUnsafe then errs.push s!"unsafe decl {c} (from {root})" else errs
    let errs := if c == root && (hasUnboundLevelParam ci.levelParams ci.type ||
          (ci.value? (allowOpaque := true)).any (hasUnboundLevelParam ci.levelParams)) then
        errs.push s!"unbound Level.param in {c}" else errs
    let isPartialDef : Bool := match ci with | .defnInfo v => v.safety == .partial | _ => false
    let (isOp, origKind) := (isOpaqueDecl env c ci, Lean.getOriginalConstKind? env c)
    let (isDefStub, isThmStub) := (ci.isAxiom && origKind == some .defn,
      ci.isAxiom && origKind == some .thm)
    let (errs, needsPriv) :=
      if isPartialDef then (errs.push s!"partial decl {c} (from {root})", acc.needsPriv)
      else if isOp then
        if (ci.isAxiom && !isInitModule initMods env c) || !isTrustedOpaque initMods env true c ci
        then (errs.push s!"partial/opaque decl {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isDefStub then
        let ok := !isImpureInitDecl c && (getModuleName? env c).any fun m =>
          initMods.contains m && isPureInitStubModule m
        if !ok then
          if !isPriv && !isInitModule initMods env c then (errs, true)
          else (errs.push s!"unexposed/impure def stub {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isThmStub then
        if !(!isImpureInitDecl c && isInitModule initMods env c) then
          if !isPriv then (errs, true)
          else (errs.push s!"unexposed/impure thm stub {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isImpureInitDecl c && !Lean.isExtern env c &&
          (Lean.Compiler.getImplementedBy? env c).isNone then
        (errs.push s!"impure Init decl {c} (from {root})", acc.needsPriv)
      else (errs, acc.needsPriv)
    let (errs, needsPriv, irRoots) :=
      match Lean.Compiler.getImplementedBy? env c with
      | none => (errs, needsPriv, irRoots)
      | some impName =>
        let errs := if !isInitModule initMods env c &&
            #[c, c ++ `_redArg, c ++ `_boxed].any (IR.findEnvDecl env · |>.isSome) then
          errs.push s!"forged IR decl on @[implemented_by] {c} (from {root})" else errs
        let isGenCtor := isGenuineCtorIdxImpl env c impName ci
        let impOk := isTrustedInitImplementedBy initMods env c impName ci || isGenCtor ||
          isAllowedNonCtorImpl initMods env isPriv c impName ci
        if impOk then
          let checkImp := isGenCtor && !isTrustedStdlibMod trustedStd env impName
          let irRoots' := if checkImp then irRoots.push impName else irRoots
          let errs' := if checkImp && hasForgedLcnfExt env trustedStd initMods impName then
            errs.push s!"forged LCNF ext entry on non-recompilable decl {impName} (from {root})"
            else errs
          (errs', needsPriv, irRoots')
        else if !isPriv && (c matches .str _ "ctorIdx") && impName == Name.str c "_impl" then
          (errs, true, irRoots)
        else (errs.push s!"@[implemented_by {impName}] on {c} (from {root})", needsPriv, irRoots)
    let errs := if Lean.isExtern env c && !isTrustedInitDef initMods env c ci then
        errs.push s!"@[extern] decl {c} (from {root})" else errs
    let errs := if (Lean.Compiler.isUnsafeRecName? c).isSome then
        errs.push s!"direct _unsafe_rec decl reference {c} (from {root})" else errs
    let isTrustStd := isTrustedStdlibMod trustedStd env c
    let hasOpqInl (ext : Lean.Compiler.LCNF.DeclExt .pure) :=
      (Lean.Compiler.LCNF.getDeclCore? env ext c).any (·.inlineAttr?.isSome)
    let badOpqInline := isOp && !isTrustStd &&
      (hasOpqInl Lean.Compiler.LCNF.baseExt || hasOpqInl Lean.Compiler.LCNF.monoExt)
    let errs := if !isTrustStd && (hasForgedLcnfExt env trustedStd initMods c || badOpqInline) then
        errs.push s!"forged LCNF ext entry on non-recompilable decl {c} (from {root})" else errs
    let ur := c ++ `_unsafe_rec
    let (stk, errs) := match env.find? ur with
      | none => (acc.stk, errs)
      | some uci =>
        if isTrustStd then
          if env.getModuleIdxFor? ur == env.getModuleIdxFor? c then (acc.stk, errs)
          else (acc.stk, errs.push s!"shadowing _unsafe_rec decl {ur} on {c} (from {root})")
        else if isValidUnsafeRecPair env c ur ci uci then
          let skipP := isPartialPanicSite trustedStd initMods env c
          let stk1 := match uci with
            | .defnInfo uv => uv.value.foldConsts acc.stk fun d s =>
                if (skipP && isPanicLeaf d) || uv.all.contains d || vis.contains d then s
                else s.push d
            | _ => acc.stk
          let stk2 := (findEqDefName? env c).elim stk1 fun eqNm =>
            if vis.contains eqNm then stk1 else stk1.push eqNm
          (stk2, errs)
        else if !isOp || isTrustedOpaque initMods env true c ci then
          (acc.stk, errs.push s!"shadowing _unsafe_rec decl {ur} on {c} (from {root})")
        else (acc.stk, errs)
    let (stk, errs, hasCsimpErr, axClean) :=
      (csimpMap[c]?.getD #[]).foldl (init := (stk, errs, acc.hasCsimpErr, acc.axClean))
        fun (s, es, csErr, axC) ent =>
          let csimpOk := isInitModule initMods env c && isInitModule initMods env ent.thmName &&
            isInitModule initMods env ent.toDeclName && !isImpureInitDecl ent.toDeclName
          let (es, csErr) := if !csimpOk then
              (es.push s!"@[csimp] {c} -> {ent.toDeclName} via {ent.thmName} (from {root})", true)
            else (es, csErr)
          let (axC, csNonStd, csUnr) := collectAxiomsCached env axC ent.thmName
          let (es, csErr) := csNonStd.foldl (init := (es, csErr)) fun (es2, _) ax =>
            (es2.push s!"disallowed @[csimp] axiom {ax} via {ent.thmName} (from {root})", true)
          let (es, csErr) := csUnr.foldl (init := (es, csErr)) fun (es2, _) u =>
            (es2.push s!"unresolved @[csimp] constant {u} via {ent.thmName} (from {root})", true)
          let s := if vis.contains ent.thmName then s else s.push ent.thmName
          let s := if vis.contains ent.toDeclName then s else s.push ent.toDeclName
          (s, es, csErr, axC)
    let stk := pushUsedConsts vis stk ci.type
    let stk := match ci.value? (allowOpaque := true) with
      | some val =>
        let stk := pushUsedConsts vis stk val (isPartialPanicSite trustedStd initMods env c)
        match ci with | .defnInfo dv => pushUnvisitedList vis stk dv.all | _ => stk
      | none => match ci with
        | .inductInfo v => pushUnvisitedList vis (pushUnvisitedList vis stk v.all) v.ctors
        | .ctorInfo v => if vis.contains v.induct then stk else stk.push v.induct
        | .recInfo v => pushUnvisitedList vis stk v.all | _ => stk
    { stk, errs, needsPriv, nonStdDecls, irRoots, axClean, hasCsimpErr }
private def isIndFamilyInfo : ConstantInfo → Bool
  | .inductInfo _ | .ctorInfo _ | .recInfo _ => true | _ => false
private def declGroupRep (decls : Std.HashMap Name ConstantInfo) (n : Name) : Name :=
  match decls[n]? with
  | some (.inductInfo v) => v.all.headD n
  | some (.ctorInfo v) =>
    match decls[v.induct]? with | some (.inductInfo iv) => iv.all.headD v.induct | _ => v.induct
  | some (.recInfo v) => v.all.headD n | _ => n
private def addNodeEdges (decls : Std.HashMap Name ConstantInfo) (g : Name) (isIndFam : Bool)
    (e : Expr) (st : Option Name × Std.HashSet Name × Array Name) :
    Option Name × Std.HashSet Name × Array Name :=
  e.foldConsts st fun d (cyc?, seen, edges) =>
    if cyc?.isSome || !decls.contains d then (cyc?, seen, edges)
    else let gd := declGroupRep decls d
      if gd == g then if isIndFam then (cyc?, seen, edges) else (some g, seen, edges)
      else if seen.contains gd then (cyc?, seen, edges)
      else (none, seen.insert gd, edges.push gd)
private partial def cycleDfsGo (adj : Std.HashMap Name (Array Name))
    (stk : Array (Name × Bool)) (col : Std.HashMap Name UInt8) :
    Option Name × Std.HashMap Name UInt8 :=
  match stk.back? with
  | none => (none, col)
  | some (n, done) =>
    let stk := stk.pop
    if done then cycleDfsGo adj stk (col.insert n 2)
    else match col[n]? with
      | some 2 => cycleDfsGo adj stk col | some _ => (some n, col)
      | none =>
        let stk := (adj[n]?.getD #[]).foldl (init := stk.push (n, true)) fun s d =>
          if col[d]? == some 2 then s else s.push (d, false)
        cycleDfsGo adj stk (col.insert n 1)
private def hasDeclCycle (decls : Std.HashMap Name ConstantInfo) : Option Name :=
  let (selfCyc, adj) := decls.fold (init := (none, ({} : Std.HashMap Name (Array Name))))
    fun (cyc?, adj) n ci => if cyc?.isSome then (cyc?, adj) else
      let g := declGroupRep decls n
      let (isInd, cur) := (isIndFamilyInfo ci, adj[g]?.getD #[])
      let seen0 := cur.foldl (init := ({} : Std.HashSet Name)) (·.insert ·)
      let st1 := addNodeEdges decls g isInd ci.type (none, seen0, cur)
      let st2 := (ci.value? (allowOpaque := true)).elim st1 (addNodeEdges decls g isInd · st1)
      (st2.1, adj.insert g st2.2.2)
  selfCyc <|> (adj.fold (init := (none, ({} : Std.HashMap Name UInt8))) fun (found, col) root _ =>
    if found.isSome || col[root]?.isSome then (found, col)
    else cycleDfsGo adj #[(root, false)] col).1
private def checkInductFamilyReplayable (toReplay : Std.HashMap Name ConstantInfo) (c : Name)
    (iv : InductiveVal) : Bool :=
  iv.all.contains c && iv.all.all fun a => match toReplay[a]? with
    | some (.inductInfo ivA) =>
      ivA.ctors.all fun ct => (toReplay[ct]? matches some (.ctorInfo _))
    | _ => false
private def checkPreReplayDecl (env : Environment) (toReplay : Std.HashMap Name ConstantInfo)
    (c : Name) (ci : ConstantInfo) : Option String :=
  if ci.isUnsafe || (match ci with | .defnInfo v => v.safety == .partial | _ => false) then none
  else if ci.levelParams.eraseDups.length != ci.levelParams.length then
    some s!"duplicate level params in {c}"
  else if ci.type.hasFVar || ci.type.hasMVar || ci.type.hasLevelMVar ||
      hasUnboundLevelParam ci.levelParams ci.type then some s!"non-closed type in {c}"
  else if (ci.value? (allowOpaque := true)).any fun val => val.hasFVar || val.hasMVar ||
      val.hasLevelMVar || hasUnboundLevelParam ci.levelParams val then
    some s!"non-closed value in {c}"
  else match ci with
    | .thmInfo _ => match Kernel.check env {} ci.type with
      | .error _ => some s!"kernel type-check failed on type of {c}"
      | .ok tyS => match Kernel.whnf env {} tyS with
        | .ok (.sort l) =>
          if l.normalize != .zero then some s!"theorem {c} type is not Prop" else none
        | _ => some s!"type of {c} is not a Sort"
    | .inductInfo iv =>
      if checkInductFamilyReplayable toReplay c iv then none
      else some s!"malformed inductive family {c}"
    | _ => none
private def collectStdRoots (env : Environment) (trustedStd : Std.HashSet Name) : Array Name :=
  let (idxMap, modData) := (buildModIdxMap env.header.moduleNames, env.header.moduleData)
  let importedByStd := trustedStd.fold (init := ({} : Std.HashSet Name)) fun acc m =>
    match idxMap[m]? with
    | some i => if h : i < modData.size then modData[i].imports.foldl (init := acc) fun s d =>
        if trustedStd.contains d.module then s.insert d.module else s
      else acc
    | none => acc
  (trustedStd.fold (init := (#[] : Array Name)) fun acc m =>
    if importedByStd.contains m then acc else acc.push m).qsort Name.quickLt
private def collectUsedStdMods (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) : Std.HashSet Name := Id.run do
  let mut used : Std.HashSet Name := {}
  if trustedStd.contains `Init.Prelude then used := used.insert `Init.Prelude
  for sp in #[``String.ofList, ``Char.ofNat] do
    if let some m := getModuleName? env sp then if trustedStd.contains m then used := used.insert m
  let addE (acc : Std.HashSet Name) (e : Expr) := e.foldConsts acc fun d s =>
    match getModuleName? env d with
    | some m => if trustedStd.contains m && !s.contains m then s.insert m else s
    | none => s
  for (_, ci) in decls do
    used := addE used ci.type
    if let some v := ci.value? (allowOpaque := true) then used := addE used v
  return used
private def getOrInitCheckedKEnv (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) :
    IO (Std.HashSet Name × Kernel.Environment × Bool) := do
  let (usedStd, cached?) := (collectUsedStdMods env trustedStd decls, ← checkedKEnvRef.get)
  if let some (loadedStd, kEnv) := cached? then
    if usedStd.all loadedStd.contains then return (loadedStd, kEnv, false)
  let seeds := cached?.elim usedStd fun (loadedStd, _) => loadedStd.fold (·.insert ·) usedStd
  let closure := collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd seeds.toArray {}
  let imps := (collectStdRoots env closure).map fun m =>
    ({ module := m, importAll := true } : Import)
  let baseEnv ← importModules imps {} (trustLevel := 0) (loadExts := false) (level := .private)
  return (closure, baseEnv.checked.get, cached?.isSome)
private def collectImportAllInfo (env : Environment) (trustedStd : Std.HashSet Name) :
    Std.HashSet Nat × Std.HashSet Nat × Nat := Id.run do
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let idxMap := buildModIdxMap modNames
  let mut (cons, tgts, stk, maxC) : Std.HashSet Nat × Std.HashSet Nat × Array Nat × Nat :=
    ({}, {}, #[], 0)
  for h : i in [:modNames.size] do
    if trustedStd.contains modNames[i] then continue
    if h2 : i < modData.size then
      let md := modData[i]
      for d in md.imports do
        if (!md.isModule || d.importAll) && !trustedStd.contains d.module then
          cons := cons.insert i; maxC := max maxC i
          if let some ti := idxMap[d.module]? then
            if !md.isModule then stk := stk.push ti else tgts := tgts.insert ti
  while !stk.isEmpty do
    let ti := stk.back!; stk := stk.pop
    if tgts.contains ti then continue
    tgts := tgts.insert ti
    if h : ti < modData.size then
      for d in modData[ti].imports do
        if !trustedStd.contains d.module then
          if let some tj := idxMap[d.module]? then
            if !tgts.contains tj then stk := stk.push tj
  return (cons, tgts, maxC)
private def getModulePubMap (modName : Name) : IO (Std.HashMap Name ConstantInfo) := do
  if let some m := (← modPubCacheRef.get)[modName]? then return m
  let m ← try
    let (md, _) ← Lean.readModuleData (← Lean.findOLean modName)
    pure <| md.constants.foldl (init := ({} : Std.HashMap Name ConstantInfo)) fun a ci =>
      a.insert ci.name ci
  catch _ => pure {}
  modPubCacheRef.modify (·.insert modName m); return m
private partial def buildPubDeclsGo (modDecls pubMap : Std.HashMap Name ConstantInfo)
    (stk : Array Name) (seen : Std.HashSet Name)
    (pubDecls : Std.HashMap Name ConstantInfo) (sealed : Std.HashSet Name) :
    Std.HashMap Name ConstantInfo × Std.HashSet Name :=
  match stk.back? with
  | none => (pubDecls, sealed)
  | some c =>
    let stk := stk.pop
    if seen.contains c then buildPubDeclsGo modDecls pubMap stk seen pubDecls sealed
    else
      let seen := seen.insert c
      let addN (s : Array Name) (d : Name) :=
        if modDecls.contains d && !seen.contains d then s.push d else s
      match modDecls[c]? with
      | none => buildPubDeclsGo modDecls pubMap stk seen pubDecls sealed
      | some ci =>
        let stk := ci.type.foldConsts stk fun d s => addN s d
        let pubStub? : Option ConstantInfo :=
          if ci matches .thmInfo _ | .opaqueInfo _ | .defnInfo _ then
            pubMap[c]?.filter fun pci => pci.isAxiom && !pci.isUnsafe && pci.name == ci.name &&
              pci.levelParams == ci.levelParams && pci.type == ci.type
          else none
        match pubStub? with
        | some pci =>
          buildPubDeclsGo modDecls pubMap stk seen (pubDecls.insert c pci) (sealed.insert c)
        | none =>
          let stk := (ci.value? (allowOpaque := true)).elim stk fun v =>
            v.foldConsts stk fun d s => addN s d
          let stk := match ci with
            | .defnInfo v | .recInfo v => v.all.foldl addN stk
            | .inductInfo v => (v.all ++ v.ctors).foldl addN stk
            | .ctorInfo v => addN stk v.induct | _ => stk
          buildPubDeclsGo modDecls pubMap stk seen (pubDecls.insert c ci) sealed
private partial def computeGroupEffGo (gBase : Std.HashMap Name Nat)
    (gAdj : Std.HashMap Name (Array Name)) (stk : Array (Name × Bool))
    (eff : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
  match stk.back? with
  | none => eff
  | some (g, done) =>
    let stk := stk.pop
    if done then
      let m := (gAdj[g]?.getD #[]).foldl (init := gBase[g]?.getD 0) fun a d =>
        max a (eff[d]?.getD 0)
      computeGroupEffGo gBase gAdj stk (eff.insert g m)
    else if eff.contains g then computeGroupEffGo gBase gAdj stk eff
    else computeGroupEffGo gBase gAdj ((gAdj[g]?.getD #[]).foldl (init := stk.push (g, true))
      fun s d => if eff.contains d then s else s.push (d, false)) (eff.insert g (gBase[g]?.getD 0))
private def verifyModJobsIO (jobs : Array (Kernel.Environment × Std.HashMap Name ConstantInfo)) :
    IO Unit := do
  if jobs.isEmpty then return
  let sorted := jobs.qsort fun a b => a.2.size > b.2.size
  let runW (w numW : Nat) : IO (Option String) := do
    for h : j in [:sorted.size] do
      if j % numW != w then continue
      try let _ ← Kernel.Environment.replay sorted[j].2 sorted[j].1
      catch e => return some (toString e)
    return none
  let numW := min 4 sorted.size
  if numW <= 1 then if let some err ← runW 0 1 then throw <| .userError err else return
  let mut tasks : Array (Task (Except IO.Error (Option String))) := #[]
  for w in [:numW] do tasks := tasks.push (← IO.asTask (runW w numW))
  let mut firstErr? : Option String := none
  for tk in tasks do
    if let some e ← IO.ofExcept tk.get then if firstErr?.isNone then firstErr? := some e
  if let some err := firstErr? then throw <| .userError err
private def replayByModuleIO (env : Environment) (trustedStd : Std.HashSet Name)
    (toReplay : Std.HashMap Name ConstantInfo) (kEnv : Kernel.Environment)
    (sealUnexposed : Bool) : IO (Kernel.Environment × Std.HashSet Name) := do
  if !sealUnexposed then return (← Kernel.Environment.replay toReplay kEnv, {})
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let numMods := modNames.size
  let rawModOf (c : Name) : Nat := (env.getModuleIdxFor? c).map (·.toNat) |>.getD numMods
  let mut (gBase, gAdj) : Std.HashMap Name Nat × Std.HashMap Name (Array Name) := ({}, {})
  for (c, ci) in toReplay do
    let g := declGroupRep toReplay c
    gBase := gBase.insert g (max (gBase[g]?.getD 0) (rawModOf c))
    let cur := gAdj[g]?.getD #[]
    let addE (st : Std.HashSet Name × Array Name) (e : Expr) := e.foldConsts st fun d (sn, ar) =>
      if !toReplay.contains d then (sn, ar) else let gd := declGroupRep toReplay d
        if gd == g || sn.contains gd then (sn, ar) else (sn.insert gd, ar.push gd)
    let st1 := addE (cur.foldl (init := ({} : Std.HashSet Name)) (·.insert ·), cur) ci.type
    gAdj := gAdj.insert g ((ci.value? (allowOpaque := true)).elim st1 (addE st1)).2
  let mut gEff : Std.HashMap Name Nat := {}
  for (g, _) in gBase do
    if !gEff.contains g then gEff := computeGroupEffGo gBase gAdj #[(g, false)] gEff
  let modOf (c : Name) : Nat := gEff[declGroupRep toReplay c]?.getD (rawModOf c)
  let mut (bumpedMods, usedOutside, byMod) :
      Std.HashSet Nat × Std.HashSet Name × Std.HashMap Nat (Std.HashMap Name ConstantInfo) :=
    ({}, {}, {})
  let addOut (mN : Nat) (acc : Std.HashSet Name) (e : Expr) := e.foldConsts acc fun d s =>
    if toReplay.contains d && modOf d != mN && !s.contains d then s.insert d else s
  for (c, ci) in toReplay do
    let (mRaw, mC) := (rawModOf c, modOf c)
    if mC != mRaw then bumpedMods := bumpedMods.insert mRaw
    byMod := byMod.insert mC ((byMod[mC]?.getD {}).insert c ci)
    usedOutside := addOut mC usedOutside ci.type
    if let some v := ci.value? (allowOpaque := true) then usedOutside := addOut mC usedOutside v
  let modOrder := (byMod.fold (init := (#[] : Array Nat)) fun a m _ => a.push m).qsort (· < ·)
  let (impAllCons, impAllTgts, maxImpCons) := collectImportAllInfo env trustedStd
  let trackImpAll := !impAllTgts.isEmpty && modOrder.any (impAllCons.contains ·)
  let mut (kPub, kImpAll, newSealed) := (kEnv, kEnv, ({} : Std.HashSet Name))
  let mut modJobs : Array (Kernel.Environment × Std.HashMap Name ConstantInfo) := #[]
  for idx in [:modOrder.size] do
    let mIdx := modOrder[idx]!
    let (modDecls, isCons) := (byMod[mIdx]!, trackImpAll && impAllCons.contains mIdx)
    let baseK := if isCons then kImpAll else kPub
    let canSeal := mIdx < numMods && !bumpedMods.contains mIdx && (modData[mIdx]?.any (·.isModule))
    let mut pubRes? : Option (Kernel.Environment × Std.HashMap Name ConstantInfo ×
        Std.HashSet Name) := none
    if canSeal then
      let pubMap ← getModulePubMap modNames[mIdx]!
      let seeds := modDecls.fold (init := (#[] : Array Name)) fun a c _ =>
        if !Lean.isPrivateName c || usedOutside.contains c then a.push c else a
      let (pubDecls, sealed) := buildPubDeclsGo modDecls pubMap seeds {} {} {}
      if !sealed.isEmpty then pubRes? ← try
          pure (some (← Kernel.Environment.replay pubDecls kPub, pubDecls, sealed))
        catch _ => pure none
    match pubRes? with
    | some (kPub1, pubDecls, sealed) =>
      modJobs := modJobs.push (baseK, modDecls)
      kPub := kPub1; newSealed := sealed.fold (·.insert ·) newSealed
      if trackImpAll && mIdx < maxImpCons then
        kImpAll ← if impAllTgts.contains mIdx then Kernel.Environment.replay modDecls kImpAll
          else try Kernel.Environment.replay pubDecls kImpAll
               catch _ => Kernel.Environment.replay modDecls kImpAll
    | none =>
      let kMod ← Kernel.Environment.replay modDecls baseK
      let hasLater : Bool := idx + 1 < modOrder.size
      let neededLater := hasLater && modDecls.fold (init := false) fun b c _ =>
        b || usedOutside.contains c
      if !isCons then kPub := kMod
      else if neededLater || !hasLater then
        kPub ← try Kernel.Environment.replay modDecls kPub catch _ => pure kMod
      if trackImpAll && mIdx < maxImpCons then
        kImpAll ← if isCons then pure kMod else Kernel.Environment.replay modDecls kImpAll
  verifyModJobsIO modJobs; return (kPub, newSealed)
private abbrev KReplayCommit :=
  Std.HashSet Name × Kernel.Environment × Array Name × Std.HashSet Name ×
    Std.HashMap Name ConstantInfo × Bool
private def replayNonStdDeclsIO (env : Environment) (trustedStd : Std.HashSet Name)
    (nonStdDecls : Std.HashMap Name ConstantInfo) (root : Name)
    (sealUnexposed : Bool := false) : IO (Except (Array String) KReplayCommit) := do
  let (loadedStd, kEnv, expanded) ← getOrInitCheckedKEnv env trustedStd nonStdDecls
  let sealedK ← if expanded then pure {} else sealedKEnvRef.get
  let workDecls ← if expanded then
      pure <| (← replayedDeclsRef.get).fold (init := nonStdDecls) fun m k v =>
        if m.contains k then m else m.insert k v
    else pure nonStdDecls
  let (toReplay, preErrs, added) := workDecls.fold
    (init := (({} : Std.HashMap Name ConstantInfo), (#[] : Array String), (#[] : Array Name)))
    fun (rep, es, ns) c ci => match kEnv.find? c with
      | some ci' => match ci, ci' with
        | .ctorInfo info, .ctorInfo info' => if info == info' then (rep, es, ns.push c)
            else (rep, es.push s!"invalid constructor {c} (from {root})", ns)
        | .recInfo info, .recInfo info' => if info == info' then (rep, es, ns.push c)
            else (rep, es.push s!"invalid recursor {c} (from {root})", ns)
        | _, _ =>
          let valEq := ci.value? (allowOpaque := true) == ci'.value? (allowOpaque := true) ||
            (sealedK.contains c && ci'.isAxiom)
          if ci.levelParams == ci'.levelParams && ci.type == ci'.type && valEq then
            (rep, es, ns.push c)
          else (rep, es.push s!"constant mismatch for {c} (from {root})", ns)
      | none => (rep.insert c ci, es, ns.push c)
  let preErrs := toReplay.fold (init := preErrs) fun es c ci =>
    (checkPreReplayDecl env toReplay c ci).elim es fun err => es.push s!"{err} (from {root})"
  if !preErrs.isEmpty then return .error preErrs
  if toReplay.isEmpty then return .ok (loadedStd, kEnv, added, {}, workDecls, expanded)
  try
    let (kEnv', newSealed) ← replayByModuleIO env trustedStd toReplay kEnv sealUnexposed
    return .ok (loadedStd, kEnv', added, newSealed, workDecls, expanded)
  catch e =>
    let msg := toString e
    let suffix := if (msg.splitOn "not a proposition").length > 1 &&
        (msg.splitOn "not Prop").length <= 1 then " (not Prop)" else ""
    return .error #[s!"kernel replay failed for {root}: {msg}{suffix}"]
private def collectIRCalls (body : IR.FnBody) : Array Name := Id.run do
  let mut (stk, out) : Array IR.FnBody × Array Name := (#[body], #[])
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop
    match b with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n =>
      stk := stk.push n; if !out.contains f then out := out.push f
    | .jdecl _ _ v n => stk := (stk.push n).push v
    | .case _ _ _ alts => stk := alts.foldl (·.push ·.body) stk
    | _ => if !b.isTerminal then stk := stk.push b.body
  return out
private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p | n => n
private def irHasReuse (b : IR.FnBody) : Bool := Id.run do
  let mut s := #[b]
  while !s.isEmpty do
    let c := s.back!; s := s.pop
    match c with
    | .vdecl _ _ (.reset ..) _ | .vdecl _ _ (.reuse ..) _
    | .vdecl _ _ (.isShared _) _ => return true
    | .jdecl _ _ u k => s := (s.push k).push u | .case _ _ _ as => s := as.foldl (·.push ·.body) s
    | _ => if !c.isTerminal then s := s.push c.body
  return false
private partial def collectLcnfCodeConsts (cd : Lean.Compiler.LCNF.Code .pure) (a : Array Name) :
    Array Name := match cd with
  | .let d k => collectLcnfCodeConsts k (match d.value with | .const n _ _ => a.push n | _ => a)
  | .fun d k | .jp d k => collectLcnfCodeConsts k (collectLcnfCodeConsts d.value a)
  | .cases cs => cs.alts.foldl (fun r alt => collectLcnfCodeConsts alt.getCode r) a | _ => a
private def irOwnedBy (env : Environment) (b n : Name) : Bool :=
  (IR.findEnvDecl env b).isSome && match env.getModuleIdxFor? b, env.getModuleIdxFor? n with
  | some mb, some mn => mb == mn && (IR.findEnvDecl env n).isSome &&
      !(IR.getDecls env).any (·.name == n)
  | none, none => (IR.getDecls env).any (·.name == n) | _, _ => false
private def irNormTy : IR.IRType → IR.IRType | .object => .tobject | t => t
private def irNormParams (xs : Array IR.Param) := xs.map fun p => { p with ty := irNormTy p.ty }
private def addArgU (s : Std.HashSet Nat) : IR.Arg → Std.HashSet Nat
  | .var v => s.insert v.idx | .erased => s
private def addArgsU (s : Std.HashSet Nat) (xs : Array IR.Arg) := xs.foldl addArgU s
private def addExprU (s : Std.HashSet Nat) : IR.Expr → Std.HashSet Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => addArgsU s ys
  | .reuse x _ _ ys | .ap x ys => addArgsU (s.insert x.idx) ys
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    s.insert x.idx | .lit _ => s
private partial def irStripAuxGo (env : Environment) (okRed? : Option (Name → Bool))
    (b : IR.FnBody) : IR.FnBody × Array Name × Std.HashSet Nat :=
  let (stmts, term) := b.flatten
  let (term', aux0, u0) : IR.FnBody × Array Name × Std.HashSet Nat := match term with
    | .case t v vt as =>
      let (as', aa, uu) := as.foldl (init := ((#[] : Array IR.Alt), (#[] : Array Name),
          ({} : Std.HashSet Nat).insert v.idx)) fun (r, a, u) x =>
        let (b', ab, ub) := irStripAuxGo env okRed? x.body
        (r.push (x.setBody b'), a ++ ab, ub.fold (·.insert ·) u)
      (.case t v (irNormTy vt) as', aa, uu)
    | .ret y => (term, #[], addArgU {} y)
    | .jmp _ ys => (term, #[], addArgsU {} ys) | _ => (term, #[], {})
  Id.run do
    let mut (k, aux, u, idx) := (term', aux0, u0, stmts.size)
    while idx > 0 do
      idx := idx - 1
      match stmts[idx]! with
      | .inc .. | .dec .. => pure ()
      | .vdecl v t e _ => match okRed? with
        | none => k := .vdecl v (irNormTy t) e k; u := addExprU u e
        | some okR =>
          let isDeadDrop := !u.contains v.idx && match e with
            | .lit _ => true
            | .fap f _ => f == ``Array.mkEmpty || f == ``Array.emptyWithCapacity | _ => false
          if !isDeadDrop then
            let (e', aux') : IR.Expr × Array Name := match e with
              | .fap f xs =>
                let f' := match f with
                  | .str b "_redArg" => if (env.find? b).isSome && okR b then b else f | _ => f
                if (env.find? f').isSome then (.fap f' (xs.filter (· != .erased)), aux)
                else (.fap `_a xs, aux.push f)
              | .pap f xs => if (env.find? f).isSome then (e, aux) else (.pap `_a xs, aux.push f)
              | _ => (e, aux)
            k := .vdecl v (irNormTy t) e' k; aux := aux'; u := addExprU u e'
      | .jdecl j p v _ =>
        let (v', av, uv) := irStripAuxGo env okRed? v
        k := .jdecl j (irNormParams p) v' k; aux := av ++ aux; u := uv.fold (·.insert ·) u
      | .set x i y _ => k := .set x i y k; u := addArgU (u.insert x.idx) y
      | .uset x i y _ => k := .uset x i y k; u := (u.insert x.idx).insert y.idx
      | .sset x i o y t _ => k := .sset x i o y t k; u := (u.insert x.idx).insert y.idx
      | .setTag x i _ => k := .setTag x i k; u := u.insert x.idx
      | .del x _ => k := .del x k; u := u.insert x.idx
      | _ => pure ()
    return (k, aux, u)
private partial def unboxRet (rR : IR.IRType) : IR.FnBody → Option IR.FnBody
  | .vdecl v _ (.box t w) (.ret (.var z)) => if v==z && t==rR then some (.ret (.var w)) else none
  | .jdecl j p u k => .jdecl j p <$> unboxRet rR u <*> unboxRet rR k | .ret _ => none
  | .case n x t as => .case n x t <$> as.mapM fun a => a.setBody <$> unboxRet rR a.body
  | b@(.jmp ..) | b@(.unreachable) => some b | b => b.setBody <$> unboxRet rR b.body
private def redArgOk (env : Environment) (iM : Std.HashSet Name) (b : Name) : Bool :=
  let (r, gD) := (b ++ `_redArg, Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt)
  let aOk (x y : Array IR.Param) := y.size<x.size || (y.size==1 && y[0]!.ty matches .erased|.void)
  let (mB, mR) := (gD b, gD r); let inl := mB.any (·.inlineAttr? == some .inline)
  let mC := inl && mR.isSome && mB.any fun d =>
    if let .code cd := d.value then (collectLcnfCodeConsts cd #[]).contains r else false
  let kp (xs : Array IR.Param) u := irNormParams (xs.filter (u.contains ·.x.idx))
  let c1 q rB rR := (if let .str p s := q then p==b && s.startsWith "_closed_" else false) &&
    irOwnedBy env b q && if let some (.fdecl _ #[] r0 (.vdecl x _ (.fap f xs) (.ret (.var z))) _) :=
    IR.findEnvDecl env q then f==r && x==z && xs.all (· == .erased) && irNormTy rB == irNormTy r0 &&
    irNormTy r0 == irNormTy rR else false
  let clOk rB rR bB := match (irStripAuxGo env none bB).1 with
    | .vdecl x _ (.fap q #[]) (.ret (.var z)) => x==z && c1 q rB rR | _ => false
  let eqS xB rB bB xR rR bR :=
    let (b1, _, u1) := irStripAuxGo env none bB; let (b2, _, u2) := irStripAuxGo env none bR
    let eq k1 := (IR.addParamsRename ∅ (kp xB u1) (kp xR u2)).any (IR.FnBody.alphaEqv · k1 b2)
    if irNormTy rB == irNormTy rR then eq b1 else (rB matches .object|.tobject) && rR.isScalar &&
      (unboxRet rR b1).any eq
  irOwnedBy env b r && match IR.findEnvDecl env b, IR.findEnvDecl env r with
  | some (.fdecl _ xB rB bB _), some (.fdecl _ xR rR bR _) => aOk xB xR && (mC ||
      (mB.isNone && mR.isNone && (collectIRCalls bB == #[r] || clOk rB rR bB)) ||
      (inl && eqS xB rB bB xR rR bR))
  | some (.extern _ xB _ _), some (.fdecl _ xR _ _ _) => isInitModule iM env b && aOk xB xR && mC
  | some (.fdecl _ xB _ _ _), some (.extern _ xR _ { entries := [.opaque] }) => aOk xB xR && mC
  | some (.extern _ xB _ { entries := [.opaque] }), some (.extern _ xR _ e) =>
      e.entries == [.opaque] && aOk xB xR && (inl || mB.isNone && mR.isNone) | _, _ => false
private def irStripAux (env : Environment) (iM : Std.HashSet Name) (b : IR.FnBody) :=
  let (b', a, _) := irStripAuxGo env (some (redArgOk env iM)) b; (b', a)
private abbrev JmpLog := Std.HashMap (Nat × Nat) (Array (Array IR.Arg × Array IR.Arg))
private def renIRArg (ρ : IR.IndexRenaming) : IR.Arg → IR.Arg
  | .var v => .var ⟨ρ.getD v.idx v.idx⟩ | .erased => .erased
private partial def findJpPerm (p0 p1 : Array IR.Param)
    (sites : Array (Array IR.Arg × Array IR.Arg)) (tryBody : IR.IndexRenaming → Option JmpLog)
    (ρ : IR.IndexRenaming) (i : Nat) (used : Array Bool) (fuel : Nat) : Option JmpLog × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p0.size then
    let rec loop (j rem : Nat) : Option JmpLog × Nat :=
      if rem == 0 then (none, 0)
      else if hj : j < p1.size then
        if !used[j]! && p0[i].ty == p1[j].ty &&
            sites.all (fun (a0, a1) => a0[i]! == a1[j]!) then
          let ρ' := IR.addVarRename ρ p0[i].x.idx p1[j].x.idx
          let (res?, rem') := findJpPerm p0 p1 sites tryBody ρ' (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else loop (j + 1) rem
      else (none, rem)
    loop 0 fuel
  else (tryBody ρ, fuel - 1)
private partial def irBodyEq (ρ0 : IR.IndexRenaming) (jMap : Std.HashMap Nat Nat)
    (jmps0 : JmpLog) (b0_init b1_init : IR.FnBody) : Option JmpLog := Id.run do
  let mut (ρ, b0, b1) := (ρ0, b0_init, b1_init)
  while true do
    match b0, b1 with
    | .vdecl x0 t0 v0 k0, .vdecl x1 t1 v1 k1 =>
      if !(t0 == t1 && IR.aeqv ρ v0 v1) then return none
      ρ := IR.addVarRename ρ x0.idx x1.idx; b0 := k0; b1 := k1
    | .set x0 i0 y0 k0, .set x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none else b0 := k0; b1 := k1
    | .uset x0 i0 y0 k0, .uset x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none else b0 := k0; b1 := k1
    | .sset x0 i0 o0 y0 t0 k0, .sset x1 i1 o1 y1 t1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && o0 == o1 && IR.aeqv ρ y0 y1 && t0 == t1) then return none
      b0 := k0; b1 := k1
    | .setTag x0 i0 k0, .setTag x1 i1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1) then return none else b0 := k0; b1 := k1
    | .del x0 k0, .del x1 k1 => if !(IR.aeqv ρ x0 x1) then return none else b0 := k0; b1 := k1
    | .jdecl j0 p0 v0 k0, .jdecl j1 p1 v1 k1 =>
      if p0.size != p1.size then return none
      let some jmps1 := irBodyEq ρ (jMap.insert j0.idx j1.idx) jmps0 k0 k1 | return none
      let (sites, jmps2) := (jmps1[(j0.idx, j1.idx)]?.getD #[], jmps1.erase (j0.idx, j1.idx))
      let tryV (ρv : IR.IndexRenaming) := irBodyEq ρv jMap jmps2 v0 v1
      if allIdx p0.size (fun i => p0[i]!.ty == p1[i]!.ty) &&
          sites.all fun (a0, a1) => a0 == a1 then
        let mut ρId := ρ
        for i in [:p0.size] do ρId := IR.addVarRename ρId p0[i]!.x.idx p1[i]!.x.idx
        if let some r := tryV ρId then return some r
      return (findJpPerm p0 p1 sites tryV ρ 0 (Array.replicate p1.size false) 32).1
    | .case n0 x0 _ alts0, .case n1 x1 _ alts1 =>
      if !(n0 == n1 && IR.aeqv ρ x0 x1 && alts0.size == alts1.size) then return none
      let mut jmps := jmps0
      for i in [:alts0.size] do match alts0[i]!, alts1[i]! with
        | .ctor c0 a0, .ctor c1 a1 =>
          if c0 != c1 then return none
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | .default a0, .default a1 =>
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | _, _ => return none
      return some jmps
    | .jmp j0 ys0, .jmp j1 ys1 =>
      if ys0.size != ys1.size || jMap[j0.idx]?.getD j0.idx != j1.idx then return none
      return some (jmps0.insert (j0.idx, j1.idx)
        ((jmps0[(j0.idx, j1.idx)]?.getD #[]).push (ys0.map (renIRArg ρ), ys1)))
    | .ret y0, .ret y1 => return if IR.aeqv ρ y0 y1 then some jmps0 else none
    | .unreachable, .unreachable => return some jmps0 | _, _ => return none
  return none
private partial def irSubgraphEqGo (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (stk : Array (Name × Name))
    (vis : Std.HashSet (Name × Name)) : Option (Std.HashSet (Name × Name)) :=
  match stk.back? with
  | none => some vis
  | some (n0, n1) =>
    let stk := stk.pop
    if vis.contains (n0, n1) then irSubgraphEqGo env initMods newMap stk vis
    else
      let vis := vis.insert (n0, n1)
      match IR.findEnvDecl env n0, newMap[n1]? with
      | some (.fdecl _ x0 t0 b0 _), some (.fdecl _ x1 t1 b1 _) =>
        match if irNormTy t0 == irNormTy t1 then
            IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1) else none with
        | none => none
        | some ρ =>
          let ((b0', a0), (b1', a1)) := (irStripAux env initMods b0, irStripAux env initMods b1)
          if a0.size != a1.size || (irBodyEq ρ {} {} b0' b1').isNone then none else
            let (ok, stk') := (a0.zip a1).foldl (init := (true, stk)) fun (ok, s) (f0, f1) =>
              if !ok then (false, s) else if newMap.contains f1 then (true, s.push (f0, f1))
              else if f0 == f1 then (true, s) else (false, s)
            if !ok then none else irSubgraphEqGo env initMods newMap stk' vis
      | some (.extern _ x0 t0 e0), some (.extern _ x1 t1 e1) =>
        if irNormTy t0 != irNormTy t1 || e0.entries != e1.entries ||
            (IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1)).isNone then none
        else irSubgraphEqGo env initMods newMap stk vis
      | _, _ => none
private def irDeclTopEqVis (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (c : Name) : Option (Std.HashSet Name) :=
  let roots := #[c, c ++ `_boxed, c ++ `_redArg, c ++ `_redArg ++ `_boxed].filter fun r =>
    r == c || (IR.findEnvDecl env r).isSome
  (irSubgraphEqGo env initMods newMap (roots.map fun r => (r, r)) {}).map fun vis =>
    vis.fold (init := ({} : Std.HashSet Name)) fun s (n0, _) => s.insert n0
private def irDeclTopEq (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (c : Name) : Bool :=
  (irDeclTopEqVis env initMods newMap c).isSome
private def isCompilerAuxSuffix (s : String) : Bool :=
  s == "_redArg" || s == "_boxed" || s.startsWith "_lam_" || s.startsWith "_closed_" ||
  s.startsWith "spec_" || s.startsWith "_spec_" || s.startsWith "_elam_" ||
  s.startsWith "_boxed_const_"
private def nameHasAtOrDot : Name → Bool
  | .str p s => s == "_at_" || s.contains '.' || nameHasAtOrDot p
  | .num p _ => nameHasAtOrDot p | .anonymous => false
private def isCompilerAuxOf (a n : Name) : Bool :=
  if n == a then true
  else if a.isPrefixOf n then
    let rec firstAfter : Name → Option (Sum String Nat)
      | .str p s => if p == a then some (.inl s) else firstAfter p
      | .num p k => if p == a then some (.inr k) else firstAfter p | .anonymous => none
    match firstAfter n with
    | some (.inl s) => isCompilerAuxSuffix s | some (.inr _) => true | none => false
  else if nameHasAtOrDot n then (n.toString.splitOn s!"._at_.{a}.").length > 1 else false
private def isOwnAuxName (roots : List Name) (n : Name) : Bool := roots.any (isCompilerAuxOf · n)
private def nameAfterLastAt (n : Name) : Option Name :=
  let rec toComps : Name → List (Sum String Nat) → List (Sum String Nat)
    | .anonymous, acc => acc | .str p s, acc => toComps p (.inl s :: acc)
    | .num p k, acc => toComps p (.inr k :: acc)
  let rec splitLastAt (rem cur : List (Sum String Nat)) (found : Bool) :
      Option (List (Sum String Nat)) := match rem with
    | [] => if found then some cur.reverse else none
    | .inl "_at_" :: rest => splitLastAt rest [] true
    | x :: rest => splitLastAt rest (x :: cur) found
  (splitLastAt (toComps n []) [] false).map fun tail =>
    tail.foldl (init := Name.anonymous) fun a c =>
      match c with | .inl s => .str a s | .inr k => .num a k
private def ownerOfAuxInMod (env : Environment) (mIdx : ModuleIdx) (nm : Name) : Option Name :=
  if (env.find? nm).isSome then if env.getModuleIdxFor? nm == some mIdx then some nm else none
  else
    let base := (nameAfterLastAt nm).getD nm
    let own := irOwnerOf env base
    if (env.find? own).isSome && env.getModuleIdxFor? own == some mIdx &&
        (isCompilerAuxOf own base || isCompilerAuxOf own nm) then some own else none
private def filterNonStdExtToFdecl {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (keepOpq : Bool) (acc : Environment) : Environment :=
  let (modNames, ee) := (env.header.moduleNames, ext.toEnvExtension)
  let s := ee.getState (asyncMode := .sync) acc
  let es := s.importedEntries.mapIdx fun i a =>
    if (modNames[i]?).any trustedStd.contains then a
    else a.filter fun x =>
      let nm := nameOf x
      (IR.findEnvDecl env nm matches some (.fdecl ..)) &&
        (ownerOfAuxInMod env i nm).any fun o =>
          (keepOpq || !(env.find? o matches some (.opaqueInfo _))) &&
          (isRecompilableDef env trustedStd initMods o).isSome
  ee.setState (asyncMode := .sync) (log := .unlogged) acc { s with importedEntries := es }
private def getOrMkCleanCompileEnv (env : Environment) (trustedStd initMods : Std.HashSet Name) :
    IO Environment := do
  let modNames := env.header.moduleNames
  if let some (cachedMods, ce) ← cleanCompileEnvRef.get then
    if cachedMods == modNames then return ce
  let (csExt, ee) := (Lean.Compiler.CSimp.ext.ext, Lean.Compiler.CSimp.ext.ext.toEnvExtension)
  let es := (ee.getState (asyncMode := .sync) env).importedEntries.mapIdx fun i a =>
    if (modNames[i]?).any initMods.contains then a else #[]
  let st ← csExt.addImportedFn es { env := env, opts := {} }
  let env1 := ee.setState (asyncMode := .sync) (log := .unlogged) env
    { importedEntries := es, state := st }
  let env1b ← (← persistentEnvExtensionsRef.get).foldlM (init := env1) fun acc x => do
    if Lean.privateToUserName x.name == `Lean.Compiler.LCNF.Specialize.specCacheExt then
      let xee := x.toEnvExtension
      let xes := (xee.getState (asyncMode := .sync) acc).importedEntries.map fun _ => #[]
      let xst ← x.addImportedFn xes { env := acc, opts := {} }
      pure <| xee.setState (asyncMode := .sync) (log := .unlogged) acc
        { importedEntries := xes, state := xst }
    else pure acc
  let fExt := fun {α β σ} [Inhabited σ] (ext : PersistentEnvExtension α β σ) n k e =>
    filterNonStdExtToFdecl ext n env trustedStd initMods k e
  let e2 := fExt Lean.Compiler.LCNF.impureSigExt (·.name) true
    (fExt Lean.Compiler.LCNF.monoExt (·.name) false
      (fExt Lean.Compiler.LCNF.baseExt (·.name) false env1b))
  let ce := Lean.Compiler.LCNF.impureExt.setState
    (Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState
      (closedTermCacheExt.setState e2 {}) ([], {})) {}
  cleanCompileEnvRef.set (some (modNames, ce)); return ce
private def runLcnfPasses (inP outP : Lean.Compiler.LCNF.Purity)
    (ps : Array Lean.Compiler.LCNF.Pass) (ds : Array (Lean.Compiler.LCNF.Decl inP)) :
    Lean.Compiler.LCNF.CompilerM (Array (Lean.Compiler.LCNF.Decl outP)) := do
  let mut st : (pu : Lean.Compiler.LCNF.Purity) × Array (Lean.Compiler.LCNF.Decl pu) := ⟨inP, ds⟩
  for p in ps do
    let ds' ← Lean.Compiler.LCNF.withPhase p.phase do
      st.1.withAssertPurity p.phase.toPurity fun h => p.run (h ▸ st.2)
    st := ⟨_, ds'⟩
  return st.1.withAssertPurity outP fun h => h ▸ st.2
private def shouldRecompileFdecl (env : Environment) (c : Name) : CoreM Bool := do
  if ← Lean.Compiler.LCNF.shouldGenerateCode c then return true
  if !Lean.isSparseCasesOn env c || Lean.Compiler.hasMacroInlineAttribute env c ||
      Lean.isCasesOnRecursor env c then return false
  let some (.defnInfo dv) := env.find? c | return false
  return !(← (Meta.isProp dv.type <||> Meta.isTypeFormerType dv.type).run') &&
    !(← Lean.Meta.isMatcher c) && !(← Lean.Meta.isMatcherLike c)
private def compileToIRDirect (declNames : Array Name) (forceNames : List Name := []) :
    CoreM (Array IR.Decl) :=
  Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let declNames ← declNames.filterM fun a =>
      if forceNames.contains a then pure true else Lean.Compiler.LCNF.shouldGenerateCode a
    if declNames.isEmpty then return #[]
    let decls := Lean.Compiler.LCNF.markRecDecls (← declNames.mapM Lean.Compiler.LCNF.toDecl)
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let decls ← runLcnfPasses .pure .pure mgr.basePasses decls
    let decls ← runLcnfPasses .pure .pure mgr.monoPasses decls
    let sccs ← Lean.Compiler.LCNF.splitScc decls
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure mgr.monoPassesNoLambda scc
      let irDs ← Lean.Compiler.LCNF.withPhase .impure do
        IR.toIR (← runLcnfPasses .impure .impure mgr.impurePasses scc)
      out := out ++ irDs
    return out
private def stripExtModAux {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (e : Environment)
    (modIdx : ModuleIdx) (roots : List Name) : Environment :=
  let (ee, i) := (ext.toEnvExtension, modIdx.toNat)
  let s := ee.getState (asyncMode := .sync) e
  if h : i < s.importedEntries.size then
    let filtered := s.importedEntries[i].filter fun x => !isOwnAuxName roots (nameOf x)
    ee.setState (asyncMode := .sync) (log := .unlogged) e
      { s with importedEntries := s.importedEntries.set i filtered }
  else e
private def normAllDecls (c : Name) (dv : DefinitionVal) : List Name :=
  if dv.all.contains c then dv.all else c :: dv.all
private def lcnfDeclAlphaEq (d0 d1 : Lean.Compiler.LCNF.Decl .pure) : Bool :=
  d0.levelParams == d1.levelParams &&
  match d0.value, d1.value with
  | .code c0, .code c1 =>
    (Lean.Compiler.LCNF.AlphaEqv.withParams d0.params d1.params
      (Lean.Compiler.LCNF.AlphaEqv.eqv c0 c1)).run {}
  | .extern e0, .extern e1 => e0 == e1 | _, _ => false
private def impureExprToIRType? (e : Expr) : Option IR.IRType :=
  match e with
  | .const ``Float [] => some .float | .const ``Float32 [] => some .float32
  | .const ``UInt8 [] => some .uint8 | .const ``UInt16 [] => some .uint16
  | .const ``UInt32 [] => some .uint32 | .const ``UInt64 [] => some .uint64
  | .const ``USize [] => some .usize | .const ``lcErased [] => some .erased
  | .const `obj [] => some .object | .const `tobj [] => some .tobject
  | .const `tagged [] => some .tagged | .const ``lcVoid [] => some .void | _ => none
private def impureSigMatchesIR (s0 : Lean.Compiler.LCNF.Signature .impure) (d : IR.Decl) : Bool :=
  match d with
  | .fdecl _ xs rty _ _ =>
    impureExprToIRType? s0.type == some rty && s0.params.size == xs.size &&
    allIdx xs.size fun k =>
      impureExprToIRType? s0.params[k]!.type == some xs[k]!.ty &&
      s0.params[k]!.borrow == xs[k]!.borrow
  | _ => false
private def collectLcnfAuxClosure (env : Environment) (trustedStd : Std.HashSet Name)
    (owners seeds : List Name) : List Name := Id.run do
  let mut (vis, stk, out) : Std.HashSet Name × Array Name × List Name := ({}, seeds.toArray, [])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop
    if vis.contains x then continue
    vis := vis.insert x; out := x :: out
    let rx := x ++ `_redArg
    if !vis.contains rx &&
        (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt rx).isSome then
      stk := stk.push rx
    for ext in #[Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt] do
      if let some d := Lean.Compiler.LCNF.getDeclCore? env ext x then
        if let .code cd := d.value then
          for n in collectLcnfCodeConsts cd #[] do
            if !vis.contains n && (env.find? n).isNone && !isTrustedStdlibMod trustedStd env n &&
                owners.contains (irOwnerOf env ((nameAfterLastAt n).getD n)) then
              stk := stk.push n
  return out.reverse
private def compileLcnfPhaseToIR (env : Environment) (isBase : Bool)
    (ds : Array (Lean.Compiler.LCNF.Decl .pure)) (opts : Options) (noExtract := false) :
    IO (Std.HashMap Name IR.Decl) := do
  let ctx : Core.Context := { fileName := "<audit-lcnf>", fileMap := default, options := opts }
  let (irDs, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <|
      Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let ds ← Lean.Compiler.LCNF.cleanup ds
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let sccs ← if isBase then
        ds.forM (·.saveBase)
        let d1 ← runLcnfPasses .pure .pure
          (#[Lean.Compiler.LCNF.simp, Lean.Compiler.LCNF.toMono] ++ mgr.monoPasses) ds
        Lean.Compiler.LCNF.splitScc d1
      else ds.forM (·.saveMono); Lean.Compiler.LCNF.splitScc ds
    let monoTail := if isBase then mgr.monoPassesNoLambda
      else if noExtract then #[Lean.Compiler.LCNF.toImpure]
      else #[Lean.Compiler.LCNF.extractClosed, Lean.Compiler.LCNF.toImpure]
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure monoTail scc
      let chunk ← Lean.Compiler.LCNF.withPhase .impure do
        IR.toIR (← runLcnfPasses .impure .impure mgr.impurePasses scc)
      out := out ++ chunk
    return out
  return irDs.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d
private def checkStoredLcnf (env cleanEnv e1 : Environment) (trustedStd initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (irVis : Std.HashSet Name) (recompDecls : List Name)
    (opts : Options) : IO Bool := do
  let topCands := recompDecls.flatMap fun a =>
    if (IR.findEnvDecl env (a ++ `_redArg)).isSome then [a, a ++ `_redArg] else [a]
  let ownIr := irVis.toList.filter fun n =>
    recompDecls.contains (irOwnerOf env ((nameAfterLastAt n).getD n))
  let allCands := collectLcnfAuxClosure env trustedStd recompDecls (topCands ++ ownIr)
  for a in allCands do
    if let some s0 := Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt a then
      let refDecl? := if topCands.contains a then newMap[a]? else IR.findEnvDecl env a
      if !(refDecl?.any (impureSigMatchesIR s0 ·)) then return false
  let stripNames (ext : Lean.Compiler.LCNF.DeclExt .pure) (rm : Std.HashSet Name)
      (e : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let s := ee.getState (asyncMode := .sync) e
    let es := s.importedEntries.map fun arr =>
      if arr.any fun x => rm.contains x.name then arr.filter fun x => !rm.contains x.name else arr
    ee.setState (asyncMode := .sync) (log := .unlogged) e { s with importedEntries := es }
  let isClosedAux : Name → Bool | .str _ s => s.startsWith "_closed_" | _ => false
  let chkPhase (isBase : Bool) (ext : Lean.Compiler.LCNF.DeclExt .pure) : IO Bool := do
    let stored := allCands.filterMap fun a => (Lean.Compiler.LCNF.getDeclCore? env ext a).map (a, ·)
    if stored.isEmpty then return true
    if stored.any fun (a, d0) => (env.find? a matches some (.opaqueInfo _)) &&
        d0.inlineAttr?.isSome then return false
    let st1 := ext.getState e1
    if stored.all fun (a, d0) => (st1.find? a).any (lcnfDeclAlphaEq d0 ·) then return true
    let chkGroup (grp : List (Name × Lean.Compiler.LCNF.Decl .pure)) (noExt : Bool) : IO Bool := do
      if grp.isEmpty then return true
      let rm := grp.foldl (init := ({} : Std.HashSet Name)) fun s (a, _) => s.insert a
      let runEnv := if isBase then stripNames Lean.Compiler.LCNF.monoExt rm
        (stripNames Lean.Compiler.LCNF.baseExt rm cleanEnv) else cleanEnv
      let irM ← compileLcnfPhaseToIR runEnv isBase (grp.toArray.map (·.2)) opts noExt
      return grp.all fun (a, _) => irM.contains a && irDeclTopEq env initMods irM a
    if isBase then chkGroup stored false
    else
      let (cls, main) := stored.partition fun (a, _) => isClosedAux a
      if !(← chkGroup main false) then return false
      chkGroup cls true
  if !(← chkPhase true Lean.Compiler.LCNF.baseExt) then return false
  chkPhase false Lean.Compiler.LCNF.monoExt
private def sigModRoots (env : Environment) (trustedStd : Std.HashSet Name)
    (used : Std.HashSet Name) : Array Import :=
  let stdC := collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd used.toArray {}
  (collectStdRoots env stdC).map fun m => ({ module := m, importAll := true } : Import)
private def verifyProofInKEnv (env curEnv : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (prf ty : Expr) : IO Bool := do
  let (_, badAx) := prf.getUsedConstants.foldl (init := (({} : Std.HashSet Name), false))
    fun (ac, bad) d => if bad then (ac, true) else
      let (ac', ns, unr) := collectAxiomsCached curEnv ac d; (ac', !ns.isEmpty || !unr.isEmpty)
  if badAx then return false
  let checkIn (ke : Kernel.Environment) : Bool :=
    let e := Environment.ofKernelEnv ke
    match Kernel.check e {} prf with
    | .ok kt => (Kernel.isDefEq e {} kt ty).toOption == some true | .error _ => false
  if let some ke := kEnv? then if checkIn ke then return true
  let mut (stk, seen, closure) : Array Name × Std.HashSet Name × Std.HashMap Name ConstantInfo :=
    (prf.getUsedConstants ++ ty.getUsedConstants, {}, {})
  while !stk.isEmpty do
    let d := stk.back!; stk := stk.pop
    if seen.contains d || isTrustedStdlibMod trustedStd env d then continue
    seen := seen.insert d
    let some ci := curEnv.find? d | return false
    if ci.isUnsafe || (match ci with | .defnInfo v => v.safety == .partial | _ => false) ||
        (ci.isAxiom && !allowedStd3Axioms.contains d) then return false
    closure := closure.insert d ci; stk := pushUsedConsts seen stk ci.type
    if let some v := ci.value? (allowOpaque := true) then stk := pushUsedConsts seen stk v
    stk := match ci with
      | .inductInfo v => pushUnvisitedList seen (pushUnvisitedList seen stk v.all) v.ctors
      | .ctorInfo v => if seen.contains v.induct then stk else stk.push v.induct
      | .recInfo v | .defnInfo v => pushUnvisitedList seen stk v.all | _ => stk
  if (hasDeclCycle closure).isSome then return false
  try
    let mut used := collectUsedStdMods env trustedStd closure
    for d in prf.getUsedConstants ++ ty.getUsedConstants do
      if let some m := getModuleName? env d then if trustedStd.contains m then used := used.insert m
    let (loadedStd, baseK0, _) ← getOrInitCheckedKEnv env trustedStd closure
    let needFresh := !used.all loadedStd.contains || closure.fold (init := false) fun b k ci =>
      b || (!ci.isAxiom && (baseK0.find? k).any (·.isAxiom))
    let baseK ← if needFresh then do
        let bE ← importModules (sigModRoots env trustedStd used) {} (trustLevel := 0)
          (loadExts := false) (level := .private)
        pure bE.checked.get
      else pure baseK0
    let toRep := closure.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun m k v =>
      if (baseK.find? k).isSome then m else m.insert k v
    let ke' ← if toRep.isEmpty then pure baseK else Kernel.Environment.replay toRep baseK
    return checkIn ke'
  catch _ => return false
private partial def checkStructDecrease (env : Environment) (recPos : Std.HashMap Name Nat)
    (origs smaller : Std.HashSet FVarId) (smallCtors : Array (Bool × Expr × Name × Array FVarId))
    (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let mut e := e.consumeMData
  while e.isHeadBetaTarget do e := e.headBeta.consumeMData
  let isOrig (arg : Expr) : Bool := match arg.consumeMData with
    | .fvar fv => origs.contains fv | _ => false
  let rec eqC : Nat → Expr → Expr → Bool
    | 0, _, _ => false
    | d + 1, a, b => let (a, b) := (a.consumeMData, b.consumeMData); a == b ||
      (match a, a.getAppFn.consumeMData with
      | .app .., .const cn _ => (env.find? cn).any fun ci => match ci with
        | .ctorInfo cv => let as := a.getAppArgs; as.size == cv.numParams + cv.numFields &&
          smallCtors.any fun (_, sm, scn, sfvs) => scn == cn && sm.consumeMData == b &&
            sfvs.size == cv.numFields && allIdx cv.numFields fun k =>
              eqC d as[cv.numParams + k]! (.fvar sfvs[k]!)
        | _ => false
      | _, _ => false)
  let rec isSmallAux : Nat → Expr → Bool
    | 0, _ => false
    | d + 1, arg => match arg.consumeMData with
      | .fvar fv => smaller.contains fv | .proj _ _ s => isOrig s || isSmallAux d s
      | a@(.app ..) => match a.getAppFn.consumeMData, a.getAppArgs with
        | .fvar fv, _ => smaller.contains fv
        | .const cn _, as => if (#[``Eq.rec,``Eq.ndrec].contains cn && as.size == 6) ||
            (#[``cast,``Eq.mp,``Eq.mpr].contains cn && as.size == 4) then isSmallAux d as[3]!
          else if #[``Eq.recOn,``Eq.ndrecOn].contains cn && as.size == 6 then isSmallAux d as[5]!
          else (env.find? cn).any fun ci => match ci with
            | .ctorInfo cv => as.size == cv.numParams + cv.numFields &&
              smallCtors.any fun (sM, _, scn, sfvs) => sM && scn == cn &&
                sfvs.size == cv.numFields && allIdx cv.numFields fun k =>
                  eqC d as[cv.numParams + k]! (.fvar sfvs[k]!)
            | _ => false
        | _, _ => false
      | _ => false
  let isSmall := isSmallAux 16
  let checkAlt (alt : Expr) (nFields nBinders : Nat) (matched : Bool)
      (cSmall? : Option (Bool × Expr × Name)) (extraArgs : Array Expr) : MetaM Bool :=
    Meta.lambdaBoundedTelescope alt nBinders fun xs altBody => do
      let (smaller', fvs) := (List.range (min nFields xs.size)).foldl (init := (smaller, #[]))
        fun (s, a) k => (cond matched (s.insert xs[k]!.fvarId!) s, a.push xs[k]!.fvarId!)
      let smallCtors' := cSmall?.elim smallCtors fun (sM, sm, cn) =>
        if fvs.size == nFields then smallCtors.push (sM, sm, cn, fvs) else smallCtors
      let rec peelExtra (k : Nat) (oS sS : Std.HashSet FVarId) (cur : Expr) : MetaM Bool := do
        let mut c := cur.consumeMData
        while c.isHeadBetaTarget do c := c.headBeta.consumeMData
        if h : k < extraArgs.size then
          if let .lam n t b bi := c then
            let ea := extraArgs[k]
            return ← Meta.withLocalDecl n bi t fun fv =>
              peelExtra (k + 1) (cond (isOrig ea) (oS.insert fv.fvarId!) oS)
                (cond (isSmall ea) (sS.insert fv.fvarId!) sS) (b.instantiate1 fv)
        checkStructDecrease env recPos oS sS smallCtors' (fuel - 1) c
      if xs.size == nBinders then peelExtra 0 origs smaller' altBody
      else checkStructDecrease env recPos origs smaller' smallCtors' (fuel - 1) altBody
  let go := checkStructDecrease env recPos
  match e with
  | .const n _ => return !recPos.contains n
  | .lam n t b bi =>
    Meta.withLocalDecl n bi t fun fv => go origs smaller smallCtors (fuel - 1) (b.instantiate1 fv)
  | .letE n t v b _ =>
    if !(← go origs smaller smallCtors (fuel - 1) v) then return false
    Meta.withLetDecl n t v fun fv =>
      go (cond (isOrig v) (origs.insert fv.fvarId!) origs)
        (cond (isSmall v) (smaller.insert fv.fvarId!) smaller) smallCtors (fuel - 1)
        (b.instantiate1 fv)
  | .proj _ _ s | .mdata _ s => go origs smaller smallCtors (fuel - 1) s
  | .forallE .. | .lit _ | .sort _ | .bvar _ | .fvar _ | .mvar _ => return true
  | .app .. =>
    let (fn, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    let checkArgs (lo hi : Nat) : MetaM Bool := (List.range (hi - lo)).allM fun k =>
      go origs smaller smallCtors (fuel - 1) args[lo + k]!
    if let .const n us := fn then
      if let some pos := recPos[n]? then
        return (if h : pos < args.size then isSmall args[pos] else false) &&
          (← args.allM (go origs smaller smallCtors (fuel - 1)))
      if let some (.recInfo rv) := env.find? n then
        let (majorIdx, altsStart) := (rv.getMajorIdx, rv.getFirstMinorIdx)
        if majorIdx < args.size && altsStart + rv.numMinors <= args.size then
          let extra := args[majorIdx + 1 :].toArray
          if !(← checkArgs 0 altsStart) || !(← checkArgs (altsStart + rv.numMinors) args.size) then
            return false
          let (matched, sM) := (isOrig args[majorIdx]! || isSmall args[majorIdx]!,
            isSmall args[majorIdx]!)
          let minorInfos ← Meta.forallTelescope rv.type fun rxs rvRet =>
            (Array.range rv.numMinors).mapM fun i => do
              Meta.forallTelescope (← Meta.inferType rxs[altsStart + i]!) fun mxs ret =>
                let sm := ret.getAppFn == rvRet.getAppFn
                match ret.getAppArgs.back?.bind (·.getAppFn.constName?) |>.bind env.find? with
                | some (.ctorInfo cv) => pure (if sm then some cv.name else none, cv.numFields,
                    mxs.size) | _ => pure (none, 0, mxs.size)
          return ← (List.range rv.numMinors).allM fun i =>
            let (ct?, nF, nB) := minorInfos[i]?.getD (none, 0, 0)
            checkAlt args[altsStart + i]! nF nB matched (ct?.map (sM, args[majorIdx]!, ·)) extra
      if (n == ``Eq.rec || n == ``Eq.ndrec || n == ``Eq.recOn || n == ``Eq.ndrecOn) &&
          args.size >= 6 then
        let minorIdx := if n == ``Eq.rec || n == ``Eq.ndrec then 3 else 5
        if !(← checkArgs 0 minorIdx) || !(← checkArgs (minorIdx + 1) args.size) then return false
        return ← checkAlt args[minorIdx]! 0 0 false none args[6:].toArray
      if (← Meta.isMatcher n) || (← Meta.isMatcherLike n) || Lean.isSparseCasesOn env n ||
          Lean.isCasesOnRecursor env n then
        if let some (.defnInfo mdv) := env.find? n then
          let unfolded := mkAppN (mdv.value.instantiateLevelParams mdv.levelParams us) args
          return ← checkStructDecrease env recPos origs smaller smallCtors (fuel - 1) unfolded
    if !(← checkStructDecrease env recPos origs smaller smallCtors (fuel - 1) fn) then return false
    args.allM (checkStructDecrease env recPos origs smaller smallCtors (fuel - 1))
private def checkPackedArg (fixArg : Expr) (myIdx totalFns : Nat) (vArgs : Array Expr) :
    Bool := Id.run do
  let mut cur := fixArg.consumeMData
  let peel (c : Expr) (nm : Name) (n i : Nat) : Option Expr :=
    let (f, as) := (c.getAppFn.consumeMData, c.getAppArgs)
    if f.constName? == some nm && as.size == n then some as[i]!.consumeMData else none
  for _ in [:myIdx] do
    let some c' := peel cur ``PSum.inr 3 2 | return false
    cur := c'
  if myIdx + 1 < totalFns then
    let some c' := peel cur ``PSum.inl 3 2 | return false
    cur := c'
  if vArgs.isEmpty then return false
  for k in [:vArgs.size - 1] do
    let (f, as) := (cur.getAppFn.consumeMData, cur.getAppArgs)
    if f.constName? != some ``PSigma.mk || as.size != 4 || as[2]!.consumeMData != vArgs[k]! then
      return false
    cur := as[3]!.consumeMData
  return cur == vArgs[vArgs.size - 1]!
private partial def hasAnyFVar (fSet : Std.HashSet FVarId) (e : Expr) : Bool :=
  if !e.hasFVar then false else match e with
  | .fvar fv => fSet.contains fv | .app f a => hasAnyFVar fSet f || hasAnyFVar fSet a
  | .lam _ t b _ | .forallE _ t b _ => hasAnyFVar fSet t || hasAnyFVar fSet b
  | .letE _ t v b _ => hasAnyFVar fSet t || hasAnyFVar fSet v || hasAnyFVar fSet b
  | .mdata _ b | .proj _ _ b => hasAnyFVar fSet b | _ => false
private def isErasedExpr (e : Expr) : MetaM Bool := do
  try let ty ← Meta.inferType e; if ty.isSort then return true
      Meta.isProp ty <||> Meta.isTypeFormerType ty catch _ => return false
private partial def wfHeadBeta (e0 : Expr) : Expr :=
  let e := e0.consumeMData; if e.isHeadBetaTarget then wfHeadBeta e.headBeta else e
private def stepWfLhs (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isHeadBetaTarget then some e.headBeta.consumeMData
  else match e with
  | .proj ``PSigma idx s =>
    let s := wfHeadBeta s
    if s.getAppFn.constName? == some ``PSigma.mk && s.getAppArgs.size == 4 then
      some s.getAppArgs[2 + idx]!.consumeMData else none
  | .app .. =>
    let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
    match fn.constName? with
    | some ``PSigma.casesOn => if as.size >= 5 then
        let m := wfHeadBeta as[3]!
        if m.getAppFn.constName? == some ``PSigma.mk && m.getAppArgs.size == 4 then
          some (mkAppN (mkApp2 as[4]! m.getAppArgs[2]! m.getAppArgs[3]!) as[5:]) else none
      else none
    | some ``PSum.casesOn => if as.size >= 6 then
        let m := wfHeadBeta as[3]!; let (mf, ma) := (m.getAppFn.consumeMData, m.getAppArgs)
        if mf.constName? == some ``PSum.inl && ma.size == 3 then
          some (mkAppN (mkApp as[4]! ma[2]!) as[6:])
        else if mf.constName? == some ``PSum.inr && ma.size == 3 then
          some (mkAppN (mkApp as[5]! ma[2]!) as[6:]) else none
      else none
    | _ => none
  | _ => none
private def stepWfRec1Ctor (env : Environment) (fSet : Std.HashSet FVarId) (e : Expr) :
    Option Expr := do
  let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs); let cn ← fn.constName?
  let is1C ind := (env.find? ind).bind fun ci => if let .inductInfo iv := ci then
    if iv.numCtors == 1 && !iv.isRec && iv.numIndices == 0 then some iv else none else none
  match env.find? cn, cn with
  | some (.recInfo rv), _ =>
    let ind := rv.getMajorInduct; let iv ← is1C ind; let mj := rv.getMajorIdx
    guard (rv.numMinors == 1 && mj < as.size && !hasAnyFVar fSet as[mj]!)
    let maj := wfHeadBeta as[mj]!
    let some (.ctorInfo cv) := (iv.ctors[0]?).bind env.find? | none
    return mkAppN (mkAppN as[rv.getFirstMinorIdx]!
      ((Array.range cv.numFields).map (Expr.proj ind · maj))) as[mj + 1:]
  | some (.defnInfo dv), .str ind _ =>
    guard (Lean.isCasesOnRecursor env cn && (is1C ind).isSome)
    return mkAppN (dv.value.instantiateLevelParams dv.levelParams fn.constLevels!) as
  | _, _ => none
private partial def wfEqStrict (env : Environment) (fSet : Std.HashSet FVarId) (fuel : Nat)
    (lhs rhs : Expr) : MetaM Bool :=
  if fuel == 0 then pure false else do
    let (lhs, rhs) := (lhs.consumeMData, rhs.consumeMData)
    if (!hasAnyFVar fSet lhs && !hasAnyFVar fSet rhs) ||
        ((← isErasedExpr lhs) && (← isErasedExpr rhs)) then return true
    let go := wfEqStrict env fSet (fuel - 1)
    if let some l' := stepWfLhs lhs <|> stepWfRec1Ctor env fSet lhs then return ← go l' rhs
    if rhs.isHeadBetaTarget then
      if let (.lam _ _ b _, as) := (rhs.getAppFn.consumeMData, rhs.getAppArgs) then
        if h : 0 < as.size then if !hasAnyFVar fSet as[0] then
          return ← go lhs (mkAppN (b.instantiate1 as[0]) as[1:])
    if let some r' := stepWfRec1Ctor env fSet rhs then return ← go lhs r'
    if lhs == rhs then return true
    match lhs, rhs with
    | .letE n t v1 b1 _, .letE _ _ v2 b2 _ =>
      (go v1 v2 <&&> Meta.withLetDecl n t v1 fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv))
    | .letE _ _ v1 b1 _, _ => go (b1.instantiate1 v1) rhs
    | _, .letE _ _ v2 b2 _ =>
      if !hasAnyFVar fSet v2 then go lhs (b2.instantiate1 v2) else return false
    | .lam n t b1 bi, .lam _ _ b2 _ =>
      Meta.withLocalDecl n bi t fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv)
    | .proj tn1 i1 s1, .proj tn2 i2 s2 => if tn1 == tn2 && i1 == i2 then go s1 s2 else return false
    | .app .., .app .. => do
      let (lfn, las) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let (rfn, ras) := (rhs.getAppFn.consumeMData, rhs.getAppArgs)
      if lfn.constName? == some ``dite && rfn.constName? == some ``ite &&
          las.size == 5 && ras.size == 5 then
        let chkB lb rb := if let .lam n t b bi := wfHeadBeta lb then
          Meta.withLocalDecl n bi t fun fv => go (b.instantiate1 fv) rb else pure false
        return ← ((List.range 3).allM (fun i => go las[i]! ras[i]!) <&&> chkB las[3]! ras[3]! <&&>
          chkB las[4]! ras[4]!)
      if lfn == rfn && las.size == ras.size then
        let isFR := lfn.isFVar && fSet.contains lfn.fvarId!
        return ← (List.range las.size).allM fun i => go las[i]! ras[i]! <&&>
          (if isFR && !hasAnyFVar fSet las[i]! && !hasAnyFVar fSet ras[i]! then
            Meta.withConfig (fun c => { c with etaStruct := .none })
              (Meta.withTransparency .default (Meta.isDefEq las[i]! ras[i]!)) else pure true)
      if let (some ln, some rn) := (lfn.constName?, rfn.constName?) then
        let (lM, rM) := (← Meta.isMatcher ln, ← Meta.isMatcher rn)
        if (lM || Lean.isCasesOnRecursor env ln) && (rM || Lean.isCasesOnRecursor env rn) &&
            (lM || rM) && (← (if !rM then pure true else (·.any fun m =>
              m.discrs.all (!hasAnyFVar fSet ·) && m.remaining.all (!hasAnyFVar fSet ·))
              <$> Meta.matchMatcherApp? rhs)) then
          let unf m nm (f : Expr) as e := if let (true, some (.defnInfo d)) := (m, env.find? nm)
            then mkAppN (d.value.instantiateLevelParams d.levelParams f.constLevels!) as else e
          return ← go (unf lM ln lfn las lhs) (unf rM rn rfn ras rhs)
      return false
    | _, _ => return false
private def verifyUnsafeRecWF (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (c : Name) (dv uv : DefinitionVal)
    (wi : Lean.Elab.WF.EqnInfo) : MetaM Bool := do
  let us := dv.levelParams.map Level.param
  let rec withRecFVars : List Name → Array (Name × Expr) → (Array (Name × Expr) → MetaM Bool) →
      MetaM Bool
    | [], acc, k => k acc
    | g :: rest, acc, k => (env.find? g).elim (pure false) fun gCi =>
        Meta.withLocalDeclD (`_fRec ++ g) (gCi.type.instantiateLevelParams gCi.levelParams us)
          fun fv => withRecFVars rest (acc.push (g, fv)) k
  withRecFVars dv.all #[] fun recFVars => do
    let uWithFVar := uv.value.replace fun
      | .const n _ => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
          (recFVars.find? (·.1 == b)).map (·.2) | _ => none
    Meta.lambdaTelescope uWithFVar fun xs rhs => do
      let fSet := recFVars.foldl (init := ({} : Std.HashSet FVarId)) fun s (_, fv) =>
        s.insert fv.fvarId!
      let unfoldFix (nm : Name) (d : DefinitionVal) (ys : Array Expr) : Expr :=
        let l0 := wfHeadBeta (mkAppN (d.value.instantiateLevelParams d.levelParams us) ys)
        match l0.getAppFn.consumeMData with
        | .const nr nrUs => if env.getModuleIdxFor? nr == env.getModuleIdxFor? nm then
            if let some (.defnInfo nrv) := env.find? nr then
              wfHeadBeta (mkAppN (nrv.value.instantiateLevelParams nrv.levelParams nrUs)
                l0.getAppArgs) else l0 else l0
        | _ => l0
      let lhs := unfoldFix c dv xs; let (fn, args) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let some (fixMotive, fixF, fixArg) := (match fn with
        | .const ``WellFounded.fix _ =>
          if args.size == 6 then some (args[1]!, args[4]!, args[5]!) else none
        | .const ``WellFounded.Nat.fix _ =>
          if args.size == 5 then some (args[1]!, args[3]!, args[4]!) else none
        | _ => none) | return false
      let .forallE _ ftype _ _ ← Meta.inferType (mkApp fixF fixArg) | return false
      let some myIdx := dv.all.idxOf? c | return false
      let nFix := wi.fixedParamPerms.numFixed
      let permOk (p : Lean.Elab.FixedParamPerm) (vn : Array Name) :=
        let fs := p.filterMap id; vn.size > 0 && p.size == nFix + vn.size && fs.size == nFix &&
          (Array.range nFix).all fs.contains
      if dv.all.eraseDups != dv.all || wi.fixedParamPerms.perms.size != dv.all.length ||
          wi.argsPacker.varNamess.size != dv.all.length || !allIdx dv.all.length fun i =>
            permOk wi.fixedParamPerms.perms[i]! wi.argsPacker.varNamess[i]! then return false
      let myPerm := wi.fixedParamPerms.perms[myIdx]!; let varyArgs := myPerm.pickVarying xs
      let varyS := varyArgs.foldl (init := ({} : Std.HashSet FVarId)) (·.insert ·.fvarId!)
      if myPerm.size != xs.size || !checkPackedArg fixArg myIdx dv.all.length varyArgs ||
          !allIdx (args.size - 1) (fun k => !hasAnyFVar varyS args[k]!) then return false
      let fixedArgs := myPerm.pickFixed xs
      if dv.all.length > 1 then for gIdx in [:dv.all.length] do
        if gIdx == myIdx then continue
        let (g, gPerm) := (dv.all[gIdx]!, wi.fixedParamPerms.perms[gIdx]!)
        let some (.defnInfo gDv) := env.find? g | return false
        let some gWi := Lean.Elab.WF.eqnInfoExt.find? env g | return false
        if gDv.safety != .safe || gDv.all != dv.all || gDv.levelParams != dv.levelParams ||
            env.getModuleIdxFor? g != env.getModuleIdxFor? c ||
            gWi.fixedParamPerms.numFixed != nFix || gWi.fixedParamPerms.perms !=
              wi.fixedParamPerms.perms || gWi.argsPacker.varNamess != wi.argsPacker.varNamess then
          return false
        let okG ← Meta.forallBoundedTelescope
            (gDv.type.instantiateLevelParams gDv.levelParams us) gPerm.size fun gXs _ => do
          if gXs.size != gPerm.size then return false
          let gLhs := (unfoldFix g gDv gXs).replaceFVars (gPerm.pickFixed gXs) fixedArgs
          let (gFn, gArgs) := (gLhs.getAppFn.consumeMData, gLhs.getAppArgs)
          return gFn == fn && gArgs.size == args.size &&
            allIdx (args.size - 1) (fun k => gArgs[k]! == args[k]!) &&
            checkPackedArg gArgs[args.size - 1]! gIdx dv.all.length (gPerm.pickVarying gXs)
        if !okG then return false
      let some recLam ← Meta.forallBoundedTelescope ftype (some 2) fun ys _ => do
        if ys.size < 2 then return none
        let rec buildUnpack (idx : Nat) (curY curMotive : Expr) : MetaM (Option Expr) := do
          let unpackSingle (fnIdx : Nat) (tup : Expr) : MetaM (Option Expr) := do
            let (some vn, some perm, some rf) := (wi.argsPacker.varNamess[fnIdx]?,
              wi.fixedParamPerms.perms[fnIdx]?, recFVars[fnIdx]?) | return none
            if vn.size == 0 || fixedArgs.size + vn.size != perm.size then return none
            let mut (vArgs, cur) := ((#[] : Array Expr), tup)
            for k in [:vn.size] do
              if k + 1 == vn.size then vArgs := vArgs.push cur
              else vArgs := vArgs.push (mkProj ``PSigma 0 cur); cur := mkProj ``PSigma 1 cur
            return some (mkAppN rf.2 (perm.buildArgs fixedArgs vArgs))
          if idx + 1 >= dv.all.length then unpackSingle idx curY
          else
            let ty ← Meta.inferType curY
            let some (α, β) := ty.app2? ``PSum | return none
            let usP := ty.getAppFn.constLevels!
            let some lhsB ← Meta.withLocalDeclD `_l α fun l => do
              (← unpackSingle idx l).mapM (Meta.mkLambdaFVars #[l]) | return none
            let rhsMotive ← Meta.withLocalDeclD `_r β fun r => do
              let m := mkApp curMotive (mkApp3 (mkConst ``PSum.inr usP) α β r)
              Meta.mkLambdaFVars #[r] m.headBeta
            let some rhsB ← Meta.withLocalDeclD `_r β fun r => do
              (← buildUnpack (idx + 1) r rhsMotive).mapM (Meta.mkLambdaFVars #[r]) | return none
            let uElim ← Meta.getLevel (mkApp curMotive curY).headBeta
            return some (mkAppN (mkConst ``PSum.casesOn (uElim :: usP))
              #[α, β, curMotive, curY, lhsB, rhsB])
        (← buildUnpack 0 ys[0]! fixMotive).mapM (Meta.mkLambdaFVars ys) | return false
      let lhsStep ← Meta.withTransparency .reducible (Meta.whnf (mkApp2 fixF fixArg recLam))
      let eqTy ← Meta.mkEq lhsStep rhs
      let verifyPrf (prf : Expr) : MetaM Bool := do
        let bs := recFVars.map (·.2) ++ xs
        verifyProofInKEnv env (← getEnv) trustedStd kEnv? (← Meta.mkLambdaFVars bs prf)
          (← Meta.mkForallFVars bs eqTy)
      if ← Meta.withConfig (fun cfg => { cfg with etaStruct := .none })
          (Meta.withTransparency .default (Meta.isDefEq lhsStep rhs)) then
        if ← wfEqStrict env fSet 1024 lhsStep rhs then
          if ← verifyPrf (← Meta.mkEqRefl rhs) then return true
      let pushArgRec (e : Expr) : Meta.Simp.SimpM Meta.Simp.Step := do
        let some mApp ← Meta.matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mApp.remaining.isEmpty || !mApp.params.all (!hasAnyFVar fSet ·) ||
            !mApp.discrs.all (!hasAnyFVar fSet ·) ||
            !mApp.remaining[1:].all (!hasAnyFVar fSet ·) then return .continue
        let p? ← Meta.lambdaBoundedTelescope mApp.remaining[0]! 2 fun fys fBody => do
          if fys.size != 2 || fBody.containsFVar fys[1]!.fvarId! then return none
          return some (← Meta.inferType fys[0]!,
            ← Meta.mkLambdaFVars #[fys[0]!] (← Meta.inferType fBody),
            ← Meta.mkLambdaFVars #[fys[0]!] fBody)
        let some (alpha, beta, fPure) := p? | return .continue
        let motive'? ← Meta.lambdaBoundedTelescope mApp.motive mApp.discrs.size fun mxs mb =>
          match mb with
          | .forallE _ _ b _ => if mxs.size == mApp.discrs.size && !b.hasLooseBVar 0 then
              some <$> Meta.mkLambdaFVars mxs b else pure none | _ => pure none
        let some motive' := motive'? | return .continue
        let rel? ← Meta.lambdaTelescope mApp.motive fun mxs mb => match mb with
          | .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ =>
            some <$> Meta.mkLambdaFVars mxs (.lam bn bd bd2 .default) | _ => pure none
        let some rel := rel? | return .continue
        let mn := mApp.matcherName; let pub := mn ++ `_arg_pusher
        let privOf m := let n := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
          if env.contains n then some n else none
        let some argPusher := (if env.contains pub then some pub else none) <|>
          (getModuleName? env c).bind privOf <|> (getModuleName? env mn).bind privOf
          | return .continue
        let pArgs := mApp.params ++ #[motive', alpha, beta, fPure, rel] ++ mApp.discrs ++ mApp.alts
        let prf ← Meta.withTransparency .all <| Meta.mkAppOptM argPusher (pArgs.map some)
        let some (_, _, prfRhs) := (← Meta.inferType prf).eq? | return .continue
        let some rApp ← Meta.matchMatcherApp? (alsoCasesOn := true) prfRhs | return .continue
        if rApp.matcherName != mn || rApp.params != mApp.params || rApp.motive != motive' ||
            rApp.discrs != mApp.discrs || !rApp.remaining.isEmpty ||
            rApp.alts.size != mApp.alts.size || rApp.altNumParams != mApp.altNumParams then
          return .continue
        let okAlts ← ((List.range mApp.alts.size).allM fun i =>
          Meta.lambdaBoundedTelescope rApp.alts[i]! mApp.altNumParams[i]! fun bs bR =>
            if bs.size != mApp.altNumParams[i]! then pure false
            else wfEqStrict env fSet 1024 (mkApp (mkAppN mApp.alts[i]! bs) mApp.remaining[0]!) bR
          : MetaM Bool)
        if !okAlts then return .continue
        let res0 : Meta.Simp.Result := { expr := prfRhs, proof? := some prf }
        return .continue (some (← res0.addExtraArgs mApp.remaining[1:]))
      let r ← Meta.withConfig ({ · with etaStruct := .none }) <| Meta.withTransparency .all do
        let cfg : Meta.Simp.Config :=
          { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }
        return (← Meta.Simp.main lhsStep (← Meta.Simp.mkContext (config := cfg))
          (methods := { pre := pushArgRec })).1
      if !(← wfEqStrict env fSet 1024 r.expr rhs) then return false
      if !(← Meta.withConfig ({ · with etaStruct := .none })
          (Meta.withTransparency .all (Meta.isDefEq r.expr rhs))) then return false
      verifyPrf (← r.getProof)
private def verifyUnsafeRecOne (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (c : Name) (dv uv : DefinitionVal) :
    IO (Except String Bool) := do
  if !uv.value.getUsedConstants.all (fun n => (Lean.Compiler.isUnsafeRecName? n).all
      dv.all.contains) then return .ok false
  let uSubst := uv.value.replace fun
    | .const n us => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
        if dv.all.contains b then some (mkConst b us) else none | _ => none
  let ctx : Core.Context := { fileName := "<audit-ur>", fileMap := default, maxHeartbeats := 0 }
  try
    let (ok, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <| withAtLeastMaxRecDepth 8192 <|
      Meta.MetaM.run' do
        if let some wi := Lean.Elab.WF.eqnInfoExt.find? env c then
          return ← verifyUnsafeRecWF env trustedStd kEnv? c dv uv wi
        let some si := Lean.Elab.Structural.eqnInfoExt.find? env c | return false
        if !dv.value.getUsedConstants.any fun n =>
            Lean.isBRecOnRecursor env n || (env.find? n matches some (.recInfo _)) then return false
        let some recPos := dv.all.foldlM (init := ({} : Std.HashMap Name Nat)) fun m g =>
          (Lean.Elab.Structural.eqnInfoExt.find? env g).map fun gsi =>
            (m.insert (Lean.Compiler.mkUnsafeRecName g) gsi.recArgPos).insert g gsi.recArgPos
          | return false
        if !(← Meta.lambdaTelescope uv.value fun xs body => if h : si.recArgPos < xs.size then
            let oS := ({} : Std.HashSet FVarId).insert xs[si.recArgPos].fvarId!
            checkStructDecrease env recPos oS {} #[] 2048 body else pure false) then return false
        let cConst := mkConst c (dv.levelParams.map Level.param)
        let checkEqThm (curEnv : Environment) (eqNm : Name) : MetaM Bool := do
          let some (.thmInfo tv) := curEnv.find? eqNm | return false
          if tv.levelParams != dv.levelParams then return false
          let some targetTy ← (Meta.forallTelescope tv.type fun xs eqBody => match eqBody.eq? with
            | some (_, lhs, _) => if lhs != mkAppN cConst xs then pure none else do
                some <$> Meta.mkForallFVars xs (← Meta.mkEq lhs (mkAppN uSubst xs))
            | none => pure none) | return false
          verifyProofInKEnv env curEnv trustedStd kEnv? tv.value targetTy
        if let some eqNm := findEqDefName? env c then if ← checkEqThm env eqNm then return true
        if let some eqNm ← Meta.getUnfoldEqnFor? (nonRec := false) c then
          return ← checkEqThm (← getEnv) eqNm
        return false
    return .ok ok catch e => return .error (toString e)
private def compileAndCheckOne (env cleanEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (dv : DefinitionVal) (c : Name) : IO (Except String Bool) := do
  let allDecls := normAllDecls c dv
  let recompDecls := allDecls.filter fun a => (isRecompilableDef env trustedStd initMods a).isSome
  let workEnv := (env.getModuleIdxFor? c).elim cleanEnv fun mIdx =>
    stripExtModAux Lean.Compiler.LCNF.baseExt (·.name) (stripExtModAux Lean.Compiler.LCNF.monoExt
      (·.name) (stripExtModAux Lean.Compiler.LCNF.impureSigExt (·.name) cleanEnv mIdx allDecls)
      mIdx allDecls) mIdx allDecls
  let runIn (e : Environment) (opts : Options) :
      IO (Option (Std.HashMap Name IR.Decl × Environment)) := do
    let ctx : Core.Context := { fileName := "<audit-ir>", fileMap := default, options := opts }
    let (ds?, st') ← (Core.CoreM.toIO (ctx := ctx) (s := { env := e })) <|
        withAtLeastMaxRecDepth 8192 do
      if !(← recompDecls.allM (shouldRecompileFdecl e ·)) then return none
      return some (← compileToIRDirect allDecls.toArray recompDecls)
    return ds?.map fun ds =>
      (ds.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d, st'.env)
  let checkMap (newMap : Std.HashMap Name IR.Decl) (e1 : Environment) (opts : Options) :
      IO Bool := do
    if !newMap.contains c then return false
    let mut irVis : Std.HashSet Name := {}
    for a in recompDecls do
      if !newMap.contains a then return false
      let some vs := irDeclTopEqVis env initMods newMap a | return false
      irVis := vs.fold (·.insert ·) irVis
    checkStoredLcnf env cleanEnv e1 trustedStd initMods newMap irVis recompDecls opts
  try
    let (ec, ru) := (Lean.Compiler.LCNF.compiler.extract_closed, Lean.Compiler.LCNF.compiler.reuse)
    let sm0 := Lean.Compiler.LCNF.compiler.small.set {} 0
    let noRu := recompDecls.all fun a => #[a, a ++ `_redArg].all fun r =>
      match IR.findEnvDecl env r with | some (.fdecl _ _ _ b _) => !irHasReuse b | _ => true
    let hasRu (m : Std.HashMap Name IR.Decl) := m.fold (init := false) fun b _ d =>
      b || match d with | .fdecl _ _ _ k _ => irHasReuse k | _ => false
    for opts in #[{}, ec.set {} false, sm0, ec.set sm0 false] do
      if let some (m, e) ← runIn workEnv opts then
        if ← checkMap m e opts then return .ok true
        if noRu && hasRu m then
          let o2 := ru.set opts false
          if let some (m2, e2) ← runIn workEnv o2 then
            if ← checkMap m2 e2 o2 then return .ok true
    return .ok false catch e => return .error (toString e)
@[noinline] private def verifyIRRecompileIO (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (kEnv? : Option Kernel.Environment)
    (irRoots : Array Name) (root : Name) (irVerified : Std.HashSet Name) :
    IO (Array String × Array Name) := do
  let mut (seen, todo, urTodo) : Std.HashSet Name × Array (Name × DefinitionVal) ×
      Array (Name × DefinitionVal × DefinitionVal) := (irVerified, #[], #[])
  for c in irRoots do
    if seen.contains c then continue
    let isStd := isTrustedStdlibMod trustedStd env c
    if !isStd then
      if let (some (.defnInfo dv), some (.defnInfo uv)) :=
          (env.find? c, env.find? (c ++ `_unsafe_rec)) then urTodo := urTodo.push (c, dv, uv)
    if let some dv := isRecompilableDef env trustedStd initMods c then
      seen := seen.insert c; todo := todo.push (c, dv)
    else if !isStd && (env.find? (c ++ `_unsafe_rec)).isSome then seen := seen.insert c
  if todo.isEmpty && urTodo.isEmpty then return (#[], #[])
  let cleanEnv ← if todo.isEmpty then pure env else getOrMkCleanCompileEnv env trustedStd initMods
  let runSlice (worker numW : Nat) : IO (Array String × Array Name × Std.HashSet Name) := do
    let mut (errs, added, urBad) : Array String × Array Name × Std.HashSet Name := (#[], #[], {})
    for j in [:urTodo.size] do
      if j % numW != worker then continue
      let (c, dv, uv) := urTodo[j]!
      match ← verifyUnsafeRecOne env trustedStd kEnv? c dv uv with
      | .ok true =>
        if (isRecompilableDef env trustedStd initMods c).isNone then added := added.push c
      | .ok false =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec mismatch for {c} (from {root})"
      | .error msg =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec check failed for {c}: {msg} (from {root})"
    for j in [:todo.size] do
      if j % numW != worker then continue
      let (c, dv) := todo[j]!
      match ← compileAndCheckOne env cleanEnv trustedStd initMods dv c with
      | .ok true => added := added.push c
      | .ok false => errs := errs.push s!"@[csimp] baked IR mismatch for {c} (from {root})"
      | .error msg =>
        errs := errs.push s!"@[csimp] baked IR recompilation failed for {c}: {msg} (from {root})"
    return (errs, added, urBad)
  let numW := min 4 (max todo.size urTodo.size)
  let (errs, added0, urBad) ← if numW <= 1 then runSlice 0 1 else do
    let tasks ← (Array.range numW).mapM fun w => IO.asTask (runSlice w numW)
    tasks.foldlM (init := (#[], #[], ({} : Std.HashSet Name))) fun (es, ad, ub) tk => do
      let (e1, a1, u1) ← IO.ofExcept tk.get; pure (es ++ e1, ad ++ a1, u1.fold (·.insert ·) ub)
  return (errs, added0.filter (!urBad.contains ·))
private partial def purityDfsGo (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (kernelVerified : Std.HashSet Name) (csimpMap : AuditCSimpMap) (isPriv : Bool) (root : Name)
    (vis : Std.HashSet Name) (acc : PurityStepAcc) : Std.HashSet Name × PurityStepAcc :=
  match acc.stk.back? with
  | none => (vis, acc)
  | some c =>
    let acc := { acc with stk := acc.stk.pop }
    if vis.contains c then
      purityDfsGo env trustedStd initMods kernelVerified csimpMap isPriv root vis acc
    else purityDfsGo env trustedStd initMods kernelVerified csimpMap isPriv root (vis.insert c)
      (checkPurityNode env trustedStd initMods kernelVerified csimpMap isPriv root c
        (vis.insert c) acc)
private def existsInClosure (env : Environment) (origC : Name)
    (p : Name → ConstantInfo → Bool) : Bool := Id.run do
  let mut (seen, stk) : Std.HashSet Name × Array Name := ({}, #[origC])
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop; if seen.contains b then continue
    seen := seen.insert b
    if let some ci := env.find? b then
      if p b ci then return true
      if let some v := ci.value? (allowOpaque := true) then
        stk := v.foldConsts stk fun d s => if seen.contains d then s else s.push d
      if let .defnInfo dv := ci then stk := pushUnvisitedList seen stk dv.all
  return false
private partial def scanIRFastGo (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (isPriv : Bool) (root origC : Name) (vis : Std.HashSet Name) (stk : Array Name)
    (irVis : Std.HashSet Name) (errs : Array String) : Std.HashSet Name × Array String :=
  match stk.back? with
  | none => (irVis, errs)
  | some f =>
    let stk := stk.pop
    if irVis.contains f then
      scanIRFastGo env trustedStd initMods isPriv root origC vis stk irVis errs
    else
      let irVis := irVis.insert f
      let isOkInit (cal : Name) : Bool := isInitModule initMods env cal &&
        (((isPanicLeaf cal || cal == ``mkPanicMessageWithDecl) &&
          existsInClosure env origC fun b _ => isPartialPanicSite trustedStd initMods env b) ||
          (!isImpureInitDecl cal && !isPanicLeaf cal &&
          (#[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
            ``Array.ugetBorrowed].contains cal || (cal == ``getObjTagNat && vis.any (· matches
              .str _ "ctorIdx" | .str _ "casesOn")) || (cal != ``unsafeCast && (getModuleName? env
            cal).any (fun m => isPureInitStubModule m || #[`Init.GetElem, `Init.WF, `Init.Coe,
              `Init.SizeOf, `Init.Classical].contains m) && (env.find? cal).any fun ci =>
            let (op, dS) := (isOpaqueDecl env cal ci, ci.isAxiom &&
              Lean.getOriginalConstKind? env cal == some .defn)
            !(ci matches .defnInfo { safety := .partial, .. }) && !ci.isUnsafe &&
              !(ci.isAxiom && !op && !dS) && (!op || isTrustedOpaque initMods env true cal ci) &&
              (!dS || (getModuleName? env cal).any isPureInitStubModule)))))
      let isOkIRCallee (cal : Name) : Bool := cal == origC || isOkInit cal || vis.contains cal ||
        (((isInitModule initMods env cal && !isImpureInitDecl cal) ||
          (cal matches .str _ "_impl" | .str _ "_override")) &&
          existsInClosure env origC fun b ci => (Lean.Compiler.getImplementedBy? env b).any fun imp
            => let sameSub := (Lean.privatePrefix? cal).isSome && env.getModuleIdxFor? cal ==
                env.getModuleIdxFor? imp && (Lean.privateToUserName cal).getPrefix == imp
              (isTrustedInitImplementedBy initMods env b imp ci && (imp == cal || (sameSub &&
                isInitModule initMods env cal && !isImpureInitDecl cal))) || (imp == cal &&
                (isGenuineCtorIdxImpl env b imp ci ||
                  isAllowedNonCtorImpl initMods env isPriv b imp ci)))
      let ownAt n := irOwnerOf env ((nameAfterLastAt n).getD n)
      let extMsg x := s!"@[csimp] baked IR extern {origC} -> {x} (from {root})"
      let (stk, errs) := match IR.findEnvDecl env f with
        | some (.fdecl _ _ _ body _) =>
          (collectIRCalls body).foldl (init := (stk, errs)) fun (s, es) cal =>
            if (env.find? cal).isSome then
              if !isOkIRCallee cal then (s, es.push
                s!"@[csimp] baked IR call {origC} -> {cal} outside kernel closure (from {root})")
              else (s, es)
            else
              let badA := match cal with
                | .str b "_redArg" => (env.find? b).isSome && !redArgOk env initMods b
                | .str (.str b "_redArg") "_boxed" =>
                  (env.find? b).isSome && !(irOwnedBy env b cal && redArgOk env initMods b)
                | .str b "_boxed" => (env.find? b).isSome && !irOwnedBy env b cal
                | _ => (nameAfterLastAt cal).isNone && let w := irOwnerOf env cal
                  isInitModule initMods env w && !isInitModule initMods env cal
              let es' := if badA then es.push
                s!"@[csimp] baked IR call {origC} -> {cal} forged aux ownership (from {root})"
                else es
              if !irVis.contains cal && !isInitModule initMods env cal then (s.push cal, es')
              else (s, es')
        | some (.extern _ _ _ e) =>
          if !(e matches { entries := [.opaque] }) &&
              (f != origC || (!Lean.isExtern env origC && !isInitModule initMods env origC)) then
            (stk, errs.push (extMsg f))
          else if f != origC && !isOkIRCallee (ownAt f) then
            (stk, errs.push s!"{extMsg f} outside kernel closure") else (stk, errs)
        | none => (stk, errs)
      scanIRFastGo env trustedStd initMods isPriv root origC vis stk irVis errs
private def commitKReplay (kCommit? : Option KReplayCommit) : IO Unit := do
  if let some (loadedStd, kEnv', kAdded, newSealed, workDecls, expanded) := kCommit? then
    checkedKEnvRef.set (some (loadedStd, kEnv'))
    if expanded then
      sealedKEnvRef.set newSealed; kernelVerifiedRef.set (kAdded.foldl (·.insert ·) {})
    else
      if !newSealed.isEmpty then sealedKEnvRef.modify (newSealed.fold (·.insert ·) ·)
      kernelVerifiedRef.modify (kAdded.foldl (·.insert ·) ·)
    replayedDeclsRef.modify fun m =>
      workDecls.fold (init := m) fun acc k v => if acc.contains k then acc else acc.insert k v
private def runReplayAndIRIO (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (nonStdDecls : Std.HashMap Name ConstantInfo) (irRoots : Array Name)
    (root : Name) (sealUnexposed allowCommit : Bool) (errs0 : Array String) (errsBefore : Nat) :
    IO (Array String) := do
  let mut (errs, kCommit?) := (errs0, none)
  if let some cyc := hasDeclCycle nonStdDecls then
    errs := errs.push s!"cyclic declaration {cyc} (from {root})"
  else if errs.size == errsBefore && !nonStdDecls.isEmpty then
    match ← replayNonStdDeclsIO env trustedStd nonStdDecls root sealUnexposed with
    | .ok kc => kCommit? := some kc | .error kErrs => errs := errs ++ kErrs
  if allowCommit && errs.size == errsBefore then commitKReplay kCommit?
  if errs.size == errsBefore && !irRoots.isEmpty then
    let kEnv? := kCommit?.map (·.2.1) <|> (← checkedKEnvRef.get).map (·.2)
    let (irErrs, added) ← verifyIRRecompileIO env trustedStd initMods kEnv? irRoots root
      (← irVerifiedRef.get)
    errs := errs ++ irErrs
    if allowCommit && !added.isEmpty then irVerifiedRef.modify fun s => added.foldl (·.insert ·) s
  return errs
private def scanIRRootsFast (env : Environment) (tS iM : Std.HashSet Name) (isPriv : Bool)
    (root : Name) (vis : Std.HashSet Name) (irRoots : Array Name) (errs : Array String) :=
  irRoots.foldl (init := errs) fun es origC =>
    let (rN, bN) := (origC ++ `_redArg, origC ++ `_boxed)
    let addF (es : Array String) n ok := if (IR.findEnvDecl env n).isSome && !ok then
      es.push s!"@[csimp] baked IR call {origC} -> {n} forged aux (from {root})" else es
    let es := addF (addF es rN (redArgOk env iM origC)) bN (irOwnedBy env origC bN)
    let seeds := #[origC, rN, bN].filter (fun n => n == origC || (IR.findEnvDecl env n).isSome)
    (scanIRFastGo env tS iM isPriv root origC vis seeds {} es).2
@[noinline] private def checkPurityIO (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (root : Name)
    (visited axClean : Std.HashSet Name) (errors : Array String) (sealUnexposed := false) :
    IO (Std.HashSet Name × Std.HashSet Name × Array String × Bool) := do
  let errsBefore := errors.size
  let initAcc : PurityStepAcc := ⟨#[root], #[], errors, false, {}, axClean, false⟩
  let (vis', acc) := purityDfsGo env trustedStd initMods (← kernelVerifiedRef.get) csimpMap
    isPriv root visited initAcc
  if allowDeferPriv && acc.needsPriv then return (visited, acc.axClean, errors, true)
  let errsFast := scanIRRootsFast env trustedStd initMods isPriv root vis' acc.irRoots acc.errs
  let errs ← runReplayAndIRIO env trustedStd initMods acc.nonStdDecls acc.irRoots root
    sealUnexposed (!acc.needsPriv && !acc.hasCsimpErr) errsFast errsBefore
  if errs.size == errsBefore && !acc.needsPriv && !acc.hasCsimpErr then
    return (vis', acc.axClean, errs, false) else return (visited, acc.axClean, errs, acc.needsPriv)
private def resolveAuditName (env : Environment) (modNm constNm : Name) : Option Name :=
  let (q, pp) := (modNm ++ constNm, (Name.mkSimple "_private" ++ modNm).num 0)
  (if modNm != Name.anonymous then #[q, constNm, pp ++ q, pp ++ constNm]
   else #[constNm, pp ++ constNm]).find? (env.find? · |>.isSome)
private inductive AuditTier | std3 | attestObs deriving BEq, Inhabited
private inductive ObsKind | native | interp
private def tier0ExactRoots : Array String := #[
  "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0", "LeanQbeBedrock2", "LeanQbeXed",
  "LeanQbeTest", "LeanQbeBootstrap0Test", "Claims", "Kraken", "KrakenAArch64", "KrakenRISCV",
  "KrakenRunnerX64", "KrakenRunnerAArch64", "KrakenRunnerRISCV", "Att2Intel", "Bedrock2C","scripts"]
private def isTier0Module (mod : Name) : Bool := match mod.getRoot with
  | .str .anonymous rawRoot =>
    let s1 := if rawRoot.startsWith "«" then (rawRoot.drop 1).toString else rawRoot
    let r := if s1.endsWith "»" then (s1.dropEnd 1).toString else s1
    tier0ExactRoots.contains r || r.startsWith "LeanQbeClaims" || r.startsWith "Main"
  | _ => false
private def privModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with | some (.num p 0) => go p | _ => none
where go : Name → Option Name
  | .str p s => if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
  | _ => none
private def isObsDigitsSuffix (rest : String) : Bool :=
  if rest.isEmpty then true else if !rest.startsWith "_" then false
  else let segs := (rest.drop 1).toString.splitOn "_"
    !segs.isEmpty && segs.all fun seg => !seg.isEmpty && seg.all Char.isDigit
private def classifyObsAxiomName? (ax : Name) : Option ObsKind :=
  if (ax.toString.splitOn "_native_obs_unpinned").length > 1 then none
  else match ax with
    | .str _ leaf =>
      if leaf.startsWith "_native_obs" &&
          isObsDigitsSuffix (leaf.drop "_native_obs".length).toString then some .native
      else if leaf.startsWith "_interp_obs" &&
          isObsDigitsSuffix (leaf.drop "_interp_obs".length).toString then some .interp
      else none
    | _ => none
private def isPinnedNativeByteSem (env : Environment) (pinE : Expr) : Bool :=
  match pinE.consumeMData with
  | .const p [] =>
    (p == `LeanQbe.T.Amd64.Native.byteSem &&
      getModuleName? env p == some `LeanQbe.T.Amd64.Native.ByteSem) ||
    (p == `LeanQbe.T.Arm64.Native.byteSem &&
      getModuleName? env p == some `LeanQbe.T.Arm64.Native.ByteSem)
  | _ => false
private def pushModUnique (mods : Array Name) (m : Name) : Array Name :=
  if m == Name.anonymous || mods.contains m then mods else mods.push m
private partial def scanObsTypeClosureGo (qEnv : Environment) (initMods : Std.HashSet Name)
    (stk : Array Name) (seen : Std.HashSet Name) (extraMods missing : Array Name) :
    Array Name × Array Name :=
  match stk.back? with
  | none => (extraMods, missing)
  | some c =>
    let stk := stk.pop
    if seen.contains c then scanObsTypeClosureGo qEnv initMods stk seen extraMods missing
    else
      let seen := seen.insert c
      match qEnv.find? c with
      | none => scanObsTypeClosureGo qEnv initMods stk seen
          ((privModOf? c).elim extraMods (pushModUnique extraMods))
          (if missing.contains c then missing else missing.push c)
      | some ci =>
        let ok := Lean.getOriginalConstKind? qEnv c
        let extraMods := if ci.isAxiom && (ok == some .defn || ok == some .thm) then
            let initOk := !isImpureInitDecl c && ((ok == some .thm &&
              isInitModule initMods qEnv c) || (getModuleName? qEnv c).any fun m =>
                initMods.contains m && isPureInitStubModule m)
            if !initOk && !isInitModule initMods qEnv c then
              (getModuleName? qEnv c).elim extraMods (pushModUnique extraMods)
            else extraMods
          else extraMods
        let s1 := pushUsedConsts seen stk ci.type
        scanObsTypeClosureGo qEnv initMods
          ((ci.value? (allowOpaque := true)).elim s1 (pushUsedConsts seen s1))
          seen extraMods missing
private def isKernelStringLit (qEnv : Environment) (fnE : Expr) : Bool :=
  match fnE.consumeMData with
  | .lit (.strVal _) => true
  | e => match Kernel.whnf qEnv {} e with
    | .ok v => (v.consumeMData matches .lit (.strVal _)) | .error _ => false
private structure ObsVerifyState where
  (vis verifiedVis axClean obsNative obsInterp : Std.HashSet Name := {})
  (pendingRoots extraMods pendingIrRoots : Array Name := #[])
  (pendingNonStd : Std.HashMap Name ConstantInfo := {}) (errs : Array String := #[])
  (needsPriv : Bool := false) (verifiedObs : Std.HashMap Name ObsKind := {})
private def recordObsKind (st : ObsVerifyState) (ax : Name) : ObsKind → ObsVerifyState
  | .native => { st with verifiedObs := st.verifiedObs.insert ax .native,
                         obsNative := st.obsNative.insert ax }
  | .interp => { st with verifiedObs := st.verifiedObs.insert ax .interp,
                         obsInterp := st.obsInterp.insert ax }
private def isTier0ObsAxiom (qEnv : Environment) (ax : Name) : Bool :=
  let u := Lean.privateToUserName ax
  isTier0Module ax || (privModOf? ax).any isTier0Module ||
    (getModuleName? qEnv ax).any isTier0Module ||
    (u.getPrefix.getPrefix != Name.anonymous && isTier0Module u)
private def checkObsProp (qEnv : Environment) (ty : Expr) : Bool :=
  match Kernel.check qEnv {} ty with
  | .ok (.sort .zero) => true
  | .ok kty => ((Kernel.whnf qEnv {} kty) matches .ok (.sort .zero)) | .error _ => false
private def checkObsShape (qEnv : Environment) (obsKind : ObsKind) (ax thmLabel : String)
    (ty : Expr) : Option (Bool × String) :=
  let tyClean := ty.consumeMData
  let (head, args) := (tyClean.getAppFn.consumeMData, tyClean.getAppArgs)
  match obsKind with
  | .native =>
    let cr := `LeanQbe.T.Native.CodeImage.Returns
    if head != .const cr [] || getModuleName? qEnv cr != some `LeanQbe.T.Native.Spec ||
        args.size != 6 then some (false,
      s!"forged/malformed _native_obs type in {ax}: expected CodeImage.Returns (from {thmLabel})")
    else if !isPinnedNativeByteSem qEnv args[1]! then
      some (false, s!"unpinned or spoofed byteSem in {ax} (from {thmLabel})")
    else if !isKernelStringLit qEnv args[2]! then
      some (true, s!"non-literal entry symbol in _native_obs {ax} (from {thmLabel})")
    else none
  | .interp =>
    let eqHeadOk := match head with | .const ``Eq [u] => u.normalize == Level.one | _ => false
    if !eqHeadOk || args.size != 3 then some (false,
      s!"forged/malformed _interp_obs type in {ax}: expected Eq at Level 1 (from {thmLabel})")
    else
      let (eqTyE, lhsE, rhsE) :=
        (args[0]!.consumeMData, args[1]!.consumeMData, args[2]!.consumeMData)
      let (lhsHead, lhsArgs) := (lhsE.getAppFn.consumeMData, lhsE.getAppArgs)
      let (rhsHead, rhsArgs) := (rhsE.getAppFn.consumeMData, rhsE.getAppArgs)
      let (icr, icrOk, ifnr, vmM, cdM) := (`LeanQbe.T.Native.InterpCallResult,
        `LeanQbe.T.Native.InterpCallResult.ok, `LeanQbe.T.Native.interpFlatNatResult,
        `LeanQbe.T.Native.InterpVM, `LeanQbe.T.Native.InterpCodec)
      let ok := eqTyE == .const icr [] && getModuleName? qEnv icr == some vmM &&
        lhsHead == .const ifnr [] && getModuleName? qEnv ifnr == some cdM && lhsArgs.size == 5 &&
        rhsHead == .const icrOk [] && getModuleName? qEnv icrOk == some vmM && rhsArgs.size == 1
      if !ok then some (false, s!"forged/malformed _interp_obs equation in {ax} (from {thmLabel})")
      else if !isKernelStringLit qEnv lhsArgs[1]! then
        some (true, s!"non-literal entry symbol in _interp_obs {ax} (from {thmLabel})")
      else none
private def tagObsErrs (ax : Name) (thmLabel : String) (errs : Array String) (i : Nat)
    (out : Array String) : Array String :=
  if h : i < errs.size then tagObsErrs ax thmLabel errs (i + 1)
    (out.push s!"observation axiom {ax} type impurity: {errs[i]} (from {thmLabel})") else out
termination_by errs.size - i
private def verifyAttestObsAxiomType (qEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv hasNewMod : Bool) (obsKind : ObsKind)
    (thmLabel : String) (ax : Name) (typeRoots : Array Name) (st0 st : ObsVerifyState) :
    IO ObsVerifyState := do
  let errsBefore := st.errs.size
  let stAfter ← typeRoots.foldlM (init := st) fun acc c => do
    let (axC1, nonStd3, unresolved) := collectAxiomsCached qEnv acc.axClean c
    let errs1 := nonStd3.foldl (init := acc.errs) fun es cax => es.push
      s!"observation axiom {ax} type depends on non-std3 axiom {cax} via {c} (from {thmLabel})"
    let errs1 := unresolved.foldl (init := errs1) fun es u => es.push
      s!"observation axiom {ax} type depends on unresolved constant {u} via {c} (from {thmLabel})"
    let (vVis', axC2, errs', np) ← checkPurityIO qEnv trustedStd initMods csimpMap
      isPriv allowDeferPriv c acc.verifiedVis axC1 errs1 false
    pure { acc with
      vis := vVis'.fold (·.insert ·) acc.vis, verifiedVis := vVis', axClean := axC2,
      errs := tagObsErrs ax thmLabel errs' errs1.size errs1, needsPriv := acc.needsPriv || np }
  if allowDeferPriv && (stAfter.needsPriv || hasNewMod) && !isPriv then
    return { stAfter with errs := st0.errs, needsPriv := true }
  else if stAfter.errs.size == errsBefore && !stAfter.needsPriv then
    return recordObsKind stAfter ax obsKind
  else return stAfter
@[noinline] private def verifyAttestObsAxiom (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (csimpMap : AuditCSimpMap)
    (isPriv allowDeferPriv : Bool) (thmLabel : String) (ax : Name) (st0 : ObsVerifyState) :
    IO ObsVerifyState := do
  if let some prevKind := st0.verifiedObs[ax]? then return recordObsKind st0 ax prevKind
  let fail (s : ObsVerifyState) (m : String) := { s with errs := s.errs.push m }
  let some obsKind := classifyObsAxiomName? ax
    | return fail st0 s!"disallowed axiom {ax} (from {thmLabel})"
  let qEnv := env.setExporting false
  if isTier0ObsAxiom qEnv ax then
    return fail st0
      s!"Tier-0 observation axiom {ax} is forbidden in Tier-1 attest_obs audit (from {thmLabel})"
  let some ci := qEnv.find? ax | do
    let em := (privModOf? ax).elim st0.extraMods (pushModUnique st0.extraMods)
    let st := { st0 with extraMods := em }
    if allowDeferPriv then return { st with needsPriv := true }
    return fail st s!"unresolvable observation axiom {ax} (from {thmLabel})"
  let (ok, ty) := (Lean.getOriginalConstKind? qEnv ax, ci.type)
  if !ci.isAxiom || isOpaqueDecl qEnv ax ci || ok == some .defn || ok == some .thm ||
      ci.isUnsafe || Lean.isMarkedMeta qEnv ax || !ci.levelParams.isEmpty then
    return fail st0 s!"invalid observation axiom declaration {ax} (from {thmLabel})"
  if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
    return fail st0 s!"non-closed observation axiom type in {ax} (from {thmLabel})"
  let typeRoots := ty.getUsedConstants
  let (discMods, missingConsts) := scanObsTypeClosureGo qEnv initMods typeRoots {} #[] #[]
  let (extraMods, hasNewMod) := discMods.foldl (init := (st0.extraMods, false)) fun (ms, a) m =>
    if ms.contains m then (ms, a) else (pushModUnique ms m, true)
  let st := { st0 with extraMods }
  if !missingConsts.isEmpty then
    if allowDeferPriv && (!isPriv || hasNewMod) then return { st with needsPriv := true }
    let errs := missingConsts.foldl (init := st.errs) fun es mc =>
      es.push s!"observation axiom {ax} references unresolvable constant {mc} (from {thmLabel})"
    return { st with errs }
  if !checkObsProp qEnv ty then
    if allowDeferPriv && (!isPriv || hasNewMod) then return { st with needsPriv := true }
    return fail st s!"kernel Prop check failed on observation axiom {ax} (from {thmLabel})"
  match checkObsShape qEnv obsKind ax.toString thmLabel ty with
  | some (defer, msg) =>
    if defer && allowDeferPriv && (!isPriv || hasNewMod) then return { st with needsPriv := true }
    return fail st msg
  | none =>
    verifyAttestObsAxiomType qEnv trustedStd initMods csimpMap isPriv allowDeferPriv
      hasNewMod obsKind thmLabel ax typeRoots st0 st
private structure AuditPassResult where
  (checked visSize obsNativeCount obsInterpCount : Nat) (errs : Array String)
  (missing needsPriv : Bool) (extraMods : Array Name)
private def auditResolvedConst (qEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (tier : AuditTier)
    (thmLabel : String) (resolvedNm : Name) (st0 : ObsVerifyState) : IO ObsVerifyState := do
  let (axC1, nonStd3, unresolved) := collectAxiomsCached qEnv st0.axClean resolvedNm
  let st1 ← nonStd3.foldlM (init := { st0 with axClean := axC1 }) fun st ax => match tier with
    | .std3 => pure { st with errs := st.errs.push s!"disallowed axiom {ax} (from {thmLabel})" }
    | .attestObs =>
      verifyAttestObsAxiom qEnv trustedStd initMods csimpMap isPriv allowDeferPriv thmLabel ax st
  let st1 := unresolved.foldl (init := st1) fun st u =>
    { st with errs := st.errs.push s!"unresolved constant {u} in axiom closure (from {thmLabel})" }
  let (kVerified, errsBefore) := (← kernelVerifiedRef.get, st1.errs.size)
  let initAcc : PurityStepAcc := ⟨#[resolvedNm], #[], st1.errs, false, {}, st1.axClean, false⟩
  let (vis', acc) := purityDfsGo qEnv trustedStd initMods kVerified csimpMap isPriv resolvedNm
    st1.vis initAcc
  if allowDeferPriv && acc.needsPriv then
    return { st1 with axClean := acc.axClean, needsPriv := true }
  let errsFast := scanIRRootsFast qEnv trustedStd initMods isPriv resolvedNm vis' acc.irRoots
    acc.errs
  if errsFast.size == errsBefore && !acc.needsPriv && !acc.hasCsimpErr then
    let pendingNonStd := acc.nonStdDecls.fold (init := st1.pendingNonStd) fun m k v =>
      if m.contains k then m else m.insert k v
    return { st1 with
      vis := vis', axClean := acc.axClean, errs := errsFast, pendingNonStd,
      pendingRoots := st1.pendingRoots.push resolvedNm,
      pendingIrRoots := st1.pendingIrRoots ++ acc.irRoots }
  else return { st1 with
    axClean := acc.axClean, errs := errsFast, needsPriv := st1.needsPriv || acc.needsPriv }
private def flushPendingReplayAndIR (qEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (st : ObsVerifyState) :
    IO ObsVerifyState := do
  if st.pendingRoots.isEmpty || (allowDeferPriv && st.needsPriv) then return st
  let batchErrs ← runReplayAndIRIO qEnv trustedStd initMods st.pendingNonStd st.pendingIrRoots
    st.pendingRoots[0]! true true #[] 0
  let clr (s : ObsVerifyState) :=
    { s with pendingRoots := #[], pendingNonStd := {}, pendingIrRoots := #[] }
  if batchErrs.isEmpty then return clr { st with verifiedVis := st.vis }
  if st.pendingRoots.size == 1 then
    return clr { st with vis := st.verifiedVis, errs := st.errs ++ batchErrs }
  let errsBeforeFb := st.errs.size
  let mut (vCur, axCur, errsCur, npCur) := (st.verifiedVis, st.axClean, st.errs, st.needsPriv)
  for r in st.pendingRoots do
    let (v', ax', es', np) ← checkPurityIO qEnv trustedStd initMods csimpMap
      isPriv allowDeferPriv r vCur axCur errsCur false
    vCur := v'; axCur := ax'; errsCur := es'; npCur := npCur || np
  if errsCur.size == errsBeforeFb then errsCur := errsCur ++ batchErrs
  return clr { st with
    vis := vCur, verifiedVis := vCur, axClean := axCur, errs := errsCur, needsPriv := npCur }
@[noinline] private def runAuditEntries (env : Environment) (isPriv allowDeferPriv : Bool)
    (grp : String) (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool)
    (extraModsInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let trustedStd ← collectTrustedStdlibMods qEnv
  let (initMods, csimpMap) := (collectInitModules qEnv trustedStd, collectAllCSimp qEnv)
  let mut (st, checked, missing) : ObsVerifyState × Nat × Bool :=
    ({ extraMods := extraModsInit }, 0, false)
  for (modNm, nm) in entries do
    if tier == .attestObs && isTier0Module modNm then
      let m := s!"Tier-0 module '{modNm}' is forbidden in Tier-1 attest_obs audit (theorem {nm})"
      st := { st with errs := st.errs.push m }; continue
    match resolveAuditName qEnv modNm nm with
    | none => IO.eprintln s!"FAIL [{grp}] missing constant: {nm}"; missing := true
    | some resolvedNm =>
      if printFp then IO.println (sigFingerprintLine qEnv modNm resolvedNm)
      if tier == .attestObs &&
          (isTier0Module resolvedNm || (getModuleName? qEnv resolvedNm).any isTier0Module) then
        st := { st with errs := st.errs.push (
          s!"Tier-0 declaration '{resolvedNm}' is forbidden in Tier-1 attest_obs audit") }
      else st ← (auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDeferPriv
        tier nm.toString resolvedNm st)
      checked := checked + 1
  st ← flushPendingReplayAndIR qEnv trustedStd initMods csimpMap isPriv allowDeferPriv st
  return { checked, errs := st.errs, visSize := st.vis.size, obsNativeCount := st.obsNative.size,
           obsInterpCount := st.obsInterp.size, missing, needsPriv := st.needsPriv,
           extraMods := st.extraMods }
private def buildPrivImports (baseMods extraMods : Array Name) (useImportAll : Bool) :
    Array Import :=
  let push (acc : Std.HashSet Name × Array Import) (impAll : Bool) (mods : Array Name) :=
    mods.foldl (init := acc) fun (s, o) m =>
      if s.contains m then (s, o) else (s.insert m, o.push { module := m, importAll := impAll })
  (push (push ({}, #[]) useImportAll baseMods) true extraMods).2
private partial def runWithPrivRetryGo (mods : Array Name)
    (step : Environment → Bool → Bool → Array Name → IO AuditPassResult)
    (loadedExtra : Array Name) (round : Nat) (useImportAll : Bool) : IO AuditPassResult := do
  unsafe enableInitializersExecution
  let (res, nextExtra?) ← do
    let env ← importModules (buildPrivImports mods loadedExtra useImportAll) {}
      (trustLevel := 0) (loadExts := true) (level := .private)
    let res ← step env (round < 2) (round == 0) loadedExtra
    if res.needsPriv && round < 2 then
      clearGlobalAuditCaches
      if res.extraMods.any (!loadedExtra.contains ·) then pure (res, some res.extraMods)
      else pure (← step env false false loadedExtra, none)
    else pure (res, none)
  match nextExtra? with
  | some newExtra => runWithPrivRetryGo mods step newExtra (round + 1) true | none => return res
private def runWithPrivRetry (mods : Array Name) (useAll : Bool)
    (step : Environment → Bool → Bool → Array Name → IO AuditPassResult) :=
  runWithPrivRetryGo mods step #[] 0 useAll
private def checkTier0NamespaceGuard (grp : String) (tier : AuditTier)
    (entries : Array (Name × Name)) : IO Bool := do
  if tier != .attestObs then return false
  let mut bad := false
  for (modNm, nm) in entries do if isTier0Module modNm then
    IO.eprintln (s!"FAIL [{grp}] Tier-0 module '{modNm}' is forbidden in Tier-1 " ++
      s!"attest_obs group (entry {nm})"); bad := true
  return bad
private def printTier0Fail (grp : String) : IO (Nat × Bool) := do
  IO.println
    s!"audit_axioms [{grp}]: 0 theorems checked (obs_native=0, obs_interp=0, visited=0, bad=1)"
  return (0, true)
private def auditEnv (grp : String) (tier : AuditTier) (mods : Array Name)
    (entries : Array (Name × Name)) (printFp : Bool := false) : IO (Nat × Bool) := do
  if ← checkTier0NamespaceGuard grp tier entries then return ← printTier0Fail grp
  let res ← runWithPrivRetry mods (tier == .attestObs) fun env allowDefer isFirst extra =>
    runAuditEntries env true allowDefer grp tier entries (printFp && isFirst) extra
  clearGlobalAuditCaches; let mut failed := res.missing
  for e in res.errs do IO.eprintln s!"FAIL [{grp}] {e}"; failed := true
  let msg := s!"audit_axioms [{grp}]: {res.checked} theorems checked"
  match tier with
  | .std3 => IO.println s!"{msg} (visited={res.visSize}, bad={res.errs.size})"
  | .attestObs => IO.println (s!"{msg} (obs_native={res.obsNativeCount}, " ++
      s!"obs_interp={res.obsInterpCount}, visited={res.visSize}, bad={res.errs.size})")
  return (res.checked, failed)
private def parseTotalFromOutput (out : String) : Nat :=
  (out.splitOn "\n").foldl (init := 0) fun acc ln => if ln.startsWith "audit_axioms: TOTAL " then
    (((ln.drop 20).toString.splitOn " ").head? >>= String.toNat?).getD acc else acc
private def retryPerModuleSubproc (grp : String) (mods : Array Name)
    (mkArgs : Name → Array String) (err : IO.Error) : IO (Nat × Bool) := do
  if mods.size <= 1 then IO.eprintln s!"FAIL [{grp}] importModules failed: {err}"; return (0, true)
  IO.println s!"NOTE [{grp}]: batch import failed ({err}); retrying per-module"
  let exe ← IO.appPath; let mut (total, anyFail) := (0, false)
  for m in mods do
    let res ← IO.Process.output { cmd := exe.toString, args := mkArgs m }
    if !res.stdout.isEmpty then IO.print res.stdout
    if !res.stderr.isEmpty then IO.eprint res.stderr
    total := total + parseTotalFromOutput res.stdout; if res.exitCode != 0 then anyFail := true
  return (total, anyFail)
private def auditGroup (manifestPath : String) (allowAttestObs : Bool) (grp : String)
    (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool := false) :
    IO (Nat × Bool) := do
  if entries.isEmpty then return (0, false)
  if ← checkTier0NamespaceGuard grp tier entries then return ← printTier0Fail grp
  let mods := (entries.foldl (init := (({} : Std.HashSet Name), (#[] : Array Name)))
    fun (s, a) (m, _) => if s.contains m then (s, a) else (s.insert m, a.push m)).2
  try auditEnv grp tier mods entries printFp catch e =>
    let pfx : Array String := if allowAttestObs then #["--allow-attest-obs"] else #[]
    let flg := if printFp then "--module-fp" else "--module"
    retryPerModuleSubproc grp mods (fun m => pfx ++ #[flg, grp, m.toString, manifestPath]) e
private structure ManifestGroup where
  (name : String) (tier : AuditTier) (entries : Array (Name × Name)) deriving Inhabited
private def parseGroupHeaderTier (lineNo : Nat) (grp : String) (tag? : Option String) (obs : Bool) :
    Except String AuditTier := match tag? with
  | none => .ok (if obs then .attestObs else .std3) | some "STD3" | some "TIER0_STD3" => .ok .std3
  | some "TIER1_ATTEST_OBS" => if obs then .ok .attestObs else
      .error s!"line {lineNo}: GROUP '{grp}' requests TIER1_ATTEST_OBS without --allow-attest-obs"
  | some other => .error s!"line {lineNo}: GROUP '{grp}' has unknown tier tag '{other}'"
private def parseManifest (content : String) (allowAttestObs : Bool) :
    Except String (Array ManifestGroup) := Id.run do
  let mut (groups, curName, curEntries, lineNo) :
      Array ManifestGroup × Option String × Array (Name × Name) × Nat := (#[], none, #[], 0)
  let mut curTier : AuditTier := if allowAttestObs then .attestObs else .std3
  for raw in content.splitOn "\n" do
    lineNo := lineNo + 1; let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let parts := (line.splitOn " ").filter (!·.isEmpty)
    if parts[0]? == some "GROUP" then
      if let some g := curName then groups := groups.push ⟨g, curTier, curEntries⟩
      if parts.length < 2 then return .error s!"line {lineNo}: GROUP missing name"
      if parts.length > 3 then return .error s!"line {lineNo}: malformed GROUP header `{line}`"
      match parseGroupHeaderTier lineNo parts[1]! parts[2]? allowAttestObs with
      | .ok tier => curName := some parts[1]!; curTier := tier; curEntries := #[]
      | .error e => return .error e
    else
      if parts.length != 2 then return .error s!"line {lineNo}: malformed entry `{line}`"
      if curName.isNone then return .error s!"line {lineNo}: entry before GROUP header"
      curEntries := curEntries.push (parseName parts[0]!, parseName parts[1]!)
  if let some g := curName then groups := groups.push ⟨g, curTier, curEntries⟩
  return .ok groups
private def runArgBatchesParallel (argBatches : Array (Array String)) (maxJobs : Nat) :
    IO (Nat × Bool) := do
  let exe ← IO.appPath; let mut (total, failed, idx) := (0, false, 0)
  let cs : IO.Process.StdioConfig := { stdin := .null, stdout := .piped, stderr := .piped }
  while idx < argBatches.size do
    let endIdx := min argBatches.size (idx + maxJobs)
    let mut children : Array (IO.Process.Child cs) := #[]
    for j in [idx:endIdx] do children := children.push (← IO.Process.spawn
      { toStdioConfig := cs, cmd := exe.toString, args := argBatches[j]! })
    for child in children do
      let (errTask, stdout) := (← IO.asTask child.stderr.readToEnd, ← child.stdout.readToEnd)
      let (stderr, rc) := (← IO.ofExcept errTask.get, ← child.wait)
      if !stdout.isEmpty then for ln in stdout.splitOn "\n" do
        if !ln.isEmpty && !ln.startsWith "audit_axioms: TOTAL " then IO.println ln
      if !stderr.isEmpty then IO.eprint stderr
      total := total + parseTotalFromOutput stdout; if rc != 0 then failed := true
    idx := endIdx
  return (total, failed)
private def runGroupsParallel (p : String) (obs : Bool) (gs : Array ManifestGroup) (fp := false) :=
  let pfx : Array String := if obs then #["--allow-attest-obs"] else #[]
  runArgBatchesParallel (gs.map fun g => pfx++ #[if fp then "--group-fp" else "--group",g.name,p]) 6
private structure ClaimSpec where
  (id status arch fileStr axiomsKind : String) (fileMod mod : Name)
  (theorems : Array Name) (forbidHyps : Array String) (genericCompiler : Bool)
private def inferClaimArch (s : String) : String :=
  if (s.splitOn "Arm64").length > 1 || (s.splitOn "AArch64").length > 1 then "arm64"
  else if #["X64", "Amd64", "Bootstrap0"].any fun k => (s.splitOn k).length > 1 then "x64"
  else "generic"
private def getOptJson {α} [FromJson α] (j : Json) (k : String) (d : α) :=
  (j.getObjValAs? α k).toOption.getD d
private def normalizeRelPath (raw : String) : Option String :=
  let s := String.intercalate "/" (raw.trimAscii.toString.splitOn "\\")
  if s.isEmpty || s.startsWith "/" then none else
    ((s.splitOn "/").foldlM (init := (#[] : Array String)) fun stk seg =>
      if seg.isEmpty || seg == "." then some stk
      else if seg == ".." then if stk.isEmpty then none else some stk.pop
      else some (stk.push seg)).bind fun stk =>
      if stk.isEmpty then none else some (String.intercalate "/" stk.toList)
private def deriveModuleFromFile (f : String) :=
  if f.endsWith ".lean" then String.intercalate "." ((f.dropEnd 5).toString.splitOn "/") else ""
private def isCoreOrTier0Mod (m : Name) :=
  m == .anonymous || isTier0Module m || #[`Init, `Std, `Lean].contains m.getRoot
private def validModulesForClaimFile (rawFile : String) : Array Name := Id.run do
  let some norm := normalizeRelPath rawFile | return #[]
  if !norm.endsWith ".lean" then return #[]
  let direct := parseName (deriveModuleFromFile norm)
  if direct == Name.anonymous then return #[] else if isTier0Module direct then return #[direct]
  let mut out : Array Name := #[direct]
  let pushSafe (arr : Array Name) (subPath : String) : Array Name :=
    let cand := parseName (deriveModuleFromFile subPath)
    if isCoreOrTier0Mod cand || arr.contains cand then arr else arr.push cand
  for pfx in #["native/","attest/","bv_decide_qbe/","sundance_tactic/","tier1/",
      "bench/grind_checkers/"] do if norm.startsWith pfx then
    let sub := (norm.drop pfx.length).toString; out := pushSafe out sub
    for sd in #["Test/", "field/"] do if sub.startsWith sd then
      out := pushSafe out (sub.drop sd.length).toString
    return out
  if norm.startsWith "examples/" then
    let parts := norm.splitOn "/"
    if parts.length >= 3 then
      out := pushSafe out (String.intercalate "/" (parts.drop 2))
      if parts[1]? == some "_common" && parts.length >= 5 && parts[2]? == some "host" then
        out := pushSafe out (String.intercalate "/" (parts.drop 4))
  return out
private def getOptTrimStrField (item : Json) (id field dflt : String) : Except String String :=
  match item.getObjVal? field with
  | .error _ => .ok dflt | .ok (.str s) => .ok s.trimAscii.toString
  | .ok v => .error s!"claim '{id}': '{field}' must be a string, got {v.compress}"
private def parseClaimSpec (item : Json) : Except String ClaimSpec := do
  let (id, status) := (getOptJson item "id" "<unknown>", getOptJson item "status" "")
  let (fileStr, rawModStr) :=
    (← getOptTrimStrField item id "file" "", ← getOptTrimStrField item id "module" "")
  let dMod := deriveModuleFromFile ((normalizeRelPath fileStr).getD fileStr)
  let modStr := if rawModStr.isEmpty then dMod else rawModStr; let aR := getOptJson item "arch" ""
  let arch := if #["x64", "arm64", "generic"].contains aR then aR
    else if aR == "core" then "generic" else inferClaimArch modStr
  let axiomsKind ← getOptTrimStrField item id "axioms" "std3"
  return { id, status, arch, fileStr, fileMod := parseName dMod, mod := parseName modStr,
           theorems := (getOptJson item "theorems" (#[] : Array String)).map parseName,
           forbidHyps := getOptJson item "forbid_hypotheses" #["ModuleOk"],
           axiomsKind, genericCompiler := getOptJson item "generic_compiler_theorem" false }
private def parseClaimsJson (content : String) : Except String (Array ClaimSpec) := do
  ((← Json.parse content).getObjVal? "claims" >>= Json.getArr?) >>= (·.mapM parseClaimSpec)
private def constMatchesPattern (c : Name) (pat : String) : Bool :=
  let s := c.toString; s == pat || s.endsWith ("." ++ pat)
private def collectBinderConsts (ty : Expr) : MetaM (Array Name) :=
  Meta.forallTelescopeReducing ty fun fvars _ => do
    let mut (seen, out) : Std.HashSet Name × Array Name := ({}, #[])
    for fv in fvars do
      let bty := (← fv.fvarId!.getDecl).type
      for e in #[bty, ← Meta.withTransparency .reducible (Meta.whnf bty), ← Meta.whnf bty] do
        for c in e.getUsedConstants do
          if !seen.contains c then seen := seen.insert c; out := out.push c
    return out
private def checkClaimBinders (env : Environment) (claim : ClaimSpec) (resolvedNm : Name) :
    IO (Array String) := do
  let some ci := env.find? resolvedNm | return #[s!"missing constant {resolvedNm}"]
  let (binderConsts, _) ← (Core.CoreM.toIO (ctx :=
    { fileName := "<audit-binders>", fileMap := default }) (s := { env })) <|
    Meta.MetaM.run' <| collectBinderConsts ci.type
  let mut errs : Array String := #[]
  if claim.status == "landed" then
    let (hasP, pfx) := (fun p => binderConsts.any (constMatchesPattern · p),
      s!"claim '{claim.id}' ({resolvedNm}): landed ")
    for fh in claim.forbidHyps do if hasP fh then
      errs := errs.push s!"{pfx}theorem carries forbidden binder '{fh}'"
    if !claim.genericCompiler then
      for fh in #["ModuleOk","PModuleOk","HModuleOk","LinkedCert","LinkedCertScc","XedDb.Wf"] do
        if hasP fh then errs := errs.push s!"{pfx}non-generic theorem carries '{fh}'"
      if (hasP "Fn.Wf" || hasP "Func.Wf" || hasP "Module.namesNodup" || hasP "Fn.callsOk") &&
          (hasP "Func.wp" || hasP "Module.checkAcyclic") then
        errs := errs.push s!"{pfx}theorem carries unfolded ModuleOk"
  return errs
private def validateClaimSpec (c : ClaimSpec) : Array String := Id.run do
  let mut errs : Array String := #[]
  if c.mod == Name.anonymous then errs := errs.push s!"claim '{c.id}': missing module"
  if c.axiomsKind == "std3" then pure ()
  else if c.axiomsKind == "attest_obs" then
    if isTier0Module c.mod || isTier0Module c.fileMod then
      let b := if isTier0Module c.mod then c.mod else c.fileMod
      errs := errs.push
        s!"claim '{c.id}' ({b}): axioms='attest_obs' is forbidden on Tier-0 module '{b}'"
  else errs := errs.push (s!"claim '{c.id}' ({c.mod}): invalid axioms kind " ++
    s!"'{c.axiomsKind}' (expected 'std3' or 'attest_obs')")
  if !c.fileStr.isEmpty then
    let vMods := validModulesForClaimFile c.fileStr
    if vMods.isEmpty then errs := errs.push s!"claim '{c.id}': invalid 'file' path '{c.fileStr}'"
    else if c.mod != Name.anonymous && !vMods.contains c.mod then
      errs := errs.push s!"claim '{c.id}': module '{c.mod}' does not match file '{c.fileStr}'"
  return errs
private def bindersSummaryLabel (cs : Array ClaimSpec) : String :=
  if cs.any (·.axiomsKind == "attest_obs") then "binders + std3/attest_obs" else "binders + std3"
@[noinline] private def runClaimsPass (groupClaims : Array ClaimSpec) (env : Environment)
    (isPriv allowDefer emitFp : Bool) (extraInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let trustedStd ← collectTrustedStdlibMods qEnv
  let (initMods, csimpMap) := (collectInitModules qEnv trustedStd, collectAllCSimp qEnv)
  let mut (st, checked) : ObsVerifyState × Nat := ({ extraMods := extraInit }, 0)
  for c in groupClaims do
    st := { st with errs := st.errs ++ validateClaimSpec c }
    for thm in c.theorems do
      match resolveAuditName qEnv c.mod thm with
      | none =>
        st := { st with errs := st.errs.push s!"claim '{c.id}' ({c.mod}): missing theorem {thm}" }
      | some resolvedNm =>
        if emitFp then IO.println (sigFingerprintLine qEnv c.mod resolvedNm)
        if c.axiomsKind == "std3" then
          st ← auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDefer .std3
            resolvedNm.toString resolvedNm st
        else if c.axiomsKind == "attest_obs" then
          if isTier0Module c.mod || isTier0Module c.fileMod || isTier0Module resolvedNm ||
              (getModuleName? qEnv resolvedNm).any isTier0Module then
            st := { st with errs := st.errs.push (s!"claim '{c.id}' ({resolvedNm}): " ++
              "axioms='attest_obs' is forbidden on Tier-0 declaration") }
          else st ← (auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDefer
            .attestObs s!"{c.id}:{resolvedNm}" resolvedNm st)
        else st := { st with errs := st.errs.push (
          s!"claim '{c.id}' ({c.mod}): invalid axioms kind '{c.axiomsKind}'") }
        st := { st with errs := st.errs ++ (← checkClaimBinders qEnv c resolvedNm) }
        checked := checked + 1
  st ← flushPendingReplayAndIR qEnv trustedStd initMods csimpMap isPriv allowDefer st
  return { checked, errs := st.errs, visSize := st.vis.size, obsNativeCount := st.obsNative.size,
           obsInterpCount := st.obsInterp.size, missing := false, needsPriv := st.needsPriv,
           extraMods := st.extraMods }
private def auditClaimsGroup (jsonPath grp : String) (claims : Array ClaimSpec) :
    IO (Nat × Bool) := do
  let groupClaims := claims.filter (·.arch == grp); if groupClaims.isEmpty then return (0, false)
  let preErrs := groupClaims.foldl (init := #[]) fun a c => a ++ validateClaimSpec c
  if !preErrs.isEmpty then
    for e in preErrs do IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println s!"audit_axioms --check-binders [{grp}]: 0 theorems checked (bad={preErrs.size})"
    return (0, true)
  let mut (modSeen, mods) : Std.HashSet Name × Array Name := ({}, #[])
  for c in groupClaims do
    if !modSeen.contains c.mod then modSeen := modSeen.insert c.mod; mods := mods.push c.mod
  try
    let res ← runWithPrivRetry mods (groupClaims.any (·.axiomsKind == "attest_obs"))
      fun env ad isF ex => runClaimsPass groupClaims env true ad isF ex
    clearGlobalAuditCaches; for e in res.errs do IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println
      s!"audit_axioms --check-binders [{grp}]: {res.checked} theorems checked (bad={res.errs.size})"
    return (res.checked, !res.errs.isEmpty)
  catch e =>
    retryPerModuleSubproc grp mods (fun m => #["--check-binders-module", grp, m.toString, jsonPath])
      e
private def okTotal (n : Nat) (lbl : String) : IO UInt32 := do
  IO.println s!"audit_axioms: TOTAL {n} theorems verified ({lbl})"; return 0
private def runCheckBindersAll (jsonPath : String) : IO UInt32 := do
  match parseClaimsJson (← IO.FS.readFile jsonPath) with
  | .error err => IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"; return 2
  | .ok claims =>
    let schemaErrs := claims.foldl (init := #[]) fun a c => a ++ validateClaimSpec c
    if !schemaErrs.isEmpty then
      for e in schemaErrs do IO.eprintln s!"FAIL: {e}"
      IO.eprintln s!"audit_axioms --check-binders: FAILED ({schemaErrs.size} schema/tier error(s))"
      return 1
    let activeGrps := #["generic", "x64", "arm64"].filter fun g =>
      claims.any fun c => c.arch == g && c.mod != Name.anonymous
    let (total, failed) ← runArgBatchesParallel
      (activeGrps.map fun g => #["--check-binders-group", g, jsonPath]) activeGrps.size
    if failed then
      IO.eprintln s!"audit_axioms --check-binders: FAILED (checked {total} theorems)"; return 1
    okTotal total (bindersSummaryLabel claims)
private def manifestSummaryLabel (allowAttestObs : Bool) : String :=
  if allowAttestObs then "0 unsafe, <= std3 + attest_obs" else "0 unsafe, <= std3"
private def runManifestMode (manifestPath : String) (allowAttestObs printFp : Bool) :
    IO UInt32 := do
  match parseManifest (← IO.FS.readFile manifestPath) allowAttestObs with
  | .error err => IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"; return 2
  | .ok groups =>
    let (total, failed) ← if groups.size <= 1 then do
        initSearchPath (← findSysroot)
        groups[0]?.elim (pure (0, false)) fun g =>
          auditGroup manifestPath allowAttestObs g.name g.tier g.entries printFp
      else runGroupsParallel manifestPath allowAttestObs groups printFp
    if failed then IO.eprintln s!"audit_axioms: FAILED (checked {total} theorems)"; return 1
    okTotal total (manifestSummaryLabel allowAttestObs)
private def runManifestTarget (targetGrp : String) (targetMod? : Option String)
    (manifestPath : String) (allowAttestObs printFp : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match parseManifest (← IO.FS.readFile manifestPath) allowAttestObs with
  | .error err => IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"; return 2
  | .ok groups =>
    let some g := groups.find? (·.name == targetGrp)
      | IO.eprintln s!"FAIL: group not found in manifest: {targetGrp}"; return 2
    let (cnt, failed) ← match targetMod? with
      | none => auditGroup manifestPath allowAttestObs targetGrp g.tier g.entries printFp
      | some targetMod =>
        let m := parseName targetMod
        auditEnv s!"{targetGrp}:{targetMod}" g.tier #[m] (g.entries.filter (·.1 == m)) printFp
    if failed then return 1 else okTotal cnt (manifestSummaryLabel allowAttestObs)
private def usageMsg := "Usage: audit_axioms [--strict-std3 | --allow-attest-obs] " ++
  "[--fingerprints] <manifest> | audit_axioms --check-binders <claims.json>"
private def conflictTierMsg :=
  "conflicting flags: --strict-std3 and --allow-attest-obs cannot be combined"
private def stripTierFlags :
    List String → Bool → Bool → Bool → Except String (Bool × Bool × List String)
  | "--strict-std3" :: r, _, o, fp => if o then .error conflictTierMsg else
      stripTierFlags r true false fp
  | "--allow-attest-obs" :: r, s, _, fp => if s then .error conflictTierMsg else
      stripTierFlags r false true fp
  | "--fingerprints" :: r, s, o, _ => stripTierFlags r s o true
  | args, _, o, fp => .ok (o, fp, args)
private def runCheckBindersSubset (jsonPath targetGrp : String)
    (modFilter? : Option Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match parseClaimsJson (← IO.FS.readFile jsonPath) with
  | .error err => IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"; return 2
  | .ok claims =>
    let sub := claims.filter fun c => c.arch == targetGrp && (modFilter?.elim true (c.mod == ·))
    let (cnt, failed) ← auditClaimsGroup jsonPath targetGrp sub
    if failed then return 1 else okTotal cnt (bindersSummaryLabel sub)
public def main (args : List String) : IO UInt32 := do
  match stripTierFlags args false false false with
  | .error msg => IO.eprintln s!"FAIL: {msg}\n{usageMsg}"; return 2
  | .ok (allowObs, fp, rest) =>
    let bad := do IO.eprintln usageMsg; return (2 : UInt32)
    match rest with
    | ["--group", grp, p] => runManifestTarget grp none p allowObs fp
    | ["--group-fp", grp, p] => runManifestTarget grp none p allowObs true
    | ["--module", grp, m, p] => runManifestTarget grp (some m) p allowObs fp
    | ["--module-fp", grp, m, p] => runManifestTarget grp (some m) p allowObs true
    | ["--check-binders", p] => if allowObs || fp then bad else runCheckBindersAll p
    | ["--check-binders-group", grp, p] =>
      if allowObs || fp then bad else runCheckBindersSubset p grp none
    | ["--check-binders-module", grp, m, p] =>
      if allowObs || fp then bad else runCheckBindersSubset p grp (some (parseName m))
    | [p] => if p.startsWith "-" then bad else runManifestMode p allowObs fp | _ => bad
