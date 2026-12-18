module
import Lean
import LeanQbe.T.Native.Std3GuardElab
import scripts.AuditAxiomsIR
/-!
Single-session compiled `.olean` axiom/purity/IR/binder auditor (`audit_axioms`).
Enforces Tier-0 (`--strict-std3`), Tier-1 (`--allow-attest-obs`), iterative purity DFS,
kernel replay, `_unsafe_rec` + IR/LCNF verification, `--fingerprints`, and `--check-binders`.
-/
set_option autoImplicit false
open Lean AuditAxiomsIR
open LeanQbe.T.Native.Std3Guard (allowedStd3Axioms classifySpecialImpl isImpureInitDecl
  isPanicLeaf isPartialPanicSiteName isPureInitStubModule isTrustedMetaName isTrustedOpaqueName)
private def parseName (s : String) : Name := (s.splitOn ".").foldl Name.str Name.anonymous
private def hexChar (n : Nat) : Char :=
  Char.ofNat ((if n < 10 then '0' else 'a').toNat + (if n < 10 then n else n - 10))
private def u64HexGo : Nat → Nat → String → String
  | 0, _, a => a | k + 1, x, a => u64HexGo k (x / 16) (String.singleton (hexChar (x % 16)) ++ a)
private def u64Hex (v : UInt64) : String := u64HexGo 16 v.toNat ""
private def countForallBinders : Expr → Nat | .forallE _ _ b _ => 1 + countForallBinders b | _ => 0
private def sigFingerprintLine (env : Environment) (modNm resolvedNm : Name) : String :=
  (env.find? resolvedNm).elim s!"SIG {modNm} {resolvedNm} missing 0" fun ci =>
    s!"SIG {modNm} {resolvedNm} {u64Hex ci.type.hash} {countForallBinders ci.type}"
private abbrev ModConstMap := Std.HashMap Name ConstantInfo
private initialize sysLibRef : IO.Ref (Option (System.FilePath × String)) ← IO.mkRef none
private initialize sealedKEnvRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize replayedDeclsRef : IO.Ref ModConstMap ← IO.mkRef {}
private initialize modPubCacheRef : IO.Ref (Std.HashMap Name ModConstMap) ← IO.mkRef {}
private initialize kernelVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize irVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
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
private def collectInitModules (env : Environment) (trustedStd : Std.HashSet Name) :
    Std.HashSet Name := if !trustedStd.contains `Init then {} else collectModClosure
  (buildModIdxMap env.header.moduleNames) env.header.moduleData trustedStd #[`Init] {}
private def isTrustedInitDef (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool := !ci.isUnsafe && !isImpureInitDecl c &&
  isInitModule initMods env c && (!isOpaqueDecl env c ci || isTrustedOpaque initMods env false c ci)
private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)
private def isTrustedMeta (env : Environment) (isRoot : Bool) (c : Name) (ci : ConstantInfo) :=
  isTrustedMetaName (getModuleName? env) isRoot ci.isUnsafe (ci.type == .const ``Lean.Syntax []) c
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
          isAllowedNonCtorImpl trustedStd initMods env isPriv c impName ci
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
